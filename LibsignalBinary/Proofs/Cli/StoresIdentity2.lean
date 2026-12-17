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
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import LibsignalBinary.Proofs.Cli.StoresIdentity3
import GeneratedLean.CliAtoms

/-!
# `IdentityFiles` `{closure#0}` Polls: `get_local_registration_id` & `get_identity` (`Cli.StoresIdentity2`)

Proves the `0-sorry` `{closure#0}` poll contracts `poll_get_local_registration_id_ok` (`77i`) and
`poll_get_identity_ok` (`79i`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  ReachesAt regsOwn StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice writeSlice readSlice_length)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord SignalProtocolErrorValOwn
  SignalProtocolErrorAnyOwn ResultNeg2Own ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo
  reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (getIdentityPollAtom getLocalRegistrationIdPollAtom
  evalPeerIdentity evalGetLocalRegId OptIdentityKeyAt PollReadyU32ResultOwn PollReadyOptIkResultOwn
  BoxedFuture16SelfOwn BoxedFuture24AddrOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS regIdFileBytes identitiesDirBytes
  decodeIdentityKey DirValidRead dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap reaches_materialize_uninit
  leBytes64_word64_exact leBytes128_word128_exact ptsToU64_pair_eq headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (abiCallOk_conseq_ctx speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (regIdFileAtom identitiesDirAtom malformedMsgAtom
  rodata_reg_id_file_ptsTo rodata_identities_dir_ptsTo rodata_malformed_msg_ptsTo dirGetOpt_eq dirValidRead_iff)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (CsAboveX27 csAboveX27_refl csAboveX27_call csAboveX27_regs
  reaches_sep_apply ws_len step_ws cliAddressRef_open dirOwn_eq evalPeerIdentity_eq truncate32_zeroExtend64
  uninit_split bfm_if_false leBytes32_word32_exact take_drop_step readSlice16_0 readSlice16_8 writeSlice_zero_prefix unpack_x26_bits)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30 identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30

/-! ## 1. Callee-Saved & Bitfield Byte-Packing Helpers -/

private def CsAboveX23 (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved ({ rb0 with x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23, x29 := r.x29, sp := r.sp }) r

private theorem csAboveX23_refl (r : MachineRegs) : CsAboveX23 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csAboveX23_call {rb0 rS r2 r3 : MachineRegs} (hc : CalleeSavedPreserved r2 r3) (hs : CsAboveX23 rb0 rS)
    (hx24 : r2.x24 = rb0.x24 := by rfl) (hx25 : r2.x25 = rb0.x25 := by rfl) (hx26 : r2.x26 = rb0.x26 := by rfl) (hx27 : r2.x27 = rb0.x27 := by rfl) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX23 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, hc.6.trans hx24, hc.7.trans hx25, hc.8.trans hx26, hc.9.trans hx27, hc.10.trans hx28, rfl, rfl,
   hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14), hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16),
   hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18), hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

private theorem csAboveX23_regs {rb0 rS : MachineRegs} (r2 : MachineRegs) (hs : CsAboveX23 rb0 rS)
    (hx24 : r2.x24 = rb0.x24 := by rfl) (hx25 : r2.x25 = rb0.x25 := by rfl) (hx26 : r2.x26 = rb0.x26 := by rfl) (hx27 : r2.x27 = rb0.x27 := by rfl) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX23 rb0 r2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, hx24, hx25, hx26, hx27, hx28, rfl, rfl,
   hd8.trans hs.13, hd9.trans hs.14, hd10.trans hs.15, hd11.trans hs.16, hd12.trans hs.17, hd13.trans hs.18, hd14.trans hs.19, hd15.trans hs.20⟩

private theorem intro_ptsTo_nil (p : BitVec 64) (dq : Dfrac) (C P : SepProp) : C ∗ P ⊢ C ∗ ptsTo p dq [] ∗ P := by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl
private theorem pull_pure_2 {A : SepProp} {φ : Prop} {R Q : SepProp} (h : φ → A ∗ R ⊢ Q) : A ∗ ⌜φ⌝ ∗ R ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (A ∗ R)) (pure_sepConj_elim_left h)
private theorem pull_pure_4 {A B C : SepProp} {φ : Prop} {R Q : SepProp} (h : φ → A ∗ B ∗ C ∗ R ⊢ Q) : A ∗ B ∗ C ∗ ⌜φ⌝ ∗ R ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) (pure_sepConj_elim_left h)

private theorem evalGetLocalRegId_eq (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8))) :
    evalGetLocalRegId entries chOwn = match dirGetOpt entries [] chOwn regIdFileBytes with | some [b0, b1, b2, b3] => some (b3 ++ b2 ++ b1 ++ b0) | _ => none := by
  unfold evalGetLocalRegId; rw [dirGetOpt_eq]; rfl

private theorem orr_u32_pair_u64 (w : BitVec 64) :
    BitVec.zeroExtend 64 (word32OfBytesLE (leBytes64 w) 0) ||| (BitVec.zeroExtend 64 (word32OfBytesLE (leBytes64 w) 4) <<< 32) = w := by
  set u0 := word32OfBytesLE (leBytes64 w) 0; set u1 := word32OfBytesLE (leBytes64 w) 4
  suffices BitVec.zeroExtend 64 u0 ||| (BitVec.zeroExtend 64 u1 <<< 32) = u1 ++ u0 from this.trans (AtomSep.Pure.word64OfBytesLE_leBytes64 w)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp [h32, hi]
  · rw [BitVec.getLsbD_of_ge u0 _ (by omega)]; simp [h32, hi, show i - 32 < 64 by omega]

private theorem word32_four_bytes (b0 b1 b2 b3 : BitVec 8) : word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := rfl

private theorem writeSlice_malformedMsg (u14 : List (BitVec 8)) (hu : u14.length = 14) :
    writeSlice (writeSlice u14 0 (leBytes64 (word64OfBytesLE (readSlice malformedMsgAtom.bytes 0 8) 0))) 6
      (leBytes64 (word64OfBytesLE (readSlice malformedMsgAtom.bytes 6 8) 0)) = malformedMsgAtom.bytes := by
  rcases u14 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at hu
  unfold writeSlice readSlice; rfl

private theorem atomsep_bfi64_8_56_eq (dst src : BitVec 64) {mClr mLow : BitVec 64}
    (hc : mClr = ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) := by decide) (hl : mLow = BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) := by decide) :
    (dst &&& mClr ||| (src &&& mLow) <<< 8) = evalBitfield .W64 .BFM dst src 56 55 := by rw [hc, hl]; rfl

private theorem bfi64_low8_high56 (dst src : BitVec 64) :
    evalBitfield .W64 .BFM dst src 56 55 = (dst &&& (BitVec.allOnes 8).setWidth 64) ||| ((src &&& (BitVec.allOnes 56).setWidth 64) <<< 8) := rfl

private theorem bfi64_preserve_word (w : BitVec 64) : evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (BitVec.truncate 32 w)) (w >>> 8) 56 55 = w := by
  rw [bfi64_low8_high56]; dsimp only [BitVec.zeroExtend, BitVec.truncate]; ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, show i < 32 by omega, decide_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  · simp only [hi8, decide_false, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, show i - 8 < 64 by omega, show i - 8 < 56 by omega, decide_true, Bool.and_true]; congr 1; omega

private theorem bfi64_preserve_word_full (w : BitVec 64) : evalBitfield .W64 .BFM w (w >>> 8) 56 55 = w := by
  rw [bfi64_low8_high56]; ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, decide_true, Bool.and_true, Bool.not_true, Bool.false_and, Bool.or_false]
  · simp only [hi8, decide_false, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, show i - 8 < 64 by omega, show i - 8 < 56 by omega, decide_true, Bool.and_true]; congr 1; omega

private theorem bfi64_zero_head (src : BitVec 64) :
    ∃ t7 : List (BitVec 8), t7.length = 7 ∧ leBytes64 (evalBitfield .W64 .BFM 0#64 src 56 55) = 0#8 :: t7 := by
  let w := evalBitfield .W64 .BFM 0#64 src 56 55; refine ⟨(leBytes64 w).drop 1, rfl, ?_⟩
  have h0 : BitVec.extractLsb' 0 8 w = 0#8 := by
    dsimp only [w]; rw [bfi64_low8_high56]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  dsimp only [w] at h0 ⊢; unfold leBytes64; simp only [List.drop_succ_cons, List.drop_zero, h0]

private theorem bfi64_one_head (x26 : BitVec 64) :
    leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55) =
      [1#8] ++ leBytes32 (BitVec.truncate 32 x26) ++ leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++ [BitVec.truncate 8 (x26 >>> 48)] := by
  rw [bfi64_low8_high56, show (1#64 : BitVec 64) &&& (BitVec.allOnes 8).setWidth 64 = (1#8).setWidth 64 from rfl]
  unfold leBytes64 leBytes32 leBytes16; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem split_uninit48 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) := by
  rw [uninit_split p 8 40 48 (p + 8#64), uninit_split (p + 8#64) 8 32 40 (p + 16#64), uninit_split (p + 16#64) 16 16 32 (p + 32#64)]

private theorem split_uninit48_16x3 (p : BitVec 64) : ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) := by
  rw [uninit_split p 16 32 48 (p + 16#64), uninit_split (p + 16#64) 16 16 32 (p + 32#64)]

/-! ## 2. `IdentityFiles::get_local_registration_id::{closure#0}` (`77i`) -/

private theorem pack_u32_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (id : BitVec 32)
    {g9 : BitVec 32} {g21 g10 g11 g12 : BitVec 64} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (p + 8#64) .full (leBytes32 id ++ leBytes32 g9) ∗
      ptsTo (p + 16#64) .full (leBytes64 g21 ++ leBytes64 g10) ∗
      ptsTo (p + 32#64) .full (leBytes64 g11 ++ leBytes64 g12)) ⊢ PollReadyU32ResultOwn block p (some id) := by
  let t36 := leBytes32 g9 ++ (leBytes64 g21 ++ leBytes64 g10) ++ (leBytes64 g11 ++ leBytes64 g12)
  unfold PollReadyU32ResultOwn ptsToU64 ptsToU32
  refine Entails.trans ?_ (sepExists_intro _ t36); refine pure_sepConj_intro_left ⟨hp, rfl⟩ ?_; dsimp only [t36]
  rw [ptsTo_append (addr := p + 8#64) (by simp), show (leBytes32 id).length = 4 from rfl, show (p + 8#64) + BitVec.ofNat 64 4 = p + 12#64 by bv_omega,
      List.append_assoc, ptsTo_append (addr := p + 12#64) (by simp), show (leBytes32 g9).length = 4 from rfl,
      show (p + 12#64) + BitVec.ofNat 64 4 = p + 16#64 by bv_omega, ptsTo_append (addr := p + 16#64) (bs1 := leBytes64 g21 ++ leBytes64 g10) (by simp),
      show (leBytes64 g21 ++ leBytes64 g10).length = 16 from rfl, show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega]
  sep_perm

private theorem pack_malformed_sret (block : BitVec 64 → Nat → SepProp) {sretPtr msgBuf : BitVec 64} {tail16 : List (BitVec 8)}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hmsgNe : msgBuf ≠ 0#64) (hmsgBnd : msgBuf.toNat + 14 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (ptsTo sretPtr .full (leBytes64 (speTagBaseWord + 1#64)) ∗ ptsTo (sretPtr + 8#64) .full (leBytes32 14#32 ++ leBytes32 0#32) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf ++ leBytes64 14#64) ∗ ptsTo (sretPtr + 32#64) .full tail16 ∗
      ptsTo msgBuf .full malformedMsgAtom.bytes ∗ block msgBuf 14) ⊢ PollReadyU32ResultOwn block sretPtr none := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show leBytes32 14#32 ++ leBytes32 0#32 = leBytes64 14#64 from rfl]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (sretPtr + 16#64) msgBuf 14#64).symm]
  have hvec : (ptsTo (sretPtr + 8#64) .full (leBytes64 14#64) ∗ ptsToU64 (sretPtr + 16#64) .full msgBuf ∗
      ptsToU64 ((sretPtr + 16#64) + 8#64) .full 14#64 ∗ ptsTo msgBuf .full malformedMsgAtom.bytes ∗ block msgBuf 14) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full malformedMsgAtom.bytes := by
    change (ptsToU64 (sretPtr + 8#64) .full 14#64 ∗ _) ⊢ _
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega, show ((sretPtr + 8#64) + 8#64) + 8#64 = (sretPtr + 8#64) + 16#64 by bv_omega,
        show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl]
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 14); refine Entails.trans ?_ (sepExists_intro _ msgBuf)
    rw [show malformedMsgAtom.bytes.length = 14 by decide]
    refine pure_sepConj_intro_left ⟨hs8, Nat.le_refl 14, by decide, hmsgNe, hmsgBnd⟩ ?_
    simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel
  sep_rw [hvec]; unfold PollReadyU32ResultOwn SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 malformedMsgAtom.bytes tail16))
  dsimp only [SignalProtocolErrorValOwn]; unfold ptsToU64; refine pure_sepConj_intro_left ⟨hsret48, by decide, ht16⟩ ?_
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl]; sep_cancel

private theorem reassemble_spe40_sret (p : BitVec 64) {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    (ptsTo (p + 8#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bsTail 0 8) 0))) ++
       leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bsTail 0 8) 4)))) ∗
     ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice bsTail 8 16) 0) ++ leBytes64 (word64OfBytesLE (readSlice bsTail 8 16) 8)) ∗
     ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice bsTail 24 16) 0) ++ leBytes64 (word64OfBytesLE (readSlice bsTail 24 16) 8))) =
    ptsTo (p + 8#64) .full bsTail := by
  rw [readSlice16_0 bsTail 8, readSlice16_8 bsTail 8, readSlice16_0 bsTail 24, readSlice16_8 bsTail 24]; simp only [truncate32_zeroExtend64]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [readSlice, ht]), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [readSlice, ht]),
      leBytes64_word64_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega)),
      leBytes64_word64_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega))]
  have h08 : ((readSlice bsTail 0 8).drop 0).take 4 ++ ((readSlice bsTail 0 8).drop 4).take 4 = readSlice bsTail 0 8 := by
    have l08 : (readSlice bsTail 0 8).length = 8 := readSlice_length (by omega)
    conv_rhs => change (readSlice bsTail 0 8).drop 0; rw [take_drop_step 0 4, take_drop_step 4 4, List.drop_eq_nil_of_le (by omega)]
    unfold readSlice; simp only [List.append_nil]
  have h8_24 : readSlice bsTail 8 8 ++ readSlice bsTail 16 8 = readSlice bsTail 8 16 := by
    unfold readSlice; simpa [List.take_take, List.drop_take, List.drop_drop] using List.take_append_drop 8 ((bsTail.drop 8).take 16)
  have h24_40 : readSlice bsTail 24 8 ++ readSlice bsTail 32 8 = readSlice bsTail 24 16 := by
    unfold readSlice; simpa [List.take_take, List.drop_take, List.drop_drop] using List.take_append_drop 8 ((bsTail.drop 24).take 16)
  rw [h08, h8_24, h24_40]
  have ha := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := readSlice bsTail 8 16) (bs2 := readSlice bsTail 24 16) (by simp [readSlice, ht])).symm
  rw [show (readSlice bsTail 8 16).length = 16 from readSlice_length (by omega), show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega] at ha
  have hb := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := readSlice bsTail 0 8) (bs2 := readSlice bsTail 8 16 ++ readSlice bsTail 24 16) (by simp [readSlice, ht])).symm
  rw [show (readSlice bsTail 0 8).length = 8 from readSlice_length (by omega), show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at hb
  have hcat : readSlice bsTail 0 8 ++ (readSlice bsTail 8 16 ++ readSlice bsTail 24 16) = bsTail := by
    change _ = bsTail.drop 0; conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 16, take_drop_step 24 16, List.drop_eq_nil_of_le (by omega : bsTail.length ≤ 40)]
    simp only [List.append_nil]
  rw [ha, hb, hcat]

private def getLocalRegIdPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqPath dqFn dqMsg dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ (pl.atomAddr regIdFileAtom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64 ∧
      (pl.atomAddr malformedMsgAtom.id).toNat + malformedMsgAtom.bytes.length ≤ 2 ^ 64 ∧ DirValidRead entries [] chOwn regIdFileBytes ∧
      DIR_GET_PHYS + mallocPhysCost 14 ≤ physAvail ∧ DIR_GET_SLOTS + mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗ DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗ ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr regIdFileAtom.id) dqFn regIdFileBytes ∗ ptsTo (pl.atomAddr malformedMsgAtom.id) dqMsg malformedMsgAtom.bytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyU32ResultOwn m.Block sretPtr (evalGetLocalRegId entries chOwn) ∗ BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗ ptsTo 1#64 dqPath [] ∗ ptsTo (pl.atomAddr regIdFileAtom.id) dqFn regIdFileBytes ∗
    ptsTo (pl.atomAddr malformedMsgAtom.id) dqMsg malformedMsgAtom.bytes ∗ openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DIR_GET_PHYS + mallocPhysCost 14)) (slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 14))

set_option maxHeartbeats 400000 in
private theorem identity_files_get_local_registration_id_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqPath dqFn dqMsg dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8))) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegIdPollAtomSpec m sretPtr futPtr selfPtr dqOwn dqPath dqFn dqMsg dqFs entries chOwn physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getLocalRegistrationIdPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv3c := hpl.no_veneers getLocalRegistrationIdPollAtom.id 0x3c; have hv74 := hpl.no_veneers getLocalRegistrationIdPollAtom.id 0x74
  have hv88 := hpl.no_veneers getLocalRegistrationIdPollAtom.id 0x88; have hv94 := hpl.no_veneers getLocalRegistrationIdPollAtom.id 0x94
  have hvc8 := hpl.no_veneers getLocalRegistrationIdPollAtom.id 0xc8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hm_le : m.mallocStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
  have hf_le : m.freeStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have hget_st : 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ 8608 + maxSt := Nat.le_refl _
  have _ : 32 + m.mallocStackNeed ≤ 8608 + maxSt := by omega
  have _ : m.freeStackNeed ≤ 8608 + maxSt := by omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getLocalRegIdPollAtomSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hfn_bnd, _hmsg_ro_bnd, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16SelfOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  rw [show 8720 + maxSt = 112 + (8608 + maxSt) by omega]; sym_stack_alloc 112; rw [show 112 + (8608 + maxSt) - 112 = 8608 + maxSt by omega]
  have hspF : (rb.sp - 112#64).toNat + 112 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 112 + 112 ≤ _; omega
  have hspF48 : (rb.sp - 112#64).toNat + 48 ≤ 2 ^ 64 := by omega
  sym_steps to 0x3c
  have hget_pre : (rb.sp - 112#64).toNat + 48 ≤ 2 ^ 64 ∧ (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
      (pl.atomAddr regIdFileAtom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries [] chOwn regIdFileBytes ∧
      DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail := ⟨hspF48, by decide, hfn_bnd, hvread, by omega, by omega⟩
  sym_call (hintra.dir_get_ok (rb.sp - 112#64) selfPtr 1#64 (pl.atomAddr regIdFileAtom.id) dqOwn dqPath dqFn dqFs entries [] chOwn regIdFileBytes physAvail slotsAvail)
  have hcs0 : CsAboveX23 rb rb_ret := csAboveX23_call ‹_› (csAboveX23_refl rb); sym_bind_regs rbAfterGet
  let p1 := physAvail - DIR_GET_PHYS; let s1 := slotsAvail - DIR_GET_SLOTS
  let pEnd := physAvail - (DIR_GET_PHYS + mallocPhysCost 14); let sEnd := slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 14)
  have hu8_1 : ptsTo (rb.x0 + 8#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))] = ptsToU8 (rb.x0 + 8#64) .full 1#8 := rfl
  rw [split_uninit48 rb.x8]
  let jPost (res : Option (BitVec 32)) : SepProp :=
    ∃ₛ rbJ : MachineRegs, ⌜rbJ.sp = rb.sp - 112#64 ∧ CsAboveX23 rb rbJ⌝ ∗ regsOwn rbJ ∗ StackBelow (rb.sp - 112#64) (8608 + maxSt) ∗
      PollReadyU32ResultOwn m.Block rb.x8 res ∗ ptsToU8 (rb.x0 + 8#64) .full 1#8 ∗ ptsTo (pl.atomAddr malformedMsgAtom.id) dqMsg malformedMsgAtom.bytes ∗
      ptsToUninit (rb.sp - 112#64) 48 ∗ m.Heap pEnd sEnd
  have close_j : ∀ {res : Option (BitVec 32)} {S : SepProp} (rbJ : MachineRegs) (hspJ : rbJ.sp = rb.sp - 112#64) (hcs : CsAboveX23 rb rbJ)
      (hS : S ⊢ regsOwn rbJ ∗ StackBelow (rb.sp - 112#64) (8608 + maxSt) ∗ PollReadyU32ResultOwn m.Block rb.x8 res ∗
        ptsToU8 (rb.x0 + 8#64) .full 1#8 ∗ ptsTo (pl.atomAddr malformedMsgAtom.id) dqMsg malformedMsgAtom.bytes ∗ ptsToUninit (rb.sp - 112#64) 48 ∗ m.Heap pEnd sEnd),
      Reaches onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id + 0x104#64) S (fun pc' => ⌜pc' = pl.atomAddr getLocalRegistrationIdPollAtom.id + 0x104#64⌝ ∗ jPost res) :=
    fun rbJ hspJ hcs hS => Reaches.mono_post
      (fun _ => sepConj_mono_right _ (by refine Entails.trans ?_ (sepExists_intro _ rbJ); exact pure_sepConj_intro_left ⟨hspJ, hcs⟩ hS)) (ReachesAt.refl onExit _ _)
  have hjoin : ReachesAt onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id + 0x40#64) (pl.atomAddr getLocalRegistrationIdPollAtom.id + 0x104#64)
      (ctx ∗ regsOwn rbAfterGet ∗ StackBelow (rb.sp - 112#64) (8608 + maxSt) ∗ ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 8 ∗
        ptsToUninit (rb.x8 + 16#64) 16 ∗ ptsToUninit (rb.x8 + 32#64) 16 ∗ ptsTo (rb.x0 + 8#64) .full [0#8] ∗
        ptsTo (pl.atomAddr malformedMsgAtom.id) dqMsg malformedMsgAtom.bytes ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (rb.sp - 112#64) .full (dirGetOpt entries [] chOwn regIdFileBytes) ∗ m.Heap p1 s1)
      (jPost (evalGetLocalRegId entries chOwn)) := by
    rw [evalGetLocalRegId_eq]
    cases hget : dirGetOpt entries [] chOwn regIdFileBytes with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]
      refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (rb.sp - 112#64) hspF48]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [show ptsToU64 (rb.sp - 112#64) .full w0 = ptsTo (rb.sp - 112#64) .full (leBytes64 w0) from rfl]; sym_steps to 0x50; sym_branch hbr_cmn
      · sym_steps to 0x104
        refine reaches_forget_ptsTo (rb.sp - 112#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 112#64) + 8#64) 40 (by sep_frame; exact Entails.rfl) htail_len
            (reaches_sep_apply (Entails.of_eq (uninit_split (rb.sp - 112#64) 8 40 48 ((rb.sp - 112#64) + 8#64)).symm) (by sep_frame; exact Entails.rfl) ?_))
        refine reaches_sep_apply (Entails.of_eq (reassemble_spe40_sret rb.x8 htail_len)) (by sep_frame; exact Entails.rfl) ?_
        rw [show ptsTo rb.x8 .full (leBytes64 w0) = ptsToU64 rb.x8 .full w0 from rfl, hu8_1]
        refine reaches_sep_apply (hrec_spe rb.x8 hsret) (by sep_frame; exact Entails.rfl)
          (reaches_sep_apply (m.Heap_mono (by omega : pEnd ≤ p1) (by omega : sEnd ≤ s1)) (by sep_frame; exact Entails.rfl) ?_)
        sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX23_regs rbJ hcs0) (by unfold PollReadyU32ResultOwn; dsimp only; sep_cancel)
      · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
    | some bs =>
      dsimp only [ResultNeg2AnyErrOwn]; by_cases hlen4 : bs.length = 4
      · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try simp at hlen4
        dsimp only; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
        rw [show (rb.sp - 112#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 112#64) + 32#64 by bv_omega]
        unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
        have hc_ne0 : capB ≠ 0 := by dsimp at hleB; omega
        simp only [hc_ne0, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
        rw [show ((rb.sp - 112#64) + 8#64) + 8#64 = (rb.sp - 112#64) + 16#64 by bv_omega, show ((rb.sp - 112#64) + 8#64) + 16#64 = (rb.sp - 112#64) + 24#64 by bv_omega,
            show ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 capB) = ptsTo ((rb.sp - 112#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 capB)) from rfl]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) bufB 4#64)]; sym_steps to 0x58; rw [orr_u32_pair_u64 (BitVec.ofNat 64 capB)]
        refine reaches_forget_ptsTo (rb.sp - 112#64) 8 (by unfold ptsToU64; sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 112#64) + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl
            (reaches_forget_ptsTo ((rb.sp - 112#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl
              (reaches_forget_ptsTo ((rb.sp - 112#64) + 32#64) 16 (by sep_frame; exact Entails.rfl) hpad16
                (reaches_sep_apply (Entails.of_eq (split_uninit48 (rb.sp - 112#64)).symm) (by sep_frame; exact Entails.rfl) ?_))))
        sym_steps to 0x64; rw [word32_four_bytes b0 b1 b2 b3]; sym_branch hcbz
        · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbz))
        · refine reaches_forget_vec_data bufB capB [b0, b1, b2, b3] hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x74; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
          have hcs1 := csAboveX23_call ‹_› hcs0; sym_steps to 0x104
          refine reaches_sep_apply (pack_u32_ok m.Block rb.x8 (b3 ++ b2 ++ b1 ++ b0) hsret) (by sep_frame; exact Entails.rfl)
            (reaches_sep_apply (m.Heap_mono (by omega : pEnd ≤ p1) (by omega : sEnd ≤ s1)) (by sep_frame; exact Entails.rfl) ?_)
          rw [hu8_1]; sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX23_regs rbJ hcs1) (by sep_cancel)
      · have heval_none : (match (some bs : Option (List (BitVec 8))) with | some [b0, b1, b2, b3] => some (b3 ++ b2 ++ b1 ++ b0) | _ => none) = none := by
          rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> first | rfl | exact False.elim (hlen4 rfl)
        rw [heval_none]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
        rw [show (rb.sp - 112#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 112#64) + 32#64 by bv_omega]
        unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
        have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
        rw [show ((rb.sp - 112#64) + 8#64) + 8#64 = (rb.sp - 112#64) + 16#64 by bv_omega, show ((rb.sp - 112#64) + 8#64) + 16#64 = (rb.sp - 112#64) + 24#64 by bv_omega,
            show ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 capB) = ptsTo ((rb.sp - 112#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 capB)) from rfl]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) bufB (BitVec.ofNat 64 bs.length))]; sym_steps to 0x58; rw [orr_u32_pair_u64 (BitVec.ofNat 64 capB)]
        refine reaches_forget_ptsTo (rb.sp - 112#64) 8 (by unfold ptsToU64; sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 112#64) + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl
            (reaches_forget_ptsTo ((rb.sp - 112#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl
              (reaches_forget_ptsTo ((rb.sp - 112#64) + 32#64) 16 (by sep_frame; exact Entails.rfl) hpad16
                (reaches_sep_apply (Entails.of_eq (split_uninit48 (rb.sp - 112#64)).symm) (by sep_frame; exact Entails.rfl) ?_))))
        sym_steps to 0x5c; sym_branch hcmp4
        · sym_call hshim; have hcs1 := csAboveX23_call ‹_› hcs0; sym_steps to 0x94
          have hpure_alloc : 1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧ mallocPhysCost (14#64 : BitVec 64).toNat ≤ p1 ∧ mallocSlotsCost (14#64 : BitVec 64).toNat ≤ s1 :=
            ⟨by decide, by decide, by decide, by decide, by dsimp +zetaDelta only [p1]; change mallocPhysCost 14 ≤ _; omega,
              by dsimp +zetaDelta only [s1]; change mallocSlotsCost 14 ≤ _; omega⟩
          sym_call (rust_alloc_in_runtime_ctx m p1 s1 hpl.runtime hext.runtimeCtx hext.mallocCtx)
          sym_open_inv as ⟨hmsg_ne, _, _, hmsg_bnd⟩; have hcs2 := csAboveX23_call ‹_› hcs1; sym_branch hoom
          · exfalso; simp at hoom; exact hmsg_ne hoom
          · change rb_ret.x0.toNat + 14 ≤ 2 ^ 64 at hmsg_bnd; clear hpure_alloc
            rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64) : BitVec 64).toNat = 14 from rfl, show p1 - mallocPhysCost 14 = pEnd by dsimp +zetaDelta only [p1, pEnd]; omega,
                show s1 - mallocSlotsCost 14 = sEnd by dsimp +zetaDelta only [s1, sEnd]; omega]
            refine reaches_materialize_uninit rb_ret.x0 14 (by sep_frame; exact Entails.rfl) fun u14 hu14 => ?_
            sym_steps to 0xb4; refine step_ws rb_ret.x0 14 (by sep_frame; exact Entails.rfl) (ws_len hu14) fun _ => ?_
            sym_steps to 0xb8; rw [writeSlice_malformedMsg u14 hu14]
            by_cases hc0 : capB = 0
            · subst hc0; simp only [↓reduceIte]; sym_steps to 0x104
              refine reaches_sep_apply (pack_malformed_sret m.Block hsret hmsg_ne hmsg_bnd rfl) (by sep_frame; exact Entails.rfl) ?_
              rw [hu8_1]; sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX23_regs rbJ hcs2) (by sep_cancel)
            · simp only [hc0, ↓reduceIte]; sym_branch hcbz
              · exfalso; exact hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbz))
              · refine reaches_forget_vec_data bufB capB bs hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
                sym_steps to 0xc8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
                have hcs3 := csAboveX23_call ‹_› hcs2; sym_steps to 0x104
                refine reaches_sep_apply (pack_malformed_sret m.Block hsret hmsg_ne hmsg_bnd rfl) (by sep_frame; exact Entails.rfl) ?_
                rw [hu8_1]; sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX23_regs rbJ hcs3) (by sep_cancel)
        · exfalso
          have := congrArg BitVec.toNat (show BitVec.ofNat 64 bs.length = 4#64 by simpa using hcmp4)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold FILE_CAP at hlen_fc; omega)] at this; exact hlen4 this
  refine reaches_bind_framed (by unfold ptsToU8; sep_frame; exact Entails.rfl) hjoin ?_
  dsimp only [jPost]; sym_open_inv as ⟨rbJ, hspJ, hcsJ⟩
  have hrJ : rbJ = { rbJ with sp := rb.sp - 112#64 } := by cases rbJ; subst hspJ; rfl
  rw [hrJ]; sym_steps; sym_stack_free; rw [show 8608 + maxSt + 112 = 8720 + maxSt by omega]
  dsimp only [CsAboveX23] at hcsJ; rcases hcsJ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

theorem poll_get_local_registration_id_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS + mallocPhysCost 14 ≤ physNeed) (hslots : DIR_GET_SLOTS + mallocSlotsCost 14 ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec m sretPtr futPtr selfPtr dqOwn dqFs
        entries chOwn physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (identity_files_get_local_registration_id_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      dqOwn .discarded .discarded .discarded dqFs entries chOwn physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec, getLocalRegIdPollAtomSpec]
    rw [dirOwn_eq, dirValidRead_iff]
    have hro := StoresSessionPreKey1.pers_pair (hctx.trans (rodata_reg_id_file_ptsTo pl)) (hctx.trans (rodata_malformed_msg_ptsTo pl))
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hfn_bnd; apply pull_pure_2; intro hmsg_bnd
    apply pull_pure_4; rintro ⟨hx8, hx0, _, hsret, hvread, hp, hs⟩
    refine Entails.trans (intro_ptsTo_nil 1#64 .discarded _ _) ?_
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hfn_bnd, hmsg_bnd, hvread, by omega, by omega⟩
      (by dsimp only [regIdFileAtom, malformedMsgAtom]; sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec, getLocalRegIdPollAtomSpec]; rw [dirOwn_eq]
    set pa' := physAvail - (DIR_GET_PHYS + mallocPhysCost 14); set sa' := slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 14)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

/-! ## 3. `IdentityFiles::get_identity::{closure#0}` (`79i`) -/

private theorem reassemble_spe40_q0 (p : BitVec 64) {w0 : BitVec 64} {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    (ptsTo p .full (leBytes64 w0 ++ leBytes64 (word64OfBytesLE (readSlice bsTail 0 8) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice bsTail 8 8) 0) ++ leBytes64 (word64OfBytesLE (readSlice bsTail 16 8) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bsTail 24 16) 0))) =
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bsTail) := by
  rw [leBytes128_word128_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega)),
      leBytes64_word64_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega))]
  have h0 : ptsTo p .full (leBytes64 w0 ++ readSlice bsTail 0 8) = (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (readSlice bsTail 0 8)) := by
    unfold ptsToU64; rw [ptsTo_append (by simp [readSlice, ht]), show (leBytes64 w0).length = 8 from rfl]
  have ha := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := readSlice bsTail 8 8 ++ readSlice bsTail 16 8)
    (bs2 := readSlice bsTail 24 16) (by simp [readSlice, ht])).symm
  rw [show (readSlice bsTail 8 8 ++ readSlice bsTail 16 8).length = 16 by simp [readSlice, ht],
      show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega] at ha
  have hb := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := readSlice bsTail 0 8)
    (bs2 := (readSlice bsTail 8 8 ++ readSlice bsTail 16 8) ++ readSlice bsTail 24 16) (by simp [readSlice, ht])).symm
  rw [show (readSlice bsTail 0 8).length = 8 from readSlice_length (by omega), show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at hb
  have hcat : readSlice bsTail 0 8 ++ ((readSlice bsTail 8 8 ++ readSlice bsTail 16 8) ++ readSlice bsTail 24 16) = bsTail := by
    change _ = bsTail.drop 0
    conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 8, take_drop_step 16 8, take_drop_step 24 16, List.drop_eq_nil_of_le (by omega : bsTail.length ≤ 40)]
    simp only [List.append_nil, List.append_assoc]
  rw [h0, sepConj_assoc, ha, hb, hcat]

private theorem pack_opt_ik_none (block : BitVec 64 → Nat → SepProp) (p src : BitVec 64)
    {b16 c16 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hb16 : b16.length = 16) (hc16 : c16.length = 16) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word ++ leBytes64 (evalBitfield .W64 .BFM 0#64 src 56 55)) ∗
      ptsTo (p + 16#64) .full b16 ∗ ptsTo (p + 32#64) .full c16) ⊢ PollReadyOptIkResultOwn block p (some none) := by
  rcases bfi64_zero_head src with ⟨t7, ht7, hbfi⟩; rw [hbfi]
  have hp8 : (p + 8#64).toNat + 33 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let tail32 := t7 ++ b16 ++ c16.take 9; let pad7 := c16.drop 9
  unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn OptIdentityKeyAt ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ pad7); refine pure_sepConj_intro_left ⟨hp, by decide, by simp [pad7, hc16]⟩ ?_
  rw [show p + BitVec.ofNat 64 (8 + 33) = p + 41#64 by bv_omega]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ tail32)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hp8, by simp [tail32, ht7, hb16, hc16]⟩ Entails.rfl)))
  have hc_sp : c16 = c16.take 9 ++ pad7 := (List.take_append_drop 9 c16).symm
  conv_lhs => rw [hc_sp]
  rw [ptsTo_append (by simp [ht7]), show (leBytes64 resultOkNeg2Word).length = 8 from rfl,
      show (0#8 :: t7 : List (BitVec 8)) = [0#8] ++ t7 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [0#8]) (bs2 := t7) (by simp [ht7]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 by bv_omega,
      ptsTo_append (addr := p + 32#64) (bs1 := c16.take 9) (bs2 := pad7) (by simp [pad7, hc16]),
      show (c16.take 9).length = 9 by simp [hc16], show (p + 32#64) + BitVec.ofNat 64 9 = p + 41#64 by bv_omega]
  dsimp only [tail32]
  rw [List.append_assoc, ptsTo_append (addr := p + 9#64) (bs1 := t7) (bs2 := b16 ++ c16.take 9) (by simp [ht7, hb16, hc16]),
      show (p + 9#64) + BitVec.ofNat 64 t7.length = p + 16#64 by rw [ht7]; bv_omega,
      ptsTo_append (addr := p + 16#64) (bs1 := b16) (bs2 := c16.take 9) (by simp [hb16, hc16]),
      show (p + 16#64) + BitVec.ofNat 64 b16.length = p + 32#64 by rw [hb16]; bv_omega]; sep_perm

private theorem pack_opt_ik_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ik : IdentityKey)
    {u16 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hu16 : u16.length = 16) :
    let pkBs := ik.publicKey.bytes.toList
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0); let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    let x21 := word64OfBytesLE (readSlice pkBs 7 8) 0; let x23 := word64OfBytesLE (readSlice pkBs 15 8) 0
    let w_last8 := word64OfBytesLE (readSlice pkBs 23 8) 0; let b31 := (readSlice pkBs 31 1).getD 0 0#8
    let sp0 := writeSlice (writeSlice u16 8 [b31]) 0 (leBytes64 w_last8)
    (ptsTo p .full (leBytes64 resultOkNeg2Word ++ leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55)) ∗
      ptsTo (p + 16#64) .full (leBytes64 x21 ++ leBytes64 x23) ∗ ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE sp0 0))) ⊢
      PollReadyOptIkResultOwn block p (some (some ik)) := by
  intro pkBs w10 w9 w8 x26 x21 x23 w_last8 b31 sp0
  have hpk : pkBs.length = 32 := ik.publicKey.bytes.2
  have hp8 : (p + 8#64).toNat + 33 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hp9 : (p + 9#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (9#64 : BitVec 64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp0_eq : sp0 = pkBs.drop 23 ++ u16.drop 9 := by
    have hb31 : [b31] = readSlice pkBs 31 1 := by
      dsimp only [b31]; have hl : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
      rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    have hd8 : (writeSlice u16 8 [b31]).drop 8 = [b31] ++ u16.drop 9 := by
      unfold writeSlice; rw [List.drop_append_of_le_length (by simp [hu16])]; simp [hu16]
    have hpk23 : readSlice pkBs 23 8 ++ readSlice pkBs 31 1 = pkBs.drop 23 := by
      conv_rhs => rw [take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
      simp only [List.append_nil]
    dsimp only [sp0, w_last8]; rw [writeSlice_zero_prefix, show (leBytes64 _).length = 8 from rfl,
      leBytes64_word64_exact (readSlice_length (by omega)), hd8, hb31, ← List.append_assoc, hpk23]
  have hsp0_len : sp0.length = 16 := by rw [hsp0_eq]; simp [hpk, hu16]
  have hlow : leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55) = 1#8 :: pkBs.take 7 := by
    rw [bfi64_one_head]; dsimp only [x26, w10, w9, w8]
    rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0) (word16OfBytesLE (readSlice pkBs 4 2) 0)
      ((readSlice pkBs 6 1).getD 0 0#8) with ⟨e0, e4, e6⟩
    have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega)
    have hb6 : [(readSlice pkBs 6 1).getD 0 0#8] = readSlice pkBs 6 1 := by rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    rw [e0, e4, e6, hb6, leBytes32_word32_exact (readSlice_length (by omega)),
        AtomSep.Pure.leBytes16_word16OfBytesLE (by simp [readSlice, hpk]), List.drop_zero,
        List.take_of_length_le (by simp [readSlice, hpk])]
    simp only [List.cons_append, List.append_assoc]; congr 1
    change _ = (pkBs.take 7).drop 0
    conv_rhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, List.drop_eq_nil_of_le (by simp [hpk])]
    unfold readSlice; simp [List.take_take, List.drop_take]
  rw [leBytes128_word128_exact hsp0_len, hsp0_eq, hlow,
      leBytes64_word64_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega))]
  have hmid : readSlice pkBs 7 8 ++ readSlice pkBs 15 8 = (pkBs.drop 7).take 16 := by
    unfold readSlice; simpa [List.take_take, List.drop_take, List.drop_drop] using List.take_append_drop 8 ((pkBs.drop 7).take 16)
  rw [hmid]; unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn OptIdentityKeyAt IdentityKeyAt PublicKeyAt ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ (u16.drop 9)); refine pure_sepConj_intro_left ⟨hp, by decide, by simp [hu16]⟩ ?_
  rw [show p + BitVec.ofNat 64 (8 + 33) = p + 41#64 by bv_omega, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left hp8 (sepConj_mono_right _ (pure_sepConj_intro_left hp9 Entails.rfl)))))
  change _ ⊢ ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ (ptsTo (p + 8#64) .full [1#8] ∗ ptsTo (p + 9#64) .full pkBs) ∗ ptsTo (p + 41#64) .full (u16.drop 9)
  have hpk_cat : pkBs = pkBs.take 7 ++ ((pkBs.drop 7).take 16 ++ pkBs.drop 23) := by
    have e2 : pkBs.drop 7 = (pkBs.drop 7).take 16 ++ pkBs.drop 23 := by
      simpa [List.drop_drop] using (List.take_append_drop 16 (pkBs.drop 7)).symm
    rw [← e2, List.take_append_drop]
  conv_rhs => rw [hpk_cat]
  rw [ptsTo_append (addr := p) (bs1 := leBytes64 resultOkNeg2Word) (bs2 := 1#8 :: pkBs.take 7) (by simp [hpk]),
      show (leBytes64 resultOkNeg2Word).length = 8 from rfl, show (1#8 :: pkBs.take 7 : List (BitVec 8)) = [1#8] ++ pkBs.take 7 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [1#8]) (bs2 := pkBs.take 7) (by simp [hpk]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 by bv_omega,
      ptsTo_append (addr := p + 32#64) (bs1 := pkBs.drop 23) (bs2 := u16.drop 9) (by simp [hpk, hu16]),
      show (pkBs.drop 23).length = 9 by simp [hpk], show (p + 32#64) + BitVec.ofNat 64 9 = p + 41#64 by bv_omega,
      ptsTo_append (addr := p + 9#64) (bs1 := pkBs.take 7) (bs2 := (pkBs.drop 7).take 16 ++ pkBs.drop 23) (by simp [hpk]),
      show (pkBs.take 7).length = 7 by simp [hpk], show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 by bv_omega,
      ptsTo_append (addr := p + 16#64) (bs1 := (pkBs.drop 7).take 16) (bs2 := pkBs.drop 23) (by simp [hpk]),
      show ((pkBs.drop 7).take 16).length = 16 by simp [hpk], show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega]; sep_perm

private def getIdentityPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr addrPtr namePtr : BitVec 64) (dqPeers dqAddr dqIdDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧ DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyOptIkResultOwn m.Block sretPtr (evalPeerIdentity entries chPeers nameBytes) ∗
    BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 1#8 ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)

set_option maxHeartbeats 400000 in
private theorem identity_files_get_identity_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr namePtr : BitVec 64) (dqPeers dqAddr dqIdDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (getIdentityPollAtomSpec m sretPtr futPtr selfPtr addrPtr namePtr dqPeers dqAddr dqIdDir dqFs entries chPeers nameBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getIdentityPollAtom.id 0x40; have hv64 := hpl.no_veneers getIdentityPollAtom.id 0x64
  have hvd8 := hpl.no_veneers getIdentityPollAtom.id 0xd8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hf_le : m.freeStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have hget_st : 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ 8608 + maxSt := Nat.le_refl _
  have _ : 96 ≤ 8608 + maxSt := by omega
  have _ : m.freeStackNeed ≤ 8608 + maxSt := by omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getIdentityPollAtomSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hiddir_bnd, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture24AddrOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr)]
  rw [show 8768 + maxSt = 160 + (8608 + maxSt) by omega]; sym_stack_alloc 160; rw [show 160 + (8608 + maxSt) - 160 = 8608 + maxSt by omega]
  have hspF : (rb.sp - 160#64).toNat + 160 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 160 + 160 ≤ _; omega
  have hsp16_48 : ((rb.sp - 160#64) + 16#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sym_steps to 0x40
  have hsp64_split := uninit_split (rb.sp - 160#64) 16 48 64 ((rb.sp - 160#64) + 16#64)
  rw [hsp64_split]; refine reaches_materialize_uninit (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) fun u16 hu16 => ?_
  have hget_pre : ((rb.sp - 160#64) + 16#64).toNat + 48 ≤ 2 ^ 64 ∧ (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries identitiesDirBytes chPeers nameBytes ∧
      DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail := ⟨hsp16_48, hiddir_bnd, hnm_bnd, hvread, hphys, hslots⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 160#64) + 16#64) (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id)
    namePtr dqPeers dqIdDir dqAddr dqFs entries identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hcs0 : CsAboveX27 rb rb_ret := csAboveX27_call ‹_› (csAboveX27_refl rb); sym_bind_regs rbAfterGet
  let p1 := physAvail - DIR_GET_PHYS; let s1 := slotsAvail - DIR_GET_SLOTS
  have hu8_1 : ptsTo (rb.x0 + 16#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))] = ptsToU8 (rb.x0 + 16#64) .full 1#8 := rfl
  rw [split_uninit48_16x3 rb.x8]
  let jPost (res : Option (Option IdentityKey)) : SepProp :=
    ∃ₛ rbJ : MachineRegs, ⌜rbJ.sp = rb.sp - 160#64 ∧ CsAboveX27 rb rbJ⌝ ∗ regsOwn rbJ ∗ StackBelow (rb.sp - 160#64) (8608 + maxSt) ∗
      PollReadyOptIkResultOwn m.Block rb.x8 res ∗ ptsToU8 (rb.x0 + 16#64) .full 1#8 ∗ ptsToUninit (rb.sp - 160#64) 64 ∗ m.Heap p1 s1
  have close_j : ∀ {res : Option (Option IdentityKey)} {S : SepProp} (rbJ : MachineRegs) (hspJ : rbJ.sp = rb.sp - 160#64) (hcs : CsAboveX27 rb rbJ)
      (hS : S ⊢ regsOwn rbJ ∗ StackBelow (rb.sp - 160#64) (8608 + maxSt) ∗ PollReadyOptIkResultOwn m.Block rb.x8 res ∗
        ptsToU8 (rb.x0 + 16#64) .full 1#8 ∗ ptsToUninit (rb.sp - 160#64) 64 ∗ m.Heap p1 s1),
      Reaches onExit (pl.atomAddr getIdentityPollAtom.id + 0xfc#64) S (fun pc' => ⌜pc' = pl.atomAddr getIdentityPollAtom.id + 0xfc#64⌝ ∗ jPost res) :=
    fun rbJ hspJ hcs hS => Reaches.mono_post
      (fun _ => sepConj_mono_right _ (by refine Entails.trans ?_ (sepExists_intro _ rbJ); exact pure_sepConj_intro_left ⟨hspJ, hcs⟩ hS)) (ReachesAt.refl onExit _ _)
  have hjoin : ReachesAt onExit (pl.atomAddr getIdentityPollAtom.id + 0x44#64) (pl.atomAddr getIdentityPollAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rbAfterGet ∗ StackBelow (rb.sp - 160#64) (8608 + maxSt) ∗ ptsToUninit rb.x8 16 ∗ ptsToUninit (rb.x8 + 16#64) 16 ∗
        ptsToUninit (rb.x8 + 32#64) 16 ∗ ptsTo (rb.x0 + 16#64) .full [0#8] ∗ ptsTo (rb.sp - 160#64) .full u16 ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) ((rb.sp - 160#64) + 16#64) .full (dirGetOpt entries identitiesDirBytes chPeers nameBytes) ∗ m.Heap p1 s1)
      (jPost (evalPeerIdentity entries chPeers nameBytes)) := by
    rw [evalPeerIdentity_eq]
    cases hget : dirGetOpt entries identitiesDirBytes chPeers nameBytes with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]
      refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 160#64) + 16#64) hsp16_48]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [show ptsToU64 ((rb.sp - 160#64) + 16#64) .full w0 = ptsTo ((rb.sp - 160#64) + 16#64) .full (leBytes64 w0) from rfl,
          show ((rb.sp - 160#64) + 16#64) + 8#64 = (rb.sp - 160#64) + 24#64 by bv_omega]; sym_steps to 0x50; sym_branch hbr_cmn
      · sym_steps to 0xfc; rw [readSlice16_0 bsTail 8, readSlice16_8 bsTail 8, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, StoresIdentity3.truncate32_zeroExtend64, bfm_if_false, atomsep_bfi64_8_56_eq, bfi64_preserve_word, hu8_1]
        have hun64 : (ptsToUninit (rb.sp - 160#64) 16 ∗ ptsToUninit ((rb.sp - 160#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 160#64) + 24#64) 40) = ptsToUninit (rb.sp - 160#64) 64 := by
          rw [← uninit_split ((rb.sp - 160#64) + 16#64) 8 40 48 ((rb.sp - 160#64) + 24#64), ← hsp64_split]
        refine reaches_forget_ptsTo (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 160#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl
            (reaches_forget_ptsTo ((rb.sp - 160#64) + 24#64) 40 (by sep_frame; exact Entails.rfl) htail_len
              (reaches_sep_apply (Entails.of_eq hun64) (by sep_frame; exact Entails.rfl)
                (reaches_sep_apply (Entails.of_eq (reassemble_spe40_q0 rb.x8 htail_len)) (by sep_frame; exact Entails.rfl)
                  (reaches_sep_apply (hrec_spe rb.x8 hsret) (by sep_frame; exact Entails.rfl) ?_)))))
        sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX27_regs rbJ hcs0) (by unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn; dsimp only; sep_cancel)
      · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
    | some bs =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show ((rb.sp - 160#64) + 16#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 160#64) + 48#64 by bv_omega]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
      rw [show ((rb.sp - 160#64) + 16#64) + 8#64 = (rb.sp - 160#64) + 24#64 by bv_omega, show ((rb.sp - 160#64) + 24#64) + 8#64 = (rb.sp - 160#64) + 32#64 by bv_omega]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 160#64) + 16#64) resultOkNeg2Word (BitVec.ofNat 64 capB)),
              Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 160#64) + 32#64) bufB (BitVec.ofNat 64 bs.length))]; sym_steps to 0x54
      have hun48 : (ptsToUninit ((rb.sp - 160#64) + 16#64) 16 ∗ ptsToUninit ((rb.sp - 160#64) + 32#64) 16 ∗ ptsToUninit ((rb.sp - 160#64) + 48#64) 16) = ptsToUninit ((rb.sp - 160#64) + 16#64) 48 := by
        rw [← uninit_split ((rb.sp - 160#64) + 32#64) 16 16 32 ((rb.sp - 160#64) + 48#64), ← uninit_split ((rb.sp - 160#64) + 16#64) 16 32 48 ((rb.sp - 160#64) + 32#64)]
      refine reaches_forget_ptsTo ((rb.sp - 160#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl
        (reaches_forget_ptsTo ((rb.sp - 160#64) + 32#64) 16 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 160#64) + 48#64) 16 (by sep_frame; exact Entails.rfl) hpad16 (reaches_sep_apply (Entails.of_eq hun48) (by sep_frame; exact Entails.rfl) ?_)))
      cases bs with
      | nil =>
        sym_branch hcbz_len
        by_cases hc0 : capB = 0
        · subst hc0; simp only [↓reduceIte]; sym_steps to 0xfc
          rw [bfm_if_false, atomsep_bfi64_8_56_eq, show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 from rfl, hu8_1]
          refine reaches_forget_ptsTo (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) hu16
            (reaches_sep_apply (Entails.of_eq hsp64_split.symm) (by sep_frame; exact Entails.rfl) (reaches_sep_apply (pack_opt_ik_none m.Block rb.x8 _ hsret rfl rfl) (by sep_frame; exact Entails.rfl) ?_))
          sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX27_regs rbJ hcs0) (by sep_cancel)
        · simp only [hc0, ↓reduceIte]; sym_steps to 0xc8; sym_branch hcbz_cap
          · exfalso; exact hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbz_cap))
          · refine reaches_forget_vec_data bufB capB [] hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
            sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
            have hcs1 := csAboveX27_call ‹_› hcs0; sym_steps to 0xfc
            rw [bfm_if_false, atomsep_bfi64_8_56_eq, show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 from rfl, hu8_1]
            refine reaches_forget_ptsTo (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) hu16
              (reaches_sep_apply (Entails.of_eq hsp64_split.symm) (by sep_frame; exact Entails.rfl) (reaches_sep_apply (pack_opt_ik_none m.Block rb.x8 _ hsret rfl rfl) (by sep_frame; exact Entails.rfl) ?_))
            sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX27_regs rbJ hcs1) (by sep_cancel)
      | cons b0 rest =>
        have hc_ne0 : capB ≠ 0 := by dsimp at hleB; omega
        simp only [hc_ne0, ↓reduceIte]; sym_branch hcbz_len
        · exfalso; have := (ofNat64_eq_zero_iff (n := (b0 :: rest).length) (by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc ⊢; omega)).mp (by simpa using hcbz_len); simp at this
        · sym_steps to 0x64
          have _ : rest.length + 1 < 2 ^ 63 := by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc; omega
          have _ : bufB.toNat + (rest.length + 1) ≤ 2 ^ 64 := by dsimp at hleB; omega
          sym_call (hext.identity_key_decode_ok ((rb.sp - 160#64) + 16#64) bufB .full (b0 :: rest)); have hcs1 := csAboveX27_call ‹_› hcs0
          refine reaches_forget_vec_data bufB capB (b0 :: rest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
          cases hdec : decodeIdentityKey (b0 :: rest) with
          | error err =>
            dsimp only [ResultNeg2Own, Except.toOption, Option.map]
            refine Reaches.mono_pre (by sep_rw [(speOwn_to_any (block := m.Block) (err := err)).trans (headRelocatable_speAnyOwn m.Block ((rb.sp - 160#64) + 16#64) hsp16_48)]; exact Entails.rfl) ?_
            sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
            rw [show ptsToU64 ((rb.sp - 160#64) + 16#64) .full w0 = ptsTo ((rb.sp - 160#64) + 16#64) .full (leBytes64 w0) from rfl,
                show ((rb.sp - 160#64) + 16#64) + 8#64 = (rb.sp - 160#64) + 24#64 by bv_omega]; sym_steps to 0x70; sym_branch hbr_cmn2
            · sym_steps to 0x130
              refine reaches_forget_ptsTo ((rb.sp - 160#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl
                (reaches_forget_ptsTo ((rb.sp - 160#64) + 24#64) 40 (by sep_frame; exact Entails.rfl) htail_len ?_); sym_branch hcbnz_cap
              · sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
                have hcs2 := csAboveX27_call ‹_› hcs1; sym_steps to 0xfc
                rw [readSlice16_0 bsTail 0, readSlice16_8 bsTail 0, bfm_if_false, atomsep_bfi64_8_56_eq, bfi64_preserve_word_full, hu8_1]
                have hun64 : (ptsToUninit (rb.sp - 160#64) 16 ∗ ptsToUninit ((rb.sp - 160#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 160#64) + 24#64) 40) = ptsToUninit (rb.sp - 160#64) 64 := by
                  rw [← uninit_split ((rb.sp - 160#64) + 16#64) 8 40 48 ((rb.sp - 160#64) + 24#64), ← hsp64_split]
                refine reaches_forget_ptsTo (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) rfl
                  (reaches_sep_apply (Entails.of_eq hun64) (by sep_frame; exact Entails.rfl)
                    (reaches_sep_apply (Entails.of_eq (reassemble_spe40_q0 rb.x8 htail_len)) (by sep_frame; exact Entails.rfl)
                      (reaches_sep_apply (hrec_spe rb.x8 hsret) (by sep_frame; exact Entails.rfl) ?_)))
                sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX27_regs rbJ hcs2) (by unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn; dsimp only; sep_cancel)
              · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))
            · exfalso; simp at hbr_cmn2; exact cmn_neg2_ne hw0_ne hbr_cmn2
          | ok ik =>
            dsimp only [ResultNeg2Own, Except.toOption, Option.map]; unfold IdentityKeyAt PublicKeyAt; sym_open_inv as ⟨pad8, _, _, hpad8, _⟩
            have hpk_len : ik.publicKey.bytes.toList.length = 32 := ik.publicKey.bytes.2
            rw [show ptsToU64 ((rb.sp - 160#64) + 16#64) .full resultOkNeg2Word = ptsTo ((rb.sp - 160#64) + 16#64) .full (leBytes64 resultOkNeg2Word) from rfl,
                show ((rb.sp - 160#64) + 16#64) + 8#64 = (rb.sp - 160#64) + 24#64 by bv_omega,
                show ((rb.sp - 160#64) + 16#64) + BitVec.ofNat 64 (8 + 32) = (rb.sp - 160#64) + 56#64 by bv_omega]
            sym_steps to 0x9c; refine step_ws (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) (ws_len hu16) fun _ => ?_
            sym_steps to 0xa4; refine step_ws (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) (ws_len ‹_›) fun _ => ?_
            refine reaches_forget_ptsTo ((rb.sp - 160#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl
              (reaches_forget_ptsTo ((rb.sp - 160#64) + 24#64) 32 (by sep_frame; exact Entails.rfl) hpk_len
                (reaches_forget_ptsTo ((rb.sp - 160#64) + 56#64) 8 (by sep_frame; exact Entails.rfl) hpad8 ?_)); sym_branch hcbnz_cap
            · sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
              have hcs2 := csAboveX27_call ‹_› hcs1; sym_steps to 0xfc
              rw [hu8_1, bfm_if_false, atomsep_bfi64_8_56_eq, show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
              have hun64 : (ptsToUninit (rb.sp - 160#64) 16 ∗ ptsToUninit ((rb.sp - 160#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 160#64) + 24#64) 32 ∗ ptsToUninit ((rb.sp - 160#64) + 56#64) 8) = ptsToUninit (rb.sp - 160#64) 64 := by
                rw [← uninit_split ((rb.sp - 160#64) + 24#64) 32 8 40 ((rb.sp - 160#64) + 56#64), ← uninit_split ((rb.sp - 160#64) + 16#64) 8 40 48 ((rb.sp - 160#64) + 24#64), ← hsp64_split]
              refine reaches_forget_ptsTo (rb.sp - 160#64) 16 (by sep_frame; exact Entails.rfl) ‹_›
                (reaches_sep_apply (Entails.of_eq hun64) (by sep_frame; exact Entails.rfl) ?_)
              simp only [StoresIdentity3.truncate8_zeroExtend64, StoresIdentity3.orr_u16_b6_32]
              refine reaches_sep_apply (pack_opt_ik_some m.Block rb.x8 ik hsret hu16) (by sep_frame; exact Entails.rfl) ?_
              sym_bind_regs rbJ; exact close_j rbJ rfl (csAboveX27_regs rbJ hcs2) (by sep_cancel)
            · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))
  refine reaches_bind_framed (by unfold ptsToU8; sep_frame; exact Entails.rfl) hjoin ?_
  dsimp only [jPost]; sym_open_inv as ⟨rbJ, hspJ, hcsJ⟩
  have hrJ : rbJ = { rbJ with sp := rb.sp - 160#64 } := by cases rbJ; subst hspJ; rfl
  rw [hrJ]; sym_steps; sym_stack_free; rw [show 8608 + maxSt + 160 = 8768 + maxSt by omega]
  dsimp only [CsAboveX27] at hcsJ; rcases hcsJ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr).symm]; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

theorem poll_get_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr : BitVec 64) (dqPeers dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS ≤ physNeed) (hslots : DIR_GET_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.getIdentityPollSpec m sretPtr futPtr selfPtr addrPtr dqPeers dqAddr dqFs
        entries chPeers nameBytes devId physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro rb cap hsp hcap; dsimp only [ExtDepsStoresSpecs.getIdentityPollSpec]; rw [dirOwn_eq, dirValidRead_iff]
  sym_open_inv as ⟨hx8, hx0, _, hsret, hself, _hnm_le, hvread, hp, hs⟩
  refine Reaches.mono_pre (by sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]; exact Entails.rfl) ?_
  sym_open_inv as ⟨namePtr, Hrest, haddr, hnm_bnd, hclose⟩; have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
  refine Reaches.mono_pre (by sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hiddir_bnd⟩
  have hcall := identity_files_get_identity_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr addrPtr namePtr
    dqPeers dqAddr .discarded dqFs entries chPeers nameBytes physAvail slotsAvail rb cap hsp (Nat.le_trans hstack hcap)
  dsimp only [getIdentityPollAtomSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (Reaches.frame Hrest hcall))
  · refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hiddir_bnd, hvread, by omega, by omega⟩ Entails.rfl)))))
    dsimp only [identitiesDirAtom]; sep_cancel
  · intro pc'; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpc
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcs
    refine pure_sepConj_intro_left hpc (Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_intro_left hcs ?_
    set pa' := physAvail - DIR_GET_PHYS; set sa' := slotsAvail - DIR_GET_SLOTS
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hclose)))))))
    dsimp only [identitiesDirAtom]; sep_cancel

end LibsignalBinary.Proofs.Cli.StoresIdentity2
