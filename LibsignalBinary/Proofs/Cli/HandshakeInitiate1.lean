/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Pre-Checks (`Cli.HandshakeInitiate1`)

Proves shared `.rodata` context strippers, register/slice helpers, `SessionRecordRawOwn` relocation,
and prologue + pre-checks (`+0x0000..+0x03b4`: `is_trusted_identity`, `signedPreKeySig`,
`kyberPreKeySig`, and `load_session`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches ReachesAt emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_f338034f43cf1bed19add95adef97012_1Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord RustVecU8Own RustBoxSliceOwn RustVecVecU8Own RustVecU8SliceOwn PublicKeyAt IdentityKeyAt SignalProtocolErrorAnyOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom isTrustedIdentityFutVtAtom loadSessionFutVtAtom loadSessionSym isTrustedIdentitySym DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx noopRetSpec DirValidRead dirGetOpt identitiesDirBytes sessionsDirBytes evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn BoxedFuture32TrustOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_memcpy_uninit_ok kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30 kem_public_key_serialize_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff RelocAt reloc_pair)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 leBytes64_word64_exact reaches_materialize_uninit reaches_blr_call RelocHead IsVecCapWord reloc_ptsTo_len reloc_u64 relocHead_of_word_tail relocHead_exists relocHead_frame_r relocHead_pair relocAt_of_relocHead relocHead_speAny relocHead_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own spe_withString_own stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed24 reaches_forget_boxed32Trust)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm hsInit_ctx_code mallocPhysCost_le_of_le_8180 mallocSlotsCost_le_32 InitiateLocals InitiateWakerSlots initiate_epilogue_350)
attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30 stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
/-! ## 1. Register Equality, `.rodata` Context Stripping, & Word/Slice Splitters -/

theorem regs_eq_of_fields (r r' : MachineRegs) (h0 : r.x0 = r'.x0 := by rfl) (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl) (h3 : r.x3 = r'.x3 := by rfl) (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl) (h6 : r.x6 = r'.x6 := by rfl) (h7 : r.x7 = r'.x7 := by rfl) (h8 : r.x8 = r'.x8 := by rfl) (h9 : r.x9 = r'.x9 := by rfl) (h10 : r.x10 = r'.x10 := by rfl) (h11 : r.x11 = r'.x11 := by rfl)
    (h12 : r.x12 = r'.x12 := by rfl) (h13 : r.x13 = r'.x13 := by rfl) (h14 : r.x14 = r'.x14 := by rfl) (h15 : r.x15 = r'.x15 := by rfl) (h16 : r.x16 = r'.x16 := by rfl) (h17 : r.x17 = r'.x17 := by rfl) (h18 : r.x18 = r'.x18 := by rfl) (h19 : r.x19 = r'.x19 := by rfl) (h20 : r.x20 = r'.x20 := by rfl) (h21 : r.x21 = r'.x21 := by rfl) (h22 : r.x22 = r'.x22 := by rfl) (h23 : r.x23 = r'.x23 := by rfl)
    (h24 : r.x24 = r'.x24 := by rfl) (h25 : r.x25 = r'.x25 := by rfl) (h26 : r.x26 = r'.x26 := by rfl) (h27 : r.x27 = r'.x27 := by rfl) (h28 : r.x28 = r'.x28 := by rfl) (h29 : r.x29 = r'.x29 := by rfl) (h30 : r.x30 = r'.x30 := by rfl) (hsp : r.sp = r'.sp := by rfl) (hp : r.pstate = r'.pstate := by rfl) (hf : r.fpsr = r'.fpsr := by rfl) (hs : r.simd = r'.simd := by rfl) : regsOwn r = regsOwn r' := by
  cases r; cases r'; dsimp only at *; subst_vars; rfl
theorem simdCsEq_of_cs {r0 r1 rPre rRet r2 : MachineRegs} (h0 : SimdCsEq r0 r1) (hcs : CalleeSavedPreserved rPre rRet) (hp8 : rPre.simd.v8 = r1.simd.v8 := by rfl) (hp9 : rPre.simd.v9 = r1.simd.v9 := by rfl) (hp10 : rPre.simd.v10 = r1.simd.v10 := by rfl) (hp11 : rPre.simd.v11 = r1.simd.v11 := by rfl) (hp12 : rPre.simd.v12 = r1.simd.v12 := by rfl) (hp13 : rPre.simd.v13 = r1.simd.v13 := by rfl)
    (hp14 : rPre.simd.v14 = r1.simd.v14 := by rfl) (hp15 : rPre.simd.v15 = r1.simd.v15 := by rfl) (hr8 : r2.simd.v8 = rRet.simd.v8 := by rfl) (hr9 : r2.simd.v9 = rRet.simd.v9 := by rfl) (hr10 : r2.simd.v10 = rRet.simd.v10 := by rfl) (hr11 : r2.simd.v11 = rRet.simd.v11 := by rfl) (hr12 : r2.simd.v12 = rRet.simd.v12 := by rfl) (hr13 : r2.simd.v13 = rRet.simd.v13 := by rfl)
    (hr14 : r2.simd.v14 = rRet.simd.v14 := by rfl) (hr15 : r2.simd.v15 = rRet.simd.v15 := by rfl) : SimdCsEq r0 r2 := by
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h0
  exact ⟨congrArg (·.truncate 64) hr8 |>.trans (hcs.d8_eq.trans (congrArg (·.truncate 64) hp8 |>.trans e8)),
    congrArg (·.truncate 64) hr9 |>.trans (hcs.d9_eq.trans (congrArg (·.truncate 64) hp9 |>.trans e9)),
    congrArg (·.truncate 64) hr10 |>.trans (hcs.d10_eq.trans (congrArg (·.truncate 64) hp10 |>.trans e10)),
    congrArg (·.truncate 64) hr11 |>.trans (hcs.d11_eq.trans (congrArg (·.truncate 64) hp11 |>.trans e11)),
    congrArg (·.truncate 64) hr12 |>.trans (hcs.d12_eq.trans (congrArg (·.truncate 64) hp12 |>.trans e12)),
    congrArg (·.truncate 64) hr13 |>.trans (hcs.d13_eq.trans (congrArg (·.truncate 64) hp13 |>.trans e13)),
    congrArg (·.truncate 64) hr14 |>.trans (hcs.d14_eq.trans (congrArg (·.truncate 64) hp14 |>.trans e14)),
    congrArg (·.truncate 64) hr15 |>.trans (hcs.d15_eq.trans (congrArg (·.truncate 64) hp15 |>.trans e15))⟩
theorem reaches_pers_extract {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Q R : SepProp}
    [SepPersistent ctx] {post : BitVec 64 → SepProp} (hq : ctx ⊢ Q)
    (hk : Reaches onExit pc (ctx ∗ Q ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx)))
    (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R hq)))) hk
class SepJoin (A B : SepProp) (C : outParam SepProp) where eq : A ∗ B = C
instance (priority := 100) sepJoin_emp_l {B : SepProp} : SepJoin emp B B := ⟨emp_sepConj B⟩
instance (priority := 90) sepJoin_emp_r {A : SepProp} : SepJoin A emp A := ⟨sepConj_emp A⟩
instance (priority := 10) sepJoin_def {A B : SepProp} : SepJoin A B (A ∗ B) := ⟨rfl⟩
class StripRoCtx (ctx P : SepProp) (Q : outParam SepProp) where entails : P ⊢ Q
instance (priority := 100) stripRoCtx_sep {ctx A B A' B' C : SepProp}
    [ha : StripRoCtx ctx A A'] [hb : StripRoCtx ctx B B'] [hj : SepJoin A' B' C] :
    StripRoCtx ctx (A ∗ B) C := ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 95) stripRoCtx_pers {ctx P : SepProp} [SepPersistent P] :
    StripRoCtx ctx P emp := ⟨by sep_cancel⟩
instance (priority := 10) stripRoCtx_keep {ctx P : SepProp} : StripRoCtx ctx P P := ⟨Entails.rfl⟩
theorem reaches_clean_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (ctx : SepProp)
    [SepPersistent ctx] {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : StripRoCtx ctx P Q) (hdup : P ⊢ ctx ∗ P := by sep_cancel) (hk : Reaches onExit pc (ctx ∗ Q) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hdup (sepConj_mono_right ctx h.entails)) hk
theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))
theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))
theorem cliAddressOwn_as_ref (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) : CliAddressOwn block ptr dq nameBytes devId ⊢ CliAddressRef block ptr dq nameBytes devId ∗ (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  have hp : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq pad7) =
      ((RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId) ∗ ptsTo (ptr + 25#64) dq pad7) := by sep_perm
  rw [hp, pure_eq_emp hbnd, emp_sepConj]; refine sepConj_mono_right _ (sepImp_intro ?_); refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp ⟨hbnd, hl7⟩, emp_sepConj]; sep_perm
theorem preKeyBundleOwn_as_ik (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) : PreKeyBundleOwn block ptr dq b ⊢ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ (IdentityKeyAt (ptr + 0x78#64) dq b.identityKey -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_)); refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
theorem word64_truncate8_cons (b0 : BitVec 8) {rest : List (BitVec 8)} (h : 7 ≤ rest.length) : (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: rest) (by simp; omega); rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes64 at hhead; simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead; exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)
theorem neg1_add1_ne_zero_iff {w : BitVec 64} (hne : w ≠ vecNoneNicheWord) : w + 1#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [vecNoneNicheWord]; bv_omega)
theorem neg2_add2_ne_zero_iff {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [resultOkNeg2Word]; bv_omega)
theorem neg3_add3_ne_zero_iff {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 :=
  fun heq => hne (by bv_omega)
theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)
theorem split_ptsTo_word64_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) : ptsTo p dq bs = (ptsToU64 p dq (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) dq (bs.drop 8)) := by
  have hle : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := (by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)); have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 (word64OfBytesLE bs 0)) (bs2 := bs.drop 8) (by simp [hle, hlen]; omega)
  conv at happ => lhs; rw [hle, List.take_append_drop]
  rw [show BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length = 8#64 from rfl] at happ; exact happ
theorem split_ptsTo_word128_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) : ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have hle : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := (by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)); have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes128 (word128OfBytesLE bs 0)) (bs2 := bs.drop 16) (by simp [hle, hlen]; omega)
  conv at happ => lhs; rw [hle, List.take_append_drop]
  rw [show BitVec.ofNat 64 (leBytes128 (word128OfBytesLE bs 0)).length = 16#64 from rfl] at happ; exact happ
theorem publicKeyAt_as_wwq (ptr : BitVec 64) (dq : Dfrac) (pk : PublicKey) : PublicKeyAt ptr dq pk = (⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 ptr dq (word64OfBytesLE pk.bytes.toList 0) ∗ ptsToU64 (ptr + 8#64) dq (word64OfBytesLE (pk.bytes.toList.drop 8) 0) ∗ ptsToU128 (ptr + 16#64) dq (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  dsimp only [PublicKeyAt]; have hl32 : pk.bytes.toList.length = 32 := pk.bytes.2
  rw [split_ptsTo_word64_dq ptr dq (n := 24) hl32, split_ptsTo_word64_dq (ptr + 8#64) dq (n := 16) (by simp [hl32]), split_ptsTo_word128_dq ((ptr + 8#64) + 8#64) dq (n := 0) (by simp [hl32]), List.eq_nil_of_length_eq_zero (by simp [hl32] : (((pk.bytes.toList.drop 8).drop 8).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
theorem ptsTo_leBytes64_5 (p a b c d e : BitVec 64) : ptsTo p .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d ∗ ptsToU64 (p + 32#64) .full e) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a ++ leBytes64 b)
    (bs2 := (leBytes64 c ++ leBytes64 d) ++ leBytes64 e) (by simp)
  have h2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := leBytes64 c ++ leBytes64 d) (bs2 := leBytes64 e) (by simp)
  simp only [List.append_assoc] at h1 h2 ⊢
  rw [h1, show BitVec.ofNat 64 (leBytes64 a ++ leBytes64 b).length = 16#64 from rfl, h2, show BitVec.ofNat 64 (leBytes64 c ++ leBytes64 d).length = 16#64 from rfl, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
theorem split_ptsTo_40_5x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) : ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗ ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) hl, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hl]), split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [hl]), split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hl]), split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl]), List.eq_nil_of_length_eq_zero (by simp [hl] : (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
theorem pack_leBytes64_5 {bs : List (BitVec 8)} (hl : bs.length = 40) : leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 24) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 32) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := (by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)); have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = (bs.drop 8).take 8 := (by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl]))
  have e2 : leBytes64 (word64OfBytesLE (bs.drop 16) 0) = (bs.drop 16).take 8 := (by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl])); have e3 : leBytes64 (word64OfBytesLE (bs.drop 24) 0) = (bs.drop 24).take 8 := (by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 24) (off := 0) (by simp [hl]))
  rw [e0, e1, e2, e3, leBytes64_word64_exact (by simp [hl])]; have t3 : (bs.drop 24).take 8 ++ bs.drop 32 = bs.drop 24 := (by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 24))
  have t2 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := (by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 16)); have t1 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := (by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8)); simp only [List.append_assoc, t3, t2, t1, List.take_append_drop]
theorem split_ptsTo_48_6x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) : ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗ ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0)) := by
  rw [split_ptsTo_word64 p (n := 40) hl, split_ptsTo_40_5x64 (p + 8#64) (by simp [hl])]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
theorem reaches_forget_poll48_5x64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) {w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗ ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗ R) (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; have hb40 := (split_ptsTo_40_5x64 (p + 8#64) hl40).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb40; rw [hb40]; refine reaches_forget_u64 p w0 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (p + 8#64) (bs := bs) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; exact reaches_merge_uninit p 8 40 (by decide) (by sep_perm) hk
theorem rustVecU8Own_as_slice (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : RustVecU8Own block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64, ⌜bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ ((ptsToU64 (ptr + 8#64) dq bufPtr ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs) -∗
        RustVecU8Own block ptr dq bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hc0 : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0; subst hbs0
    simp only [↓reduceIte, List.length_nil, Nat.add_zero]; rw [pure_eq_emp (Nat.le_of_lt bufPtr.isLt), emp_sepConj]
    refine Entails.trans
      (by simp only [AtomSep.ptsTo_nil, sepConj_emp]; sep_perm :
        _ ⊢ ptsToU64 (ptr + 8#64) dq bufPtr ∗ ptsToU64 (ptr + 16#64) dq 0#64 ∗ ptsTo bufPtr dq [] ∗ ptsToU64 ptr dq 0#64)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; simp only [↓reduceIte, AtomSep.ptsTo_nil, sepConj_emp]; sep_perm
  · simp only [hc0, ↓reduceIte]; rw [pure_eq_emp (by omega : bufPtr.toNat + bs.length ≤ 2 ^ 64), emp_sepConj]
    let Extra := if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp
    refine Entails.trans
      (by dsimp only [Extra]; sep_perm :
        _ ⊢ ptsToU64 (ptr + 8#64) dq bufPtr ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ Extra))
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; simp only [hc0, ↓reduceIte]; sep_perm
theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own; refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      have htn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word; refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest := (if cap = 0 then emp else RustVecU8SliceOwn block bufPtr .full prev ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗ block bufPtr (24 * cap)))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0 (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length)))) src dst hdst
    dsimp only [HeapRest] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp; refine Entails.trans (by sep_perm) (Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_)); refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))); rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]; refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord) (reloc_ptsTo_len .full t336 336 hl) src dst hdst; dsimp only at hp; refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))); refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336)); rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]; refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst; dsimp only at hp; simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp; refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_); refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))); rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _
private theorem reaches_opt_drop_124 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec) (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x130#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x124#64) P post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 (by refine { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := (by refine { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x130#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm) (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))
private theorem reaches_opt_drop_2fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec) (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x308#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x2fc#64) P post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 (by refine { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := (by refine { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x308#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm) (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))
private theorem reaches_reset_poll48_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64) {v1 v2 w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToUninit (spF + 0x128#64) 0x498 ∗ ptsToU64 (spF + 0x5c0#64) .full v1 ∗ ptsToU64 (spF + 0x5c8#64) .full v2 ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x1600#64) .full w0 ∗ ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗ ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗ ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗ ptsToUninit (spF + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x128#64) 0x4b0 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5c0#64) v1 (by sep_frame; exact Entails.rfl) ?_); refine reaches_forget_u64 (spF + 0x5c8#64) v2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_5x64 (spF + 0x1600#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x128#64) 0x498 8 (by decide) (by rw [show (spF + 0x128#64) + 0x498#64 = spF + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 0x4a0 8 (by decide) (by rw [show (spF + 0x128#64) + 0x4a0#64 = spF + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x128#64) 0x4a8 8 (by decide) (by rw [show (spF + 0x128#64) + 0x4a8#64 = spF + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1010 48 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x5f0#64) 0x1040 0x660 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1040#64 = spF + 0x1630#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hk
private theorem reaches_reset_load_5f0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64) {bs312 bs16a bs16b : List (BitVec 8)} (hl312 : bs312.length = 312) (h16a : bs16a.length = 16) (h16b : bs16b.length = 16) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 8 ∗ ptsTo (spF + 0x5f8#64) .full bs312 ∗
      ptsToUninit (spF + 0x730#64) 0xed0 ∗ ptsTo (spF + 0x1600#64) .full bs16a ∗ ptsTo (spF + 0x1610#64) .full bs16b ∗ ptsToUninit (spF + 0x1620#64) 336 ∗ ptsToUninit (spF + 0x1770#64) 0x520) ∗ R) (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spF + 0x5f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_); refine reaches_forget_ptsTo_len (spF + 0x1600#64) 16 h16a (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1610#64) 16 h16b (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x5f0#64) 8 312 (by decide) (by rw [show (spF + 0x5f0#64) + 8#64 = spF + 0x5f8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 320 0xed0 (by decide) (by rw [show (spF + 0x5f0#64) + 320#64 = spF + 0x730#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x5f0#64) 0x1010 16 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1020 16 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1020#64 = spF + 0x1610#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x5f0#64) 0x1030 336 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1030#64 = spF + 0x1620#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1180 0x520 (by decide) (by rw [show (spF + 0x5f0#64) + 0x1180#64 = spF + 0x1770#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hk
/-! ## 2. Prologue & Pre-Checks (`+0x0000..+0x03b4`) -/

set_option maxHeartbeats 400000 in
private theorem initiate_untrusted_err_244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrn_len : rName.length ≤ 8180) (hpa : 523712 ≤ pa) (hsa : 32 ≤ sa) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x8b0#64) (hsimd : SimdCsEq rb0 rb) (herr : ∀ pa' sa', pa - 523712 ≤ pa' → sa - 32 ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x244#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit (spF + 0x128#64) 0x4b0 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hven := hpl.no_veneers handshakeInitiateAtom.id 0x254; have _ := hcode; have _ := hrem; have _ := hven; intro spF; have h1600_ne : spF + 0x1600#64 ≠ 0#64 := (by dsimp only [spF]; bv_omega); have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := (by dsimp only [spF]; bv_omega)
  have h1600_24 : (spF + 0x1600#64).toNat + 24 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have hrn_max : rName.length ≤ MAX_MALLOC_REQ := (by dsimp [MAX_MALLOC_REQ]; omega); have hmc := mallocPhysCost_le_of_le_8180 hrn_len; have hsc := mallocSlotsCost_le_32 rName.length; have hpa_rn : mallocPhysCost rName.length ≤ pa := Nat.le_trans hmc hpa
  have hsa_rn : mallocSlotsCost rName.length ≤ sa := Nat.le_trans hsc hsa; dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have h5f0 : ptsToUninit (spF + 0x5f0#64) 0x16a0 = (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 24 ∗ ptsToUninit (spF + 0x1618#64) 8 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := by
    rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega, ptsToUninit_add (addr := spF + 0x1600#64) (m := 24) (n := 0x678) (by decide), show (spF + 0x1600#64) + 24#64 = spF + 0x1618#64 by bv_omega, ptsToUninit_add (addr := spF + 0x1618#64) (m := 8) (n := 0x670) (by decide), show (spF + 0x1618#64) + 8#64 = spF + 0x1620#64 by bv_omega]
  sep_rw [Entails.of_eq h5f0]
  refine reaches_materialize_uninit (spF + 0x1618#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hl8 => ?_
  rcases pad8 with _ | ⟨b0, pad7S⟩; · simp at hl8
  have hl7S : pad7S.length = 7 := (by simp at hl8; omega)
  have hsplit8 : ptsTo (spF + 0x1618#64) .full (b0 :: pad7S) = (ptsToU8 (spF + 0x1618#64) .full b0 ∗ ptsTo (spF + 0x1619#64) .full pad7S) := by
    dsimp only [ptsToU8]; simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := spF + 0x1618#64) (dq := .full) (bs1 := [b0]) (bs2 := pad7S) (by simp [hl7S])
  sep_rw [Entails.of_eq hsplit8]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x21 := spF + 0x8b0#64 } (h19 := hx19) (h21 := hx21) (hsp := hsp)]
  dsimp only [InitiateLocals, spF]; sym_steps to 0x254; sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 7408#64) + 0x1600#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm); have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa', sa', hpa', hsa'⟩
  conv in (RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full rName) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capC, bufC, _, hleC, hc63C, hneC, hbndC⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x26c
  have hpack8 : (ptsToU8 ((rb0.sp - 7408#64) + 0x1618#64) .full rDev ∗ ptsTo ((rb0.sp - 7408#64) + 0x1619#64) .full pad7S) ⊢ ptsToU64 ((rb0.sp - 7408#64) + 0x1618#64) .full (word64OfBytesLE (rDev :: pad7S) 0) := by
    have h1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1618#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7S) (by simp [hl7S]); rw [List.singleton_append, show ([rDev] : List (BitVec 8)).length = 1 from rfl] at h1; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; dsimp only [ptsToU8, ptsToU64]; rw [← h1, leBytes64_word64_exact (by simp [hl7S])]; exact Entails.rfl
  refine reaches_apply_sub hpack8 (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x350; refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x1600#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1618#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 24 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1010#64 = (rb0.sp - 7408#64) + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1028 8 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1028#64 = (rb0.sp - 7408#64) + 0x1618#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1030 0x670 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1030#64 = (rb0.sp - 7408#64) + 0x1620#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rE
  let CloneHeap := (if capC = 0 then emp else ptsTo bufC .full rName ∗
    (ptsToUninit (bufC + BitVec.ofNat 64 rName.length) (capC - rName.length) ∗ m.Block bufC capC))
  have hrepack_addr : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR pad7R) ⊢ CliAddressOwn m.Block remotePtr dqR rName rDev := (by unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R); rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; exact Entails.rfl); refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [InitiateLocals, CloneHeap]; simp only [Nat.reduceAdd, ↓reduceIte]; sep_perm)
    (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr)
      (idPtr := idPtr) (bundlePtr := bundlePtr) (Frame := CloneHeap ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame)
      hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (simdCsEq_of_cs hsimd hcsC) ?_)
  have hsret_vec : (ptsToU64 sretPtr .full rE.x26 ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21)) ∗ CloneHeap ⊢ PollReadyUnitResultOwn m.Block sretPtr false := by
    dsimp only [PollReadyUnitResultOwn, CloneHeap]; have hx26_eq : rE.x26 = speTagBaseWord + 12#64 := (by dsimp only [rE, speTagBaseWord]; decide); have hrE_hdr : rE.x27 = BitVec.ofNat 64 capC ∧ rE.x25 = bufC ∧ rE.x28 = BitVec.ofNat 64 rName.length := ⟨rfl, rfl, rfl⟩; have hp2 := ptsToU64_pair_eq (sretPtr + 32#64) rE.x24 rE.x21
    rw [ptsTo_leBytes64_5, hx26_eq, hrE_hdr.1, hrE_hdr.2.1, hrE_hdr.2.2]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp2 ⊢; rw [hp2]
    have hvec_dst : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (sretPtr + 16#64) .full bufC ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rName.length) ∗ (if capC = 0 then emp else ptsTo bufC .full rName ∗ (ptsToUninit (bufC + BitVec.ofNat 64 rName.length) (capC - rName.length) ∗ m.Block bufC capC))) ⊢ RustVecU8Own m.Block (sretPtr + 8#64) .full rName := by
      unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ capC); refine Entails.trans ?_ (sepExists_intro _ bufC); rw [pure_eq_emp ⟨by bv_omega, hleC, hc63C, hneC, hbndC⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hvec_dst) ?_); exact Entails.trans (by sep_perm) (spe_withString_own m.Block sretPtr 12 rName (leBytes64 rE.x24 ++ leBytes64 rE.x21) hsret_48 rfl (by simp))
  exact Entails.trans (by sep_frame; exact Entails.rfl)
    (Entails.trans (sepConj_mono_left _ hsret_vec) (Entails.trans (by sep_perm) (herr pa' sa' (by omega) (by omega))))
set_option maxHeartbeats 400000 in
private theorem initiate_verify_sigs_154_to_1fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqB : Dfrac} {bundle : PreKeyBundleData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61) (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hpa : 350000 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (herr : (pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = false ∨ pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = false) → ∀ pa' sa', pa - 350000 ≤ pa' → sa - 64 ≤ sa' → PollReadyUnitResultOwn m.Block sretPtr false ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ pa' sa' (r' : MachineRegs), pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true → pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true → pa - 350000 ≤ pa' → sa - 64 ≤ sa' → r'.sp = rb0.sp - 7408#64 → r'.x19 = sretPtr → r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1fc#64) (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa' ∗ Frame) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x154#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit (spF + 0x128#64) 0x4b0 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x178; have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x198; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x1b0; have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x1c0; have hv5 := hpl.no_veneers handshakeInitiateAtom.id 0x1e0; have hv6 := hpl.no_veneers handshakeInitiateAtom.id 0x1f8
  have hv7 := hpl.no_veneers handshakeInitiateAtom.id 0x290; have hv8 := hpl.no_veneers handshakeInitiateAtom.id 0x2bc; have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; have _ := hv4; have _ := hv5; have _ := hv6; have _ := hv7; have _ := hv8; intro spF; have h1600_32 : (spF + 0x1600#64).toNat + 32 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega)
  have hpa33 : mallocPhysCost 33 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 33 ≤ 132656) (by omega); have hsa33 : mallocSlotsCost 33 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 32) (by omega); dsimp only [PreKeyBundleOwn]; sym_open_inv as ⟨padS4, padK4, padE2, hb192, hlS4, hlK4, hlE2⟩; refine reaches_apply_sub (rustVecU8Own_as_slice m.Block bundlePtr dqB bundle.signedPreKeySig) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨spkSigBuf, hspkSigBnd⟩; refine reaches_apply_sub (rustVecU8Own_as_slice m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨kpkSigBuf, hkpkSigBnd⟩; dsimp only [RustBoxSliceOwn]; sym_open_inv as ⟨kpkRawPtr, _, _, hkpkNe, hkpkRawBnd⟩
  have hkpk_ne0 : bundle.kyberPreKeyPublicRaw.length ≠ 0 := (by omega); simp only [hkpk_ne0, ↓reduceIte]; dsimp only [IdentityKeyAt]; let KpkBoxExtra := (if dqB = .full then m.Block kpkRawPtr bundle.kyberPreKeyPublicRaw.length else emp)
  have hrepack_bundle : (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗ ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗ ptsTo spkSigBuf dqB bundle.signedPreKeySig ∗ ((ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗ ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗ ptsTo spkSigBuf dqB bundle.signedPreKeySig) -∗ RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig) ∗
        PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗ ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗ ptsTo (bundlePtr + 0x3c#64) dqB padS4 ∗ ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗ ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗ ptsTo kpkSigBuf dqB bundle.kyberPreKeySig ∗ ((ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
          ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗ ptsTo kpkSigBuf dqB bundle.kyberPreKeySig) -∗ RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig) ∗ ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗ ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗ ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra ∗
        ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗ ptsTo (bundlePtr + 0x6c#64) dqB padK4 ∗ OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId ∗ PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey ∗ ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId ∗ OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ∗
        ptsToU8 (bundlePtr + 0xbd#64) dqB bundle.deviceId ∗ ptsTo (bundlePtr + 0xbe#64) dqB padE2) ⊢ PreKeyBundleOwn m.Block bundlePtr dqB bundle := by
    have hw1 := sepImp_mp_swap (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
      ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗ ptsTo spkSigBuf dqB bundle.signedPreKeySig)
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig)
    have hw2 := sepImp_mp_swap (ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
      ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗ ptsTo kpkSigBuf dqB bundle.kyberPreKeySig)
      (RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig)
    have hbox : (ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗ ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗ ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra) ⊢ RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw := by
      unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ kpkRawPtr); rw [pure_eq_emp ⟨by omega, by omega, hkpkNe, hkpkRawBnd⟩, emp_sepConj]; dsimp only [KpkBoxExtra]; simp only [hkpk_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw1) ?_); refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw2) ?_); refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hbox) ?_); unfold PreKeyBundleOwn IdentityKeyAt; refine Entails.trans ?_ (sepExists_intro _ padS4)
    refine Entails.trans ?_ (sepExists_intro _ padK4); refine Entails.trans ?_ (sepExists_intro _ padE2); rw [pure_eq_emp ⟨hb192, hlS4, hlK4, hlE2⟩, emp_sepConj]; sep_perm
  have h5f0 : ptsToUninit (spF + 0x5f0#64) 0x16a0 = (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 32 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := (by rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega, ptsToUninit_add (addr := spF + 0x1600#64) (m := 32) (n := 0x670) (by decide), show (spF + 0x1600#64) + 32#64 = spF + 0x1620#64 by bv_omega])
  sep_rw [Entails.of_eq h5f0]; sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]; sym_open_inv as ⟨hbSpk32⟩
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 } (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x178
  have hfold_src : (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hbSpk32, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_dst : (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0x1610#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x1600#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h1600_32, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_src (by sep_frame; exact Entails.rfl) (reaches_apply_sub hfold_dst (by sep_frame; exact Entails.rfl) ?_); sym_call (hproto.public_key_serialize_ok ((rb0.sp - 7408#64) + 0x1600#64) .full bundle.signedPreKeyPublic pa sa); have hcsS1 := ‹CalleeSavedPreserved _ _›; dsimp only [BoxSliceRegsOwn]
  conv in (PublicKeyAt ((rb0.sp - 7408#64) + 0x1600#64) .full _) => dsimp only [PublicKeyAt, List.Vector.toList]
  have hser33 : bundle.signedPreKeyPublic.serialize.length = 33 := (by simp [PublicKey.serialize]); sym_open_inv as ⟨_, _, hserSpkNe, hserSpkBnd, hserSpkLen⟩
  simp only [hser33, show (33 = 0) = False by decide, ↓reduceIte] at hserSpkBnd ⊢
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 bundle.signedPreKeyPublic.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 32 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1010#64 = (rb0.sp - 7408#64) + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1030 0x670 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1030#64 = (rb0.sp - 7408#64) + 0x1620#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x198; sym_bind_regs rPreV1
  sym_call (hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV1.x1 spkSigBuf dqB .full dqB
    bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
    (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsV1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV1⟩; sym_bind_regs rPostV1
  rw [regs_eq_of_fields rPostV1 ({ rPostV1 with x0 := if pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then 1#64 else 0#64 }) (h0 := hretV1)]
  have hsimdV1 : SimdCsEq rb0 rPreV1 := simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS1; have h21_ne1 : rPreV1.x21 ≠ 0#64 := (by dsimp only [rPreV1]; rw [hserSpkLen, hser33]; decide)
  cases hspk : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig with
  | true =>
    sym_steps to 0x1a0; sym_branch h21z; · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
    refine reaches_forget_ptsTo_len rPreV1.x1 33 hser33 (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x1b0; sym_call (dealloc_no_refund_in_hrm_ctx m rPreV1.x1 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›; have hpa1569 : mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ pa - mallocPhysCost 33 := (by rw [hkpk_len]; simp only [Nat.reduceAdd]; have : mallocPhysCost 1569 = 206384 := (by decide); have : mallocPhysCost 33 = 132656 := (by decide); omega)
    have hsa1569 : mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ sa - mallocSlotsCost 33 := (by rw [hkpk_len]; simp only [Nat.reduceAdd]; have : mallocSlotsCost 1569 = 32 := (by decide); have : mallocSlotsCost 33 = 32 := (by decide); omega); have hout_max : 1 + bundle.kyberPreKeyPublicRaw.length ≤ MAX_MALLOC_REQ := (by rw [hkpk_len]; dsimp [MAX_MALLOC_REQ]; decide); sym_steps to 0x1c0
    sym_call (kem_public_key_serialize_hrm_ok m kpkRawPtr dqB bundle.kyberPreKeyPublicRaw
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl (hsInit_ctx_hrm hctx) hs.runtimeCtx hm hs.runtime)
    have hcsS2 := ‹CalleeSavedPreserved _ _›; dsimp only [BoxSliceRegsOwn]; have hser1569 : (0x08#8 :: bundle.kyberPreKeyPublicRaw).length = 1569 := (by simp [hkpk_len]); sym_open_inv as ⟨_, hserKpkNe, hserKpkBnd, hserKpkLen⟩
    simp only [hser1569, show (1569 = 0) = False by decide, ↓reduceIte] at hserKpkBnd ⊢
    sym_steps to 0x1e0; sym_bind_regs rPreV2
    sym_call (hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV2.x1 kpkSigBuf dqB .full dqB
      bundle.identityKey.publicKey (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig
      (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length))
      (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)))
    have hcsV2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV2⟩; sym_bind_regs rPostV2
    rw [regs_eq_of_fields rPostV2 ({ rPostV2 with x0 := if pops.sigVerify bundle.identityKey.publicKey (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then 1#64 else 0#64 }) (h0 := hretV2)]
    let paOut := pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length); let saOut := sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)
    have hpaOut : pa - 350000 ≤ paOut := (by dsimp only [paOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]; have : mallocPhysCost 33 = 132656 := (by decide); have : mallocPhysCost 1569 = 206384 := (by decide); omega); have hsaOut : sa - 64 ≤ saOut := (by dsimp only [saOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]; have : mallocSlotsCost 33 = 32 := (by decide); have : mallocSlotsCost 1569 = 32 := (by decide); omega)
    have hsimdV2 : SimdCsEq rb0 rPreV2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimdV1 hcsV1) hcsD1) hcsS2; have h21_ne2 : rPreV2.x21 ≠ 0#64 := (by dsimp only [rPreV2]; rw [hserKpkLen, hser1569]; decide)
    cases hkpk : pops.sigVerify bundle.identityKey.publicKey (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig with
    | true =>
      sym_steps to 0x1e8; sym_branch h21z2; · exact False.elim (h21_ne2 (beq_iff_eq.mp h21z2))
      refine reaches_forget_ptsTo_len rPreV2.x1 1569 hser1569 (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x1f8; sym_call (dealloc_no_refund_in_hrm_ctx m rPreV2.x1 1569 paOut saOut hpl hs.runtimeCtx hm); have hcsD2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rOk
      refine reaches_apply_sub hrepack_bundle (by dsimp only [KpkBoxExtra]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [InitiateLocals]; simp only [Nat.reduceAdd]; sep_perm)
        (hok paOut saOut rOk hspk hkpk hpaOut hsaOut rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimdV2 hcsV2) hcsD2))
    | false =>
      sym_steps to 0x2ac; sym_branch h21z2; · exact False.elim (h21_ne2 (beq_iff_eq.mp h21z2))
      refine reaches_forget_ptsTo_len rPreV2.x1 1569 hser1569 (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x2bc; sym_call (dealloc_no_refund_in_hrm_ctx m rPreV2.x1 1569 paOut saOut hpl hs.runtimeCtx hm); have hcsD2 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x350; sym_bind_regs rE2
      refine reaches_apply_sub hrepack_bundle (by dsimp only [KpkBoxExtra]; sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by dsimp only [InitiateLocals]; simp only [Nat.reduceAdd]; sep_perm)
        (initiate_epilogue_350 (rb := rE2) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
          (Frame := PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap paOut saOut ∗ Frame)
          hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimdV2 hcsV2) hcsD2) ?_)
      rw [show rE2.x26 = speTagBaseWord + 11#64 by dsimp only [rE2, speTagBaseWord]; decide]; dsimp only [PollReadyUnitResultOwn] at herr
      exact Entails.trans (sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 11 hsret_48 (by decide) (by simp)))
        (herr (Or.inr hkpk) paOut saOut hpaOut hsaOut)
  | false =>
    sym_steps to 0x280; sym_branch h21z; · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
    refine reaches_forget_ptsTo_len rPreV1.x1 33 hser33 (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x290; sym_call (dealloc_no_refund_in_hrm_ctx m rPreV1.x1 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl hs.runtimeCtx hm); have hcsD1 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x350; sym_bind_regs rE1
    refine reaches_apply_sub hrepack_bundle (by dsimp only [KpkBoxExtra]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [InitiateLocals]; simp only [Nat.reduceAdd]; sep_perm)
      (initiate_epilogue_350 (rb := rE1) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
        (Frame := PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimdV1 hcsV1) hcsD1) ?_)
    rw [show rE1.x26 = speTagBaseWord + 11#64 by dsimp only [rE1, speTagBaseWord]; decide]; dsimp only [PollReadyUnitResultOwn] at herr; have hpa1 : pa - 350000 ≤ pa - mallocPhysCost 33 := (by have : mallocPhysCost 33 = 132656 := (by decide); omega); have hsa1 : sa - 64 ≤ sa - mallocSlotsCost 33 := (by have : mallocSlotsCost 33 = 32 := (by decide); omega)
    exact Entails.trans (sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 11 hsret_48 (by decide) (by simp)))
      (herr (Or.inl hspk) _ _ hpa1 hsa1)
private def LoadPollPostWand (block : BitVec 64 → Nat → SepProp) (sretPtr dstSr : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData))) (w0 : BitVec 64) (bs48 bs312 : List (BitVec 8)) : SepProp :=
  match res with
  | none => ⌜w0 = resultOkNeg2Word ∧ word64OfBytesLE bs48 0 ≠ (-3#64 : BitVec 64)⌝ ∗
      ((ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗ ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) -∗ SignalProtocolErrorAnyOwn block sretPtr .full)
  | some none => ⌜w0 = vecNoneNicheWord⌝
  | some (some (prev, curr)) => ⌜IsVecCapWord w0⌝ ∗
      ((ptsToU64 dstSr .full w0 ∗ ptsTo (dstSr + 8#64) .full (bs48 ++ bs312)) -∗ SessionRecordRawOwn block dstSr .full prev curr)
private theorem unpack_loadSessionPollResult (block : BitVec 64 → Nat → SepProp) (src sretPtr dstSr : BitVec 64) (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData))) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hdst368 : dstSr.toNat + 368 ≤ 2 ^ 64) : LoadSessionPollResultOwn block src res ⊢ ∃ₛ (w0 : BitVec 64) (bs48 bs312 : List (BitVec 8)),
      ⌜w0 ≠ (-3#64 : BitVec 64) ∧ bs48.length = 48 ∧ bs312.length = 312⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bs48 ∗ ptsTo (src + 56#64) .full bs312 ∗ LoadPollPostWand block sretPtr dstSr res w0 bs48 bs312 := by
  cases res with
  | none =>
    dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]; refine sepExists_elim fun tail312 => pure_sepConj_elim_left fun ⟨_, hl312⟩ => ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (relocHead_speAny block (src + 8#64) sretPtr hsret48))) ?_
    simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun wSpe => sepExists_elim fun bs40 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜RatchetEncrypt1.IsNonReadyPollWord wSpe ∧ bs40.length = 40⌝ ∗ (ptsToU64 src .full resultOkNeg2Word ∗ ptsToU64 (src + 8#64) .full wSpe ∗ ptsTo ((src + 8#64) + 8#64) .full bs40 ∗ ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) ∗ ptsTo (src + 56#64) .full tail312)) ?_
    refine pure_sepConj_elim_left fun ⟨hwSpe, hl40⟩ => ?_
    let bs48 := leBytes64 wSpe ++ bs40; have hl48 : bs48.length = 48 := (by simp [bs48, hl40]); have hw0_bs : word64OfBytesLE bs48 0 = wSpe := AtomSep.word64OfBytesLE_append_leBytes64_zero wSpe bs40
    have hdrop_bs : bs48.drop 8 = bs40 := by
      dsimp only [bs48]; rw [List.drop_append, List.drop_of_length_le (by rfl : (leBytes64 wSpe).length ≤ 8), List.nil_append, show (leBytes64 wSpe).length = 8 from rfl, Nat.sub_self, List.drop_zero]
    have hp48 : (ptsToU64 (src + 8#64) .full wSpe ∗ ptsTo ((src + 8#64) + 8#64) .full bs40) = ptsTo (src + 8#64) .full bs48 :=
      (ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := leBytes64 wSpe) (bs2 := bs40) (by simp [hl40])).symm
    refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word); refine Entails.trans ?_ (sepExists_intro _ bs48); refine Entails.trans ?_ (sepExists_intro _ tail312); rw [pure_eq_emp ⟨by decide, hl48, hl312⟩, emp_sepConj, hw0_bs, hdrop_bs, pure_eq_emp ⟨rfl, hwSpe.2⟩, emp_sepConj]; sep_rw [Entails.of_eq hp48]; sep_perm
  | some sessOpt =>
    cases sessOpt with
    | none =>
      dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]; refine sepExists_elim fun tail360 => pure_sepConj_elim_left fun ⟨_, hl360⟩ => ?_
      have hsp360 := ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := tail360.take 48) (bs2 := tail360.drop 48) (by simp [hl360]); rw [List.take_append_drop, show BitVec.ofNat 64 (tail360.take 48).length = 48#64 by simp [hl360], show (src + 8#64) + 48#64 = src + 56#64 by bv_omega] at hsp360
      rw [hsp360]; refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ (tail360.take 48)); refine Entails.trans ?_ (sepExists_intro _ (tail360.drop 48)); rw [pure_eq_emp ⟨by decide, by simp [hl360], by simp [hl360]⟩, emp_sepConj, pure_eq_emp rfl, sepConj_emp]; sep_perm
    | some pcPair =>
      rcases pcPair with ⟨prev, curr⟩; dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]
      refine Entails.trans (relocHead_sessionRecordRawOwn block prev curr src dstSr hdst368) ?_
      refine sepExists_elim fun wSr => sepExists_elim fun bs360 => pure_sepConj_elim_left fun ⟨hwSr, hl360⟩ => ?_
      have hsp360 := ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := bs360.take 48) (bs2 := bs360.drop 48) (by simp [hl360]); rw [List.take_append_drop, show BitVec.ofNat 64 (bs360.take 48).length = 48#64 by simp [hl360], show (src + 8#64) + 48#64 = src + 56#64 by bv_omega] at hsp360
      rw [hsp360]; conv in (ptsTo (dstSr + 8#64) .full bs360) => rw [← List.take_append_drop 48 bs360]
      refine Entails.trans ?_ (sepExists_intro _ wSr); refine Entails.trans ?_ (sepExists_intro _ (bs360.take 48)); refine Entails.trans ?_ (sepExists_intro _ (bs360.drop 48)); rw [pure_eq_emp ⟨hwSr.2.2, by simp [hl360], by simp [hl360]⟩, emp_sepConj, pure_eq_emp hwSr, emp_sepConj]; sep_perm
set_option maxHeartbeats 400000 in
private theorem initiate_load_session_post_31c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sops : CliStoresSpqrOps} {Frame Out : SepProp} {rb0 rPost : MachineRegs} {rem pa sa pa2 sa2 : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {w0 : BitVec 64} {bs48 bs312 : List (BitVec 8)} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl48 : bs48.length = 48) (hl312 : bs312.length = 312) (hpa_out : pa - (150000 + sops.sessPollPhys) ≤ pa2) (hsa_out : sa - (32 + sops.sessPollSlots) ≤ sa2)
    (hsp : rPost.sp = rb0.sp - 7408#64) (hx19 : rPost.x19 = sretPtr) (hx21 : rPost.x21 = word64OfBytesLE (bs48.drop 40) 0) (hx22 : rPost.x22 = w0) (hx24 : rPost.x24 = word64OfBytesLE (bs48.drop 32) 0) (hx25 : rPost.x25 = word64OfBytesLE (bs48.drop 16) 0) (hx26 : rPost.x26 = word64OfBytesLE bs48 0) (hx27 : rPost.x27 = word64OfBytesLE (bs48.drop 8) 0) (hx28 : rPost.x28 = word64OfBytesLE (bs48.drop 24) 0) (hx29 : rPost.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rPost)
    (herr : evalLoadSession sops.sessDec entries chSess rName rDev = none → ∀ pa' sa', pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' → PollReadyUnitResultOwn m.Block sretPtr false ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) pa' sa' (r' : MachineRegs), evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt → pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' → r'.sp = rb0.sp - 7408#64 → r'.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r'.x1 = 32#64 → r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7408#64) + 0x298#64 → r'.x23 = (rb0.sp - 7408#64) + 0x80#64 → r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r' →
      let (prev, curr) := match sessOpt with | none => ([], none) | some (pr, cu) => (pr, cu)
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64) (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x31c#64) (ctx ∗ regsOwn rPost ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 8 ∗ ptsTo ((rb0.sp - 7408#64) + 0x5f8#64) .full bs312 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x730#64) 0xed0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 368 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1770#64) 0x520 ∗ LoadPollPostWand m.Block sretPtr ((rb0.sp - 7408#64) + 0x128#64) (evalLoadSession sops.sessDec entries chSess rName rDev) w0 bs48 bs312 ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_mc2 := hpl.no_veneers handshakeInitiateAtom.id 0x344; have h128_368 : ((rb0.sp - 7408#64) + 0x128#64).toNat + 368 ≤ 2 ^ 64 := (by bv_omega); have _ := hcode; have _ := hv_mc2
  rw [regs_eq_of_fields rPost ({ rPost with sp := rb0.sp - 7408#64, x19 := sretPtr, x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := w0, x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0, x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0, x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  cases hsess : evalLoadSession sops.sessDec entries chSess rName rDev with
  | none =>
    dsimp only [LoadPollPostWand]; sym_open_inv as ⟨hw0_eq, hwSpe_ne3⟩; sym_steps to 0x320; sym_branch heq2
    · sym_steps to 0x15d8; sym_branch hne3
      · refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x5f8#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 8 312 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 8#64 = (rb0.sp - 7408#64) + 0x5f8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 320 0xed0 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 320#64 = (rb0.sp - 7408#64) + 0x730#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 368 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1010#64 = (rb0.sp - 7408#64) + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1180 0x520 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1180#64 = (rb0.sp - 7408#64) + 0x1770#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rE
        refine Reaches.mono_pre ?_
          (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
            (Frame := ((ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗ ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) -∗
              SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
              CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)
            hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd; exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) ?_)
        · simp only [Nat.reduceAdd]; sep_perm
        · have heq_sret : leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs48.drop 8 := (by simpa only [List.drop_drop] using pack_leBytes64_5 (bs := bs48.drop 8) (by simp [hl48]))
          rw [show rE.x26 = word64OfBytesLE bs48 0 from rfl, heq_sret, ← sepConj_assoc]
          exact Entails.trans (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗ ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) (SignalProtocolErrorAnyOwn m.Block sretPtr .full))) (herr hsess pa2 sa2 hpa_out hsa_out)
      · exact False.elim (neg3_add3_ne_zero_iff hwSpe_ne3 (bne_eq_false_iff_eq.mp hne3))
    · simp [hw0_eq, resultOkNeg2Word] at heq2
  | some sessOpt =>
    have hsplit_1600 : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 368 = (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 336) := (by rw [ptsToUninit_add (m := 32) (n := 336) (by decide), show ((rb0.sp - 7408#64) + 0x1600#64) + 32#64 = (rb0.sp - 7408#64) + 0x1620#64 by bv_omega]); sep_rw [Entails.of_eq hsplit_1600]
    cases sessOpt with
    | none =>
      dsimp only [LoadPollPostWand]; sym_open_inv as ⟨hw0_eq⟩
      have hs128 : ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 = (ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x148#64) 336 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340) := by
        rw [ptsToUninit_add (m := 32) (n := 0x490) (by decide), show ((rb0.sp - 7408#64) + 0x128#64) + 32#64 = (rb0.sp - 7408#64) + 0x148#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x148#64) (m := 336) (n := 0x340) (by decide), show ((rb0.sp - 7408#64) + 0x148#64) + 336#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]
      sep_rw [Entails.of_eq hs128]
      refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x148#64) 336 (by sep_frame; exact Entails.rfl) fun tail336 hl336 => ?_
      sym_steps to 0x320; sym_branch heq2; · simp [hw0_eq, vecNoneNicheWord] at heq2
      sym_steps to 0x32c; sym_branch heq1
      · sym_steps to 0x3b4; refine reaches_reset_load_5f0 (rb0.sp - 7408#64) hl312 rfl rfl (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rOk
        have hpack_sr : (ptsTo ((rb0.sp - 7408#64) + 0x128#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗ ptsTo ((rb0.sp - 7408#64) + 0x138#64) .full (leBytes64 0#64 ++ leBytes64 (-1#64)) ∗ ptsTo ((rb0.sp - 7408#64) + 0x148#64) .full tail336) ⊢ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none := by
          rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; unfold SessionRecordRawOwn; rw [pure_eq_emp h128_368, emp_sepConj]
          have hv : (ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full 0#64 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x130#64) .full 8#64 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x138#64) .full 0#64) ⊢ RustVecVecU8Own m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] := by
            unfold RustVecVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64); rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [↓reduceIte, sepConj_emp, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
          have ho : (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (-1#64) ∗ ptsTo ((rb0.sp - 7408#64) + 0x148#64) .full tail336) ⊢ OptSessionStructureOwn m.Block (((rb0.sp - 7408#64) + 0x128#64) + 0x18#64) .full none := by
            dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ tail336); rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
          exact Entails.trans (by sep_perm) (sepConj_mono hv ho)
        refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_perm) (hok none pa2 sa2 rOk hsess hpa_out hsa_out rfl rfl rfl rfl rfl rfl rfl (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd; exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩))
      · simp [hw0_eq, vecNoneNicheWord] at heq1
    | some pcPair =>
      rcases pcPair with ⟨prev, curr⟩; dsimp only [LoadPollPostWand]; sym_open_inv as ⟨hwSr⟩
      have hs128 : ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 = (ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x148#64) 24 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x160#64) 312 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340) := by
        rw [ptsToUninit_add (m := 32) (n := 0x490) (by decide), show ((rb0.sp - 7408#64) + 0x128#64) + 32#64 = (rb0.sp - 7408#64) + 0x148#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x148#64) (m := 24) (n := 0x478) (by decide), show ((rb0.sp - 7408#64) + 0x148#64) + 24#64 = (rb0.sp - 7408#64) + 0x160#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x160#64) (m := 312) (n := 0x340) (by decide), show ((rb0.sp - 7408#64) + 0x160#64) + 312#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]
      sep_rw [Entails.of_eq hs128]
      sym_steps to 0x320; sym_branch heq2; · exact False.elim (neg2_add2_ne_zero_iff hwSr.2.1 (beq_iff_eq.mp heq2))
      sym_steps to 0x32c; sym_branch heq1; · exact False.elim (neg1_add1_ne_zero_iff hwSr.1 (beq_iff_eq.mp heq1))
      sym_steps to 0x344; sym_bind_regs rPreM2
      rw [regs_eq_of_fields rPreM2 { rPreM2 with x0 := (rb0.sp - 7408#64) + 0x160#64 } (h0 := rfl)]
      sym_call (hrm_memcpy_uninit_ok .full bs312 hpl (hsInit_ctx_hrm hctx)); have hcsM2 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x3b4; refine reaches_reset_load_5f0 (rb0.sp - 7408#64) hl312 rfl rfl (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rOk
      have hpack_sr : (ptsTo ((rb0.sp - 7408#64) + 0x128#64) .full (leBytes64 w0 ++ leBytes64 (word64OfBytesLE bs48 0)) ∗
          ptsTo ((rb0.sp - 7408#64) + 0x138#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 8) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 16) 0)) ∗
          ptsTo ((rb0.sp - 7408#64) + 0x148#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 24) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 32) 0)) ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x158#64) .full (word64OfBytesLE (bs48.drop 40) 0) ∗ ptsTo ((rb0.sp - 7408#64) + 0x160#64) .full bs312 ∗
          ((ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full w0 ∗ ptsTo (((rb0.sp - 7408#64) + 0x128#64) + 8#64) .full (bs48 ++ bs312)) -∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr)) ⊢ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr := by
        rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; have hb48 := (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x130#64) hl48).symm; have hb_all := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x130#64) (dq := .full) (bs1 := bs48) (bs2 := bs312) (by simp [hl48, hl312])).symm; rw [show BitVec.ofNat 64 bs48.length = 48#64 by simp [hl48]] at hb_all
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hb_all ⊢
        let SrHead := ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full w0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (bs48 ++ bs312)
        have hhead : (ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full w0 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x130#64) .full (word64OfBytesLE bs48 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x138#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x148#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x150#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x158#64) .full (word64OfBytesLE (bs48.drop 40) 0) ∗ ptsTo ((rb0.sp - 7408#64) + 0x160#64) .full bs312) ⊢ SrHead := by
          dsimp only [SrHead]; rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
        exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap SrHead _))
      refine reaches_apply_sub hpack_sr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (hok (some (prev, curr)) pa2 sa2 rOk hsess hpa_out hsa_out rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcsM2))
set_option maxHeartbeats 400000 in
private theorem initiate_load_session_1fc_to_3b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180) (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : 150000 + sops.sessPollPhys ≤ pa) (hsa : 32 + sops.sessPollSlots ≤ sa) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (herr : evalLoadSession sops.sessDec entries chSess rName rDev = none → ∀ pa' sa', pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' → PollReadyUnitResultOwn m.Block sretPtr false ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) pa' sa' (r' : MachineRegs), evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt → pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' → r'.sp = rb0.sp - 7408#64 → r'.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r'.x1 = 32#64 → r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7408#64) + 0x298#64 →
      r'.x23 = (rb0.sp - 7408#64) + 0x80#64 → r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r' →
      let (prev, curr) := match sessOpt with | none => ([], none) | some (pr, cu) => (pr, cu)
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64) (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1fc#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit (spF + 0x128#64) 0x4b0 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_mc1 := hpl.no_veneers handshakeInitiateAtom.id 0x2ec; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x318; have _ := hcode; have _ := hv_mc1; have _ := hv_d; intro spF; have hspF_al : spF.toNat % 16 = 0 := (by dsimp only [spF]; bv_omega)
  have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := (by dsimp only [spF]; bv_omega); have h1600_368 : (spF + 0x1600#64).toNat + 368 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have h128_368 : (spF + 0x128#64).toNat + 368 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have hpa24 : mallocPhysCost 24 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132224) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega); refine reaches_pers_extract (vt_slot_load_session hctx) ?_; sym_open_inv
  have h4b0 : ptsToUninit (spF + 0x128#64) 0x4b0 = (ptsToUninit (spF + 0x128#64) 0x498 ∗ ptsToUninit (spF + 0x5c0#64) 16 ∗ ptsToUninit (spF + 0x5d0#64) 8) := (by rw [ptsToUninit_add (m := 0x498) (n := 24) (by decide), show (spF + 0x128#64) + 0x498#64 = spF + 0x5c0#64 by bv_omega, ptsToUninit_add (addr := spF + 0x5c0#64) (m := 16) (n := 8) (by decide), show (spF + 0x5c0#64) + 16#64 = spF + 0x5d0#64 by bv_omega])
  have h5f0 : ptsToUninit (spF + 0x5f0#64) 0x16a0 = (ptsToUninit (spF + 0x5f0#64) 8 ∗ ptsToUninit (spF + 0x5f8#64) 312 ∗ ptsToUninit (spF + 0x730#64) 0xed0 ∗ ptsToUninit (spF + 0x1600#64) 368 ∗ ptsToUninit (spF + 0x1770#64) 0x520) := by
    rw [ptsToUninit_add (m := 8) (n := 0x1698) (by decide), show (spF + 0x5f0#64) + 8#64 = spF + 0x5f8#64 by bv_omega, ptsToUninit_add (addr := spF + 0x5f8#64) (m := 312) (n := 0x1560) (by decide), show (spF + 0x5f8#64) + 312#64 = spF + 0x730#64 by bv_omega, ptsToUninit_add (addr := spF + 0x730#64) (m := 0xed0) (n := 0x690) (by decide), show (spF + 0x730#64) + 0xed0#64 = spF + 0x1600#64 by bv_omega, ptsToUninit_add (addr := spF + 0x1600#64) (m := 368) (n := 0x520) (by decide), show (spF + 0x1600#64) + 368#64 = spF + 0x1770#64 by bv_omega]
  sep_rw [Entails.of_eq h4b0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 } (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, spF]; sym_steps to 0x208; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x20c#64)
    (hs.load_session_ok sessPtr remotePtr pa sa) hspF_al rfl
    (by dsimp [ExtDepsStoresSpecs.loadSessionSpec, ExtDepsStoresSpecs.boxed24AddrTraitSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.loadSessionSpec, ExtDepsStoresSpecs.boxed24AddrTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]; dsimp only [ExtDepsStoresSpecs.loadSessionSpec, ExtDepsStoresSpecs.boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt1⟩; refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv; refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 ({ r1 with sp := rb0.sp - 7408#64, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }) (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x22c; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); have hpaP : sops.sessPollPhys ≤ pa - mallocPhysCost 24 := (by have : mallocPhysCost 24 = 132224 := (by decide); omega); have hsaP : sops.sessPollSlots ≤ sa - mallocSlotsCost 24 := (by have : mallocSlotsCost 24 = 32 := (by decide); omega)
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x230#64)
    (hs.poll_load_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
    hspF_al rfl (by dsimp [ExtDepsStoresSpecs.loadSessionPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.loadSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_368, hrn_len, hv_sess, hsdb, hpaP, hsaP⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]; dsimp only [ExtDepsStoresSpecs.loadSessionPollSpec]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩; refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_; have hpa_out : pa - (150000 + sops.sessPollPhys) ≤ pa2 := (by have : mallocPhysCost 24 = 132224 := (by decide); omega); have hsa_out : sa - (32 + sops.sessPollSlots) ≤ sa2 := (by have : mallocSlotsCost 24 = 32 := (by decide); omega)
  refine reaches_apply_sub (unpack_loadSessionPollResult m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr
    ((rb0.sp - 7408#64) + 0x128#64) (evalLoadSession sops.sessDec entries chSess rName rDev) hsret_48 h128_368) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs48, bs312, hw0_ne3, hl48, hl312⟩; sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hl48)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r2 ({ r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }) (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  sym_steps to 0x238; sym_branch hpend; swap; · exact False.elim (neg3_add3_ne_zero_iff hw0_ne3 (bne_eq_false_iff_eq.mp hpend))
  sym_steps to 0x2ec; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full bs312 hpl (hsInit_ctx_hrm hctx)); have hcsM := ‹CalleeSavedPreserved _ _›; refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv; sym_steps to 0x2fc; sym_bind_regs rPreD
  refine reaches_opt_drop_2fc (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed24 r1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD ({ rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := r1.x0, x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := w0, x23 := pl.atomAddr loadSessionFutVtAtom.id, x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0, x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0, x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x318; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (dealloc_no_refund_in_hrm_ctx m r1.x0 24 pa2 sa2 hpl hs.runtimeCtx hm); have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdCsEq rb0 rAD := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsM) hcsD
  have hf1600 : (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full w0 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full (word64OfBytesLE bs48 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1610#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1618#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1620#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1628#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x1630#64) .full (word64OfBytesLE (bs48.drop 40) 0)) = (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full w0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs48) := by
    have hs6 := (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs6; exact congrArg (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full w0 ∗ ·) hs6
  sep_rw [Entails.of_eq hf1600]; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x498 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x498#64 = (rb0.sp - 7408#64) + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x4a0 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x4a0#64 = (rb0.sp - 7408#64) + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x4a8 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x4a8#64 = (rb0.sp - 7408#64) + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 8 48 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 56 312 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 56#64 = (rb0.sp - 7408#64) + 0x1638#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs r31c
  exact Reaches.mono_pre (by dsimp only [InitiateLocals]; simp only [Nat.reduceAdd]; sep_perm)
    (initiate_load_session_post_31c (rPost := r31c) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hsp0 hf_le hsret_al hsret_48 hl48 hl312 hpa_out hsa_out rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs hsimdF hcsF) herr hok)
/-- Pure helper matching `isTrustedIdentityPollSpec`'s trust check without binding motive hypotheses. -/
@[expose] def peerTrustedBool (peerOpt : Option IdentityKey) (ik : IdentityKey) : Bool :=
  match peerOpt with | none => true | some known => known == ik

set_option maxHeartbeats 400000 in
private theorem initiate_prechecks_post_b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP abortPre Keep Out : SepProp} {rb0 r2 : MachineRegs} {rem pa0 sa0 paT saT : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr futPtr : BitVec 64) {dqR dqB dqFs dqSp : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges} {bundle : PreKeyBundleData} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrn_len : rName.length ≤ 8180) (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61) (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa0 : 700000 + sops.pollPhys + sops.sessPollPhys ≤ pa0) (hsa0 : 128 + sops.pollSlots + sops.sessPollSlots ≤ sa0) (hpaT : pa0 - mallocPhysCost 32 - sops.pollPhys ≤ paT) (hsaT : sa0 - mallocSlotsCost 32 - sops.pollSlots ≤ saT) (hsp2 : r2.sp = rb0.sp - 7408#64) (hx19_2 : r2.x19 = sretPtr) (hx29_2 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (herr : ∀ (peerOpt? : Option (Option IdentityKey)), (evalPeerIdentity entries chIdPeers rName = none ∧ peerOpt? = none ∨ ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧ peerOpt? = some peerOpt ∧
          ((match peerOpt with | none => true | some known => known == bundle.identityKey) = false ∨ pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = false ∨ pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = false ∨ evalLoadSession sops.sessDec entries chSess rName rDev = none)) →
      ∀ pa' sa', pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa' → sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa' → PollReadyUnitResultOwn m.Block sretPtr false ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep ⊢ Out)
    (hok : ∀ (peerOpt : Option IdentityKey) (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) pa1 sa1 (r1 : MachineRegs), 7408 ≤ rb0.sp.toNat → evalPeerIdentity entries chIdPeers rName = some peerOpt → (match peerOpt with | none => true | some known => known == bundle.identityKey) = true →
      pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true → pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true → evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt → pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa1 → sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 7408#64 → r1.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r1.x1 = 32#64 → r1.x19 = sretPtr → r1.x21 = (rb0.sp - 7408#64) + 0x298#64 → r1.x23 = (rb0.sp - 7408#64) + 0x80#64 → r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r1 →
      let (prev, curr) := match sessOpt with | none => ([], none) | some (pr, cu) => (pr, cu)
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64) (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb8#64) (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x498 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x5c0#64) .full futPtr ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x5c8#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗
        PollReadyBoolResultOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) ((evalPeerIdentity entries chIdPeers rName).map (fun peerOpt => match peerOpt with | none => true | some known => known == bundle.identityKey)) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ BoxedFuture32TrustOwn m.Block futPtr idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_d0 := hpl.no_veneers handshakeInitiateAtom.id 0x140; have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := (by bv_omega); have _ := hcode; have _ := hv_d0
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2 ({ r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }) (h19 := hx19_2) (h29 := hx29_2) (hsp := hsp2)]
  cases hpeer : evalPeerIdentity entries chIdPeers rName with
  | none =>
    dsimp only [Option.map, PollReadyBoolResultOwn]; refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩; sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hl40)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0xc0; sym_branch hpend; swap; · exact False.elim (neg3_add3_ne_zero_iff hwSpe.2 (bne_eq_false_iff_eq.mp hpend))
    sym_steps to 0x124; sym_bind_regs rPreD
    refine reaches_opt_drop_124 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
    rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
    refine reaches_forget_boxed32Trust futPtr idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    rw [regs_eq_of_fields rAD ({ rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0, x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
      (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
    sym_steps to 0x140; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 paT saT hpl hs.runtimeCtx hm); have hcsF := ‹CalleeSavedPreserved _ _›; sym_steps to 0x148; sym_branch hne2
    · refine reaches_reset_poll48_slots (rb0.sp - 7408#64) hl40 (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rE
      refine Reaches.mono_pre ?_
        (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
            ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Keep)
          hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD) hcsF) ?_)
      · sep_perm
      · rw [show rE.x26 = wSpe from rfl, show leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 from pack_leBytes64_5 hl40, ← sepConj_assoc]
        have hpa_e : pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ paT := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsa_e : sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ saT := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
        exact Entails.trans (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) (SignalProtocolErrorAnyOwn m.Block sretPtr .full))) (herr none (Or.inl ⟨hpeer, rfl⟩) paT saT hpa_e hsa_e)
    · exact False.elim (neg2_add2_ne_zero_iff hwSpe.1 (bne_eq_false_iff_eq.mp hne2))
  | some peerOpt =>
    dsimp only [Option.map, PollReadyBoolResultOwn]; let trusted : Bool := peerTrustedBool peerOpt bundle.identityKey
    sym_open_inv as ⟨tail39, _, hl39⟩; let bsT : List (BitVec 8) := (if trusted then 1#8 else 0#8) :: tail39; have hlT : bsT.length = 40 := (by simp [bsT, hl39])
    have hjoinT : (ptsToU8 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full (if trusted then 1#8 else 0#8) ∗ ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 9#64) .full tail39) = ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full bsT := by
      dsimp only [ptsToU8, bsT]; have h := ptsTo_append (addr := ((rb0.sp - 7408#64) + 0x1600#64) + 8#64) (dq := .full) (bs1 := [if trusted then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39]); rw [List.singleton_append, show ([if trusted then 1#8 else 0#8] : List (BitVec 8)).length = 1 from rfl, show (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) + 1#64 = ((rb0.sp - 7408#64) + 0x1600#64) + 9#64 by bv_omega] at h; exact h.symm
    dsimp only [trusted, peerTrustedBool] at hjoinT; sep_rw [Entails.of_eq hjoinT]; sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hlT)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x124; sym_bind_regs rPreD
    refine reaches_opt_drop_124 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
    rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
    refine reaches_forget_boxed32Trust futPtr idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    rw [regs_eq_of_fields rAD ({ rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x26 := resultOkNeg2Word, x27 := word64OfBytesLE bsT 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
      (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
    sym_steps to 0x140; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 paT saT hpl hs.runtimeCtx hm); have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdCsEq rb0 rAD := simdCsEq_of_cs hsimd2 hcsD; refine reaches_reset_poll48_slots (rb0.sp - 7408#64) hlT (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x150
    have hbit0 : (word64OfBytesLE bsT 0).getLsbD 0 = trusted := by
      have htr : (word64OfBytesLE bsT 0).toNat % 256 = (if trusted then 1#8 else 0#8).toNat := by
        simpa only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using
          congrArg BitVec.toNat (word64_truncate8_cons (if trusted then 1#8 else 0#8) (rest := tail39) (by dsimp only [bsT] at hlT; omega))
      unfold BitVec.getLsbD; rw [Nat.testBit_zero]
      cases h : trusted <;> (simp [h] at htr ⊢; omega)
    sym_branch htbz
    · have htr_f : trusted = false := by cases h : trusted <;> simp [h] at htbz; rfl
      sym_bind_regs rUnt; have hpaU : 523712 ≤ paT := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsaU : 32 ≤ saT := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
      refine Reaches.mono_pre ?_
        (initiate_untrusted_err_244 (rb0 := rb0) (rb := rUnt) (rem := rem) (pa := paT) (sa := saT)
          (dqR := dqR) (rName := rName) (rDev := rDev)
          (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hrem_ne hrem_al hrn_len hpaU hsaU rfl rfl rfl (simdCsEq_of_cs hsimdF hcsF) fun pa' sa' hpa' hsa' => by
          have hpa_e : pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa' := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsa_e : sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa' := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
          exact Entails.trans (by sep_perm) (herr (some peerOpt) (Or.inr ⟨peerOpt, hpeer, rfl, Or.inl htr_f⟩) pa' sa' hpa_e hsa_e))
      sep_perm
    · have htr_t : trusted = true := by cases h : trusted <;> simp [h] at htbz; rfl
      sym_bind_regs rSig; have hpaS : 350000 ≤ paT := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsaS : 64 ≤ saT := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
      refine Reaches.mono_pre ?_
        (initiate_verify_sigs_154_to_1fc (rb0 := rb0) (rb := rSig) (rem := rem) (pa := paT) (sa := saT)
          (dqB := dqB) (bundle := bundle)
          (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_48 hspk_sig hkpk_sig hkpk_len hpaS hsaS rfl rfl rfl (simdCsEq_of_cs hsimdF hcsF)
          (fun hsig_f pa' sa' hpa' hsa' => by
            have hpa_e : pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa' := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsa_e : sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa' := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
            exact Entails.trans (by sep_perm) (herr (some peerOpt) (Or.inr ⟨peerOpt, hpeer, rfl, match hsig_f with | Or.inl h1 => Or.inr (Or.inl h1) | Or.inr h2 => Or.inr (Or.inr (Or.inl h2))⟩) pa' sa' hpa_e hsa_e))
          fun paS saS rL hspk hkpk hpaS' hsaS' hspL hx19L hx29L hsimdL =>
            Reaches.mono_pre (by sep_perm)
              (initiate_load_session_1fc_to_3b4 (rb0 := rb0) (rb := rL) (rem := rem) (pa := paS) (sa := saS)
                (dqR := dqR) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev) (chSess := chSess)
                (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep)
                sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hrn_len hv_sess hsdb
                (by have : mallocPhysCost 32 = 132608 := (by decide); omega) (by have : mallocSlotsCost 32 = 32 := (by decide); omega) hspL hx19L hx29L hsimdL
                (fun hsess_n pa' sa' hpa' hsa' => by
                  have hpa_e : pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa' := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsa_e : sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa' := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
                  exact Entails.trans (by sep_perm) (herr (some peerOpt) (Or.inr ⟨peerOpt, hpeer, rfl, Or.inr (Or.inr (Or.inr hsess_n))⟩) pa' sa' hpa_e hsa_e))
                fun sessOpt pa1 sa1 r1' hsess hpa1 hsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1 =>
                  Reaches.mono_pre (by sep_perm) (hok peerOpt sessOpt pa1 sa1 r1' hf_le hpeer htr_t hspk hkpk hsess
                    (by have : mallocPhysCost 32 = 132608 := (by decide); omega) (by have : mallocSlotsCost 32 = 32 := (by decide); omega) hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1)))
      sep_perm

set_option maxHeartbeats 400000 in
/-- Steps `initiate` from entry (`+0x0000`) through all 4 prechecks (`is_trusted_identity`,
`signedPreKeySig`, `kyberPreKeySig`, and `load_session`), handling all early `.err` returns via
`herr` and passing control to `hok` at `+0x03b4` with `SessionRecordRawOwn` materialized at `spF + 0x128`. -/
theorem initiate_prechecks_to_3b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP abortPre Keep Out : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqR dqB dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges} {bundle : PreKeyBundleData} (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = remotePtr) (hx1 : rb0.x1 = localPtr) (hx2 : rb0.x2 = sessPtr) (hx3 : rb0.x3 = pl.atomAddr sessionStoreVtAtom.id) (hx4 : rb0.x4 = idPtr) (hx5 : rb0.x5 = pl.atomAddr identityStoreVtAtom.id) (hx6 : rb0.x6 = bundlePtr) (hx7 : rb0.x7 = 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180) (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61) (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa0 : 700000 + sops.pollPhys + sops.sessPollPhys ≤ pa0) (hsa0 : 128 + sops.pollSlots + sops.sessPollSlots ≤ sa0) (herr : ∀ (peerOpt? : Option (Option IdentityKey)), (evalPeerIdentity entries chIdPeers rName = none ∧ peerOpt? = none ∨ ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧ peerOpt? = some peerOpt ∧
          ((match peerOpt with | none => true | some known => known == bundle.identityKey) = false ∨ pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = false ∨ pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = false ∨ evalLoadSession sops.sessDec entries chSess rName rDev = none)) →
      ∀ pa' sa', pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa' → sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa' → PollReadyUnitResultOwn m.Block sretPtr false ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep ⊢ Out) (hok : ∀ (peerOpt : Option IdentityKey) (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) pa1 sa1 (r1 : MachineRegs), 7408 ≤ rb0.sp.toNat → evalPeerIdentity entries chIdPeers rName = some peerOpt → (match peerOpt with | none => true | some known => known == bundle.identityKey) = true →
      pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true → pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true → evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt → pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa1 → sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 7408#64 → r1.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r1.x1 = 32#64 → r1.x19 = sretPtr → r1.x21 = (rb0.sp - 7408#64) + 0x298#64 → r1.x23 = (rb0.sp - 7408#64) + 0x80#64 → r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r1 →
      let (prev, curr) := match sessOpt with | none => ([], none) | some (pr, cu) => (pr, cu)
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64) (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 7408) ∗ ptsToUninit sretPtr 48 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode
  apply Reaches.assert_pure (φ := 7408 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hf_le
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := (by bv_omega); have h1600_al : ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 := (by bv_omega); have h1600_48 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 48 ≤ 2 ^ 64 := (by bv_omega); have hpa32 : mallocPhysCost 32 ≤ pa0 := Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa0 := Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega); refine reaches_pers_extract (vt_slot_is_trusted_id hctx) ?_; sym_open_inv
  rw [regs_eq_of_fields rb0 ({ rb0 with x0 := remotePtr, x1 := localPtr, x2 := sessPtr, x3 := pl.atomAddr sessionStoreVtAtom.id, x4 := idPtr, x5 := pl.atomAddr identityStoreVtAtom.id, x6 := bundlePtr, x7 := 0#64, x8 := sretPtr }) (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4) (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8)]
  (conv => arg 3; rw [show rem + 7408 = 7408 + rem by omega]); sym_stack_alloc 7408
  have hstk : ptsToUninit (rb0.sp - 7408#64) 7408 = (ptsToUninit (rb0.sp - 7408#64) 0x80 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x80#64) 0xa8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5d8#64) 0x18 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c90#64) 0x60) := by
    rw [ptsToUninit_add (m := 0x80) (n := 0x1c70) (by decide), ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x80#64) (m := 0xa8) (n := 0x1bc8) (by decide), show ((rb0.sp - 7408#64) + 0x80#64) + 0xa8#64 = (rb0.sp - 7408#64) + 0x128#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x128#64) (m := 0x4b0) (n := 0x1718) (by decide), show ((rb0.sp - 7408#64) + 0x128#64) + 0x4b0#64 = (rb0.sp - 7408#64) + 0x5d8#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5d8#64) (m := 0x18) (n := 0x1700) (by decide), show ((rb0.sp - 7408#64) + 0x5d8#64) + 0x18#64 = (rb0.sp - 7408#64) + 0x5f0#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5f0#64) (m := 0x16a0) (n := 0x60) (by decide), show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x16a0#64 = (rb0.sp - 7408#64) + 0x1c90#64 by bv_omega]
  sep_rw [Entails.of_eq hstk]; sym_steps to 0x98; sym_step; sym_bind_regs rCall0
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); refine reaches_forget_u64 (rb0.sp - 7408#64) 0#64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (rb0.sp - 7408#64) 8 0x78 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x5b8#64) 2 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x490 2 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x490#64 = (rb0.sp - 7408#64) + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x492 0x1e (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x492#64 = (rb0.sp - 7408#64) + 0x5ba#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0xc90#64) 0#64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x6a0 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x6a0#64 = (rb0.sp - 7408#64) + 0xc90#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x6a8 0xff8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x6a8#64 = (rb0.sp - 7408#64) + 0xc98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; simp only [Nat.reduceAdd]
  have h4b0_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 = (ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x498 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    rw [ptsToUninit_add (m := 0x498) (n := 24) (by decide), show ((rb0.sp - 7408#64) + 0x128#64) + 0x498#64 = (rb0.sp - 7408#64) + 0x5c0#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5c0#64) (m := 16) (n := 8) (by decide), show ((rb0.sp - 7408#64) + 0x5c0#64) + 16#64 = (rb0.sp - 7408#64) + 0x5d0#64 by bv_omega]
  have h5f0_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 = (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660) := by
    rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1010#64 = (rb0.sp - 7408#64) + 0x1600#64 by bv_omega, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1600#64) (m := 48) (n := 0x660) (by decide), show ((rb0.sp - 7408#64) + 0x1600#64) + 48#64 = (rb0.sp - 7408#64) + 0x1630#64 by bv_omega]
  sep_rw [Entails.of_eq h4b0_sp]; sep_rw [Entails.of_eq h5f0_sp]; have hrC0_sp : rCall0.sp = rb0.sp - 7408#64 := (by dsimp only [rCall0]; bv_omega); have hrC0_29 : rCall0.x29 = (rb0.sp - 7408#64) + 0x1c90#64 := (by dsimp only [rCall0]; bv_omega)
  refine reaches_blr_call (rb := rCall0) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x9c#64)
    (hs.is_trusted_id_ok idPtr remotePtr (bundlePtr + 0x78#64) 0#8 pa0 sa0)
    (by rw [hrC0_sp]; exact hspF_al) rfl (by dsimp [ExtDepsStoresSpecs.isTrustedIdentitySpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; rw [hrC0_sp, pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]; sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [hrC0_sp]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; sym_open_inv as ⟨hvt1⟩; refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv; refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_; refine reaches_apply_sub (preKeyBundleOwn_as_ik m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 ({ r1 with sp := rb0.sp - 7408#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }) (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq.trans hrC0_29) (hsp := hcs1.sp_eq.trans hrC0_sp)]
  sym_steps to 0xb4; sym_step; sym_bind_regs rPoll0
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); have hpaP0 : sops.pollPhys ≤ pa0 - mallocPhysCost 32 := (by have : mallocPhysCost 32 = 132608 := (by decide); omega); have hsaP0 : sops.pollSlots ≤ sa0 - mallocSlotsCost 32 := (by have : mallocSlotsCost 32 = 32 := (by decide); omega)
  refine reaches_blr_call (rb := rPoll0) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0xb8#64)
    (hs.poll_is_trusted_id_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 0#8 .full dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; rw [show rPoll0.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hv_peers, hpaP0, hsaP0⟩, emp_sepConj]; sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rPoll0.sp = rb0.sp - 7408#64 from rfl]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_; refine reaches_apply_sub (sepImp_mp_swap (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
  have hfold_init : (ptsTo ((rb0.sp - 7408#64) + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x88#64) .full 0#32 ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x110#64) .full 0#32 ∗ ptsTo ((rb0.sp - 7408#64) + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗ ptsTo ((rb0.sp - 7408#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x80#64) .full 0#64 ∗ ptsTo ((rb0.sp - 7408#64) + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗ ptsTo ((rb0.sp - 7408#64) + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗ ptsTo ((rb0.sp - 7408#64) + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗ ptsTo ((rb0.sp - 7408#64) + 0x118#64) .full (leBytes64 (((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64) ++ leBytes64 (bundlePtr + 0x78#64)) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8c#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x114#64) 4) ⊢
      InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr := by
    rw [show ((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64 = (rb0.sp - 7408#64) + 0x1c7f#64 by bv_omega]; dsimp only [InitiateLocals]; sep_perm
  have hfold_waker : (ptsToU64 ((rb0.sp - 7408#64) + 0x5d8#64) .full (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x5e0#64) .full (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x5e8#64) .full 0#64) ⊢ InitiateWakerSlots pl (rb0.sp - 7408#64) := Entails.rfl
  have hfold_saved : (ptsTo ((rb0.sp - 7408#64) + 0x1c90#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1ca0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1cb0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1cc0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1cd0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1ce0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 := by dsimp only [SavedRegs96]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_init (by rw [show rb0.sp - 96#64 = (rb0.sp - 7408#64) + 0x1c90#64 by bv_omega]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_waker (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (initiate_prechecks_post_b8 (r2 := r2) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr r1.x0 hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48 hrem_ne hrem_al hrn_len hspk_sig hkpk_sig hkpk_len hv_sess hsdb hpa0 hsa0 hpaT hsaT hcs2.sp_eq hcs2.x19_eq hcs2.x29_eq (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_refl rb0) hcs1) hcs2) herr hok)
  sep_perm
end LibsignalBinary.Proofs.Cli.HandshakeInitiate1
