/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` Save, Apply, & Finish Tail (`Cli.RatchetEncrypt4`)

Proves `encrypt_ok_finish_tail` (`+0xea4`) and `encrypt_save_and_store_tail` (`+0xbf0`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches ReachesAt SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r bupd_intro bupd_mono emp emp_sepConj fdCredit fsEntries pers_dup ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left sepImp sepImp_intro sepImp_mp)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey OutgoingTripleRatchet)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn RustVecU8Own RustVecVecU8Own IdentityKeyAt ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CliAddressOwn CiphertextMessageVal CiphertextMessageOwn PollReadyUnitResultOwn PollReadyCiphertextResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity PollReadyBoolResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_upd simdCsEq_step pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 reaches_blr_call relocAt_of_relocHead relocHead_speAny relocHead_otr relocHead_ciphertextMessage)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (Words192At Words208At ptsTo_eq_words192 split_ptsTo_40 split_ptsTo_240 reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub OptOtrSlotOwn EncryptLocals EncryptPollSlots ss_cap_ne_neg1 sessionStructure_peek_cap encrypt_epilogue_248 encrypt_drop_cm_cleanup_err)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30

theorem simdCsEq_trans_cs {r0 r1 r2 rPre : MachineRegs} (h0 : SimdCsEq r0 r1) (hcs : CalleeSavedPreserved rPre r2)
    (hv : rPre.simd.v8 = r1.simd.v8 ∧ rPre.simd.v9 = r1.simd.v9 ∧ rPre.simd.v10 = r1.simd.v10 ∧ rPre.simd.v11 = r1.simd.v11 ∧
      rPre.simd.v12 = r1.simd.v12 ∧ rPre.simd.v13 = r1.simd.v13 ∧ rPre.simd.v14 = r1.simd.v14 ∧ rPre.simd.v15 = r1.simd.v15) : SimdCsEq r0 r2 := by
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h0; obtain ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩ := hv
  exact ⟨hcs.d8_eq.trans (congrArg (·.truncate 64) w8 |>.trans e8), hcs.d9_eq.trans (congrArg (·.truncate 64) w9 |>.trans e9),
    hcs.d10_eq.trans (congrArg (·.truncate 64) w10 |>.trans e10), hcs.d11_eq.trans (congrArg (·.truncate 64) w11 |>.trans e11),
    hcs.d12_eq.trans (congrArg (·.truncate 64) w12 |>.trans e12), hcs.d13_eq.trans (congrArg (·.truncate 64) w13 |>.trans e13),
    hcs.d14_eq.trans (congrArg (·.truncate 64) w14 |>.trans e14), hcs.d15_eq.trans (congrArg (·.truncate 64) w15 |>.trans e15)⟩

theorem reaches_pers_extract {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Q R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} (hq : ctx ⊢ Q) (hk : Reaches onExit pc (ctx ∗ Q ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R hq)))) hk

class SepJoin (A B : SepProp) (C : outParam SepProp) where eq : A ∗ B = C
instance (priority := 100) sepJoin_emp_l {B : SepProp} : SepJoin emp B B := ⟨emp_sepConj B⟩
instance (priority := 90) sepJoin_emp_r {A : SepProp} : SepJoin A emp A := ⟨sepConj_emp A⟩
instance (priority := 10) sepJoin_def {A B : SepProp} : SepJoin A B (A ∗ B) := ⟨rfl⟩

class StripRoCtx (ctx P : SepProp) (Q : outParam SepProp) where entails : P ⊢ Q
instance (priority := 100) stripRoCtx_sep {ctx A B A' B' C : SepProp} [ha : StripRoCtx ctx A A'] [hb : StripRoCtx ctx B B'] [hj : SepJoin A' B' C] :
    StripRoCtx ctx (A ∗ B) C := ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 100) stripRoCtx_big_nil {ctx : SepProp} : StripRoCtx ctx (AtomSep.sepBig []) emp := ⟨Entails.rfl⟩
instance (priority := 100) stripRoCtx_big_cons {ctx A A' B' C : SepProp} {ps : List SepProp}
    [ha : StripRoCtx ctx A A'] [hb : StripRoCtx ctx (AtomSep.sepBig ps) B'] [hj : SepJoin A' B' C] :
    StripRoCtx ctx (AtomSep.sepBig (A :: ps)) C := ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 90) stripRoCtx_ctx {ctx : SepProp} : StripRoCtx ctx ctx emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_emp {ctx : SepProp} : StripRoCtx ctx emp emp := ⟨Entails.rfl⟩
instance (priority := 90) stripRoCtx_ptsTo {ctx : SepProp} {p : BitVec 64} {bs : List (BitVec 8)} : StripRoCtx ctx (ptsTo p .discarded bs) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_u64 {ctx : SepProp} {p v : BitVec 64} : StripRoCtx ctx (ptsToU64 p .discarded v) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_u8 {ctx : SepProp} {p : BitVec 64} {v : BitVec 8} : StripRoCtx ctx (ptsToU8 p .discarded v) emp := ⟨by sep_cancel⟩
instance (priority := 10) stripRoCtx_keep {ctx P : SepProp} : StripRoCtx ctx P P := ⟨Entails.rfl⟩

theorem reaches_clean_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (ctx : SepProp) [SepPersistent ctx]
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : StripRoCtx ctx P Q) (hdup : P ⊢ ctx ∗ P) (hk : Reaches onExit pc (ctx ∗ Q) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hdup (sepConj_mono_right ctx h.entails)) hk

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr ExtDepsStoresLayout.storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_save_identity {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr ExtDepsStoresLayout.saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem pollReadyUnit_true (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    PollReadyUnitResultOwn b p true = (∃ₛ t : List (BitVec 8), ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗ ptsToU64 p .full resultOkNeg2Word ∗ ptsTo (p + 8#64) .full t) := rfl

theorem pollReadyUnit_false (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) : PollReadyUnitResultOwn b p false = SignalProtocolErrorAnyOwn b p .full := rfl

theorem pollReadyBool_some (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : Bool) :
    PollReadyBoolResultOwn b p (some v) = (∃ₛ t : List (BitVec 8), ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ t.length = 39⌝ ∗ ptsToU64 p .full resultOkNeg2Word ∗ ptsToU8 (p + 8#64) .full (if v then 1#8 else 0#8) ∗ ptsTo (p + 9#64) .full t) := rfl

theorem cliAddressOwn_as_ref (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢ CliAddressRef block ptr dq nameBytes devId ∗
      (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  have hp : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq pad7) =
      ((RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId) ∗ ptsTo (ptr + 25#64) dq pad7) := by sep_perm
  rw [hp, pure_eq_emp hbnd, emp_sepConj]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp ⟨hbnd, hl7⟩, emp_sepConj]; sep_perm

theorem word64_truncate8_cons (b0 : BitVec 8) {rest : List (BitVec 8)} (h : 7 ≤ rest.length) :
    (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: rest) (by simp; omega); rw [List.drop_zero] at hle
  have hhead : (leBytes64 (word64OfBytesLE (b0 :: rest) 0)).head? = ((b0 :: rest).take 8).head? := congrArg List.head? hle
  unfold leBytes64 at hhead; simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

theorem applyOtrProto_otrSessionAfter {pops : CliProtocolModelOps} {sd : ProtoSessionData}
    (heq : pops.otrSessionAfter sd = sd ∨ pops.otrSessionAfter sd = { sd with pqRatchetState := [] })
    (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    applyOtrProto otr' (pops.otrSessionAfter sd) = applyOtrProto otr' sd := by
  rcases heq with h | h; · rw [h]
  · rw [h]; rfl

theorem neg2_add2_ne_zero_iff {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 := by
  intro heq; apply hne; dsimp only [resultOkNeg2Word]; bv_omega

theorem neg3_add3_ne_zero_iff {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 := by
  intro heq; apply hne; bv_omega

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem split_ptsTo_40_off8 (base : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (base + 8#64) .full bs ⊢
      ptsToU64 (base + 8#64) .full (word64OfBytesLE bs 0) ∗ ptsToU64 (base + 16#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU128 (base + 24#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (base + 40#64) .full (word64OfBytesLE (bs.drop 32) 0) :=
  Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40 (base + 8#64) hl)

theorem reaches_forget_poll48 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) {w0 : BitVec 64} {bs : List (BitVec 8)}
    (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hb40 : (ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 32) 0)) =
      ptsTo (p + 8#64) .full bs := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split_ptsTo_40 (p + 8#64) hl40).symm
  rw [hb40]
  refine reaches_forget_u64 p w0 (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (p + 8#64) (bs := bs) 40 hl40 (by sep_frame; exact Entails.rfl) ?_)
  exact reaches_merge_uninit p 8 40 (by decide) (by sep_frame) hk

theorem reaches_forget_pair24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) {v0 : BitVec 128} {v1 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU128 p .full v0 ∗ ptsToU64 (p + 16#64) .full v1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo_len p 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (p + 16#64) v1 (by sep_frame; exact Entails.rfl) ?_)
  exact reaches_merge_uninit p 16 8 (by decide) (by sep_frame) hk

/-! ## 2. `Ok` Finish Epilogue (`+0xea4..+0xfb8 -> +0x610`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_ok_finish_from_f74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt wCm : BitVec 64}
    {bs240 : List (BitVec 8)} {cm : CiphertextMessageVal} {Frame Out : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hwCm : wCm ≠ resultOkNeg2Word) (hl240 : bs240.length = 240)
    (hx26_eq : ptsTo ((rb0.sp - 3040#64) + 0x9d0#64) .full (bs240.drop 24) =
      (Words208At ((rb0.sp - 3040#64) + 0x9d0#64) ((bs240.drop 24).take 208) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx22 : rb.x22 = wCm) (hx27 : rb.x27 = word64OfBytesLE bs240 0) (hx21 : rb.x21 = word64OfBytesLE (bs240.drop 8) 0) (hx23 : rb.x23 = word64OfBytesLE (bs240.drop 16) 0)
    (hsimd : SimdCsEq rb0 rb) (hwand : PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xf74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr futVt wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsTo (spF + 0x9d0#64) .full (bs240.drop 24) ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ((ptsToU64 sretPtr .full wCm ∗ ptsTo (sretPtr + 8#64) .full bs240) -∗ CiphertextMessageOwn m.Block sretPtr .full cm) ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hx26_fold : (Words208At (spF + 0x9d0#64) ((bs240.drop 24).take 208) ∗
      ptsToU64 (spF + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)) ⊢ ptsTo (spF + 0x9d0#64) .full (bs240.drop 24) := Entails.of_eq hx26_eq.symm
  dsimp only [Words208At, Words192At] at hx26_fold; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hx26_fold
  refine reaches_apply_sub (Entails.of_eq hx26_eq) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x22 := wCm, x27 := word64OfBytesLE bs240 0, x21 := word64OfBytesLE (bs240.drop 8) 0, x23 := word64OfBytesLE (bs240.drop 16) 0 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 hx22 hx27 hx21 hx23 ⊢; rw [hsp, hx19, hx26, hx28, hx22, hx27, hx21, hx23]
  rw [hr]; dsimp only [Words208At, Words192At, spF]; sym_steps to 0xfb8; sym_branch hne2
  · repeat rw [← ptsToU128_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub hx26_fold (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x9d0#64) (bs := bs240.drop 24) 216 (by simp [hl240]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x458 216 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x458#64 = (rb0.sp - 3040#64) + 0x9d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x530 0xd8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x530#64 = (rb0.sp - 3040#64) + 0xaa8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r3; simp only [Nat.reduceAdd]
    refine Reaches.mono_pre ?_
      (encrypt_epilogue_248 (rb := r3) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (bs240 := bs240)
        (Frame := ((ptsToU64 sretPtr .full wCm ∗ ptsTo (sretPtr + 8#64) .full bs240) -∗ CiphertextMessageOwn m.Block sretPtr .full cm) ∗ m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl240 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r3]; exact hsimd) ?_)
    · dsimp only [Words208At, Words192At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    · have hmp : ((ptsToU64 sretPtr .full r3.x22 ∗ ptsTo (sretPtr + 8#64) .full bs240) ∗
          (((ptsToU64 sretPtr .full wCm ∗ ptsTo (sretPtr + 8#64) .full bs240) -∗ CiphertextMessageOwn m.Block sretPtr .full cm) ∗ m.Heap pa sa ∗ Frame)) ⊢
          PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa sa ∗ Frame := by
        dsimp only [PollReadyCiphertextResultOwn]; rw [show r3.x22 = wCm from rfl]
        exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left (m.Heap pa sa ∗ Frame) (sepImp_mp_swap _ _))
      exact Entails.trans hmp hwand
  · exact False.elim (neg2_add2_ne_zero_iff hwCm (bne_eq_false_iff_eq.mp hne2))

set_option maxHeartbeats 400000 in
private theorem encrypt_ok_finish_from_f14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt w50 w280 wCm : BitVec 64}
    {bs240 : List (BitVec 8)} {cm : CiphertextMessageVal} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hwCm : wCm ≠ resultOkNeg2Word) (hl240 : bs240.length = 240)
    (hx26_eq : ptsTo ((rb0.sp - 3040#64) + 0x9d0#64) .full (bs240.drop 24) =
      (Words208At ((rb0.sp - 3040#64) + 0x9d0#64) ((bs240.drop 24).take 208) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx22 : rb.x22 = wCm) (hx27 : rb.x27 = word64OfBytesLE bs240 0) (hx21 : rb.x21 = word64OfBytesLE (bs240.drop 8) 0) (hx23 : rb.x23 = word64OfBytesLE (bs240.drop 16) 0)
    (hsimd : SimdCsEq rb0 rb) (hwand : PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xf14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full w50 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        ptsToUninit (spF + 0x128#64) 344 ∗ ptsToU64 (spF + 0x280#64) .full w280 ∗ ptsToUninit (spF + 0x288#64) 232 ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 0#8 futPtr futVt wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsTo (spF + 0x9d0#64) .full (bs240.drop 24) ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ((ptsToU64 sretPtr .full wCm ∗ ptsTo (sretPtr + 8#64) .full bs240) -∗ CiphertextMessageOwn m.Block sretPtr .full cm) ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_pv := hpl.no_veneers encryptAtom.id 0xf70
  have _ := hcode; have _ := hrem; have _ := hven_pv; intro spF
  dsimp only [RustVecVecU8Own, LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, _, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  refine reaches_forget_u64 (spF + 0x50#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (spF + 0x280#64) _ (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0x50 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 344 8 (by decide) (by rw [show (spF + 0x128#64) + 344#64 = spF + 0x280#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 352 232 (by decide) (by rw [show (spF + 0x128#64) + 352#64 = spF + 0x288#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 584 248 (by decide) (by rw [show (spF + 0x128#64) + 584#64 = spF + 0x370#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x22 := wCm, x27 := word64OfBytesLE bs240 0, x21 := word64OfBytesLE (bs240.drop 8) 0, x23 := word64OfBytesLE (bs240.drop 16) 0 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 hx22 hx27 hx21 hx23 ⊢; rw [hsp, hx19, hx26, hx28, hx22, hx27, hx21, hx23]
  rw [hr]; dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xf5c; sym_branch hpv0
  · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpv0; subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x110#64) + 24#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by sep_perm) (encrypt_ok_finish_from_f74 (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
      hctx hsp0 hf_le hsret_al hsret_248 hwCm hl240 hx26_eq rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) hwand)
  · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
    simp only [hc_ne, ↓reduceIte]; have _ := hpvNe; sym_steps to 0xf70
    sym_call (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm)
    have hcsPv := ‹CalleeSavedPreserved _ _›; have hsimd2 : SimdCsEq rb0 _ := simdCsEq_step hsimd hcsPv rfl
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x110#64) + 24#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by sep_perm) (encrypt_ok_finish_from_f74 (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
      hctx hsp0 hf_le hsret_al hsret_248 hwCm hl240 hx26_eq rfl rfl rfl rfl rfl rfl rfl rfl hsimd2 hwand)

set_option maxHeartbeats 400000 in
theorem encrypt_ok_finish_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64}
    {otrFlag : BitVec 8} {futPtr futVt wakerVt w280 : BitVec 64} {sdCur : ProtoSessionData} {cm : CiphertextMessageVal} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hsimd : SimdCsEq rb0 rb) (hwand : PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xea4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗ ptsToU64 (spF + 0x280#64) .full w280 ∗ ptsToUninit (spF + 0x288#64) 232 ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF otrFlag futPtr futVt wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x608 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_ss := hpl.no_veneers encryptAtom.id 0xf10
  have _ := hcode; have _ := hrem; have _ := hven_ss; intro spF
  have hcm := relocHead_ciphertextMessage m.Block cm (spF + 0x370#64) sretPtr hsret_248
  have hpeek := sessionStructure_peek_cap (block := m.Block) (spF + 0x128#64) sdCur
  refine reaches_apply_sub hcm (by sep_frame; exact Entails.rfl) (reaches_apply_sub hpeek (by sep_frame; exact Entails.rfl) ?_)
  sym_open_inv as ⟨ssCap, ssRest, wCm, bs240, hss63, hwCm, hl240⟩
  have hrestore_ss : (ptsToU64 (spF + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
      ((ptsToU64 (spF + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur)) ⊢
      SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur :=
    Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepImp_mp_swap _ _)
  have hcm_split : ptsTo ((spF + 0x370#64) + 8#64) .full bs240 =
      (ptsToU64 (spF + 0x378#64) .full (word64OfBytesLE bs240 0) ∗ ptsToU64 (spF + 0x380#64) .full (word64OfBytesLE (bs240.drop 8) 0) ∗
        ptsToU64 (spF + 0x388#64) .full (word64OfBytesLE (bs240.drop 16) 0) ∗ Words208At (spF + 0x390#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 (spF + 0x460#64) .full (word64OfBytesLE (bs240.drop 232) 0)) := by
    rw [show (spF + 0x370#64) + 8#64 = spF + 0x378#64 by bv_omega]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_240 (spF + 0x378#64) hl240
  have h578_split : ptsToUninit (spF + 0x578#64) 0x608 = (ptsToUninit (spF + 0x578#64) 0x458 ∗ ptsToUninit (spF + 0x9d0#64) 216 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8) := by
    rw [ptsToUninit_add (m := 0x458) (n := 0x1b0) (by decide), show (spF + 0x578#64) + 0x458#64 = spF + 0x9d0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9d0#64) (m := 216) (n := 0xd8) (by decide), show (spF + 0x9d0#64) + 216#64 = spF + 0xaa8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq hcm_split) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h578_split) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 ⊢; rw [hsp, hx19, hx26, hx28]
  rw [hr]; dsimp only [Words208At, Words192At, EncryptPollSlots, spF]
  sym_steps to 0xf08; sym_branch hcmn
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
  · repeat rw [← ptsToU128_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
    have hcm_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full wCm ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x378#64) .full (word64OfBytesLE bs240 0) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x380#64) .full (word64OfBytesLE (bs240.drop 8) 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x388#64) .full (word64OfBytesLE (bs240.drop 16) 0) ∗
          Words208At ((rb0.sp - 3040#64) + 0x390#64) ((bs240.drop 24).take 208) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x460#64) .full (word64OfBytesLE (bs240.drop 232) 0)) ⊢
        ptsTo ((rb0.sp - 3040#64) + 0x370#64) .full (leBytes64 wCm ++ bs240) := by
      have happ := (ptsTo_append (addr := (rb0.sp - 3040#64) + 0x370#64) (dq := .full) (bs1 := leBytes64 wCm) (bs2 := bs240) (by simp [leBytes64, hl240])).symm
      dsimp only [spF] at hcm_split; exact Entails.of_eq (by rw [← hcm_split]; unfold ptsToU64; exact happ)
    have hx26_eq : ptsTo ((rb0.sp - 3040#64) + 0x9d0#64) .full (bs240.drop 24) =
        (Words208At ((rb0.sp - 3040#64) + 0x9d0#64) ((bs240.drop 24).take 208) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)) := by
      have h216 : bs240.drop 24 = (bs240.drop 24).take 208 ++ (bs240.drop 24).drop 208 := (List.take_append_drop 208 (bs240.drop 24)).symm
      have happ2 := ptsTo_append (addr := (rb0.sp - 3040#64) + 0x9d0#64) (dq := .full) (bs1 := (bs240.drop 24).take 208) (bs2 := (bs240.drop 24).drop 208) (by simp [hl240])
      rw [← h216, show ((rb0.sp - 3040#64) + 0x9d0#64) + BitVec.ofNat 64 ((bs240.drop 24).take 208).length = (rb0.sp - 3040#64) + 0xaa0#64 by simp [hl240]] at happ2
      rw [happ2, RatchetEncrypt2.ptsTo_eq_words208 ((rb0.sp - 3040#64) + 0x9d0#64) (by simp [hl240]), List.drop_drop, split_ptsTo_word64 ((rb0.sp - 3040#64) + 0xaa0#64) (n := 0) (by simp [hl240])]
      have hnil : (bs240.drop 232).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl240]
      rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    have hx26_fold : (Words208At ((rb0.sp - 3040#64) + 0x9d0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)) ⊢ ptsTo ((rb0.sp - 3040#64) + 0x9d0#64) .full (bs240.drop 24) := Entails.of_eq hx26_eq.symm
    dsimp only [Words208At, Words192At] at hcm_pack hx26_fold; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hcm_pack hx26_fold
    refine reaches_apply_sub hcm_pack (by sep_frame; exact Entails.rfl) (reaches_apply_sub hx26_fold (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x370#64) (bs := leBytes64 wCm ++ bs240) 248 (by simp [leBytes64, hl240]) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0xf10
    sym_call (drop_glue_session_structure_atom_ok m ((rb0.sp - 3040#64) + 0x128#64) sdCur pa sa hpl hctx hrt hm)
    have hcsSs := ‹CalleeSavedPreserved _ _›
    have hsimd1 := simdCsEq_trans_cs hsimd hcsSs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; sym_bind_regs r1
    exact Reaches.mono_pre (by dsimp only [EncryptPollSlots]; sep_perm)
      (encrypt_ok_finish_from_f14 (m := m) (rb := r1) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (w50 := (rb0.sp - 3040#64) + 0x128#64) (w280 := w280)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_248 hwCm.1 hl240 hx26_eq rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r1]; exact hsimd1) hwand)

/-! ## 3. `save_identity` -> `apply_to_session_state` -> `store_session` (`+0xbf0`) -/

theorem cs_refl (r : MachineRegs) : CalleeSavedPreserved r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reaches_opt_drop_e7c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx ExtDepsStoresLayout.noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr encryptAtom.id + 0xe88#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xe7c#64) P post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch hdz
  · sym_bind_regs r0; exact hcont r0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xe88#64) hdrop (by dsimp only [rC]; exact hsp) rfl (Nat.zero_le rem)
      (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (AtomSep.CalleeSavedPreserved.trans (b := rC) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs))

theorem reaches_opt_drop_d90 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx ExtDepsStoresLayout.noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr encryptAtom.id + 0xd9c#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xd90#64) P post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch hdz
  · sym_bind_regs r0; exact hcont r0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xd9c#64) hdrop (by dsimp only [rC]; exact hsp) rfl (Nat.zero_le rem)
      (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (AtomSep.CalleeSavedPreserved.trans (b := rC) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs))

set_option maxHeartbeats 400000 in
private theorem encrypt_store_err_from_e30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem pa2 sa2 : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr2 wakerVt w38 : BitVec 64}
    {sdAfter : ProtoSessionData} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xe30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdAfter ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x288#64) 200 ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF 0#8 futPtr2 (pl.atomAddr storeSessionFutVtAtom.id) wakerVt ∗
        ExtDepsStoresLayout.BoxedFuture32Ptr3Own m.Block futPtr2 sessPtr remotePtr (spF + 0x110#64) 1#8 ∗ SignalProtocolErrorAnyOwn m.Block (spF + 0x580#64) .full ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x5b0#64) 0x400 ∗
        ptsToUninit (spF + 0x9b0#64) 24 ∗ ptsToUninit (spF + 0x9c8#64) 0x1b8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d2 := hpl.no_veneers encryptAtom.id 0xe98; have _ := hcode; have _ := hven_d2; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (relocHead_speAny m.Block (spF + 0x580#64) (sretPtr + 8#64) hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x580#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptPollSlots, spF]; sym_steps to 0xe38; sym_branch hpend2
  · sym_steps to 0xe7c; sym_bind_regs rPreD2
    refine reaches_opt_drop_e7c (rb := rPreD2) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD2]; exact hspF_al) rfl
      (by rw [show rPreD2.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterDrop2 hcsD2 => ?_
    rw [show rPreD2.sp = rb0.sp - 3040#64 from rfl]
    refine reaches_forget_boxed32Ptr3 futPtr2 sessPtr remotePtr ((rb0.sp - 3040#64) + 0x110#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut2_ne => ?_
    have _ := hfut2_ne
    have hd2_sp := hcsD2.sp_eq; have hd2_19 := hcsD2.x19_eq; have hd2_20 := hcsD2.x20_eq; have hd2_21 := hcsD2.x21_eq
    have hd2_22 := hcsD2.x22_eq; have hd2_23 := hcsD2.x23_eq; have hd2_26 := hcsD2.x26_eq; have hd2_27 := hcsD2.x27_eq; have hd2_28 := hcsD2.x28_eq
    have hrD2 : rAfterDrop2 = ({ rAfterDrop2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := futPtr2, x21 := word64OfBytesLE bs40 0, x22 := pl.atomAddr storeSessionFutVtAtom.id, x23 := word64OfBytesLE (bs40.drop 8) 0, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := wSpe, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
      cases rAfterDrop2; dsimp only [rPreD2] at hd2_sp hd2_19 hd2_20 hd2_21 hd2_22 hd2_23 hd2_26 hd2_27 hd2_28 ⊢; rw [hd2_sp, hd2_19, hd2_20, hd2_21, hd2_22, hd2_23, hd2_26, hd2_27, hd2_28]
    rw [hrD2]; sym_steps to 0xe98
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr2 32 pa2 sa2 hpl hs.runtimeCtx hm)
    have hcsF2 := ‹CalleeSavedPreserved _ _›
    have h9c8_split : ptsToUninit ((rb0.sp - 3040#64) + 0x9c8#64) 0x1b8 = (ptsToUninit ((rb0.sp - 3040#64) + 0x9c8#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9d0#64) 16 ∗
        ptsToUninit ((rb0.sp - 3040#64) + 0x9e0#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9e8#64) 192 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0xaa8#64) 0xd8) := by
      rw [ptsToUninit_add (m := 8) (n := 0x1b0) (by decide), show ((rb0.sp - 3040#64) + 0x9c8#64) + 8#64 = (rb0.sp - 3040#64) + 0x9d0#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), show ((rb0.sp - 3040#64) + 0x9d0#64) + 16#64 = (rb0.sp - 3040#64) + 0x9e0#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9e0#64) (m := 8) (n := 0x198) (by decide), show ((rb0.sp - 3040#64) + 0x9e0#64) + 8#64 = (rb0.sp - 3040#64) + 0x9e8#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 3040#64) + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), show ((rb0.sp - 3040#64) + 0x9e8#64) + 192#64 = (rb0.sp - 3040#64) + 0xaa8#64 by bv_omega]
    refine reaches_apply_sub (Entails.of_eq h9c8_split) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0xea0; sym_branch herr2
    · sym_steps to 0xd5c
      refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x9b0#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 48 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 56 0x400 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 56#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x438 24 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x438#64 = (rb0.sp - 3040#64) + 0x9b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x450 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x450#64 = (rb0.sp - 3040#64) + 0x9c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rErr2; simp only [Nat.reduceAdd]
      have hsimdE := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsD2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, OptOtrSlotOwn, ptsToU128, ptsToU64, ptsToU8]; sep_cancel)
        (encrypt_drop_cm_cleanup_err (m := m) (rb := rErr2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr2) (futVt := pl.atomAddr storeSessionFutVtAtom.id) (wakerVt := wakerVt)
          (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := sdAfter) (otrOpt := none) (remoteIk := remoteIk) (cm := cm) (bs40 := bs40)
          (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
          (Frame := Frame) hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rErr2]; exact hsimdE)
          (by rw [show rErr2.x27 = wSpe from rfl]; exact sepImp_mp_swap _ _) hwand)
    · exact False.elim (neg2_add2_ne_zero_iff hwSpe.1 (bne_eq_false_iff_eq.mp herr2))
  · exact False.elim (neg3_add3_ne_zero_iff hwSpe.2 (bne_eq_false_iff_eq.mp hpend2))

set_option maxHeartbeats 400000 in
private theorem encrypt_store_ok_from_e30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem pa2 sa2 : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr2 wakerVt w38 : BitVec 64}
    {sdAfter : ProtoSessionData} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xe30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdAfter ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x288#64) 200 ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF 0#8 futPtr2 (pl.atomAddr storeSessionFutVtAtom.id) wakerVt ∗
        ExtDepsStoresLayout.BoxedFuture32Ptr3Own m.Block futPtr2 sessPtr remotePtr (spF + 0x110#64) 1#8 ∗ PollReadyUnitResultOwn m.Block (spF + 0x580#64) true ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x5b0#64) 0x400 ∗
        ptsToUninit (spF + 0x9b0#64) 24 ∗ ptsToUninit (spF + 0x9c8#64) 0x1b8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d2 := hpl.no_veneers encryptAtom.id 0xe98; have _ := hcode; have _ := hven_d2; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [pollReadyUnit_true]; sym_open_inv as ⟨tail40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x580#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptPollSlots, spF]; sym_steps to 0xe7c; sym_bind_regs rPreD2
  refine reaches_opt_drop_e7c (rb := rPreD2) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD2]; exact hspF_al) rfl
    (by rw [show rPreD2.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterDrop2 hcsD2 => ?_
  rw [show rPreD2.sp = rb0.sp - 3040#64 from rfl]
  refine reaches_forget_boxed32Ptr3 futPtr2 sessPtr remotePtr ((rb0.sp - 3040#64) + 0x110#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut2_ne => ?_
  have _ := hfut2_ne
  have hd2_sp := hcsD2.sp_eq; have hd2_19 := hcsD2.x19_eq; have hd2_20 := hcsD2.x20_eq; have hd2_22 := hcsD2.x22_eq
  have hd2_26 := hcsD2.x26_eq; have hd2_27 := hcsD2.x27_eq; have hd2_28 := hcsD2.x28_eq
  have hrD2 : rAfterDrop2 = ({ rAfterDrop2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := futPtr2, x22 := pl.atomAddr storeSessionFutVtAtom.id, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := resultOkNeg2Word, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rAfterDrop2; dsimp only [rPreD2] at hd2_sp hd2_19 hd2_20 hd2_22 hd2_26 hd2_27 hd2_28 ⊢; rw [hd2_sp, hd2_19, hd2_20, hd2_22, hd2_26, hd2_27, hd2_28]
  rw [hrD2]; sym_steps to 0xe98
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr2 32 pa2 sa2 hpl hs.runtimeCtx hm)
  have hcsF2 := ‹CalleeSavedPreserved _ _›; sym_steps to 0xea4
  refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x9b0#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [IdentityKeyAt, LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt, List.Vector.toList]; sym_open_inv
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x350#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x288#64) 200 32 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x288#64) + 200#64 = (rb0.sp - 3040#64) + 0x350#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 48 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 56 0x400 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 56#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x438 24 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x438#64 = (rb0.sp - 3040#64) + 0x9b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x450 0x1b8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x450#64 = (rb0.sp - 3040#64) + 0x9c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rFin; simp only [Nat.reduceAdd]
  have hsimdF := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsD2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, ptsToU128, ptsToU64, ptsToU8, ptsToU32]; sep_cancel)
    (encrypt_ok_finish_tail (m := m) (rb := rFin) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (otrFlag := 0#8) (futPtr := futPtr2) (futVt := pl.atomAddr storeSessionFutVtAtom.id) (wakerVt := wakerVt)
      (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := sdAfter) (cm := cm) (Frame := Frame)
      hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 rfl rfl rfl rfl (by dsimp only [SimdCsEq, rFin]; exact hsimdF) hwand)

set_option maxHeartbeats 400000 in
theorem encrypt_store_session_from_e04 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 wakerVt w38 : BitVec 64}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers' chSess : DirChanges} {sdAfter : ProtoSessionData} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some sdAfter))
    (hpa1 : 2165000 + sops.sessPollPhys ≤ pa1) (hsa1 : 128 + sops.sessPollSlots ≤ sa1) (hpa_orig : paOrig ≤ pa1 - (2165000 + sops.sessPollPhys)) (hsa_orig : saOrig ≤ sa1 - (128 + sops.sessPollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some sdAfter) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some sdAfter) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xe04#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdAfter ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x288#64) 200 ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF 0#8 futPtr1 (pl.atomAddr saveIdentityFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 0x600 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_48 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  refine reaches_pers_extract (vt_slot_store_session hctx) ?_; sym_open_inv
  have h580_b : ptsToUninit (spF + 0x580#64) 0x600 =
      (ptsToUninit (spF + 0x580#64) 48 ∗ ptsToUninit (spF + 0x5b0#64) 0x400 ∗
        ptsToUninit (spF + 0x9b0#64) 24 ∗ ptsToUninit (spF + 0x9c8#64) 0x1b8) := by
    rw [ptsToUninit_add (m := 48) (n := 0x5d0) (by decide), show (spF + 0x580#64) + 48#64 = spF + 0x5b0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5b0#64) (m := 0x400) (n := 0x1d0) (by decide), show (spF + 0x5b0#64) + 0x400#64 = spF + 0x9b0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9b0#64) (m := 24) (n := 0x1b8) (by decide), show (spF + 0x9b0#64) + 24#64 = spF + 0x9c8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h580_b) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]
  sym_steps; sym_step; sym_bind_regs rCall2
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xe18#64)
    (hs.store_session_ok sessPtr remotePtr ((rb0.sp - 3040#64) + 0x110#64) pa1 sa1)
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall2.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet3 hcs3 => ?_
  rw [show rCall2.sp = rb0.sp - 3040#64 from rfl]
  dsimp only [ExtDepsStoresSpecs.storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt2⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have h3_sp := hcs3.sp_eq; have h3_19 := hcs3.x19_eq; have h3_25 := hcs3.x25_eq; have h3_26 := hcs3.x26_eq; have h3_28 := hcs3.x28_eq
  have hx1_3 : rRet3 = ({ rRet3 with sp := rb0.sp - 3040#64, x1 := pl.atomAddr storeSessionFutVtAtom.id }) := by
    cases rRet3; dsimp only [rCall2] at h3_sp hvt2 ⊢; rw [h3_sp, hvt2]
  rw [hx1_3]; sym_steps; sym_step; sym_bind_regs rPoll2
  have hs110_368 : ((rb0.sp - 3040#64) + 0x110#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  have hrec_pack :
      (RustVecVecU8Own m.Block ((rb0.sp - 3040#64) + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdAfter) ⊢
      SessionRecordRawOwn m.Block ((rb0.sp - 3040#64) + 0x110#64) .full [] (some sdAfter) := by
    dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec, SessionRecordRawOwn, OptSessionStructureOwn]
    rw [pure_eq_emp hs110_368, emp_sepConj, show ((rb0.sp - 3040#64) + 0x110#64) + 0x18#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hrec_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPoll2) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xe30#64)
    (hs.poll_store_session_ok ((rb0.sp - 3040#64) + 0x580#64) rRet3.x0
      sessPtr remotePtr ((rb0.sp - 3040#64) + 0x110#64) dqR .full chSess rName rDev [] (some sdAfter)
      (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec]
        rw [show rPoll2.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_48, hrName_le, hch_sess, hser_bnd, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet4 hcs4 => ?_
  rw [show rPoll2.sp = rb0.sp - 3040#64 from rfl]
  dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec, SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show ((rb0.sp - 3040#64) + 0x110#64) + 0x18#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, _⟩
  have h4_sp := hcs4.sp_eq; have h4_19 := hcs4.x19_eq; have h4_25 := hcs4.x25_eq; have h4_26 := hcs4.x26_eq; have h4_28 := hcs4.x28_eq
  dsimp only [rPoll2, rCall2] at h3_19 h3_25 h3_26 h3_28 h4_sp h4_19 h4_25 h4_26 h4_28
  have hr4 : rRet4 = ({ rRet4 with sp := rb0.sp - 3040#64, x19 := sretPtr, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rRet4; dsimp only at h4_sp h4_19 h4_25 h4_26 h4_28 ⊢; rw [h4_sp, h4_19, h3_19, h4_25, h3_25, h4_26, h3_26, h4_28, h3_28]
  rw [hr4]
  have hsimd_chain : SimdCsEq rb0 rRet4 :=
    simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcs3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hsess : sops.sessEnc [] (some sdAfter) with
  | some serBs =>
    dsimp only
    exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU8, ptsToU32]; sep_cancel)
      (encrypt_store_ok_from_e30 (m := m) (rb := { rRet4 with sp := rb0.sp - 3040#64, x19 := sretPtr, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
        (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr2 := rRet3.x0) (wakerVt := wakerVt) (w38 := w38) (sdAfter := sdAfter) (remoteIk := remoteIk) (cm := cm)
        (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq]; exact hsimd_chain)
        (Entails.trans (by sep_perm) (hwandOk pa2 sa2 serBs hsess (by omega) (by omega))))
  | none =>
    dsimp only; rw [pollReadyUnit_false]
    exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU8, ptsToU32]; sep_cancel)
      (encrypt_store_err_from_e30 (m := m) (rb := { rRet4 with sp := rb0.sp - 3040#64, x19 := sretPtr, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
        (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr2 := rRet3.x0) (wakerVt := wakerVt) (w38 := w38) (sdAfter := sdAfter) (remoteIk := remoteIk) (cm := cm)
        (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq]; exact hsimd_chain)
        (Entails.trans (by sep_perm) (hwandErr pa2 sa2 chSess hsess (by omega) (by omega))))

end LibsignalBinary.Proofs.Cli.RatchetEncrypt4
