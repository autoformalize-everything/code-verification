/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::from_pb` (`StatesFromPbUnchunkedCt`)

Defines `ct1SentFromPbSpec` and proves `0-sorry` `ct1_sent_from_pb_atom_ok`
(`Ct1Sent::from_pb`, `108` insns, `0x80` B) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ProtoAuthenticator V1State
  HEADER_SIZE ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  OptAuthMaxOk auth_keys_le_max_of_phys
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 pack_stateDecode_err
  ofNat64_ne_nicheMinus1 add_ofNat_bound unchunkedCt1SentPB_eq_ct1SentEkRecvPB
  DropVecSlot dqHalf pack_byteVec_hdr pack_dropVecSlot_raw
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  CsAboveX22 regs_with_sp_x19 regs_with_sp_x19_x0 sp_sub_align16
  csAboveX22_step csAboveX22_after_call csAboveX22_after_two_calls jump_join
  cbz_zero_of_lt cbz_ne_zero cmp_bne_ne cmp_bne_eq_of_lt cmn_minus1_beq_iff
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  open_dropVecSlot_in open_byteVec_in materialize_err_in
  open_optProtoAuth_none_in open_protoAuth_in open_auth_in open_authCall_post_in
  open_protoAuth_dropSlots_in prepare_auth_half_split rejoin_auth_half_reclaim
  forget_optProtoAuth_none forget_u64 forget_merge_u64_in
  split_ptsTo256 split_ptsTo128 split_ptsTo64_pair pack_auth_hdrs finish_budget_post
)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. `Ct1Sent::from_pb` `AbiSpec` & Cost Helpers -/

@[expose] def ct1SentFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authPhysNeed a

@[expose] def ct1SentFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authSlotsNeed a

@[expose] def ct1SentFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0xb0 + max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN

/-- Internal Rust ABI contract for `Ct1Sent::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def ct1SentFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x80 ∗
    UnchunkedCt1SentPBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      Ct1SentResultOwn (F := F) block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x80 ∗
      heap physAfter slotsAfter

#derive_abi_frames ct1SentFromPbSpec

private theorem pack_ct1Sent_err {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (bs23 tail : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (h23 : bs23.length = 23) (htail : tail.length = 96) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ⊢
      Ct1SentResultOwn (F := F) block outPtr .full (.error (.err .stateDecode)) := by
  have herr := pack_stateDecode_err (outPtr + 8#64) bs23 (add_ofNat_bound hbnd (by decide)) h23
  rw [show (outPtr + 8#64) + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl] at herr
  dsimp only [Ct1SentResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  sep_rw [herr]; sep_cancel

/-! ## 2. Factored Error-Drop & Epilogue Helpers -/

private abbrev ct1SubSN {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN

private abbrev ct1SavedFrame (rb : MachineRegs) (subSN : Nat) : SepProp :=
  StackBelow (rb.sp - 0xb0#64) subSN ∗
  ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
  ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private abbrev ct1PostGoal {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb : MachineRegs) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (physAvail slotsAvail : Nat) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (0xb0 + ct1SubSN deps) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - ct1SentFromPbPhysNeed deps pb ≤ physAfter ∧
          slotsAvail - ct1SentFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap physAfter slotsAfter)

section Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (rb : MachineRegs) (outPtr pbPtr : BitVec 64)
  (pb : V1State.Unchunked.Ct1Sent) (physAvail slotsAvail : Nat)
  (hpl : SpqrStatesFromPbPlacement pl)
  (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
  (hsp : rb.sp.toNat % 16 = 0) (hspB0 : 0xb0 ≤ rb.sp.toNat)

include hpl hcode hsp hspB0

private theorem ct1Sent_tail_128 (rb_128 : MachineRegs)
    (herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs_128 : CsAboveX22 rb rb_128) (hsp_128 : rb_128.sp = rb.sp - 0xb0#64) (hx19_128 : rb_128.x19 = pbPtr) :
    Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb_128 ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
        ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail)
      (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) := by
  have hsn_dealloc : deps.deallocSN ≤ ct1SubSN deps := by dsimp [ct1SubSN]; omega
  have hsp_al := sp_sub_align16 hsp hspB0 (by decide)
  dsimp only [ct1SavedFrame]
  refine open_dropVecSlot_in m pbPtr (by sep_frame; exact Entails.rfl) fun capH bufH lenH hh24 hh63 _ _ => ?_
  refine open_dropVecSlot_in m (pbPtr + 0x18#64) (by sep_frame; exact Entails.rfl) fun capE bufE lenE he24 he63 _ _ => ?_
  refine open_dropVecSlot_in m (pbPtr + 0x30#64) (by sep_frame; exact Entails.rfl) fun capC bufC lenC hc24 hc63 _ _ => ?_
  have he20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have he28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hc38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hc40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [he20, he28, hc38, hc40]
  suffices h13c : ∀ rb_13c : MachineRegs,
      CsAboveX22 rb rb_13c → rb_13c.sp = rb.sp - 0xb0#64 → rb_13c.x19 = pbPtr →
      Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x13c#64)
        (ctx ∗ regsOwn rb_13c ∗ ct1SavedFrame rb (ct1SubSN deps) ∗ ptsToUninit pbPtr 0x18 ∗
          Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗
          ptsToU64 (pbPtr + 0x20#64) .full bufE ∗ ptsToU64 (pbPtr + 0x28#64) .full lenE ∗
          (if capE = 0 then emp else ptsToUninit bufE capE ∗ m.Block bufE capE) ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗
          ptsToU64 (pbPtr + 0x38#64) .full bufC ∗ ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
          (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
          ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail)
        (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) by
    conv in regsOwn _ => rw [regs_with_sp_x19 hsp_128 hx19_128]
    sym_steps to 0x12c; sym_branch hcbzH
    · have hh0 := cbz_zero_of_lt hh63 hcbzH; subst hh0; simp only [↓reduceIte, emp_sepConj]
      refine reaches_bupd_in (forget_vec_hdr24 pbPtr 0#64 bufH lenH hh24) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h13c _ (csAboveX22_step hcs_128 _) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
    · have hh0 := cbz_ne_zero hcbzH; simp only [hh0, ↓reduceIte]
      have _hven138 := hpl.ven_ct1_sent 0x138 (by decide)
      sym_steps to 0x138; sym_call (dealloc_no_refund_ok deps bufH capH physAvail slotsAvail)
      refine reaches_bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capH) bufH lenH hh24) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h13c _ (csAboveX22_after_call hcs_128 ‹_›) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
  intro rb_13c hcs_13c hsp_13c hx19_13c; dsimp only [ct1SavedFrame]
  suffices h150 : ∀ rb_150 : MachineRegs,
      CsAboveX22 rb rb_150 → rb_150.sp = rb.sp - 0xb0#64 → rb_150.x19 = pbPtr →
      Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x150#64)
        (ctx ∗ regsOwn rb_150 ∗ ct1SavedFrame rb (ct1SubSN deps) ∗ ptsToUninit pbPtr 0x30 ∗
          Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗
          ptsToU64 (pbPtr + 0x38#64) .full bufC ∗ ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
          (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
          ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail)
        (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) by
    conv in regsOwn _ => rw [regs_with_sp_x19 hsp_13c hx19_13c]
    sym_steps to 0x140; sym_branch hcbzE
    · have he0 := cbz_zero_of_lt he63 hcbzE; subst he0; simp only [↓reduceIte, emp_sepConj]; rw [← he20, ← he28]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) 0#64 bufE lenE he24) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h150 _ (csAboveX22_step hcs_13c _) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
    · have he0 := cbz_ne_zero hcbzE; simp only [he0, ↓reduceIte]
      have _hven14c := hpl.ven_ct1_sent 0x14c (by decide)
      sym_steps to 0x14c; sym_call (dealloc_no_refund_ok deps bufE capE physAvail slotsAvail); rw [← he20, ← he28]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capE) bufE lenE he24) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h150 _ (csAboveX22_after_call hcs_13c ‹_›) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
  intro rb_150 hcs_150 hsp_150 hx19_150
  unfold CsAboveX22 at hcs_150; dsimp only [ct1SavedFrame]
  conv in regsOwn _ => rw [regs_with_sp_x19 hsp_150 hx19_150]
  sym_steps to 0x154; sym_branch hcbzC
  · have hc0 := cbz_zero_of_lt hc63 hcbzC; subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x184; rw [← hc38, ← hc40]
    refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) 0#64 bufC lenC hc24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x48 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free; unfold ct1PostGoal; rw [herr_eq]; sym_ret
    exact Entails.trans (finish_budget_post (pa := physAvail) (sa := slotsAvail) (by omega) (by omega) (by sep_perm)) (AtomSep.bupd_intro _)
  · have hc0 := cbz_ne_zero hcbzC; simp only [hc0, ↓reduceIte]
    have _hven170 := hpl.ven_ct1_sent 0x170 (by decide)
    sym_steps to 0x170; rw [← hc38, ← hc40]
    refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capC) bufC lenC hc24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x48 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free; unfold ct1PostGoal; rw [herr_eq, Nat.add_comm 0xb0]
    sym_call (dealloc_no_refund_ok deps bufC capC physAvail slotsAvail); sep_cancel
    exact finish_budget_post (pa := physAvail) (sa := slotsAvail) (by omega) (by omega) (by sep_perm)

private theorem ct1Sent_err_ec (rb_ec : MachineRegs)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64)
    (herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs_ec : CsAboveX22 rb rb_ec) (hsp_ec : rb_ec.sp = rb.sp - 0xb0#64)
    (hx19_ec : rb_ec.x19 = pbPtr) (hx0_ec : rb_ec.x0 = outPtr) :
    Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb_ec ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
        ptsToUninit outPtr 0x80 ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
        OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
        ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail)
      (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) := by
  have hsn_dealloc : deps.deallocSN ≤ ct1SubSN deps := by dsimp [ct1SubSN]; omega
  have hsp_al := sp_sub_align16 hsp hspB0 (by decide)
  dsimp only [ct1SavedFrame]
  refine materialize_err_in outPtr 0x80 96 (by decide) rfl (by sep_frame; exact Entails.rfl) fun bs23 tail h23 htail => ?_
  conv in regsOwn _ => rw [regs_with_sp_x19_x0 hsp_ec hx19_ec hx0_ec]
  cases hauth : pb.auth with
  | none =>
    refine open_optProtoAuth_none_in m.Block (pbPtr + 0x48#64) (by sep_frame; exact Entails.rfl) fun authTail ha48 hatail => ?_
    sym_steps to 0x128
    refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_optProtoAuth_none (pbPtr + 0x48#64) authTail ha48 hatail) (by sep_frame; exact Entails.rfl) ?_
    rw [← show (pbPtr + 0x48#64) + 0x30#64 = pbPtr + 0x78#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (ct1Sent_tail_128 m deps rb outPtr pbPtr pb physAvail slotsAvail hpl hcode hsp hspB0 _
      herr_eq (csAboveX22_step hcs_ec _) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine open_protoAuth_dropSlots_in m (pbPtr + 0x48#64) a (by sep_frame; exact Entails.rfl)
      fun capRk bufRk lenRk capMk bufMk lenMk hr24 hr63 _hrne hm24 hm63 _hmne => ?_
    have h50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have h58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    have h60 : (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
    have h68 : (pbPtr + 0x48#64) + 32#64 = pbPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
    have h70 : (pbPtr + 0x48#64) + 40#64 = pbPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    rw [h50, h58, h60, h68, h70]; sym_steps to 0x100; sym_branch hcmn
    · exfalso; exact ofNat64_ne_nicheMinus1 hr63 ((cmn_minus1_beq_iff _).mp hcmn)
    · suffices h114 : ∀ rb_114 : MachineRegs,
          CsAboveX22 rb rb_114 → rb_114.sp = rb.sp - 0xb0#64 → rb_114.x19 = pbPtr →
          Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x114#64)
            (ctx ∗ regsOwn rb_114 ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
              Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
              ptsToUninit (pbPtr + 0x48#64) 0x18 ∗
              ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗
              ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗ ptsToU64 (pbPtr + 0x70#64) .full lenMk ∗
              (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
              DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
              ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail)
            (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) by
        sym_branch hcbzR
        · have hr0 := cbz_zero_of_lt hr63 hcbzR; subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← h50, ← h58]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) 0#64 bufRk lenRk hr24) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (h114 _ (csAboveX22_step hcs_ec _) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
        · have hr0 := cbz_ne_zero hcbzR; simp only [hr0, ↓reduceIte]
          have _hven110 := hpl.ven_ct1_sent 0x110 (by decide)
          sym_steps to 0x110; sym_call (dealloc_no_refund_ok deps bufRk capRk physAvail slotsAvail); rw [← h50, ← h58]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) (BitVec.ofNat 64 capRk) bufRk lenRk hr24) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (h114 _ (csAboveX22_after_call hcs_ec ‹_›) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
      intro rb_114 hcs_114 hsp_114 hx19_114; dsimp only [ct1SavedFrame]
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_114 hx19_114]
      have hmk_done : ∀ (wCap : BitVec 64) (rb_e : MachineRegs),
          CsAboveX22 rb rb_e → rb_e.sp = rb.sp - 0xb0#64 → rb_e.x19 = pbPtr →
          Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x128#64)
            (ctx ∗ regsOwn rb_e ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
              Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
              ptsToUninit (pbPtr + 0x48#64) 0x18 ∗
              ptsToU64 (pbPtr + 0x60#64) .full wCap ∗ ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗
              ptsToU64 (pbPtr + 0x70#64) .full lenMk ∗
              DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
              ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail)
            (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) := fun wCap rb_e hcs_e hsp_e hx19_e => by
        rw [show pbPtr + 0x60#64 = (pbPtr + 0x48#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
          show pbPtr + 0x68#64 = ((pbPtr + 0x48#64) + 24#64) + 8#64 by simp only [BitVec.add_assoc]; rfl,
          show pbPtr + 0x70#64 = ((pbPtr + 0x48#64) + 24#64) + 16#64 by simp only [BitVec.add_assoc]; rfl]
        refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) wCap bufMk lenMk hm24) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        rw [← show (pbPtr + 0x48#64) + 0x30#64 = pbPtr + 0x78#64 by rw [BitVec.add_assoc]; rfl]
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (ct1Sent_tail_128 m deps rb outPtr pbPtr pb physAvail slotsAvail hpl hcode hsp hspB0 rb_e
          herr_eq hcs_e hsp_e hx19_e) (by sep_perm)
      sym_steps to 0x118; sym_branch hcbzM
      · have hm0 := cbz_zero_of_lt hm63 hcbzM; subst hm0; simp only [↓reduceIte, emp_sepConj]
        exact jump_join (hmk_done 0#64 _ (csAboveX22_step hcs_114 _) rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
      · have hm0 := cbz_ne_zero hcbzM; simp only [hm0, ↓reduceIte]
        have _hven124 := hpl.ven_ct1_sent 0x124 (by decide)
        sym_steps to 0x124; sym_call (dealloc_no_refund_ok deps bufMk capMk physAvail slotsAvail)
        exact jump_join (hmk_done (BitVec.ofNat 64 capMk) _ (csAboveX22_after_call hcs_114 ‹_›) rfl rfl)
          (by dsimp only [ct1SavedFrame]; sep_perm)

private theorem ct1Sent_auth_some (rb_br : MachineRegs) (bufH bufE bufC : BitVec 64)
    (capH capE capC : Nat) (a : ProtoAuthenticator)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hh24 : pbPtr.toNat + 24 ≤ 2 ^ 64) (hh_le : pb.hdr.length ≤ capH) (hh_cap63 : capH < 2 ^ 63)
    (hh_ne : bufH ≠ 0#64) (hh_bnd : bufH.toNat + capH ≤ 2 ^ 64)
    (he24 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64) (he_le : pb.es.length ≤ capE) (he_cap63 : capE < 2 ^ 63)
    (he_ne : bufE ≠ 0#64) (he_bnd : bufE.toNat + capE ≤ 2 ^ 64)
    (hc24 : (pbPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hc_le : pb.ct1.length ≤ capC) (hc_cap63 : capC < 2 ^ 63)
    (hc_ne : bufC ≠ 0#64) (hc_bnd : bufC.toNat + capC ≤ 2 ^ 64)
    (hauth : pb.auth = some a)
    (hok_eq : Ct1Sent.from_pb (spqrAuthApi F) pb =
      .ok { epoch := pb.epoch, auth := Authenticator.fromPb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1 })
    (hpa : deps.authPhysNeed a ≤ physAvail) (hsa : deps.authSlotsNeed a ≤ slotsAvail)
    (hr_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hm_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hcs_br : CsAboveX22 rb rb_br) (hsp_br : rb_br.sp = rb.sp - 0xb0#64)
    (hx19_br : rb_br.x19 = pbPtr) (hx0_br : rb_br.x0 = outPtr) :
    Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x3c#64)
      (ctx ∗ regsOwn rb_br ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
        ptsToUninit outPtr 0x80 ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
        (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
          ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
        (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
          ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
        ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
          ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
        ProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full a ∗
        ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail)
      (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) := by
  have hsn_auth : deps.authStackNeed ≤ ct1SubSN deps := by dsimp [ct1SubSN]; omega
  have hsn_dealloc : deps.deallocSN ≤ ct1SubSN deps := by dsimp [ct1SubSN]; omega
  have hsp_al := sp_sub_align16 hsp hspB0 (by decide)
  dsimp only [ct1SavedFrame]
  refine open_protoAuth_in m.Block (pbPtr + 0x48#64) a (by sep_frame; exact Entails.rfl) fun ha48 => ?_
  refine open_byteVec_in m (pbPtr + 0x48#64) a.rootKey (by sep_frame; exact Entails.rfl) fun capRk bufRk hr24 hr_le hrcap63 hrne hrbnd => ?_
  refine open_byteVec_in m ((pbPtr + 0x48#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl) fun capMk bufMk hm24 hm_le hmcap63 hmne hmbnd => ?_
  conv in regsOwn _ => rw [regs_with_sp_x19_x0 hsp_br hx19_br hx0_br]
  sym_steps to 0x48; sym_branch hcmn
  · exfalso; exact ofNat64_ne_nicheMinus1 hrcap63 ((cmn_minus1_beq_iff _).mp hcmn)
  · have _hven58 := hpl.ven_ct1_sent 0x58 (by decide)
    have hsp8_bnd : ((rb.sp - 0xb0#64) + 8#64).toNat + 0x30 ≤ 2 ^ 64 := by bv_omega
    rw [ptsToUninit_add (addr := rb.sp - 0xb0#64) (m := 8) (n := 0x78) (by decide),
      ptsToUninit_add (addr := (rb.sp - 0xb0#64) + 8#64) (m := 0x30) (n := 0x48) (by decide)]
    sym_steps to 0x58
    refine reaches_rw_in (prepare_auth_half_split m (pbPtr + 0x48#64) a capRk bufRk capMk bufMk ha48
      hr24 hr_le hrcap63 hrne hrbnd hm24 hm_le hmcap63 hmne hmbnd) (by sep_frame; exact Entails.rfl) ?_
    have hpure_auth : ((rb.sp - 0xb0#64) + 8#64).toNat + 0x30 ≤ 2 ^ 64 ∧ (pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧
        deps.authPhysNeed a ≤ physAvail ∧ deps.authSlotsNeed a ≤ slotsAvail := ⟨hsp8_bnd, ha48, hpa, hsa⟩
    sym_call (deps.auth_from_pb_ok ((rb.sp - 0xb0#64) + 8#64) (pbPtr + 0x48#64) dqHalf a physAvail slotsAvail hr_max hm_max)
    have hcs_call := ‹CalleeSavedPreserved _ _›
    refine open_authCall_post_in m ((rb.sp - 0xb0#64) + 8#64) (pbPtr + 0x48#64) dqHalf a physAvail slotsAvail
      (deps.authPhysNeed a) (deps.authSlotsNeed a) (by sep_frame; exact Entails.rfl) fun pa1 sa1 hpa1 hsa1 => ?_
    refine open_auth_in m.Block ((rb.sp - 0xb0#64) + 8#64) (Authenticator.fromPb a) (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine open_byteVec_in m ((rb.sp - 0xb0#64) + 8#64) (Authenticator.fromPb a).rootKey (by sep_frame; exact Entails.rfl)
      fun capOrk bufOrk hork24 hork_le hork63 hork_ne hork_bnd => ?_
    refine open_byteVec_in m (((rb.sp - 0xb0#64) + 8#64) + 24#64) (Authenticator.fromPb a).macKey (by sep_frame; exact Entails.rfl)
      fun capOmk bufOmk homk24 homk_le homk63 homk_ne homk_bnd => ?_
    refine reaches_bupd_in (rejoin_auth_half_reclaim m (pbPtr + 0x48#64) a capRk bufRk capMk bufMk
      hr_le hrcap63 hrbnd hm_le hmcap63 hmbnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (pbPtr + 0x78#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
    have hsp10 : ((rb.sp - 0xb0#64) + 8#64) + 8#64 = (rb.sp - 0xb0#64) + 0x10#64 := by rw [BitVec.add_assoc]; rfl
    have hsp18 : ((rb.sp - 0xb0#64) + 8#64) + 16#64 = (rb.sp - 0xb0#64) + 0x18#64 := by rw [BitVec.add_assoc]; rfl
    have hsp20 : ((rb.sp - 0xb0#64) + 8#64) + 24#64 = (rb.sp - 0xb0#64) + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hsp28 : ((rb.sp - 0xb0#64) + 0x20#64) + 8#64 = (rb.sp - 0xb0#64) + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hsp30 : ((rb.sp - 0xb0#64) + 0x20#64) + 16#64 = (rb.sp - 0xb0#64) + 0x30#64 := by rw [BitVec.add_assoc]; rfl
    have hsp38 : ((rb.sp - 0xb0#64) + 8#64) + 0x30#64 = (rb.sp - 0xb0#64) + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have hpb50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have hpb58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    have hpb60 : (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
    have hpb68 : (pbPtr + 0x60#64) + 8#64 = pbPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
    have hpb70 : (pbPtr + 0x60#64) + 16#64 = pbPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    rw [hsp20, hsp10, hsp18, hsp28, hsp30, hsp38, hpb60, hpb50, hpb58, hpb68, hpb70]
    sym_steps to 0x94; simp only [split_ptsTo256, split_ptsTo128, BitVec.add_assoc]
    sym_steps to 0xb4; simp only [split_ptsTo256, split_ptsTo128, split_ptsTo64_pair, BitVec.add_assoc]
    refine reaches_rw_in (pack_auth_hdrs m outPtr (Authenticator.fromPb a) capOrk bufOrk capOmk bufOmk
      (by omega) hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (by
        simpa only [BitVec.add_assoc] using
          pack_byteVec_hdr m (outPtr + 0x30#64) pb.hdr capH bufH
            (add_ofNat_bound hout_bnd (by decide)) hh_le hh_cap63 hh_ne hh_bnd)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (by
        simpa only [BitVec.add_assoc] using
          pack_byteVec_hdr m (outPtr + 0x48#64) pb.es capE bufE
            (add_ofNat_bound hout_bnd (by decide)) he_le he_cap63 he_ne he_bnd)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (by
        simpa only [BitVec.add_assoc] using
          pack_byteVec_hdr m (outPtr + 0x60#64) pb.ct1 capC bufC
            (add_ofNat_bound hout_bnd (by decide)) hc_le hc_cap63 hc_ne hc_bnd)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in
      (show (AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
          SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full pb.hdr ∗
          SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full pb.es ∗
          SpqrByteVecOwn m.Block (outPtr + 0x60#64) .full pb.ct1 ∗
          ptsToU64 (outPtr + 0x78#64) .full pb.epoch) ⊢
        Ct1SentResultOwn (F := F) m.Block outPtr .full
          (Ct1Sent.from_pb (spqrAuthApi F) pb) by
        rw [hok_eq]; exact pure_sepConj_intro_left hout_bnd Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    rw [← hsp10, ← hsp18, ← hsp28, ← hsp30, ← hsp20]
    refine reaches_bupd_in (forget_vec_hdr24 ((rb.sp - 0xb0#64) + 8#64) (BitVec.ofNat 64 capOrk) bufOrk _ hork24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_vec_hdr24 (((rb.sp - 0xb0#64) + 8#64) + 24#64) (BitVec.ofNat 64 capOmk) bufOmk _ homk24) (by sep_frame; exact Entails.rfl) ?_
    rw [hsp20]
    refine reaches_merge_uninit_in (rb.sp - 0xb0#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb.sp - 0xb0#64) 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 56 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 64 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 72 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 80 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 88 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 96 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 104 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 112 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine forget_merge_u64_in (rb.sp - 0xb0#64) 120 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hpb20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hpb28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hpb38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have hpb40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    rw [← hpb20, ← hpb28, ← hpb38, ← hpb40]
    refine reaches_bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capH) bufH _ hh24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capE) bufE _ he24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capC) bufC _ hc24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    suffices hc8 : ∀ rb_c8 : MachineRegs,
        CsAboveX22 rb rb_c8 → rb_c8.sp = rb.sp - 0xb0#64 → rb_c8.x19 = pbPtr →
        Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xc8#64)
          (ctx ∗ regsOwn rb_c8 ∗ StackBelow (rb.sp - 0xb0#64) (ct1SubSN deps) ∗
            ptsToUninit pbPtr 0x60 ∗ ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
            ptsToU64 ((rb.sp - 0xb0#64) + 0x80#64) .full rb.x29 ∗ ptsToU64 ((rb.sp - 0xb0#64) + 0x88#64) .full rb.x30 ∗
            ptsToU64 ((rb.sp - 0xb0#64) + 0x90#64) .full rb.x22 ∗ ptsToU64 ((rb.sp - 0xb0#64) + 0x98#64) .full rb.x21 ∗
            ptsToU64 ((rb.sp - 0xb0#64) + 0xa0#64) .full rb.x20 ∗ ptsToU64 ((rb.sp - 0xb0#64) + 0xa8#64) .full rb.x19 ∗
            Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
            ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗
            ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗ ptsToU64 (pbPtr + 0x70#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
            (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
            ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap pa1 sa1)
          (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) by
      sym_branch hcbzRk
      · have hr0 := cbz_zero_of_lt hrcap63 hcbzRk; subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← hpb50, ← hpb58]
        refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) 0#64 bufRk _ hr24) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (hc8 _ (csAboveX22_after_call hcs_br hcs_call) rfl rfl) (by sep_perm)
      · have hr0 := cbz_ne_zero hcbzRk; simp only [hr0, ↓reduceIte]
        have _hvenc4 := hpl.ven_ct1_sent 0xc4 (by decide)
        sym_steps to 0xc4; sym_call (dealloc_no_refund_ok deps bufRk capRk pa1 sa1); rw [← hpb50, ← hpb58]
        refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) (BitVec.ofNat 64 capRk) bufRk _ hr24) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (hc8 _ (csAboveX22_after_two_calls (csAboveX22_step hcs_br _) hcs_call ‹_›) rfl rfl) (by sep_perm)
    intro rb_c8 hcs_c8 hsp_c8 hx19_c8
    unfold CsAboveX22 at hcs_c8
    conv in regsOwn _ => rw [regs_with_sp_x19 hsp_c8 hx19_c8]
    sym_steps to 0xcc; sym_branch hcbzMk
    · have hm0 := cbz_zero_of_lt hmcap63 hcbzMk; subst hm0; simp only [↓reduceIte, emp_sepConj]
      sym_steps to 0x184; rw [← hpb68, ← hpb70, ← hpb60]
      refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) 0#64 bufMk _ hm24) (by sep_frame; exact Entails.rfl) ?_
      rw [hpb60]
      refine reaches_merge_uninit_in pbPtr 0x60 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; unfold ct1PostGoal; sym_ret
      exact Entails.trans (finish_budget_post (pa := pa1) (sa := sa1)
        (by simp only [ct1SentFromPbPhysNeed, hauth]; omega)
        (by simp only [ct1SentFromPbSlotsNeed, hauth]; omega) (by sep_perm)) (AtomSep.bupd_intro _)
    · have hm0 := cbz_ne_zero hcbzMk; simp only [hm0, ↓reduceIte]
      have _hvene8 := hpl.ven_ct1_sent 0xe8 (by decide)
      sym_steps to 0xe8; rw [← hpb68, ← hpb70, ← hpb60]
      refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) (BitVec.ofNat 64 capMk) bufMk _ hm24) (by sep_frame; exact Entails.rfl) ?_
      rw [hpb60]
      refine reaches_merge_uninit_in pbPtr 0x60 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; unfold ct1PostGoal; dsimp only [ct1SubSN]; rw [Nat.add_comm 0xb0]
      sym_call (dealloc_no_refund_ok deps bufMk capMk pa1 sa1); sep_cancel
      exact finish_budget_post (pa := pa1) (sa := sa1)
        (by simp only [ct1SentFromPbPhysNeed, hauth]; omega)
        (by simp only [ct1SentFromPbSlotsNeed, hauth]; omega) (by sep_perm)

end Helpers

/-! ## 3. Main Theorem: `ct1_sent_from_pb_atom_ok` -/

theorem ct1_sent_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hmax : OptAuthMaxOk pb.auth ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_ge : ct1SentFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_ge : ct1SentFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstack_ge : ct1SentFromPbStackNeed deps ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx
      (ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
      physAvail slotsAvail (ct1SentFromPbPhysNeed deps pb)
      (ct1SentFromPbSlotsNeed deps pb) (ct1SentFromPbStackNeed deps))
    hstack_ge
    (fun _ => by
      dsimp only [ct1SentFromPbSpec]
      apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3, hp, hs⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [ct1SentFromPbSpec]
      refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
      exact finish_budget_post (by omega) (by omega) Entails.rfl)
    ?_
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ct1SentFromPbSpec, ct1SentFromPbStackNeed]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hout_bnd, hpb_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1; set outPtr := rb.x0; set pbPtr := rb.x1
  have hsn_drop : deps.dropPbCt1EkSN ≤ ct1SubSN deps := by dsimp [ct1SubSN]; omega
  sym_open_inv [UnchunkedCt1SentPBOwn]
  refine open_byteVec_in m pbPtr pb.hdr (by sep_frame; exact Entails.rfl) fun capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd => ?_
  refine open_byteVec_in m (pbPtr + 0x18#64) pb.es (by sep_frame; exact Entails.rfl) fun capE bufE he24 he_le he_cap63 he_ne he_bnd => ?_
  refine open_byteVec_in m (pbPtr + 0x30#64) pb.ct1 (by sep_frame; exact Entails.rfl) fun capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd => ?_
  have he20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have he28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hc38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hc40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [he20, he28, hc38, hc40]; sym_stack_alloc 0xb0
  have hspB0 : 0xb0 ≤ rb.sp.toNat := by assumption
  have hsp_al := sp_sub_align16 hsp hspB0 (by decide)
  have to_err_ec : ∀ (rb_br : MachineRegs),
      Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) →
      CsAboveX22 rb rb_br → rb_br.sp = rb.sp - 0xb0#64 → rb_br.x19 = pbPtr → rb_br.x0 = outPtr →
      Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xec#64)
        (ctx ∗ regsOwn rb_br ∗ ct1SavedFrame rb (ct1SubSN deps) ∗
          ptsToUninit outPtr 0x80 ∗
          ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
          (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
            ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
          (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
            ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
          ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
          (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
            ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
          OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
          ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail)
        (ct1PostGoal m deps rb outPtr pbPtr pb physAvail slotsAvail) := fun rb_br herr hcs hsp_b hx19 hx0 => by
    rw [← he20, ← he28, ← hc38, ← hc40]
    refine reaches_bupd_in (pack_dropVecSlot_raw m pbPtr pb.hdr capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (pack_dropVecSlot_raw m (pbPtr + 0x18#64) pb.es capE bufE he24 he_le he_cap63 he_ne he_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (pack_dropVecSlot_raw m (pbPtr + 0x30#64) pb.ct1 capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (pbPtr + 0x78#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (ct1Sent_err_ec m deps rb outPtr pbPtr pb physAvail slotsAvail hpl hcode hsp hspB0 rb_br hout_bnd herr hcs hsp_b hx19 hx0) (by sep_perm)
  sym_steps to 0x20; simp only [Nat.add_sub_cancel_left, BitVec.add_assoc]; sym_branch hne_hdr
  · exact jump_join (to_err_ec _ (by unfold Ct1Sent.from_pb; simp [cmp_bne_ne (k := HEADER_SIZE) hne_hdr])
      (csAboveX22_step (rb := rb) {} _) rfl rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
  · have hhdr_eq_sz := cmp_bne_eq_of_lt (k := HEADER_SIZE) (by omega) (by decide) hne_hdr
    sym_steps to 0x2c; sym_branch hne_es
    · exact jump_join (to_err_ec _ (by unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, cmp_bne_ne (k := ENCAPSULATION_STATE_SIZE) hne_es])
        (csAboveX22_step (rb := rb) {} _) rfl rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
    · have hes_eq_sz := cmp_bne_eq_of_lt (k := ENCAPSULATION_STATE_SIZE) (by omega) (by decide) hne_es
      sym_steps to 0x38; sym_branch hne_ct1
      · exact jump_join (to_err_ec _ (by unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, hes_eq_sz, cmp_bne_ne (k := CIPHERTEXT1_SIZE) hne_ct1])
          (csAboveX22_step (rb := rb) {} _) rfl rfl rfl) (by dsimp only [ct1SavedFrame]; sep_perm)
      · have hct1_eq_sz := cmp_bne_eq_of_lt (k := CIPHERTEXT1_SIZE) (by omega) (by decide) hne_ct1
        cases hauth : pb.auth with
        | none =>
          have herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, hes_eq_sz, hct1_eq_sz, hauth]
          refine open_optProtoAuth_none_in m.Block (pbPtr + 0x48#64) (by sep_frame; exact Entails.rfl) fun authTail ha48 hatail => ?_
          refine materialize_err_in outPtr 0x80 96 (by decide) rfl (by sep_frame; exact Entails.rfl) fun bs23 tail h23 htail => ?_
          have _hven1ac := hpl.ven_ct1_sent 0x1ac (by decide)
          sym_steps to 0x1ac; rw [← he20, ← he28, ← hc38, ← hc40]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m pbPtr pb.hdr capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m (pbPtr + 0x18#64) pb.es capE bufE he24 he_le he_cap63 he_ne he_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m (pbPtr + 0x30#64) pb.ct1 capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail) ⊢
                OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth by
              rw [hauth]; dsimp only [OptProtoAuthenticatorOwn]
              exact Entails.trans (pure_sepConj_intro_left (⟨ha48, hatail⟩ : (pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧ authTail.length = 40) Entails.rfl)
                (sepExists_intro (fun tail => ⌜(pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
                  ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 0x48#64) + 8#64) .full tail) authTail))
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (SpqrByteVecOwn m.Block pbPtr .full pb.hdr ∗ SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.es ∗
                SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full pb.ct1 ∗ OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
                ptsToU64 (pbPtr + 0x78#64) .full pb.epoch) ⊢
              UnchunkedCt1SentEkReceivedPBOwn m.Block pbPtr .full { epoch := pb.epoch, auth := pb.auth, es := pb.hdr, ek := pb.es, ct1 := pb.ct1 } by
              rw [← unchunkedCt1SentPB_eq_ct1SentEkRecvPB]; exact pure_sepConj_intro_left hpb_bnd Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          sym_stack_free; dsimp only [ct1SubSN, outPtr, pbPtr]; rw [herr_eq, Nat.add_comm 0xb0]
          sym_call (deps.drop_pb_ct1_ek_ok pbPtr
            { epoch := pb.epoch, auth := pb.auth, es := pb.hdr, ek := pb.es, ct1 := pb.ct1 } physAvail slotsAvail)
          sep_cancel
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa_drop => ?_
          rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hpa_drop => ?_
          exact finish_budget_post (pa := pa_drop) (sa := slotsAvail) (by omega) (Nat.sub_le _ _) (by sep_perm)
        | some a =>
          dsimp only [ct1SentFromPbPhysNeed, ct1SentFromPbSlotsNeed] at hpa hsa
          simp only [hauth] at hpa hsa hmax
          obtain ⟨hr_max, hm_max⟩ := auth_keys_le_max_of_phys (Nat.le_trans (deps.auth_phys_ge a) hpa) hmax
          exact jump_join (ct1Sent_auth_some m deps rb outPtr pbPtr pb physAvail slotsAvail hpl hcode hsp hspB0 _
            bufH bufE bufC capH capE capC a hout_bnd hh24 hh_le hh_cap63 hh_ne hh_bnd
            he24 he_le he_cap63 he_ne he_bnd hc24 hc_le hc_cap63 hc_ne hc_bnd hauth
            (by unfold Ct1Sent.from_pb spqrAuthApi; simp [hhdr_eq_sz, hes_eq_sz, hct1_eq_sz, hauth])
            hpa hsa hr_max hm_max (csAboveX22_step (rb := rb) {} _) rfl rfl rfl)
            (by dsimp only [ct1SavedFrame, OptProtoAuthenticatorOwn]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
