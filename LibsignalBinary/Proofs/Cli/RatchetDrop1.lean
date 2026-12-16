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
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement

/-!
# Ratchet Uninit/Dealloc Helpers, `closure#0`, & `Option::map<KyberPayload>` (`Cli.RatchetDrop1`)

Proves shared uninit/dealloc helpers alongside `0-sorry` `AbiCallOk` contracts for
`try_decrypt_from_record<Coins>::{closure#0}` (`closure0Atom`) and
`Option::map<KyberPayload>` (`optMapKyberAtom`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDrop1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_mono pure_true pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_right pers_dup bupd_frame_r false_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPreKeyIdAt OptKyberPayloadOwn)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  optMapKyberAtom closure0Atom
  rd_ctx_memcpy_code rd_ctx_opt_map_kyber_code rd_ctx_closure0_code
)

/-! ## 1. Shared Deallocation, Uninit-Reclamation, & Arithmetic Helpers -/

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_in_rt_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem dealloc_no_refund_in_hrm_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl.runtime hrt hm

export LibsignalBinary.Proofs.Cli.StoresDrop1 (
  pure_eq_true reaches_bind_framed reaches_finish_tail_dealloc_gen
  reaches_forget_ptsTo reaches_merge_uninit
)
export LibsignalBinary.Proofs.Cli.StoresDrop1 (
  uninit_of_vecHdr24 reaches_forget_vecHdr24 uninit_of_pair16
  reaches_forget_pair16 reaches_forget_vec_data
)
export LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_niche_tail reaches_forget_u32_pad4
  ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_sub_one
)
export LibsignalBinary.Proofs.Cli.StoresDrop1 (CsAboveX22 CsAboveX19)

theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp :=
  (pure_eq_true h).trans pure_true

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_finish_tail_dealloc_rt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ m.Heap pa sa)) :=
  reaches_finish_tail_dealloc_gen m.Heap m.Block m.freeStackNeed rb0 rb1 ptr req pa sa stackCap
    (dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl hrt hm) hsp0 hcap hx30 hcs01 hpre hframe

theorem reaches_finish_tail_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ m.Heap pa sa)) :=
  reaches_finish_tail_dealloc_rt m rb0 rb1 ptr req pa sa stackCap hpl.runtime hrt hm
    hsp0 hcap hx30 hcs01 hpre hframe

theorem reaches_forget_u32_u32_u8_pad7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (a b : BitVec 32) (c : BitVec 8) {pad : List (BitVec 8)}
    (hpad : pad.length = 7) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b ∗
      ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  have h8 : (ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) = ptsTo (p + 8#64) .full (c :: pad) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [c]) (bs2 := pad) (by simp [hpad])
    rw [show ([c] : List (BitVec 8)).length = 1 by rfl, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h; exact h.symm
  have h12 : (ptsToU32 (p + 4#64) .full b ∗ ptsTo (p + 8#64) .full (c :: pad)) = ptsTo (p + 4#64) .full (leBytes32 b ++ (c :: pad)) := by
    have h := ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := leBytes32 b) (bs2 := c :: pad) (by simp [hpad])
    rw [show (leBytes32 b).length = 4 by simp, show (p + 4#64) + 4#64 = p + 8#64 by bv_omega] at h; exact h.symm
  have h16 : (ptsToU32 p .full a ∗ ptsTo (p + 4#64) .full (leBytes32 b ++ (c :: pad))) = ptsTo p .full (leBytes32 a ++ (leBytes32 b ++ (c :: pad))) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 a) (bs2 := leBytes32 b ++ (c :: pad)) (by simp [hpad])
    rw [show (leBytes32 a).length = 4 by simp] at h; exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [h8, h12, h16]; exact Entails.rfl))
    (reaches_forget_ptsTo p 16 Entails.rfl (by simp [hpad]) hk)

private theorem uninit_of_opt_pre_key_id (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    refine AtomSep.sepExists_elim fun tail4 => AtomSep.pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tail4) (by simp [hlen])
    rw [show (leBytes32 0#32).length = 4 by simp] at h; dsimp only [ptsToU32]; rw [← h]
    simpa [show (leBytes32 0#32 ++ tail4).length = 8 by simp [hlen]] using ptsTo_uninit_of_full p (leBytes32 0#32 ++ tail4)
  | some id =>
    dsimp only [OptPreKeyIdAt]
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)
    rw [show (leBytes32 1#32).length = 4 by simp] at h; dsimp only [ptsToU32]; rw [← h]
    simpa [show (leBytes32 1#32 ++ leBytes32 id).length = 8 by simp] using ptsTo_uninit_of_full p (leBytes32 1#32 ++ leBytes32 id)

theorem reaches_forget_opt_pre_key_id {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option (BitVec 32)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPreKeyIdAt p .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_opt_pre_key_id p opt))
      (bupd_frame_r _ R))) hk

theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn := ofNat64_toNat (n := cap) (by omega)
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]
  omega

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at ht; omega

@[expose] def CsAboveX20 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb

/-! ## 2. `try_decrypt_from_record<Coins>::{closure#0}` (`closure0Atom`) -/

@[expose] def closure0Spec : AbiSpec where
  stackNeed := 384
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames closure0Spec

theorem closure0_atom_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr closure0Atom.id) ctx closure0Spec := by
  have hcode : ctx ⊢ CodeAtomLoaded closure0Atom pl := rd_ctx_closure0_code hctx
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp0
  dsimp only [closure0Spec]
  have hdup : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hlog)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) (by rw [sepConj_assoc]; exact Entails.rfl)) ?_
  sym_stack_alloc 384
  sym_steps to 0x2c
  sym_branch _hblo
  sym_steps
  sym_stack_free
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepConj_elim_left _ _))) ?_
  sym_ret

theorem closure0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr closure0Atom.id) ctx closure0Spec :=
  closure0_atom_rd_ok (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hlog

/-! ## 3. `Option::map<KyberPayload>` (`optMapKyberAtom`) -/

@[expose] def OptKyberSrcOwn (srcPtr : BitVec 64) (dqSrc dqSlice : Dfrac)
    (opt : Option (BitVec 32 × BitVec 64 × List (BitVec 8))) : SepProp :=
  match opt with
  | none => ptsToU64 (srcPtr + 8#64) dqSrc 0#64
  | some (id, slicePtr, bs) =>
    ⌜slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ MAX_MALLOC_REQ⌝ ∗
    ptsToU32 srcPtr dqSrc id ∗
    ptsToU64 (srcPtr + 8#64) dqSrc slicePtr ∗
    ptsToU64 (srcPtr + 16#64) dqSrc (BitVec.ofNat 64 bs.length) ∗
    ptsTo slicePtr dqSlice bs

@[expose] def optMapKyberPhysCost : Option (BitVec 32 × BitVec 64 × List (BitVec 8)) → Nat
  | none => 0
  | some (_, _, bs) => if bs.length = 0 then 0 else mallocPhysCost bs.length

@[expose] def optMapKyberSlotsCost : Option (BitVec 32 × BitVec 64 × List (BitVec 8)) → Nat
  | none => 0
  | some (_, _, bs) => if bs.length = 0 then 0 else mallocSlotsCost bs.length

@[expose] def optMapKyberSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc dqSlice : Dfrac)
    (opt : Option (BitVec 32 × BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      optMapKyberPhysCost opt ≤ physAvail ∧ optMapKyberSlotsCost opt ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    OptKyberSrcOwn srcPtr dqSrc dqSlice opt ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    OptKyberPayloadOwn block sretPtr .full (opt.map fun (id, _, bs) => ⟨id, bs⟩) ∗
    OptKyberSrcOwn srcPtr dqSrc dqSlice opt ∗
    heap (physAvail - optMapKyberPhysCost opt) (slotsAvail - optMapKyberSlotsCost opt)

#derive_abi_frames optMapKyberSpec

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

private theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h; exact h.symm

private theorem reaches_strip_alloc_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {o : BitVec 64} {n : Nat} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ R)
    (hk : o ≠ 0#64 → o.toNat % 16 = 0 → o.toNat + n ≤ 2 ^ 64 → Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left fun ⟨h1, h2, _, h4⟩ => hk h1 h2 h4)

theorem opt_map_kyber_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr srcPtr : BitVec 64) (dqSrc dqSlice : Dfrac)
    (opt : Option (BitVec 32 × BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr optMapKyberAtom.id) ctx
      (optMapKyberSpec m.Heap m.Block sretPtr srcPtr dqSrc dqSlice opt
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded optMapKyberAtom pl := rd_ctx_opt_map_kyber_code hctx
  have hven_shim := hpl.no_veneers optMapKyberAtom.id 0x2c
  have hven_alloc := hpl.no_veneers optMapKyberAtom.id 0x38
  have hven_memcpy := hpl.no_veneers optMapKyberAtom.id 0x4c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp0
  dsimp only [optMapKyberSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 64
  cases opt with
  | none =>
    dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map, Nat.sub_zero]
    sym_steps
    sym_stack_free
    refine reaches_mat_uninit (rb0.x0 + 8#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
    sym_ret
    dsimp only [OptKyberPayloadOwn]
    sym_pack_post [tail16]
  | some val =>
    rcases val with ⟨id, slicePtr, bs⟩
    dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map] at hphys hslots ⊢
    sym_open_inv as ⟨hslice_nz, hslice_bnd, hbs_max⟩
    have hbs_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hbs_max max_malloc_req_lt_pow63
    have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
    sym_steps to 0x1c
    sym_branch hcbz_slice
    · exfalso; exact hslice_nz (beq_iff_eq.mp hcbz_slice)
    · sym_steps to 0x28
      sym_branch hcbz_len
      · have hl0 : bs.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_len
        have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hl0
        subst hbs_nil
        simp only [List.length_nil, ↓reduceIte, Nat.sub_zero] at hphys hslots ⊢
        sym_steps
        sym_stack_free
        refine reaches_mat_uninit (rb0.x0 + 20#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
        sym_ret
        dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn]
        sym_pack_post [pad4, (1#64 : BitVec 64)]
        simp only [List.length_nil, ↓reduceIte]
        sep_frame
      · have hl_ne : bs.length ≠ 0 := fun h0 => by rw [h0] at hcbz_len; simp at hcbz_len
        have hl_pos : 1 ≤ bs.length := Nat.pos_of_ne_zero hl_ne
        simp only [hl_ne, ↓reduceIte] at hphys hslots ⊢
        have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSlice bs) :=
          AbiCallOk.mono_ctx (rd_ctx_memcpy_code hctx) (memcpy_uninit_sym_ok dqSlice bs hpl.sym_memcpy)
        sym_call hshim
        sym_steps
        have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        have hpure_alloc :
            1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
              (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
                (BitVec.ofNat 64 bs.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
          rw [hbs_tn, halign1]
          exact ⟨hl_pos, hbs_max, by decide, hl_pos, hphys, hslots⟩
        obtain ⟨_, _, _, _, _, _⟩ := hpure_alloc
        sym_call halloc
        sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom
          simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let allocPtr := rb_ret.x0
          rw [hbs_tn]
          refine reaches_strip_alloc_pure (o := allocPtr) (n := bs.length)
            (by sep_frame; exact Entails.rfl) fun hnew_nz _hnew_al hnew_bnd => ?_
          sym_steps
          have hpure_memcpy :
              bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
                allocPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
                slicePtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
            rw [hbs_tn]
            exact ⟨rfl, hnew_bnd, hslice_bnd⟩
          obtain ⟨_, _, _⟩ := hpure_memcpy
          sym_call hmemcpy
          sym_steps
          repeat rw [← ptsToU64_pair_eq]
          sym_stack_free
          refine reaches_mat_uninit (rb0.x0 + 20#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
          sym_ret
          dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn]
          sym_pack_post [pad4, allocPtr]
          simp only [hl_ne, ↓reduceIte]
          sep_frame

theorem opt_map_kyber_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr srcPtr : BitVec 64) (dqSrc dqSlice : Dfrac)
    (opt : Option (BitVec 32 × BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr optMapKyberAtom.id) ctx
      (optMapKyberSpec m.Heap m.Block sretPtr srcPtr dqSrc dqSlice opt
        physAvail slotsAvail m.mallocStackNeed) :=
  opt_map_kyber_rd_ok m sretPtr srcPtr dqSrc dqSlice opt physAvail slotsAvail hpl
    (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hrt hm

end LibsignalBinary.Proofs.Cli.RatchetDrop1
