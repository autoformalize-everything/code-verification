/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
public import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreV4
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Erased WP Proofs for Core `Stdin` Atoms (`StdinCoreWpV4`)

Reusable, `Arm64CallCfg`-polymorphic V4 erased WP proofs for all 7 atoms/variants in
`StdinCoreV4`:
- `stdinInitClosure_wp` (shared by `stdinInitClosureAtom`, `stdinInitVtableShimAtom`, and
  `StdinPoolBase.stdin_init_closure_pool_atom_ok`)
- `stdin_wp` (shared by `StdinInit.stdin_first_init_atom_ok` and
  `StdinPoolBase.stdin_first_pool_init_rust_sym_ok`)
- `stdinFast_wp` (`stdin_ready_atom_ok`)
- `stdinInitializeFast_wp` (`stdin_initialize_complete_atom_ok`)
- `stdinConsume_wp` (`stdin_consume_full_atom_ok`)
- `stdinFillBuf_wp` (`stdin_fill_buf_atom_ok`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Shared V4 Helpers -/

theorem mallocngHeap_tpidr_dup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    m.Heap physAvail slotsAvail ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail := by
  refine Entails.trans (m.split_errno physAvail slotsAvail) ?_
  unfold ErrnoOwn
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun tp => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun errnoVal => ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  have hdup := tpidrOwn_dup_left tp
    (ptsToU32 (tp - 0xa4#64) .full errnoVal ∗ m.HeapCore physAvail slotsAvail)
  refine Entails.trans (by sep_cancel) (Entails.trans hdup ?_)
  refine sepConj_mono_right (tpidrOwn .discarded tp) ?_
  refine Entails.trans ?_ (m.join_errno physAvail slotsAvail)
  refine Entails.trans (by sep_cancel :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal ∗ m.HeapCore physAvail slotsAvail) ⊢
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗ m.HeapCore physAvail slotsAvail) ?_
  refine sepConj_mono_left (m.HeapCore physAvail slotsAvail) ?_
  unfold ErrnoOwn
  refine Entails.trans ?_ (sepExists_intro _ tp)
  exact sepExists_intro (fun e => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full e) errnoVal

theorem decodeLE_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

theorem decodeLE_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (leBytes32 v) = .int .w32 v :=
  Val.decodeLE_encodeLE .w32 (v := .int .w32 v) rfl

theorem decodeLE_u8 (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b :=
  Val.decodeLE_encodeLE .w8 (v := .int .w8 b) rfl

theorem ptsTo_rep16_split8 (addr : BitVec 64) :
    ptsTo addr .full (List.replicate 16 0#8) =
      (ptsTo addr .full (List.replicate 8 0#8) ∗
        ptsTo (addr + 8#64) .full (List.replicate 8 0#8)) := by
  have h : List.replicate 16 (0#8 : BitVec 8) = List.replicate 8 0#8 ++ List.replicate 8 0#8 := rfl
  rw [h, ptsTo_append (by decide)]
  rfl

theorem ptsTo_split_pair_u64 (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    have h1 : (leBytes64 v1).length = 8 := rfl
    have h2 : (leBytes64 v2).length = 8 := rfl
    omega
  rw [ptsTo_append hbnd]
  have hlen : BitVec.ofNat 64 (leBytes64 v1).length = 8#64 := rfl
  rw [hlen]; rfl

theorem align4_and3_eq_zero {addr : BitVec 64} (hal : addr.toNat % 4 = 0) :
    addr &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change addr.toNat &&& (2 ^ 2 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact hal

theorem wpOps_pure_step
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (op : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (v : Val)
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  wpOps_pure_erased_step_val (A := arm64V4Arch) hv h

theorem wpOps_load_at
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P R : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (v : Val)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = v)
    (hFrame : P ⊢ ptsTo addr dq bs ∗ R)
    (hRest : (R ∗ ptsTo addr dq bs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  Entails.trans hFrame
    (wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hDec ▸ hRest)))

theorem wpOps_store_full_at
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P R : SepProp)
    (addr : BitVec 64) (oldBs newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hFrame : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hRest : (R ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  Entails.trans hFrame
    (wpOps_store_full_erased (A := arm64V4Arch) hAddr hLen
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hEnc ▸ hRest)))

theorem wpOps_store_uninit_at
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P R : SepProp)
    (addr : BitVec 64) (newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hFrame : P ⊢ ptsToUninit addr w.bytes ∗ R)
    (hRest : (R ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  Entails.trans hFrame
    (wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hEnc ▸ hRest)))

theorem wpOps_call_at
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (spec : V4CallSpec SepProp) (P R : SepProp) (args : List Val)
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hFrame : P ⊢ spec.pre args ∗ R)
    (hRest : ∀ retVals : List Val,
      (R ∗ spec.post args retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (hArgs ▸ hFrame) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hArgs ▸ hRest retVals))

private theorem encodeLE_w128_8192 :
    Val.encodeLE .w128 (.v128 0x00000000000000000000000000002000#128) =
      leBytes64 8192#64 ++ leBytes64 0#64 := by
  decide

/-! ## 2. `stdinInitClosure_l2` / `stdinInitVtableShim_l2` WP Proof -/

theorem stdinInitClosure_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (closurePtr slotPtr base : BitVec 64)
    (heap0 heap1 : SepProp) (block : BitVec 64 → Nat → SepProp) (frame : SepProp)
    (shimSpec allocSpec : V4CallSpec SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hbase_ne : base ≠ 0#64)
    (hShimCall : envCtx.calls 0 (ccId_gpr 0 0) shimSpec)
    (hShimPre : emp ⊢ shimSpec.pre [])
    (hShimPost : ∀ rv, shimSpec.post [] rv ⊢ ⌜rv = []⌝)
    (hAllocCall : envCtx.calls 1 (ccId_gpr 2 1) allocSpec)
    (hAllocPre : heap0 ⊢ allocSpec.pre [.int .w64 8192#64, .int .w64 1#64])
    (hAllocPost : ∀ rv, allocSpec.post [.int .w64 8192#64, .int .w64 1#64] rv ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜rv = [.int .w64 bufPtr] ∧
          bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 8192 ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr 8192 ∗
        block bufPtr 8192 ∗
        heap1)
    (hPost : ∀ bufPtr : BitVec 64,
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 →
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT → bufPtr.toNat + 8192 ≤ 2 ^ 64 →
      (ptsToU64 closurePtr .full slotPtr ∗
       ptsToU64 slotPtr .full 0#64 ∗
       ptsToU32 base .full 0#32 ∗
       ptsToU8 (base + 4#64) .full 0#8 ∗
       ptsToU64 (base + 8#64) .full bufPtr ∗
       ptsToU64 (base + 16#64) .full 8192#64 ∗
       ptsToU64 (base + 24#64) .full 0#64 ∗
       ptsToU64 (base + 32#64) .full 0#64 ∗
       ptsToU8 (base + 40#64) .full 0#8 ∗
       ptsToUninit bufPtr 8192 ∗
       block bufPtr 8192 ∗
       heap1 ∗
       frame) ⊢ post []) :
    (ptsToU64 closurePtr .full slotPtr ∗
     ptsToU64 slotPtr .full base ∗
     ptsToU32 base .full 0#32 ∗
     ptsToU8 (base + 4#64) .full 0#8 ∗
     ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
     ptsTo (base + 24#64) .full (List.replicate 16 0#8) ∗
     ptsToU8 (base + 40#64) .full 0#8 ∗
     heap0 ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinInitClosure_l2 ab post tailPost onExit
      [.int .w64 closurePtr] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 closurePtr] _
  -- Block 0: load slotPtr, load base, store 0 to slotPtr, branch on base == 0
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ closurePtr .full
    (leBytes64 slotPtr) (.int .w64 slotPtr) rfl rfl (decodeLE_leBytes64 slotPtr)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ slotPtr .full
    (leBytes64 base) (.int .w64 base) rfl rfl (decodeLE_leBytes64 base)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 2 0 _ _ _ _ _ slotPtr
    (leBytes64 base) (leBytes64 0#64) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (base == 0#64) = Val.bool false; simp [hbase_ne]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 base]
  -- Block 1: call shim, call alloc(8192, 1), branch on bufPtr == 0
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 base] _
  let F1 : SepProp :=
    ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
    ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
    ptsTo (base + 24#64) .full (List.replicate 16 0#8) ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗ heap0 ∗ frame ∗
    ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full 0#64
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hShimCall
    (Entails.trans (by dsimp only [F1]; sep_cancel) (sepConj_mono_left F1 hShimPre)) ?_
  intro rvShim
  refine Entails.trans (sepConj_mono_left F1 (hShimPost rvShim)) ?_
  refine pure_sepConj_elim_left fun hrvShim => ?_
  subst hrvShim; dsimp only [List.reverse_nil, List.nil_append]
  wp_erased_pure
  let F2 : SepProp :=
    ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
    ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
    ptsTo (base + 24#64) .full (List.replicate 16 0#8) ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗ frame ∗
    ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full 0#64
  refine wpOps_call_at envCtx cfg ab onExit 1 11 [2, 0] _ _ _ allocSpec _ F2
    [.int .w64 8192#64, .int .w64 1#64] rfl hAllocCall
    (Entails.trans (by dsimp only [F1, F2]; sep_cancel) (sepConj_mono_left F2 hAllocPre)) ?_
  intro rvAlloc
  refine Entails.trans (sepConj_mono_right F2 (hAllocPost rvAlloc)) ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_comm F2, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hrvAlloc, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
  subst hrvAlloc
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 bufPtr, .int .w64 1#64, .int .w32 1#32, .int .w64 8192#64, .int .w32 8192#32, .int .w64 base] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (bufPtr == 0#64) = Val.bool false; simp [hbuf_ne]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2 [.int .w64 bufPtr, .int .w64 base]
  -- Block 2: 16 pure ops stepped via `wp_erased_pure` + 7 stores
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 base, .int .w64 bufPtr] _
  wp_erased_pure
  -- Split the two 16-byte zero regions into (+8: 8B), (+16: 16B), (+32: 8B)
  have hsplit32 :
      (ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
       ptsTo (base + 24#64) .full (List.replicate 16 0#8)) =
      (ptsTo (base + 8#64) .full (List.replicate 8 0#8) ∗
       ptsTo ((base + 8#64) + 8#64) .full (List.replicate 16 0#8) ∗
       ptsTo ((base + 24#64) + 8#64) .full (List.replicate 8 0#8)) := by
    rw [ptsTo_rep16_split8 (base + 8#64), ptsTo_rep16_split8 (base + 24#64)]
    have h16 : (base + 8#64) + 8#64 + 8#64 = base + 24#64 := by
      simp only [BitVec.add_assoc]; rfl
    have hj : (ptsTo ((base + 8#64) + 8#64) .full (List.replicate 8 0#8) ∗
        ptsTo (base + 24#64) .full (List.replicate 8 0#8)) =
        ptsTo ((base + 8#64) + 8#64) .full (List.replicate 16 0#8) := by
      rw [← h16]; exact (ptsTo_rep16_split8 ((base + 8#64) + 8#64)).symm
    rw [← hj]; sep_perm
  -- Store 1: w32 at base (var 16), val 0#32 (var 15)
  refine wpOps_store_full_at envCtx cfg ab onExit .w32 16 15 _ _ _ _ _ base
    (leBytes32 0#32) (leBytes32 0#32) rfl rfl rfl
    (by
      dsimp only [F2]
      rw [show (ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
          ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
          ptsTo (base + 24#64) .full (List.replicate 16 0#8) ∗
          ptsToU8 (base + 40#64) .full 0#8 ∗ frame ∗ ptsToU64 closurePtr .full slotPtr ∗
          ptsToU64 slotPtr .full 0#64) =
        (ptsToU32 base .full 0#32 ∗
          (ptsTo (base + 8#64) .full (List.replicate 16 0#8) ∗
           ptsTo (base + 24#64) .full (List.replicate 16 0#8)) ∗
          ptsToU8 (base + 4#64) .full 0#8 ∗ ptsToU8 (base + 40#64) .full 0#8 ∗ frame ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full 0#64) by sep_perm, hsplit32]
      sep_frame; exact Entails.rfl) ?_
  -- Store 2: w8 at base+4 (var 13), val 0#8 (var 12)
  refine wpOps_store_full_at envCtx cfg ab onExit .w8 13 12 _ _ _ _ _ (base + 4#64)
    [0#8] [0#8] rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  -- Store 3: w64 at base+8 (var 10), val bufPtr (var 17)
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 10 17 _ _ _ _ _ (base + 8#64)
    (List.replicate 8 0#8) (leBytes64 bufPtr) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  -- Pure const128 0x2000#128
  wp_erased_pure
  -- Store 4: w128 at (base+8)+8 (var 9), val const128 (var 0)
  refine wpOps_store_full_at envCtx cfg ab onExit .w128 9 0 _ _ _ _ _ ((base + 8#64) + 8#64)
    (List.replicate 16 0#8) (leBytes64 8192#64 ++ leBytes64 0#64) rfl rfl encodeLE_w128_8192
    (by sep_frame; exact Entails.rfl) ?_
  -- Store 5: w64 at (base+24)+8 (var 4), val 0#64 (var 6)
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 4 6 _ _ _ _ _ ((base + 24#64) + 8#64)
    (List.replicate 8 0#8) (leBytes64 0#64) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  -- Store 6: w8 at base+40 (var 2), val 0#8 (var 1)
  refine wpOps_store_full_at envCtx cfg ab onExit .w8 2 1 _ _ _ _ _ (base + 40#64)
    [0#8] [0#8] rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  have ha16 : (base + 8#64) + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : (base + 16#64) + 8#64 = base + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : (base + 24#64) + 8#64 = base + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha16, ha32, ptsTo_split_pair_u64 (base + 16#64) 8192#64 0#64, ha24]
  refine Entails.trans ?_ (hPost bufPtr hbuf_ne hbuf_al hbuf_va hbuf_64)
  change _ ⊢ _
  sep_cancel

/-! ## 3. `stdin_l2` (First-Init Slow Path) WP Proof -/

theorem stdin_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (base : BitVec 64)
    (initSpec : V4CallSpec SepProp) (preRest postRest : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hSym : envCtx.symAddr 1 = base)
    (hal4 : (base + 48#64).toNat % 4 = 0)
    (hInitCall : envCtx.calls 0 (ccId_gpr 0 0) initSpec)
    (hInitPre : (ptsToU32 (base + 48#64) .full Pure.ONCE_INCOMPLETE ∗ preRest) ⊢ initSpec.pre [])
    (hInitPost : ∀ rv, initSpec.post [] rv ⊢ ⌜rv = []⌝ ∗ postRest)
    (hPost : postRest ⊢ post [.int .w64 base]) :
    (ptsToU32 (base + 48#64) .full Pure.ONCE_INCOMPLETE ∗ preRest) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdin_l2 ab post tailPost onExit [] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (base + 48#64))
    (by simp [evalCorePureOp, hSym]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 3#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 ((base + 48#64) &&& 3#64) = Val.int .w64 0#64; rw [align4_and3_eq_zero hal4]) ?_
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) rfl ?_
  refine wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := base + 48#64) (dq := .full)
    (bs := leBytes32 Pure.ONCE_INCOMPLETE) rfl rfl ?_
  rw [decodeLE_leBytes32]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2 []
  -- Block 2: call 0 0 [], symAddr 1 0, ret [0]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hInitCall
    (Entails.trans (by sep_cancel) (sepConj_mono_left emp hInitPre)) ?_
  intro rv
  refine Entails.trans (sepConj_mono_left emp (hInitPost rv)) ?_
  refine Entails.trans (by sep_cancel : ((⌜rv = []⌝ ∗ postRest) ∗ emp) ⊢ ⌜rv = []⌝ ∗ postRest) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 base)
    (by simp [evalCorePureOp, hSym]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact hPost

/-! ## 4. `stdinFast_l2` & `stdinInitializeFast_l2` WP Proofs -/

theorem stdinFast_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (base : BitVec 64) (dq : Dfrac) (frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hSym : envCtx.symAddr 1 = base)
    (hal4 : (base + 48#64).toNat % 4 = 0)
    (hPost : (ptsToU32 (base + 48#64) dq Pure.ONCE_COMPLETE ∗ frame) ⊢ post [.int .w64 base]) :
    (ptsToU32 (base + 48#64) dq Pure.ONCE_COMPLETE ∗ frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinFast_l2 ab post tailPost onExit [] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (base + 48#64))
    (by simp [evalCorePureOp, hSym]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 3#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 ((base + 48#64) &&& 3#64) = Val.int .w64 0#64; rw [align4_and3_eq_zero hal4]) ?_
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) rfl ?_
  refine wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := base + 48#64) (dq := dq)
    (bs := leBytes32 Pure.ONCE_COMPLETE) rfl rfl ?_
  rw [decodeLE_leBytes32]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 []
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 base)
    (by simp [evalCorePureOp, hSym]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact Entails.trans (by sep_cancel) hPost

theorem stdinInitializeFast_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (base : BitVec 64) (dq : Dfrac) (frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hSym : envCtx.symAddr 1 = base)
    (hal4 : (base + 48#64).toNat % 4 = 0)
    (hPost : (ptsToU32 (base + 48#64) dq Pure.ONCE_COMPLETE ∗ frame) ⊢ post []) :
    (ptsToU32 (base + 48#64) dq Pure.ONCE_COMPLETE ∗ frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinInitializeFast_l2 ab post tailPost onExit [] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (base + 48#64))
    (by simp [evalCorePureOp, hSym]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 3#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 ((base + 48#64) &&& 3#64) = Val.int .w64 0#64; rw [align4_and3_eq_zero hal4]) ?_
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) rfl ?_
  refine wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := base + 48#64) (dq := dq)
    (bs := leBytes32 Pure.ONCE_COMPLETE) rfl rfl ?_
  rw [decodeLE_leBytes32]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 []
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [] _
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact Entails.trans (by sep_cancel) hPost

/-! ## 5. `stdinConsume_l2` WP Proof -/

theorem stdinConsume_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (lockPtr base amt : BitVec 64) (dqLock : Dfrac) (frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hPost : (ptsToU64 lockPtr dqLock base ∗
              ptsToU64 (base + 24#64) .full amt ∗
              ptsToU64 (base + 32#64) .full amt ∗
              frame) ⊢ post []) :
    (ptsToU64 lockPtr dqLock base ∗
     ptsToU64 (base + 24#64) .full 0#64 ∗
     ptsToU64 (base + 32#64) .full amt ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinConsume_l2 ab post tailPost onExit
      [.int .w64 lockPtr, .int .w64 amt] := by
  unfold wpFnTerm
  -- Extract `NoWrap` for the 3 origins and pack into `WorldState SepProp` over `memState3`.
  have hNw0 : ptsToU64 lockPtr dqLock base ⊢
      ⌜lockPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 lockPtr dqLock base :=
    shallow_ptsTo_noWrap lockPtr dqLock (leBytes64 base)
  have hNw1 : ptsToU64 (base + 24#64) .full 0#64 ⊢
      ⌜(base + 24#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 (base + 24#64) .full 0#64 :=
    shallow_ptsTo_noWrap (base + 24#64) .full (leBytes64 0#64)
  have hNw2 : ptsToU64 (base + 32#64) .full amt ⊢
      ⌜(base + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 (base + 32#64) .full amt :=
    shallow_ptsTo_noWrap (base + 32#64) .full (leBytes64 amt)
  refine Entails.trans (sepConj_mono hNw0 (sepConj_mono hNw1 (sepConj_mono hNw2 (Entails.refl _)))) ?_
  refine Entails.trans
    (Q := ⌜lockPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ⌜(base + 24#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ⌜(base + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 lockPtr dqLock base ∗ ptsToU64 (base + 24#64) .full 0#64 ∗
       ptsToU64 (base + 32#64) .full amt ∗ frame))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hLockNw =>
    pure_sepConj_elim_left fun hPosNw =>
    pure_sepConj_elim_left fun hFilNw => ?_
  let o0 : Origin := ⟨.immut dqLock, ⟨lockPtr, 8⟩⟩
  let o1 : Origin := ⟨.mut, ⟨base + 24#64, 8⟩⟩
  let o2 : Origin := ⟨.mut, ⟨base + 32#64, 8⟩⟩
  let st0 : MemState := memState3 o0 (leBytes64 base) o1 (leBytes64 0#64) o2 (leBytes64 amt)
  let w0 : WorldState SepProp := ⟨st0, frame⟩
  have hWs0 : st0.WellSized := memStateOfEntries_wellSized _ fun i o bs h => by
    match i with
    | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | 2 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 3 => simp at h
  have hPack :
      (ptsToU64 lockPtr dqLock base ∗
       ptsToU64 (base + 24#64) .full 0#64 ∗
       ptsToU64 (base + 32#64) .full amt ∗
       frame) ⊢ (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) := by
    change _ ⊢ ((ptsTo lockPtr dqLock (leBytes64 base) ∗
      (ptsTo (base + 24#64) .full (leBytes64 0#64) ∗
        (ptsTo (base + 32#64) .full (leBytes64 amt) ∗ emp))) ∗ frame) ∗ emp
    dsimp only [ptsToU64]
    sep_perm
  refine Entails.trans hPack ?_
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 amt, .int .w64 lockPtr] _
  -- Load 0: `base` from origin 0 (`lockPtr + 0`)
  refine wpOps_cons_load_world_off_erased (world := w0) (oid := 0) (o := o0) (off := 0)
    rfl hLockNw hWs0 (by simp [envGet, o0]) (by simp [o0]) ?_
  have hLoad0 : st0.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 base :=
    loadVal_w64_eq (by simp [MemState.readSlice, st0, memState3, memStateOfEntries, leBytes64])
  rw [show w0.mem.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 base from hLoad0]
  wp_erased_pure
  -- Load 1: `0#64` from origin 1 (`base + 24`)
  refine wpOps_cons_load_world_off_erased (world := w0) (oid := 1) (o := o1) (off := 0)
    rfl hPosNw hWs0 (by simp [envGet, o1]) (by simp [o1]) ?_
  have hLoad1 : st0.loadVal .w64 ⟨1, 0, 8⟩ = .int .w64 0#64 :=
    loadVal_w64_eq (by simp [MemState.readSlice, st0, memState3, memStateOfEntries, leBytes64])
  rw [show w0.mem.loadVal .w64 ⟨1, 0, 8⟩ = .int .w64 0#64 from hLoad1]
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
  have ha32 : (base + 24#64) + 8#64 = base + 32#64 := by rw [BitVec.add_assoc]; rfl
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (base + 32#64))
    (by change Val.int .w64 ((base + 24#64) + 8#64) = Val.int .w64 (base + 32#64); rw [ha32]) ?_
  -- Load 2: `amt` from origin 2 (`base + 32`)
  refine wpOps_cons_load_world_off_erased (world := w0) (oid := 2) (o := o2) (off := 0)
    rfl hFilNw hWs0 (by simp [envGet, o2]) (by simp [o2]) ?_
  have hLoad2 : st0.loadVal .w64 ⟨2, 0, 8⟩ = .int .w64 amt :=
    loadVal_w64_eq (by simp [MemState.readSlice, st0, memState3, memStateOfEntries, leBytes64])
  rw [show w0.mem.loadVal .w64 ⟨2, 0, 8⟩ = .int .w64 amt from hLoad2]
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 amt)
    (by change Val.int .w64 (0#64 + amt) = Val.int .w64 amt; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by simp [envGet, envGetList, evalCorePureOp, evalCmpPred, BitVec.ult]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 amt)
    (by simp [envGet, envGetList, evalCorePureOp]) ?_
  wp_erased_pure
  -- Store: `amt` into origin 1 (`base + 24`), framing origins 0, 2, and `frame` automatically
  refine wpOps_cons_store_world_off_erased (world := w0) (oid := 1) (o := o1) (off := 0)
    rfl rfl hPosNw hWs0 (by simp [envGet, o1]) (by simp [o1]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  refine Entails.trans ?_ hPost
  have hUnpack :
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (w0.withMem (w0.mem.storeVal .w64 ⟨1, 0, 8⟩ (.int .w64 amt))) ∗ emp) ⊢
      (ptsToU64 lockPtr dqLock base ∗
       ptsToU64 (base + 24#64) .full amt ∗
       ptsToU64 (base + 32#64) .full amt ∗
       frame) := by
    change ((ptsTo lockPtr dqLock (st0.bytes 0) ∗
      (ptsTo (base + 24#64) .full (MemState.writeSlice st0 ⟨1, 0, 8⟩ (Val.encodeLE .w64 (.int .w64 amt)) |>.bytes 1) ∗
        (ptsTo (base + 32#64) .full (st0.bytes 2) ∗ emp))) ∗ frame) ∗ emp ⊢ _
    have hb1 : (MemState.writeSlice st0 ⟨1, 0, 8⟩ (Val.encodeLE .w64 (.int .w64 amt))).bytes 1 =
        leBytes64 amt := by
      simp [MemState.writeSlice, st0, memState3, memStateOfEntries, val_encodeLE_w64, leBytes64]
      rfl
    rw [hb1]
    dsimp only [st0, memState3, memStateOfEntries, ptsToU64]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    sep_perm
  exact hUnpack

/-! ## 6. `stdinFillBuf_l2` WP Proof -/

theorem stdinFillBuf_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (lockPtr sretPtr base bufPtr : BitVec 64) (dqLock : Dfrac) (n : Nat)
    (rem : List (BitVec 8)) (readSpec : V4CallSpec SepProp) (frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hReadCall : envCtx.calls 0 (ccId_gpr 3 1) readSpec)
    (hReadPre : (ptsToUninit bufPtr 8192 ∗ stdinStream rem) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 bufPtr, .int .w64 8192#64])
    (hReadPost : ∀ rv, readSpec.post [.int .w64 0#64, .int .w64 bufPtr, .int .w64 8192#64] rv ⊢
      let chunk := rem.take 8192
      ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
      ptsTo bufPtr .full chunk ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length) ∗
      stdinStream (rem.drop 8192))
    (hPost :
      let chunk := rem.take 8192
      (ptsToU64 lockPtr dqLock base ∗
       ptsToU64 sretPtr .full bufPtr ∗
       ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 chunk.length) ∗
       ptsToU64 (base + 8#64) .full bufPtr ∗
       ptsToU64 (base + 16#64) .full 8192#64 ∗
       ptsToU64 (base + 24#64) .full 0#64 ∗
       ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 chunk.length) ∗
       ptsToU8 (base + 40#64) .full 0#8 ∗
       ptsTo bufPtr .full chunk ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length) ∗
       stdinStream (rem.drop 8192) ∗
       frame) ⊢ post []) :
    (ptsToU64 lockPtr dqLock base ∗
     ptsToUninit sretPtr 16 ∗
     ptsToU64 (base + 8#64) .full bufPtr ∗
     ptsToU64 (base + 16#64) .full 8192#64 ∗
     ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU8 (base + 40#64) .full 0#8 ∗
     ptsToUninit bufPtr 8192 ∗
     stdinStream rem ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinFillBuf_l2 ab post tailPost onExit
      [.int .w64 lockPtr, .int .w64 sretPtr] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 sretPtr, .int .w64 lockPtr] _
  -- Block 0: load base, filled, bufPtr, pos; check pos < filled (false)
  refine wpOps_load_at envCtx cfg ab onExit .w64 1 _ _ _ _ _ lockPtr dqLock
    (leBytes64 base) (.int .w64 base) rfl rfl (decodeLE_leBytes64 base)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 sretPtr)
    (by change Val.int .w64 (0#64 ||| sretPtr) = Val.int .w64 sretPtr; simp) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (base + 32#64) .full
    (leBytes64 (BitVec.ofNat 64 n)) (.int .w64 (BitVec.ofNat 64 n)) rfl rfl (decodeLE_leBytes64 _)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (base + 8#64) .full
    (leBytes64 bufPtr) (.int .w64 bufPtr) rfl rfl (decodeLE_leBytes64 bufPtr)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (base + 24#64) .full
    (leBytes64 (BitVec.ofNat 64 n)) (.int .w64 (BitVec.ofNat 64 n)) rfl rfl (decodeLE_leBytes64 _)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by simp [envGet, envGetList, evalCorePureOp, evalCmpPred, BitVec.ult]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 base]
  -- Block 1: load cap (8192), load fd (0#8), 15 pure ops, call read(0, bufPtr, 8192)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 base, .int .w64 bufPtr, .int .w64 sretPtr] _
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (base + 16#64) .full
    (leBytes64 8192#64) (.int .w64 8192#64) rfl rfl (decodeLE_leBytes64 8192#64)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w8 0 _ _ _ _ _ (base + 40#64) .full
    [0#8] (.int .w8 0#8) rfl rfl (decodeLE_u8 0#8) (by sep_frame; exact Entails.rfl) ?_
  -- 15 pure ops stepped in one shot by `wp_erased_pure`
  wp_erased_pure
  -- Call read(0, bufPtr, 8192)
  let F1 : SepProp :=
    ptsToU64 lockPtr dqLock base ∗ ptsToUninit sretPtr 16 ∗
    ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
    ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 n) ∗
    ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 n) ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 16 [10, 8, 0] _ _ _ readSpec _ F1
    [.int .w64 0#64, .int .w64 bufPtr, .int .w64 8192#64] (by simp [envGetList, envGet]) hReadCall
    (Entails.trans (by dsimp only [F1]; sep_cancel) (sepConj_mono_left F1 hReadPre)) ?_
  intro rvRead
  refine Entails.trans (sepConj_mono_right F1 (hReadPost rvRead)) ?_
  dsimp only
  rw [sepConj_comm F1, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvRead => ?_
  subst hrvRead
  change _ ⊢ wpOps _ _ _ _ _ _ _
    (.int .w64 (BitVec.ofNat 64 (rem.take 8192).length) :: _) _
  -- Check chunk.length + 1 ≠ 0 (true)
  wp_erased_pure
  have hchunk_le : (rem.take 8192).length ≤ 8192 := by rw [List.length_take]; omega
  have hne : BitVec.ofNat 64 (rem.take 8192).length + 1#64 ≠ 0#64 := by
    intro h
    have hv := congrArg BitVec.toNat h
    have hc : (BitVec.ofNat 64 (rem.take 8192).length).toNat = (rem.take 8192).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by change (rem.take 8192).length < 18446744073709551616; omega)
    rw [BitVec.toNat_add, hc, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by change (rem.take 8192).length + 1 < 18446744073709551616; omega)] at hv
    omega
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch)
    (by change (!(BitVec.ofNat 64 (rem.take 8192).length + 1#64 == 0#64)) = true
        rw [beq_eq_false_iff_ne.mpr hne]; rfl) ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 3
    [.int .w64 (BitVec.ofNat 64 (rem.take 8192).length),
     .int .w64 sretPtr, .int .w64 bufPtr, .int .w64 base, .int .w64 0#64]
  -- Block 3: store pos=0 at base+24, filled=chunk.length at base+32, fd=0 at base+40
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 0#64, .int .w64 base, .int .w64 bufPtr, .int .w64 sretPtr,
     .int .w64 (BitVec.ofNat 64 (rem.take 8192).length)] _
  wp_erased_pure
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 1 0 _ _ _ _ _ (base + 24#64)
    (leBytes64 (BitVec.ofNat 64 n)) (leBytes64 0#64) rfl rfl rfl (by dsimp only [F1]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
  have ha32 : (base + 24#64) + 8#64 = base + 32#64 := by rw [BitVec.add_assoc]; rfl
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (base + 32#64))
    (by change Val.int .w64 ((base + 24#64) + 8#64) = Val.int .w64 (base + 32#64); rw [ha32]) ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 10 _ _ _ _ _ (base + 32#64)
    (leBytes64 (BitVec.ofNat 64 n)) (leBytes64 (BitVec.ofNat 64 (rem.take 8192).length)) rfl rfl rfl
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_store_full_at envCtx cfg ab onExit .w8 1 0 _ _ _ _ _ (base + 40#64)
    [0#8] [0#8] rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 4
    [.int .w64 (BitVec.ofNat 64 (rem.take 8192).length), .int .w64 0#64,
     .int .w64 sretPtr, .int .w64 bufPtr]
  -- Block 4: store bufPtr to sretPtr, chunk.length to sretPtr+8, ret []
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 0#64,
     .int .w64 (BitVec.ofNat 64 (rem.take 8192).length)] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 bufPtr)
    (by change Val.int .w64 (bufPtr + 0#64) = Val.int .w64 bufPtr; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _
    (.int .w64 (BitVec.ofNat 64 (rem.take 8192).length))
    (by change Val.int .w64 (BitVec.ofNat 64 (rem.take 8192).length - 0#64) = _; simp) ?_
  have hsretSplit : ptsToUninit sretPtr 16 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8) :=
    ptsToUninit_add (addr := sretPtr) (m := 8) (n := 8) (by decide)
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w64 3 1 _ _ _ _ _ sretPtr
    (leBytes64 bufPtr) rfl rfl (by rw [hsretSplit]; sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w64 0 2 _ _ _ _ _ (sretPtr + 8#64)
    (leBytes64 (BitVec.ofNat 64 (rem.take 8192).length)) rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  refine Entails.trans ?_ hPost
  change _ ⊢ _
  sep_cancel

end VerifiedLibraries.RustStd

end
