/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.V4.SigactionLibcV4
public import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.Tactics

/-!
# `__libc_sigaction` ProofLib V4 Block & Sub-Path Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibc`)

Provides shared V4 callee/syscall specifications (`syscallRetFastV4Spec`, `memcpyUninit8V4Spec`,
`svcSigprocmaskUnblockV4Spec`, `svcRtSigaction*V4Spec`) and modular `wpBlockTerm` proofs over
`libcSigaction_l2` for all blocks of `libc_sigactionAtom`:
- Epilogues: Block 19 (`__syscall_ret`) and Block 20 (`oldact` copy + `memcpy` + Block 19),
- Syscall dispatch: Block 18 (`SYS_rt_sigaction` + `ccmp` branch),
- `k_sigaction` assembly & globals update: Blocks 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17,
- Entry dispatch: Block 0 (`Query` → Block 18, `Set` → Block 1).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.SigactionLibcV4Proof

open Arm64 Arm64.Process AtomSep AtomSep.Reaches AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4

private theorem load_u8_slice_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {b : BitVec 8} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 1 ≤ bs.length)
    (hSlice : AtomSep.Pure.readSlice bs idx 1 = [b])
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) (base := base) (idx := idx) hAddr hBnd ?_
  have hEq : (bs.drop idx).take 1 = [b] := hSlice
  rw [show MemW.w8.bytes = 1 from rfl, hEq, val_decodeLE_w8]
  exact hCont

private theorem load_u32_slice_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 32} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 4 ≤ bs.length)
    (hSlice : AtomSep.Pure.readSlice bs idx 4 = leBytes32 v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) (base := base) (idx := idx) hAddr hBnd ?_
  have hEq : (bs.drop idx).take 4 = leBytes32 v := hSlice
  rw [show MemW.w32.bytes = 4 from rfl, hEq, val_decodeLE_w32]
  exact hCont

private theorem load_u64_slice_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 8 ≤ bs.length)
    (hSlice : AtomSep.Pure.readSlice bs idx 8 = leBytes64 v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) (base := base) (idx := idx) hAddr hBnd ?_
  have hEq : (bs.drop idx).take 8 = leBytes64 v := hSlice
  rw [show MemW.w64.bytes = 8 from rfl, hEq, val_decodeLE_w64]
  exact hCont

private theorem store_u32_uninit_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w32 v)
    (hCont : (ptsTo addr .full (leBytes32 v) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 4 ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w32) (a := addr) hAddr ?_
  rw [hVal, val_encodeLE_w32]
  exact hCont

private theorem store_u64_uninit_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsTo addr .full (leBytes64 v) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 8 ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := addr) hAddr ?_
  rw [hVal, val_encodeLE_w64]
  exact hCont

private theorem store_u32_cell_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {oldV newV : BitVec 32} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w32 newV)
    (hCont : (ptsToU32 addr .full newV ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU32 addr .full oldV ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  refine wpOps_store_full_erased (A := arm64V4Arch) (a := addr) (oldBs := leBytes32 oldV)
    hAddr (AtomSep.Pure.leBytes32_length oldV) ?_
  rw [hVal, val_encodeLE_w32]
  exact hCont

private theorem call_ret64_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp}
    {spec : V4CallSpec SepProp} {postBody : BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ (spec.pre (envGetList env argVars) ∗ F))
    (hPost : ∀ rv : BitVec 64, spec.post (envGetList env argVars) [.int .w64 rv] ⊢ postBody rv)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      spec.post (envGetList env argVars) rets ⊢ ⌜False⌝)
    (hCont : ∀ rv : BitVec 64, (postBody rv ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_ret64_erased (A := arm64V4Arch) hCall hPre hPost hPostOther hCont

private theorem cc3_val_eq_iff {a0 a1 a2 b0 b1 b2 : BitVec 64} :
    ([.int .w64 a0, .int .w64 a1, .int .w64 a2] : List Val) =
      [.int .w64 b0, .int .w64 b1, .int .w64 b2] ↔
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem svc5_args_eq (rb : MachineRegs) :
    ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)) =
    [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] := rfl

private theorem cc1_1_args_eq (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem cc1_1_rets_eq (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem cc3_1_args_eq (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl

private theorem cc3_1_rets_eq (rb : MachineRegs) :
    readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl

private theorem pack_muslSigactionGlobals (pl : LinkPlacement)
    {hs0 hs1 unmask eintr : BitVec 32}
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0) :
    (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
     ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
     ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
     ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr) ⊢
    MuslSigactionGlobals pl := by
  unfold MuslSigactionGlobals
  refine Entails.trans ?_ (sepExists_intro _ hs0)
  refine Entails.trans ?_ (sepExists_intro _ hs1)
  refine Entails.trans ?_ (sepExists_intro _ unmask)
  refine Entails.trans ?_ (sepExists_intro _ eintr)
  exact pure_sepConj_intro_left ⟨hinv, hhs_al, hhs_bd, hun_al, hei_al⟩ (Entails.refl _)

/-! ## 1. Pure Bitvector, Address, & Byte-Slice Helpers -/

public section

/-- `ADRP` page base plus `lo12` offset reconstructs any 64-bit address. -/
theorem adrp_add_lo12_eq (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have hmask : (0xfffffffffffff000#64 : BitVec 64) = ~~~0xfff#64 := by decide
  rw [hmask]
  have hdisj : (x &&& ~~~0xfff#64) &&& (x &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    cases x.getLsbD i <;> cases (0xfff#64 : BitVec 64).getLsbD i <;> rfl
  have hor : (x &&& ~~~0xfff#64) ||| (x &&& 0xfff#64) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases x.getLsbD i <;> cases (0xfff#64 : BitVec 64).getLsbD i <;> rfl
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]

/-- Sign-extending a 32-bit value via `shl 32; ashr 32` preserves its low 32 bits. -/
theorem sxtw_shl_ashr_truncate32 (x : BitVec 64) :
    (evalBinOp .ashr .w64 (evalBinOp .shl .w64 x 0x20#64) 0x20#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((BitVec.sshiftRight (x <<< 32) 32).setWidth 32).getLsbD i = (x.setWidth 32).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  have hlt : 32 + i < 64 := by omega
  simp only [hi, decide_true, Bool.true_and, hlt, ↓reduceIte, BitVec.getLsbD_shiftLeft]
  have hge : ¬ (32 + i < 32) := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hge, hsub]
  intro _; omega

/-- Slot resource for `ab 0 + 32#64` (`ksa_old` / `sigprocmask` scratch): either `32` uninit bytes
    or `8` written bytes (`sigprocmask` mask) followed by `24` uninit bytes. -/
@[expose] def KsaOldSlot (addr : BitVec 64) : SepProp :=
  ptsToUninit addr 32 ∨ₛ
    (∃ₛ bs8 : List (BitVec 8), ⌜bs8.length = 8⌝ ∗ ptsTo addr .full bs8 ∗ ptsToUninit (addr + 8#64) 24)

theorem ksaOldSlot_of_uninit (addr : BitVec 64) :
    ptsToUninit addr 32 ⊢ KsaOldSlot addr :=
  sepOr_intro_left _ _

theorem ksaOldSlot_to_uninit (addr : BitVec 64) :
    KsaOldSlot addr ⊢ |==> ptsToUninit addr 32 := by
  refine sepOr_elim (bupd_intro _) ?_
  refine sepExists_elim fun bs8 => pure_sepConj_elim_left fun hlen => ?_
  have hu : ptsTo addr .full bs8 ⊢ |==> ptsToUninit addr 8 := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr bs8
  refine Entails.trans (sepConj_mono_left _ hu) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hadd := ptsToUninit_add (addr := addr) (m := 8) (n := 24) (by decide)
  rw [show (8 + 24 : Nat) = 32 from rfl] at hadd
  rw [hadd]; exact Entails.refl _

theorem split_alloca64 (ab : AllocaId → BitVec 64) :
    allocaRes libcSigaction_l2.allocas ab ⊢
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) := by
  simp only [libcSigaction_l2, allocaRes, allocaResAux, sepConj_emp]
  refine pure_sepConj_elim_left fun _ => ?_
  have hadd := ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by decide)
  rw [show (32 + 32 : Nat) = 64 from rfl] at hadd
  rw [hadd]; exact Entails.refl _

theorem join_alloca64 {ab : AllocaId → BitVec 64} (h64 : (ab 0).toNat + 64 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) ⊢
      allocaRes libcSigaction_l2.allocas ab := by
  simp only [libcSigaction_l2, allocaRes, allocaResAux, sepConj_emp]
  refine pure_sepConj_intro_left h64 ?_
  have hadd := ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by decide)
  rw [show (32 + 32 : Nat) = 64 from rfl] at hadd
  rw [hadd]; exact Entails.refl _

theorem split_uninit32_4x8 (addr : BitVec 64) :
    ptsToUninit addr 32 =
      (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗
       ptsToUninit (addr + 16#64) 8 ∗ ptsToUninit (addr + 24#64) 8) := by
  have h1 := ptsToUninit_add (addr := addr) (m := 8) (n := 24) (by decide)
  have h2 := ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 16) (by decide)
  have h3 := ptsToUninit_add (addr := addr + 16#64) (m := 8) (n := 8) (by decide)
  have ha16 : addr + 8#64 + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : addr + 16#64 + 8#64 = addr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (8 + 24 : Nat) = 32 from rfl] at h1
  rw [show (8 + 16 : Nat) = 24 from rfl] at h2
  rw [show (8 + 8 : Nat) = 16 from rfl] at h3
  rw [h1, h2, ha16, h3, ha24]

theorem ptsTo_join_ksa32 (addr : BitVec 64) (w0 w1 w2 : BitVec 64) {maskBs : List (BitVec 8)}
    (hmask : maskBs.length = 8) :
    (ptsTo addr .full (leBytes64 w0) ∗
     ptsTo (addr + 8#64) .full (leBytes64 w1) ∗
     ptsTo (addr + 16#64) .full (leBytes64 w2) ∗
     ptsTo (addr + 24#64) .full maskBs) ⊢
    ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ maskBs) := by
  have hb1 : (leBytes64 w0).length + (leBytes64 w1 ++ (leBytes64 w2 ++ maskBs)).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length, hmask]
  have hb2 : (leBytes64 w1).length + (leBytes64 w2 ++ maskBs).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length, hmask]
  have hb3 : (leBytes64 w2).length + maskBs.length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length, hmask]
  have h16 : addr + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = addr + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have h24 : addr + 16#64 + BitVec.ofNat 64 8 = addr + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  conv =>
    rhs
    simp only [List.append_assoc]
    rw [ptsTo_append hb1, AtomSep.Pure.leBytes64_length, ptsTo_append hb2,
        AtomSep.Pure.leBytes64_length, ptsTo_append hb3, AtomSep.Pure.leBytes64_length, h16, h24]
  exact Entails.refl _

theorem ptsTo_split_actBs_8_8 (addr : BitVec 64) (dq : Dfrac) (actBs : List (BitVec 8))
    (hlen : actBs.length = 152) :
    ptsTo addr dq actBs =
      (ptsTo addr dq (actBs.take 8) ∗
       ptsTo (addr + 8#64) dq ((actBs.drop 8).take 8) ∗
       ptsTo (addr + 16#64) dq (actBs.drop 16)) := by
  have heq : actBs = actBs.take 8 ++ ((actBs.drop 8).take 8 ++ actBs.drop 16) := by
    have h1 : actBs = actBs.take 8 ++ actBs.drop 8 := (List.take_append_drop 8 actBs).symm
    have h2 : actBs.drop 8 = (actBs.drop 8).take 8 ++ (actBs.drop 8).drop 8 :=
      (List.take_append_drop 8 (actBs.drop 8)).symm
    have h3 : (actBs.drop 8).drop 8 = actBs.drop 16 := by rw [List.drop_drop]
    conv => lhs; rw [h1, h2, h3]
  have ht8 : (actBs.take 8).length = 8 := by simp [hlen]
  have hm8 : ((actBs.drop 8).take 8).length = 8 := by simp [hlen]
  have hd16 : (actBs.drop 16).length = 136 := by simp [hlen]
  have hb1 : (actBs.take 8).length + ((actBs.drop 8).take 8 ++ actBs.drop 16).length ≤ 2 ^ 64 := by
    simp only [List.length_append, ht8, hm8, hd16]; omega
  have hb2 : ((actBs.drop 8).take 8).length + (actBs.drop 16).length ≤ 2 ^ 64 := by
    simp only [hm8, hd16]; omega
  conv => lhs; rw [heq, ptsTo_append hb1, ht8, ptsTo_append hb2, hm8]
  have ha8 : addr + BitVec.ofNat 64 8 = addr + 8#64 := rfl
  have ha16 : addr + 8#64 + BitVec.ofNat 64 8 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha8, ha16]

theorem toKernel_maskSlice {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs) (flags64 restorer : BitVec 64) :
    ValidRtSigactionSet signum
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8) := by
  obtain ⟨hlen, hsig, hdisp⟩ := h
  have hlen_mask : ((actBs.drop 8).take 8).length = 8 := by simp [hlen]
  have hlen32 :
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8).length = 32 := by
    simp only [List.length_append, hlen_mask]; rfl
  refine ⟨hlen32, hsig.sle_zero_false, hsig.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1, ?_⟩
  have hw0 : word64OfBytesLE
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8) 0 = word64OfBytesLE actBs 0 := by
    simp only [List.append_assoc, word64OfBytesLE_append_leBytes64_zero]
  rw [hw0]; exact hdisp

theorem custom_sig_of_not_le_one {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs)
    (hgt : ¬ (word64OfBytesLE actBs 0 ≤ 1#64)) :
    signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS := by
  rcases h.2.2 with hdfl | hign | hsegv | hbus
  · exfalso; apply hgt; rw [hdfl]; decide
  · exfalso; apply hgt; rw [hign]; decide
  · exact Or.inl hsegv
  · exact Or.inr hbus

theorem readSlice_leBytes64_0 {bs : List (BitVec 8)} (hlen : 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs 0 8 = leBytes64 (word64OfBytesLE bs 0) := by
  unfold AtomSep.Pure.readSlice
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]

theorem readSlice_leBytes32_88 {bs : List (BitVec 8)} (hlen : bs.length = 152) :
    AtomSep.Pure.readSlice bs 0x88 4 = leBytes32 (word32OfBytesLE bs 0x88) := by
  unfold AtomSep.Pure.readSlice
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]

theorem sigAction_readSlice_handler (sa : SigAction) :
    AtomSep.Pure.readSlice (SigAction.toBytes sa) 0 8 = leBytes64 sa.handler := by
  unfold SigAction.toBytes AtomSep.Pure.readSlice
  simp only [List.drop_zero, List.append_assoc, List.take_append, AtomSep.Pure.leBytes64_length,
    Nat.sub_self, Nat.zero_sub, List.take_zero, List.append_nil]
  exact List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes64_length _))

theorem sigAction_readSlice_flags (sa : SigAction) :
    AtomSep.Pure.readSlice (SigAction.toBytes sa) 8 8 = leBytes64 sa.flags := by
  unfold SigAction.toBytes AtomSep.Pure.readSlice
  have h8 : (leBytes64 sa.handler).length = 8 := AtomSep.Pure.leBytes64_length _
  simp only [List.append_assoc, List.drop_append, h8, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (Nat.le_of_eq h8), List.nil_append, List.take_append,
    AtomSep.Pure.leBytes64_length, Nat.zero_sub, List.take_zero, List.append_nil]
  exact List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes64_length _))

theorem sigAction_split_mask (addr : BitVec 64) (sa : SigAction) :
    ptsTo addr .full (SigAction.toBytes sa) =
      (ptsTo addr .full (leBytes64 sa.handler ++ leBytes64 sa.flags ++ leBytes64 sa.restorer) ∗
       ptsTo (addr + 24#64) .full (leBytes64 sa.mask)) := by
  have heq : SigAction.toBytes sa =
      (leBytes64 sa.handler ++ leBytes64 sa.flags ++ leBytes64 sa.restorer) ++ leBytes64 sa.mask := by
    unfold SigAction.toBytes; simp [List.append_assoc]
  have h24 : (leBytes64 sa.handler ++ leBytes64 sa.flags ++ leBytes64 sa.restorer).length = 24 := by
    simp [AtomSep.Pure.leBytes64_length]
  rw [heq, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), h24]

theorem sigAction_toBytes_length (sa : SigAction) : (SigAction.toBytes sa).length = 32 := by
  unfold SigAction.toBytes; simp [AtomSep.Pure.leBytes64_length]

/-! ## 2. V4 Callee & Syscall Contracts -/

/-- V4 contract for fast-path `__syscall_ret(v)` (`v < syscallErrThreshold`), returning `v`. -/
@[expose] def syscallRetFastV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => ∃ₛ v : BitVec 64, ⌜args = [.int .w64 v] ∧ v < syscallErrThreshold⌝
  post := fun args rets => ∃ₛ v : BitVec 64, ⌜args = [.int .w64 v] ∧ rets = [.int .w64 v]⌝

theorem fnSpecAt_syscallRetFast {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    libcSigactionCodeCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) syscallRetFastV4Spec) := by
  have hOk : AbiCallOk onExit (pl.symAddr "__syscall_ret") (libcSigactionCodeCtx pl)
      syscallRetOkSpec :=
    AbiCallOk.mono_ctx (by unfold libcSigactionCodeCtx; sep_cancel)
      (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (abiSpec := syscallRetOkSpec)
    rfl rfl (by decide) ?_ ?_ hOk
  · intro rb
    rw [cc1_1_args_eq]; dsimp only [syscallRetFastV4Spec, syscallRetOkSpec]
    refine sepExists_elim fun v => pure_elim fun ⟨h, hlt⟩ => ?_
    cases h
    exact pure_intro hlt
  · intro rb rb'
    rw [cc1_1_args_eq, cc1_1_rets_eq]; dsimp only [syscallRetFastV4Spec, syscallRetOkSpec]
    refine pure_elim fun hx0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_intro ⟨rfl, by rw [hx0]⟩

/-- V4 contract for `memcpy(dst, src, 8)` into uninitialized `dst`. -/
@[expose] def memcpyUninit8V4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ dst src : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 8#64] ∧
        srcBs.length = 8 ∧ dst.toNat + 8 ≤ 2 ^ 64 ∧ src.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 8 ∗ ptsTo src dq srcBs
  post := fun args rets =>
    ∃ₛ dst src len : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 len] ∧ rets = [.int .w64 dst]⌝ ∗
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs

theorem fnSpecAt_memcpyUninit8 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    libcSigactionCodeCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyUninit8V4Spec dq srcBs)) := by
  have hOk : AbiCallOk onExit (pl.symAddr "memcpy") (libcSigactionCodeCtx pl)
      (memcpyUninitSpec dq srcBs) :=
    AbiCallOk.mono_ctx (by unfold libcSigactionCodeCtx; sep_cancel)
      (memcpy_uninit_sym_ok (onExit := onExit) (pl := pl) dq srcBs hsym_memcpy)
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
    (abiSpec := memcpyUninitSpec dq srcBs) rfl rfl (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    rw [cc3_1_args_eq]; dsimp only [memcpyUninit8V4Spec, memcpyUninitSpec]
    refine sepExists_elim fun dst => sepExists_elim fun src =>
      pure_sepConj_elim_left fun ⟨hargs, hlen, hdst, hsrc⟩ => ?_
    rw [cc3_val_eq_iff] at hargs
    rcases hargs with ⟨hx0, hx1, hx2⟩
    rw [hx0, hx1, hx2]
    refine pure_sepConj_intro_left ⟨by simp [hlen], by simpa using hdst, by simpa using hsrc⟩
      (Entails.refl _)
  · intro rb rb'
    rw [cc3_1_args_eq, cc3_1_rets_eq]; dsimp only [memcpyUninit8V4Spec, memcpyUninitSpec]
    refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hx0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    refine pure_sepConj_intro_left ⟨rfl, by rw [hx0]⟩ (Entails.refl _)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigprocmask(SIG_UNBLOCK, setPtr, NULL, 8)` on `0#64` mask. -/
@[expose] def svcSigprocmaskUnblockV4Spec (dq : Dfrac) (setBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ setPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGPROCMASK, .int .w64 1#64, .int .w64 setPtr,
               .int .w64 0#64, .int .w64 8#64] ∧
        setPtr ≠ 0#64 ∧ setBs.length = 8 ∧
        (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64⌝ ∗
      sigMaskOwn 0#64 ∗ ptsTo setPtr dq setBs
  post := fun args rets =>
    ∃ₛ setPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGPROCMASK, .int .w64 1#64, .int .w64 setPtr,
               .int .w64 0#64, .int .w64 8#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigMaskOwn 0#64 ∗ ptsTo setPtr dq setBs

private theorem svc5_val_eq_iff {a8 a0 a1 a2 a3 b8 b0 b1 b2 b3 : BitVec 64} :
    ([.int .w64 a8, .int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3] : List Val) =
      [.int .w64 b8, .int .w64 b0, .int .w64 b1, .int .w64 b2, .int .w64 b3] ↔
    a8 = b8 ∧ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem sepConj_sepExists_r {α : Type _} (P : SepProp) (Q : α → SepProp) :
    (P ∗ ∃ₛ x, Q x) = ∃ₛ x, P ∗ Q x := by
  rw [sepConj_comm, sepExists_sepConj_left]
  congr 1; funext x; exact sepConj_comm _ _

theorem svc20_sigprocmask_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {setBs : List (BitVec 8)}
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        (svcSigprocmaskUnblockV4Spec dq setBs).pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          (svcSigprocmaskUnblockV4Spec dq setBs).post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcSigprocmaskUnblockV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun setPtr => Reaches.mono_pre
    (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
        [.int .w64 SYS_RT_SIGPROCMASK, .int .w64 1#64, .int .w64 setPtr,
         .int .w64 0#64, .int .w64 8#64] ∧
      setPtr ≠ 0#64 ∧ setBs.length = 8 ∧
      (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64⌝ ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ sigMaskOwn 0#64 ∗ ptsTo setPtr dq setBs))
    (by sep_perm) (Reaches.pure_left fun ⟨hargs, hne, hlen, hnoabrt⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  have hstep := Reaches.step_sys_rt_sigprocmask_unblock_nonabrt (onExit := onExit)
    (pc := pc0) (rb := rb) (mask := 0#64) (dq := dq) (setBs := setBs)
    hAl hx8 (by rw [hx0]; rfl) (by rw [hx1]; exact hne) hlen hx2 hx3 hnoabrt
  refine Reaches.conseq (by rw [hx1]; sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗
      sigMaskOwn (0#64 &&& ~~~word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
      ptsTo rb.x1 dq setBs)) (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ setPtr)
  rw [BitVec.zero_and, BitVec.zero_and, hx8, hx0, hx1, hx2, hx3]
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigaction(sig, NULL, NULL, 8)`. -/
@[expose] def svcRtSigactionQueryNullV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ sig64 : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
               .int .w64 0#64, .int .w64 8#64] ∧
        ValidMuslSignum (sig64.truncate 32)⌝
  post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝

theorem svc21_query_null_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        svcRtSigactionQueryNullV4Spec.pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          svcRtSigactionQueryNullV4Spec.post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcRtSigactionQueryNullV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun sig64 => Reaches.mono_pre
    (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
        [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
         .int .w64 0#64, .int .w64 8#64] ∧
      ValidMuslSignum (sig64.truncate 32)⌝ ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0))
    (by sep_perm) (Reaches.pure_left fun ⟨hargs, hvalid⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  have hstep := Reaches.step_sys_rt_sigaction_query_null (onExit := onExit)
    (pc := pc0) (rb := rb) hAl hx8 (by rw [hx0]; exact hvalid.sle_zero_false)
    (by rw [hx0]; exact hvalid.2.1) hx1 hx2 hx3
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗ emp)) (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  exact sepConj_mono_right _ (pure_intro rfl)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigaction(sig, NULL, oldPtr, 8)`. -/
@[expose] def svcRtSigactionQueryOldV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ sig64 oldPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
               .int .w64 oldPtr, .int .w64 8#64] ∧
        ValidMuslSignum (sig64.truncate 32) ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit oldPtr 32
  post := fun args rets =>
    ∃ₛ sig64 oldPtr : BitVec 64, ∃ₛ oldSa : SigAction,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
               .int .w64 oldPtr, .int .w64 8#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      ptsTo oldPtr .full (SigAction.toBytes oldSa)

theorem svc21_query_old_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        svcRtSigactionQueryOldV4Spec.pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          svcRtSigactionQueryOldV4Spec.post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcRtSigactionQueryOldV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun sig64 => Reaches.exists_left fun oldPtr => Reaches.mono_pre
    (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
        [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
         .int .w64 oldPtr, .int .w64 8#64] ∧
      ValidMuslSignum (sig64.truncate 32) ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        ptsToUninit oldPtr 32))
    (by sep_perm) (Reaches.pure_left fun ⟨hargs, hvalid, hne, hnw⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  have hstep := Reaches.step_sys_rt_sigaction_query_old (onExit := onExit)
    (pc := pc0) (rb := rb) hAl hx8 (by rw [hx0]; exact hvalid.sle_zero_false)
    (by rw [hx0]; exact hvalid.2.1) hx1 (by rw [hx2]; exact hne) (by rw [hx2]; exact hnw) hx3
  refine Reaches.conseq (by rw [hx2]; sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (by simp only [sepConj_sepExists_r, sepExists_sepConj_left]; exact Entails.refl _) ?_
  refine sepExists_elim fun oldSa => ?_
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 .full (SigAction.toBytes oldSa))) (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ sig64)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine Entails.trans ?_ (sepExists_intro _ oldSa)
  rw [hx8, hx0, hx1, hx2, hx3]
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigaction(sig, NULL, oldPtr, 8)` under `sigActionsOwn acts`. -/
@[expose] def svcRtSigactionQueryOldOwnV4Spec (acts : BitVec 32 → SigAction) :
    V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ sig64 oldPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
               .int .w64 oldPtr, .int .w64 8#64] ∧
        ValidMuslSignum (sig64.truncate 32) ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      sigActionsOwn acts ∗ ptsToUninit oldPtr 32
  post := fun args rets =>
    ∃ₛ sig64 oldPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
               .int .w64 oldPtr, .int .w64 8#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn acts ∗ ptsTo oldPtr .full (SigAction.toBytes (acts (sig64.truncate 32)))

theorem svc21_query_old_own_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {acts : BitVec 32 → SigAction}
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        (svcRtSigactionQueryOldOwnV4Spec acts).pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          (svcRtSigactionQueryOldOwnV4Spec acts).post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcRtSigactionQueryOldOwnV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun sig64 => Reaches.exists_left fun oldPtr => Reaches.mono_pre
    (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
        [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 0#64,
         .int .w64 oldPtr, .int .w64 8#64] ∧
      ValidMuslSignum (sig64.truncate 32) ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        sigActionsOwn acts ∗ ptsToUninit oldPtr 32))
    (by sep_perm) (Reaches.pure_left fun ⟨hargs, hvalid, hne, hnw⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  have hstep := Reaches.step_sys_rt_sigaction_query_old_own (onExit := onExit)
    (pc := pc0) (rb := rb) (acts := acts) hAl hx8
    (by rw [hx0]; exact hvalid.sle_zero_false) (by rw [hx0]; exact hvalid.2.1)
    hx1 (by rw [hx2]; exact hne) (by rw [hx2]; exact hnw) hx3
  refine Reaches.conseq (by rw [hx2]; sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗
      sigActionsOwn acts ∗ ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32)))))
    (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ sig64)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  rw [hx8, hx0, hx1, hx2, hx3]
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigaction(sig, ksaPtr, NULL, 8)`. -/
@[expose] def svcRtSigactionSetNullV4Spec (acts : BitVec 32 → SigAction)
    (ksaBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ sig64 actPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
               .int .w64 0#64, .int .w64 8#64] ∧
        actPtr ≠ 0#64 ∧ actPtr.toNat + 32 ≤ 2 ^ 64 ∧
        ValidRtSigactionSet (sig64.truncate 32) ksaBs ∧
        sig64.truncate 32 ≠ LINUX_SIGABRT⌝ ∗
      sigActionsOwn acts ∗ ptsTo actPtr .full ksaBs
  post := fun args rets =>
    ∃ₛ sig64 actPtr : BitVec 64, ∃ₛ newSa : SigAction,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
               .int .w64 0#64, .int .w64 8#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn (updateSigActions acts (sig64.truncate 32) newSa) ∗
      ptsTo actPtr .full ksaBs

theorem svc21_set_null_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {acts : BitVec 32 → SigAction} {ksaBs : List (BitVec 8)}
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        (svcRtSigactionSetNullV4Spec acts ksaBs).pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          (svcRtSigactionSetNullV4Spec acts ksaBs).post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcRtSigactionSetNullV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun sig64 => Reaches.exists_left fun actPtr => Reaches.mono_pre
    (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
        [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
         .int .w64 0#64, .int .w64 8#64] ∧
      actPtr ≠ 0#64 ∧ actPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ValidRtSigactionSet (sig64.truncate 32) ksaBs ∧
      sig64.truncate 32 ≠ LINUX_SIGABRT⌝ ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        sigActionsOwn acts ∗ ptsTo actPtr .full ksaBs))
    (by sep_perm) (Reaches.pure_left fun ⟨hargs, hne, hnw, hvalid, hnoabrt⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  have hstep := Reaches.step_sys_rt_sigaction_set_null (onExit := onExit)
    (pc := pc0) (rb := rb) (acts := acts) (dq := .full) (actBs := ksaBs)
    hAl hx8 (by rw [hx1]; exact hne) (by rw [hx1]; exact hnw)
    (by rw [hx0]; exact hvalid) hx2 hx3 (Or.inl (by rw [hx0]; exact hnoabrt))
  refine Reaches.conseq (by rw [hx1]; sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗
      sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate ksaBs)) ∗
      ptsTo rb.x1 .full ksaBs)) (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ sig64)
  refine Entails.trans ?_ (sepExists_intro _ actPtr)
  refine Entails.trans ?_ (sepExists_intro _ (evalRtSigactionUpdate ksaBs))
  rw [hx8, hx0, hx1, hx2, hx3]
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-- V4 syscall spec for `SVC #0` `SYS_rt_sigaction(sig, ksaPtr, oldPtr, 8)`, accepting `KsaOldSlot oldPtr`. -/
@[expose] def svcRtSigactionSetOldV4Spec (acts : BitVec 32 → SigAction)
    (ksaBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ∃ₛ sig64 actPtr oldPtr : BitVec 64,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
               .int .w64 oldPtr, .int .w64 8#64] ∧
        actPtr ≠ 0#64 ∧ actPtr.toNat + 32 ≤ 2 ^ 64 ∧
        oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64 ∧
        ValidRtSigactionSet (sig64.truncate 32) ksaBs ∧
        sig64.truncate 32 ≠ LINUX_SIGABRT⌝ ∗
      sigActionsOwn acts ∗ ptsTo actPtr .full ksaBs ∗ KsaOldSlot oldPtr
  post := fun args rets =>
    ∃ₛ sig64 actPtr oldPtr : BitVec 64, ∃ₛ newSa : SigAction,
      ⌜args = [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
               .int .w64 oldPtr, .int .w64 8#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn (updateSigActions acts (sig64.truncate 32) newSa) ∗
      ptsTo actPtr .full ksaBs ∗
      ptsTo oldPtr .full (SigAction.toBytes (acts (sig64.truncate 32)))

theorem svc21_set_old_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {acts : BitVec 32 → SigAction} {ksaBs : List (BitVec 8)}
    (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64) (hAl : pc0.toNat % 4 = 0) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        (svcRtSigactionSetOldV4Spec acts ksaBs).pre
          ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          (svcRtSigactionSetOldV4Spec acts ksaBs).post
            ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
            [.int .w64 r]) := by
  rw [svc5_args_eq]; dsimp only [svcRtSigactionSetOldV4Spec]
  refine Reaches.mono_pre (by simp only [sepConj_sepExists_r]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun sig64 => Reaches.exists_left fun actPtr =>
    Reaches.exists_left fun oldPtr => Reaches.mono_pre
      (P' := ⌜([.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] : List Val) =
          [.int .w64 SYS_RT_SIGACTION, .int .w64 sig64, .int .w64 actPtr,
           .int .w64 oldPtr, .int .w64 8#64] ∧
        actPtr ≠ 0#64 ∧ actPtr.toNat + 32 ≤ 2 ^ 64 ∧
        oldPtr ≠ 0#64 ∧ oldPtr.toNat + 32 ≤ 2 ^ 64 ∧
        ValidRtSigactionSet (sig64.truncate 32) ksaBs ∧
        sig64.truncate 32 ≠ LINUX_SIGABRT⌝ ∗
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          sigActionsOwn acts ∗ ptsTo actPtr .full ksaBs ∗ KsaOldSlot oldPtr))
      (by sep_perm) (Reaches.pure_left fun ⟨hargs, hane, hanw, hone, honw, hvalid, hnoabrt⟩ => ?_)
  rw [svc5_val_eq_iff] at hargs
  rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3⟩
  refine Reaches.bupd_left
    (Entails.trans (Q := KsaOldSlot oldPtr ∗
      (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        sigActionsOwn acts ∗ ptsTo actPtr .full ksaBs)) (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (ksaOldSlot_to_uninit oldPtr)) (bupd_frame_r _ _))) ?_
  have hstep := Reaches.step_sys_rt_sigaction_set_old (onExit := onExit)
    (pc := pc0) (rb := rb) (acts := acts) (dq := .full) (actBs := ksaBs)
    hAl hx8 (by rw [hx1]; exact hane) (by rw [hx1]; exact hanw)
    (by rw [hx0]; exact hvalid) (by rw [hx2]; exact hone) (by rw [hx2]; exact honw)
    hx3 (Or.inl (by rw [hx0]; exact hnoabrt))
  refine Reaches.conseq (by rw [hx1, hx2]; sep_perm) (fun pc' => ?_)
    (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) hstep)
  refine Entails.trans (Q := ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
    (regsOwn { rb with x0 := 0#64 } ∗
      sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate ksaBs)) ∗
      ptsTo rb.x1 .full ksaBs ∗
      ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32)))))
    (by sep_cancel) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ sig64)
  refine Entails.trans ?_ (sepExists_intro _ actPtr)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine Entails.trans ?_ (sepExists_intro _ (evalRtSigactionUpdate ksaBs))
  rw [hx8, hx0, hx1, hx2, hx3]
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-! ## 3. Bottom-Up V4 Block Proofs for `libcSigaction_l2` -/

section Blocks

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {post tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

/-- Block 19 (`+0x16c`): sign-extend `0#64`, call `__syscall_ret(0#64)`, and return `0#64`. -/
theorem wp_blk19_ret0 {P : SepProp}
    (hRet : envCtx.calls 2 3 syscallRetFastV4Spec)
    (hPost : P ⊢ post [.int .w64 0#64]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      19 [.int .w64 0#64] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[19]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine call_ret64_erased (spec := syscallRetFastV4Spec) (F := P)
    (postBody := fun rv => ⌜rv = 0#64⌝) hRet ?_ ?_ ?_ ?_
  · refine Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono_left P ?_)
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine pure_intro ⟨?_, by decide⟩
    decide
  · intro rv
    dsimp only [syscallRetFastV4Spec, envGetList, List.map_cons, List.map_nil, envGet]
    refine sepExists_elim fun v => pure_elim fun ⟨ha, hr⟩ => ?_
    have h0 : ((0#64 : BitVec 64) <<< 32).sshiftRight 32 = 0#64 := by decide
    simp only [h0] at ha
    cases ha
    exact pure_intro (by cases hr; rfl)
  · intro rets hne
    dsimp only [syscallRetFastV4Spec]
    refine sepExists_elim fun v => pure_elim fun ⟨_, hr⟩ => ?_
    exact pure_intro (hne v hr)
  · intro rv
    refine pure_sepConj_elim_left fun hrv => ?_
    subst hrv
    exact wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) hPost)

/-- Block 20 (`+0x184`): unpack `ksa_old` (`ab 0 + 32#64`) into `oldact` (`+0..16`, `+0x88..0x8c`)
    via `oldSa.handler`, `oldSa.flags`, and `memcpy` of `oldSa.mask`, then branch to Block 19. -/
theorem wp_blk20_copy_old {oldact : BitVec 64} {oldSa : SigAction} {R : SepProp}
    (hRet : envCtx.calls 2 3 syscallRetFastV4Spec)
    (hMemcpy1a0 : envCtx.calls 3 7 (memcpyUninit8V4Spec .full (leBytes64 oldSa.mask)))
    (hold_nw : oldact.toNat + 152 ≤ 2 ^ 64)
    (hab56_nw : (ab 0 + 56#64).toNat + 8 ≤ 2 ^ 64)
    (hPost : (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
        ptsTo oldact .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
        ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗ R) ⊢
      post [.int .w64 0#64]) :
    (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
      ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4 ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      20 [.int .w64 8#64, .int .w64 (ab 0 + 32#64), .int .w64 0#64, .int .w64 oldact] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[20]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hlen32 := sigAction_toBytes_length oldSa
  have h16 : ptsToUninit oldact 16 = (ptsToUninit oldact 8 ∗ ptsToUninit (oldact + 8#64) 8) := by
    have h := ptsToUninit_add (addr := oldact) (n := 8) (m := 8) (by decide)
    exact h
  rw [h16]
  refine load_u64_slice_erased (base := ab 0 + 32#64) (idx := 0) (v := oldSa.handler)
    (by simp [envGet, BitVec.add_zero]) (by omega) (sigAction_readSlice_handler oldSa) ?_
  refine Entails.trans (Q := ptsToUninit oldact 8 ∗
      (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
        ptsToUninit (oldact + 8#64) 8 ∗ ptsToUninit (oldact + 0x88#64) 4 ∗ R))
    (by sep_perm) ?_
  refine store_u64_uninit_erased (addr := oldact) (v := oldSa.handler) rfl rfl ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
      (ptsTo oldact .full (leBytes64 oldSa.handler) ∗
        ptsToUninit (oldact + 8#64) 8 ∗ ptsToUninit (oldact + 0x88#64) 4 ∗ R))
    (by sep_perm) ?_
  refine load_u64_slice_erased (base := ab 0 + 32#64) (idx := 8) (v := oldSa.flags)
    (by simp [envGet, BitVec.add_assoc]) (by omega) (sigAction_readSlice_flags oldSa) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (oldact + 0x88#64) 4 ∗
      (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
        ptsTo oldact .full (leBytes64 oldSa.handler) ∗ ptsToUninit (oldact + 8#64) 8 ∗ R))
    (by sep_perm) ?_
  refine store_u32_uninit_erased (addr := oldact + 0x88#64) (v := oldSa.flags.truncate 32)
    (by simp [envGet]) rfl ?_
  wp_erased_pure
  have hsrc56' : ab 0 + 32#64 + 24#64 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hold8_nw : (oldact + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    have hlt := oldact.isLt
    rw [BitVec.toNat_add]; change (oldact.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [sigAction_split_mask (ab 0 + 32#64) oldSa]
  refine call_ret64_erased (spec := memcpyUninit8V4Spec .full (leBytes64 oldSa.mask))
    (F := ptsTo (ab 0 + 32#64) .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.flags ++ leBytes64 oldSa.restorer) ∗
      ptsTo oldact .full (leBytes64 oldSa.handler) ∗
      ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗ R)
    (postBody := fun _ =>
      ptsTo (oldact + 8#64) .full (leBytes64 oldSa.mask) ∗
      ptsTo (ab 0 + 32#64 + 24#64) .full (leBytes64 oldSa.mask))
    hMemcpy1a0 ?_ ?_ ?_ ?_
  · refine Entails.trans (Q := (ptsToUninit (oldact + 8#64) 8 ∗
        ptsTo (ab 0 + 32#64 + 24#64) .full (leBytes64 oldSa.mask)) ∗
        (ptsTo (ab 0 + 32#64) .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.flags ++ leBytes64 oldSa.restorer) ∗
          ptsTo oldact .full (leBytes64 oldSa.handler) ∗
          ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗ R))
      (by sep_perm) (sepConj_mono_left _ ?_)
    dsimp only [memcpyUninit8V4Spec]
    refine Entails.trans ?_ (sepExists_intro _ (oldact + 8#64))
    refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 32#64 + 24#64))
    refine pure_sepConj_intro_left ⟨?_, AtomSep.Pure.leBytes64_length _, hold8_nw,
      by rw [hsrc56']; exact hab56_nw⟩ (Entails.refl _)
    simp only [envGetList, List.map_cons, List.map_nil]
    simp [envGet]
  · intro rv
    dsimp only [memcpyUninit8V4Spec]
    refine sepExists_elim fun dst => sepExists_elim fun src => sepExists_elim fun len =>
      pure_sepConj_elim_left fun ⟨hargs, _⟩ => ?_
    simp only [envGetList, List.map_cons, List.map_nil] at hargs
    simp [envGet] at hargs
    rcases hargs with ⟨hd, hs, _⟩
    rw [← hd, ← hs, hsrc56']; exact Entails.refl _
  · intro rets hne
    dsimp only [memcpyUninit8V4Spec]
    refine sepExists_elim fun dst => sepExists_elim fun src => sepExists_elim fun len =>
      pure_sepConj_elim_left fun ⟨_, hr⟩ => ?_
    exact Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne dst hr))
  · intro _
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
    refine wp_blk19_ret0 hRet ?_
    refine Entails.trans ?_ hPost
    have h8 : (leBytes64 oldSa.handler).length = 8 := AtomSep.Pure.leBytes64_length _
    rw [sigAction_split_mask (ab 0 + 32#64) oldSa,
        ptsTo_append (addr := oldact) (by simp [AtomSep.Pure.leBytes64_length]), h8]
    change _ ⊢ (ptsTo (ab 0 + 32#64) .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.flags ++ leBytes64 oldSa.restorer) ∗
      ptsTo (ab 0 + 32#64 + 24#64) .full (leBytes64 oldSa.mask)) ∗
      (ptsTo oldact .full (leBytes64 oldSa.handler) ∗ ptsTo (oldact + 8#64) .full (leBytes64 oldSa.mask)) ∗
      ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗ R
    sep_perm

/-- Block 18 (`+0x140`, `oldact = 0#64`): invoke `SYS_rt_sigaction(x21, actArg, 0, 8)` and branch
    to Block 19 (`__syscall_ret(0#64)`). -/
theorem wp_blk18_null {actArg x21 : BitVec 64} {svcSpec : V4CallSpec SepProp} {P F PostBody : SepProp}
    (hSvc : envCtx.calls 21 1 svcSpec)
    (hRet : envCtx.calls 2 3 syscallRetFastV4Spec)
    (hPre : P ⊢ svcSpec.pre [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 0#64, .int .w64 8#64] ∗ F)
    (hPostSvc : ∀ rv : BitVec 64,
      svcSpec.post [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 0#64, .int .w64 8#64] [.int .w64 rv] ⊢ ⌜rv = 0#64⌝ ∗ PostBody)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      svcSpec.post [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 0#64, .int .w64 8#64] rets ⊢ ⌜False⌝)
    (hDone : (PostBody ∗ F) ⊢ post [.int .w64 0#64]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      18 [.int .w64 actArg, .int .w64 0#64, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[18]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine call_ret64_erased (spec := svcSpec) (F := F) (postBody := fun rv => ⌜rv = 0#64⌝ ∗ PostBody)
    hSvc ?_ ?_ ?_ ?_
  · simp [envGetList, envGet, BitVec.zero_or]; exact hPre
  · intro rv; simp [envGetList, envGet, BitVec.zero_or]; exact hPostSvc rv
  · intro rets hne; simp [envGetList, envGet, BitVec.zero_or]; exact hPostOther rets hne
  · intro rv
    refine Entails.trans (Q := ⌜rv = 0#64⌝ ∗ (PostBody ∗ F)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hrv => ?_
    subst hrv
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
    · intro h
      simp [envGet] at h
    · intro _
      simp [envGetList, envGet]
      exact wp_blk19_ret0 hRet hDone

/-- Block 18 (`+0x140`, `oldact ≠ 0#64`): invoke `SYS_rt_sigaction(x21, actArg, ab 0 + 32#64, 8)`
    and branch to Block 20 to copy `oldSa` into `oldact`. -/
theorem wp_blk18_old {actArg oldact x21 : BitVec 64} {svcSpec : V4CallSpec SepProp} {P F : SepProp}
    {oldSaPred : SigAction → SepProp}
    (hold_ne : oldact ≠ 0#64)
    (hSvc : envCtx.calls 21 1 svcSpec)
    (hPre : P ⊢ svcSpec.pre [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 (ab 0 + 32#64), .int .w64 8#64] ∗ F)
    (hPostSvc : ∀ rv : BitVec 64,
      svcSpec.post [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 (ab 0 + 32#64), .int .w64 8#64] [.int .w64 rv] ⊢
        ⌜rv = 0#64⌝ ∗ ∃ₛ oldSa : SigAction, oldSaPred oldSa)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      svcSpec.post [.int .w64 SYS_RT_SIGACTION, .int .w64 x21, .int .w64 actArg,
        .int .w64 (ab 0 + 32#64), .int .w64 8#64] rets ⊢ ⌜False⌝)
    (hBlk20 : ∀ oldSa : SigAction, (oldSaPred oldSa ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
        20 [.int .w64 8#64, .int .w64 (ab 0 + 32#64), .int .w64 0#64, .int .w64 oldact]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      18 [.int .w64 actArg, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[18]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hNeTrue : (oldact != 0#64) = true := by
    simp [hold_ne]
  refine call_ret64_erased (spec := svcSpec) (F := F)
    (postBody := fun rv => ⌜rv = 0#64⌝ ∗ ∃ₛ oldSa : SigAction, oldSaPred oldSa)
    hSvc ?_ ?_ ?_ ?_
  · simp [envGetList, envGet, BitVec.zero_or, hNeTrue]; exact hPre
  · intro rv; simp [envGetList, envGet, BitVec.zero_or, hNeTrue]; exact hPostSvc rv
  · intro rets hne; simp [envGetList, envGet, BitVec.zero_or, hNeTrue]; exact hPostOther rets hne
  · intro rv
    refine Entails.trans (Q := ⌜rv = 0#64⌝ ∗ ((∃ₛ oldSa : SigAction, oldSaPred oldSa) ∗ F))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hrv => ?_
    subst hrv
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun oldSa => ?_
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
    · intro _
      simp [envGetList, envGet]
      exact hBlk20 oldSa
    · intro h
      simp [envGet, hNeTrue] at h

/-- Block 17 (`+0x100`): assemble 32-byte `struct k_sigaction` at `ab 0`, copy `sa_mask` via
    `memcpy`, and branch to Block 18 with `x1 = ab 0`. -/
theorem wp_blk17_assemble_ksa {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {flags64 act oldact x21 : BitVec 64} {R : SepProp}
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ ptsTo act dqAct actBs ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      17 [.int .w64 flags64, .int .w64 act, .int .w64 (word64OfBytesLE actBs 0),
          .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[17]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  rw [split_uninit32_4x8 (ab 0)]
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (ab 0) 8 ∗
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsTo act dqAct actBs ∗ R)) (by sep_perm) ?_
  refine store_u64_uninit_erased (addr := ab 0) (v := word64OfBytesLE actBs 0)
    (by simp [envGet]) rfl ?_
  wp_erased_pure
  let flags' : BitVec 64 :=
    evalBinOp .ashr .w64 (evalBinOp .shl .w64
      ((evalBinOp .or .w32 (flags64.truncate 32) 0x04000000#32).zeroExtend 64) 0x20#64) 0x20#64
  refine Entails.trans (Q := ptsToUninit (ab 0 + 8#64) 8 ∗
      (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE actBs 0)) ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsTo act dqAct actBs ∗ R)) (by sep_perm) ?_
  refine store_u64_uninit_erased (addr := ab 0 + 8#64) (v := flags')
    (by simp [envGet]) rfl ?_
  wp_erased_pure
  let restorer : BitVec 64 :=
    if evalCmpPred .ne .w64 (evalBinOp .and .w64 flags64 4#64) 0#64 then
      evalBinOp .add .w64 (evalBinOp .and .w64 (envCtx.symAddr 15) 0xfffffffffffff000#64)
        (evalBinOp .and .w64 (envCtx.symAddr 15) 0xfff#64)
    else
      evalBinOp .add .w64 (evalBinOp .and .w64 (envCtx.symAddr 14) 0xfffffffffffff000#64)
        (evalBinOp .and .w64 (envCtx.symAddr 14) 0xfff#64)
  refine Entails.trans (Q := ptsToUninit (ab 0 + 16#64) 8 ∗
      (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE actBs 0)) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 flags') ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsTo act dqAct actBs ∗ R)) (by sep_perm) ?_
  refine store_u64_uninit_erased (addr := ab 0 + 16#64) (v := restorer)
    (by simp [envGet]) rfl ?_
  have hact_len : actBs.length = 152 := hvalid.1
  have hmask_len : ((actBs.drop 8).take 8).length = 8 := by simp [hact_len]
  have hact8_nw : (act + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    have hlt := act.isLt
    rw [BitVec.toNat_add]; change (act.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [ptsTo_split_actBs_8_8 act dqAct actBs hact_len]
  refine call_ret64_erased (spec := memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8))
    (F := ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE actBs 0)) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 flags') ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 restorer) ∗
      ptsTo act dqAct (actBs.take 8) ∗ ptsTo (act + 16#64) dqAct (actBs.drop 16) ∗ R)
    (postBody := fun _ =>
      ptsTo (ab 0 + 24#64) .full ((actBs.drop 8).take 8) ∗
      ptsTo (act + 8#64) dqAct ((actBs.drop 8).take 8))
    hMemcpy138 ?_ ?_ ?_ ?_
  · refine Entails.trans (Q := (ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsTo (act + 8#64) dqAct ((actBs.drop 8).take 8)) ∗
        (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE actBs 0)) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 flags') ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 restorer) ∗
          ptsTo act dqAct (actBs.take 8) ∗ ptsTo (act + 16#64) dqAct (actBs.drop 16) ∗ R))
      (by sep_perm) (sepConj_mono_left _ ?_)
    dsimp only [memcpyUninit8V4Spec]
    refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 24#64))
    refine Entails.trans ?_ (sepExists_intro _ (act + 8#64))
    refine pure_sepConj_intro_left ⟨?_, hmask_len, hab24_nw, hact8_nw⟩ (Entails.refl _)
    simp only [envGetList, List.map_cons, List.map_nil, envGet]; rfl
  · intro rv
    dsimp only [memcpyUninit8V4Spec]
    refine sepExists_elim fun dst => sepExists_elim fun src => sepExists_elim fun len =>
      pure_sepConj_elim_left fun ⟨hargs, _⟩ => ?_
    simp only [envGetList, List.map_cons, List.map_nil, envGet, 
      List.cons.injEq, and_true] at hargs
    rcases hargs with ⟨hd, hs, _⟩
    have hd' : ab 0 + 24#64 = dst := by simpa using hd
    have hs' : act + 8#64 = src := by simpa using hs
    rw [← hd', ← hs']; exact Entails.refl _
  · intro rets hne
    dsimp only [memcpyUninit8V4Spec]
    refine sepExists_elim fun dst => sepExists_elim fun src => sepExists_elim fun len =>
      pure_sepConj_elim_left fun ⟨_, hr⟩ => ?_
    exact Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne dst hr))
  · intro _
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
    simp only [envGetList, List.map_cons, List.map_nil]; dsimp [envGet]
    simp only [BitVec.zero_or]
    let ksaBs := leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags' ++
      leBytes64 restorer ++ (actBs.drop 8).take 8
    refine Entails.trans ?_ (hBlk18 ksaBs (toKernel_maskSlice hvalid flags' restorer))
    rw [ptsTo_split_actBs_8_8 act dqAct actBs hact_len]
    refine Entails.trans (Q :=
      (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE actBs 0)) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 flags') ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 restorer) ∗
       ptsTo (ab 0 + 24#64) .full ((actBs.drop 8).take 8)) ∗
      ((ptsTo act dqAct (actBs.take 8) ∗
        ptsTo (act + 8#64) dqAct ((actBs.drop 8).take 8) ∗
        ptsTo (act + 16#64) dqAct (actBs.drop 16)) ∗ R)) (by sep_perm) ?_
    exact sepConj_mono_left _ (ptsTo_join_ksa32 (ab 0) _ _ _ hmask_len)

/-- Block 16 (`+0x0fc`): load `sa_flags` at `act + 0x88` and branch to Block 17. -/
theorem wp_blk16_load_flags {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {act oldact x21 : BitVec 64} {R : SepProp}
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ ptsTo act dqAct actBs ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      16 [.int .w64 act, .int .w64 (word64OfBytesLE actBs 0), .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[16]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsTo act dqAct actBs ∗ (ptsToUninit (ab 0) 32 ∗ R)) (by sep_perm) ?_
  refine load_u32_slice_erased (base := act) (idx := 0x88) (v := word32OfBytesLE actBs 0x88)
    (by simp [envGet]) (by have := hvalid.1; omega)
    (readSlice_leBytes32_88 hvalid.1) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  refine Entails.trans (by sep_perm)
    (wp_blk17_assemble_ksa hact_nw hab24_nw hvalid hMemcpy138 hBlk18)

/-- Block 6 (`+0x074`): reload `sa_handler` at `act + 0` and branch to Block 17. -/
theorem wp_blk6_load_handler {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {flags64 act oldact x21 : BitVec 64} {R : SepProp}
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ ptsTo act dqAct actBs ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      6 [.int .w64 flags64, .int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[6]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  refine Entails.trans (Q := ptsTo act dqAct actBs ∗ (ptsToUninit (ab 0) 32 ∗ R)) (by sep_perm) ?_
  refine load_u64_slice_erased (base := act) (idx := 0) (v := word64OfBytesLE actBs 0)
    (by simp [envGet, BitVec.add_zero]) (by have := hvalid.1; omega)
    (readSlice_leBytes64_0 (by have := hvalid.1; omega)) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  refine Entails.trans (by sep_perm)
    (wp_blk17_assemble_ksa hact_nw hab24_nw hvalid hMemcpy138 hBlk18)

/-- Block 15 (`+0x0e4`): set `__eintr_valid_flag = 1`, reload `sa_handler`, and branch to Block 16. -/
theorem wp_blk15_set_eintr {pl : LinkPlacement} {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {act oldact x21 : BitVec 64} {hs0 hs1 unmask eintr : BitVec 32} {R : SepProp}
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      15 [.int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[15]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
      (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗ R)) (by sep_perm) ?_
  refine store_u32_cell_erased (addr := pl.atomAddr eintr_valid_flagAtom.id)
    (oldV := eintr) (newV := 1#32)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      arm64V4Arch, hSym13]; exact adrp_add_lo12_eq _) rfl ?_
  refine Entails.trans (Q := ptsTo act dqAct actBs ∗
      (ptsToUninit (ab 0) 32 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full 1#32 ∗ R)) (by sep_perm) ?_
  refine load_u64_slice_erased (base := act) (idx := 0) (v := word64OfBytesLE actBs 0)
    (by simp [envGet, BitVec.add_zero]) (by have := hvalid.1; omega)
    (readSlice_leBytes64_0 (by have := hvalid.1; omega)) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  refine Entails.trans ?_
    (wp_blk16_load_flags (R := MuslSigactionGlobals pl ∗ R) hact_nw hab24_nw hvalid hMemcpy138 hBlk18)
  refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
      (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full 1#32) ∗ R) (by sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left R
    (pack_muslSigactionGlobals pl ⟨hinv.1, Or.inr rfl⟩ hhs_al hhs_bd hun_al hei_al)))

/-- Block 5 (`+0x06c`): check `SA_RESTART` bit (`0x10000000`) and dispatch to Block 15 or Block 6. -/
theorem wp_blk5_check_restart {pl : LinkPlacement} {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {act oldact x21 : BitVec 64} {hs0 hs1 unmask eintr : BitVec 32} {R : SepProp}
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      5 [.int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[5]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsTo act dqAct actBs ∗
      (ptsToUninit (ab 0) 32 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
  refine load_u32_slice_erased (base := act) (idx := 0x88) (v := word32OfBytesLE actBs 0x88)
    (by simp [envGet]) (by have := hvalid.1; omega)
    (readSlice_leBytes32_88 hvalid.1) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    refine Entails.trans (by sep_perm)
      (wp_blk15_set_eintr hSym13 hinv hhs_al hhs_bd hun_al hei_al
        hact_nw hab24_nw hvalid hMemcpy138 hBlk18)
  · intro _
    refine Entails.trans ?_
      (wp_blk6_load_handler (R := MuslSigactionGlobals pl ∗ R) hact_nw hab24_nw hvalid hMemcpy138 hBlk18)
    refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr) ∗ R) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left R
      (pack_muslSigactionGlobals pl hinv hhs_al hhs_bd hun_al hei_al)))

/-- Block 14 (`+0x0b8`): write `0x300000000#64` to `ab 0 + 32#64`, invoke `SYS_rt_sigprocmask`,
    set `unmask_done = 1`, and branch to Block 5. -/
theorem wp_blk14_unblock_unmask {pl : LinkPlacement} {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {act oldact x21 : BitVec 64} {hs0 hs1 unmask eintr : BitVec 32} {R : SepProp}
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hSvc20 : envCtx.calls 20 1 (svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64)))
    (hab32_ne : ab 0 + 32#64 ≠ 0#64)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
        ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
      ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      14 [.int .w64 act,
          .int .w64 (evalBinOp .and .w64 (envCtx.symAddr 12) 0xfffffffffffff000#64),
          .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[14]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hsp32 : ptsToUninit (ab 0 + 32#64) 32 =
      (ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 32#64 + 8#64) 24) := by
    exact ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 24) (by decide)
  rw [hsp32]
  refine Entails.trans (Q := ptsToUninit (ab 0 + 32#64) 8 ∗
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64 + 8#64) 24 ∗ sigMaskOwn 0#64 ∗
        ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
  refine store_u64_uninit_erased (addr := ab 0 + 32#64) (v := 0x300000000#64)
    (by simp [envGet]) rfl ?_
  refine call_ret64_erased (spec := svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64))
    (F := ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64 + 8#64) 24 ∗
      ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)
    (postBody := fun _ => sigMaskOwn 0#64 ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 0x300000000#64))
    hSvc20 ?_ ?_ ?_ ?_
  · refine Entails.trans (Q := (sigMaskOwn 0#64 ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 0x300000000#64)) ∗
        (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64 + 8#64) 24 ∗
          ptsTo act dqAct actBs ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R))
      (by sep_perm) (sepConj_mono_left _ ?_)
    dsimp only [svcSigprocmaskUnblockV4Spec]
    refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 32#64))
    refine pure_sepConj_intro_left ⟨?_, hab32_ne, by decide, by decide⟩ (Entails.refl _)
    rfl
  · intro rv
    dsimp only [svcSigprocmaskUnblockV4Spec]
    refine sepExists_elim fun sp => pure_sepConj_elim_left fun ⟨hargs, _⟩ => ?_
    simp only [envGetList, List.map_cons, List.map_nil] at hargs
    simp [envGet] at hargs
    rw [← hargs.2]; exact Entails.refl _
  · intro rets hne
    dsimp only [svcSigprocmaskUnblockV4Spec]
    refine sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, hr⟩ => ?_
    exact Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne 0#64 hr))
  · intro _
    wp_erased_pure
    refine Entails.trans (Q := ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 0x300000000#64) ∗
          ptsToUninit (ab 0 + 32#64 + 8#64) 24 ∗ sigMaskOwn 0#64 ∗ ptsTo act dqAct actBs ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
    refine store_u32_cell_erased (addr := pl.atomAddr unmask_doneAtom.id)
      (oldV := unmask) (newV := 1#32)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        arm64V4Arch, hSym12]; exact adrp_add_lo12_eq _) rfl ?_
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
    simp [envGetList, envGet]
    refine Entails.trans ?_
      (wp_blk5_check_restart (hs0 := hs0) (hs1 := hs1) (R := KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗ R)
        hSym13 ⟨Or.inr rfl, hinv.2⟩ hhs_al hhs_bd hun_al hei_al
        hact_nw hab24_nw hvalid hMemcpy138
        (fun ksaBs hv => Entails.trans (by sep_perm) (hBlk18 ksaBs hv)))
    refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full 1#32 ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
        ((ptsTo (ab 0 + 32#64) .full (leBytes64 0x300000000#64) ∗
          ptsToUninit (ab 0 + 32#64 + 8#64) 24) ∗ sigMaskOwn 0#64 ∗ R)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))))))
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 0x300000000#64))
    exact pure_sepConj_intro_left (AtomSep.Pure.leBytes64_length _) (Entails.refl _)

/-- Block 13 (`+0x0ac`): check `unmask_done` and branch to Block 5 or Block 14. -/
theorem wp_blk13_check_unmask {pl : LinkPlacement} {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {act oldact x21 : BitVec 64} {hs0 hs1 unmask eintr : BitVec 32} {R : SepProp}
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hSvc20 : envCtx.calls 20 1 (svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64)))
    (hab32_ne : ab 0 + 32#64 ≠ 0#64)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
        ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
      ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      13 [.int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[13]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsTo (pl.atomAddr unmask_doneAtom.id) .full (leBytes32 unmask) ∗
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
        ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
  refine load_u32_slice_erased (base := pl.atomAddr unmask_doneAtom.id) (idx := 0) (v := unmask)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      arm64V4Arch, hSym12, BitVec.add_zero]; exact adrp_add_lo12_eq _)
    (by simp [AtomSep.Pure.leBytes32_length])
    (by unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes32_length _))) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    refine Entails.trans ?_
      (wp_blk5_check_restart (R := KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗ R)
        hSym13 hinv hhs_al hhs_bd hun_al hei_al hact_nw hab24_nw hvalid hMemcpy138
        (fun ksaBs hv => Entails.trans (by sep_perm) (hBlk18 ksaBs hv)))
    refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
        (ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗ R)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (ksaOldSlot_of_uninit _)))))))
  · intro _
    refine Entails.trans (by sep_perm)
      (wp_blk14_unblock_unmask hSym12 hSym13 hSvc20 hab32_ne hinv hhs_al hhs_bd hun_al hei_al
        hact_nw hab24_nw hvalid hMemcpy138 hBlk18)

/-- Block 4 (`+0x060`): check `libc.threaded` byte at `__libc + 1` and branch to Block 13 or Block 5. -/
theorem wp_blk4_check_threaded {pl : LinkPlacement} {dqThr dqAct : Dfrac} {thrByte : BitVec 8}
    {actBs : List (BitVec 8)} {act oldact x21 : BitVec 64} {hs0 hs1 unmask eintr : BitVec 32}
    {R : SepProp}
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__libc" + 1#64)
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hSvc20 : envCtx.calls 20 1 (svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64)))
    (hab32_ne : ab 0 + 32#64 ≠ 0#64)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_al : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bd : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_al : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_al : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
      ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      4 [.int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[4]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
        ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
  refine load_u8_slice_erased (base := pl.symAddr "__libc" + 1#64) (idx := 0) (b := thrByte)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      arm64V4Arch, hSym11, BitVec.add_zero]; exact adrp_add_lo12_eq _)
    (by simp) rfl ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    refine Entails.trans (by sep_perm)
      (wp_blk13_check_unmask (R := ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)
        hSym12 hSym13 hSvc20 hab32_ne hinv hhs_al hhs_bd hun_al hei_al
        hact_nw hab24_nw hvalid hMemcpy138
        (fun ksaBs hv => Entails.trans (by sep_perm) (hBlk18 ksaBs hv)))
  · intro _
    refine Entails.trans ?_
      (wp_blk5_check_restart
        (R := KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)
        hSym13 hinv hhs_al hhs_bd hun_al hei_al hact_nw hab24_nw hvalid hMemcpy138
        (fun ksaBs hv => Entails.trans (by sep_perm) (hBlk18 ksaBs hv)))
    refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
        (ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (ksaOldSlot_of_uninit _)))))))

/-- Block 3 (`+0x054`): for `x1 = 1024#64` (`SIGSEGV`) or `x1 = 64#64` (`SIGBUS`), `x1 >>> 32 = 0`,
    so `handler_set[1]` (Blocks 10–12) is skipped and control branches directly to Block 4. -/
theorem wp_blk3_skip_hs1 {hsAddr bitmask act oldact x21 : BitVec 64} {P : SepProp}
    (hHiZero : evalBinOp .lshr .w64 bitmask 0x20#64 = 0#64)
    (hBlk4 : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      4 [.int .w64 act, .int .w64 oldact, .int .w64 x21]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      3 [.int .w64 hsAddr, .int .w64 bitmask, .int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[3]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro h
    exfalso
    have hHi' : bitmask >>> 32 = 0#64 := hHiZero
    simp [envGet, hHi'] at h
  · intro _
    exact hBlk4

/-- Block 8 (`+0x080`): fused 32-bit LL/SC atomic-OR on `handler_set[0]` via
    `Op.rmwAtm .or .w32 .acqRel`, exiting directly to Block 9. -/
theorem wp_blk8_llsc_hs0 {hsAddr bitmask act w5 oldact x21 : BitVec 64} {hs0 : BitVec 32}
    {R : SepProp}
    (hAl : hsAddr.toNat % 4 = 0)
    (hBlk9 : (ptsToU32 hsAddr .full (w5.truncate 32 ||| hs0) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
        9 [.int .w64 hsAddr, .int .w64 bitmask, .int .w64 act, .int .w64 oldact, .int .w64 x21]) :
    (ptsToU32 hsAddr .full hs0 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
        8 [.int .w64 hsAddr, .int .w64 bitmask, .int .w64 act, .int .w64 w5,
           .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[8]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hAlEq : (hsAddr &&& 3#64 == 0#64) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact hAl
  refine wpOps_assert_erased (A := arm64V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, hAlEq]) ?_
  wp_erased_pure
  change (ptsTo hsAddr .full (leBytes32 hs0) ∗ R) ⊢
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.rmwAtm .or .w32 .acqRel 10 0) _ _
  refine Entails.trans ?_ (Entails.of_eq (wpOp_rmwAtm_erased_eq arm64V4Arch envCtx cfg ab onExit
    .or .w32 .acqRel 10 0 _ _).symm)
  refine Entails.trans ?_ (sepExists_intro _ (leBytes32 hs0))
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64, MemW.bytes, evalRmwVal, evalRmwBv, Val.asInt]
  have hLen4 : (leBytes32 hs0).length = 4 := by simp [AsmCore.leBytes32]
  have hDec : (Val.decodeLE .w32 (leBytes32 hs0)).asInt .w32 = hs0 := by
    simp only [Val.decodeLE, Val.asInt, ↓reduceDIte]
    exact AtomSep.Pure.word32OfBytesLE_leBytes32 hs0
  have hEnc : Val.encodeLE .w32 (.int .w32 ((Val.decodeLE .w32 (leBytes32 hs0)).asInt .w32 ||| BitVec.truncate W.w32.bits w5)) =
      leBytes32 (w5.truncate 32 ||| hs0) := by
    rw [hDec, BitVec.or_comm]; rfl
  have hPts : ptsTo hsAddr .full (Val.encodeLE .w32 (.int .w32
      ((Val.decodeLE .w32 (leBytes32 hs0)).asInt .w32 ||| BitVec.truncate W.w32.bits w5))) ⊢
      ptsToU32 hsAddr .full (w5.truncate 32 ||| hs0) :=
    Entails.of_eq (by rw [hEnc]; rfl)
  refine pure_sepConj_intro_left hLen4 ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans (sepConj_mono_right _ hPts) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  dsimp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD]
  exact Entails.trans (by sep_perm) hBlk9

/-- Block 2 (`+0x030`, custom handler on `SIGSEGV` or `SIGBUS`) through Blocks 7, 8, 9, 3, 4,
    13/14, 5, 15/6, 16, 17 → Block 18. -/
theorem wp_blk2_custom_handler {pl : LinkPlacement} {dqThr dqAct : Dfrac} {thrByte : BitVec 8}
    {actBs : List (BitVec 8)} {sig act oldact x21 : BitVec 64} {R : SepProp}
    (hCustom : sig.truncate 32 = LINUX_SIGSEGV ∨ sig.truncate 32 = LINUX_SIGBUS)
    (hSym10 : envCtx.symAddr 10 = pl.atomAddr handler_setAtom.id)
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__libc" + 1#64)
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hSvc20 : envCtx.calls 20 1 (svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64)))
    (hab32_ne : ab 0 + 32#64 ≠ 0#64)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      2 [.int .w64 sig, .int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine Entails.trans (Q := MuslSigactionGlobals pl ∗
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs ∗ R))
    (by sep_perm) ?_
  unfold MuslSigactionGlobals
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun hs0 => sepExists_elim fun hs1 =>
    sepExists_elim fun unmask => sepExists_elim fun eintr => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hinv, hhs_al, hhs_bd, hun_al, hei_al⟩ => ?_
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[2]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hcase :
      let w1 := (sig.truncate 32 - 1#32).zeroExtend 64
      let idxOff := ((w1 <<< 32).sshiftRight 35) &&& 0x1ffffffffffffff8#64
      let bm := (1#64 : BitVec 64) <<< (w1.toNat % 64)
      idxOff = 0#64 ∧
      (bm.truncate 32 != 0#32) = true ∧
      evalBinOp .lshr .w64 bm 0x20#64 = 0#64 := by
    rcases hCustom with h | h <;> rw [h] <;> decide
  rcases hcase with ⟨hOff0, hNe0, hHi0⟩
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[7]!) rfl ?_
    dsimp only [List.reverse, List.reverseAux]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
    have hAddrEq : arm64V4Arch.symAddr envCtx 10 +
        ((((sig.truncate 32 - 1#32).zeroExtend 64 <<< 32).sshiftRight 35) &&& 0x1ffffffffffffff8#64) =
        pl.atomAddr handler_setAtom.id := by
      rw [hOff0]; change envCtx.symAddr 10 + 0#64 = _; rw [hSym10, BitVec.add_zero]
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hAddrEq]
    refine Entails.trans (Q := ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ R)) (by sep_perm) ?_
    refine wp_blk8_llsc_hs0 (hsAddr := pl.atomAddr handler_setAtom.id) (by omega) ?_
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[9]!) rfl ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
    refine wp_blk3_skip_hs1 hHi0 ?_
    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      evalCorePureOp, argAt, Val.asInt]
    let hs0' : BitVec 32 :=
      BitVec.truncate 32
        (BitVec.zeroExtend W.w64.bits
          (BitVec.truncate W.w32.bits
            ((1#64 : BitVec 64) <<< ((BitVec.zeroExtend 64 (sig.truncate 32 - 1#32)).toNat % 64)))) ||| hs0
    refine Entails.trans (by sep_perm)
      (wp_blk4_check_threaded (hs0 := hs0') (hs1 := hs1) hSym11 hSym12 hSym13 hSvc20 hab32_ne
        (hinv := ⟨hinv.1, hinv.2⟩) hhs_al hhs_bd hun_al hei_al hact_nw hab24_nw hvalid hMemcpy138 hBlk18)
  · intro hF
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, hNe0] at hF
    cases hF

/-- Block 1 (`+0x024`): load `act->sa_handler`, dispatch `SIG_DFL`/`SIG_IGN` to Block 16 or
    custom `SIGSEGV`/`SIGBUS` handler to Block 2. -/
theorem wp_blk1_prepare_ksa {pl : LinkPlacement} {dqThr dqAct : Dfrac} {thrByte : BitVec 8}
    {actBs : List (BitVec 8)} {sig act oldact x21 : BitVec 64} {R : SepProp}
    (hsig_eq : x21.truncate 32 = sig.truncate 32)
    (hSym10 : envCtx.symAddr 10 = pl.atomAddr handler_setAtom.id)
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__libc" + 1#64)
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.atomAddr eintr_valid_flagAtom.id)
    (hSvc20 : envCtx.calls 20 1 (svcSigprocmaskUnblockV4Spec .full (leBytes64 0x300000000#64)))
    (hab32_ne : ab 0 + 32#64 ≠ 0#64)
    (hact_nw : act.toNat + 152 ≤ 2 ^ 64)
    (hab24_nw : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (x21.truncate 32) actBs)
    (hMemcpy138 : envCtx.calls 1 7 (memcpyUninit8V4Spec dqAct ((actBs.drop 8).take 8)))
    (hBlk18 : ∀ ksaBs : List (BitVec 8),
      ValidRtSigactionSet (x21.truncate 32) ksaBs →
      (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
          18 [.int .w64 (ab 0), .int .w64 oldact, .int .w64 x21]) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      1 [.int .w64 sig, .int .w64 act, .int .w64 oldact, .int .w64 x21] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[1]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  refine Entails.trans (Q := ptsTo act dqAct actBs ∗
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R))
    (by sep_perm) ?_
  refine load_u64_slice_erased (base := act) (idx := 0) (v := word64OfBytesLE actBs 0)
    (by simp [envGet, BitVec.add_zero]) (by have := hvalid.1; omega)
    (readSlice_leBytes64_0 (by have := hvalid.1; omega)) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    refine Entails.trans ?_
      (wp_blk16_load_flags
        (R := KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ MuslSigactionGlobals pl ∗ R)
        hact_nw hab24_nw hvalid hMemcpy138
        (fun ksaBs hv => Entails.trans (by sep_perm) (hBlk18 ksaBs hv)))
    refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsTo act dqAct actBs ∗
        (ptsToUninit (ab 0 + 32#64) 32 ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ MuslSigactionGlobals pl ∗ R))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (ksaOldSlot_of_uninit _)))
  · intro hGt
    have hNotLe : ¬ (word64OfBytesLE actBs 0 ≤ 1#64) := by
      intro hle
      have hT : (word64OfBytesLE actBs 0).ule 1#64 = true := by
        simpa [BitVec.ule_eq_decide, BitVec.le_def] using hle
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, hT] at hGt
      cases hGt
    have hCustom : sig.truncate 32 = LINUX_SIGSEGV ∨ sig.truncate 32 = LINUX_SIGBUS := by
      rw [← hsig_eq]
      exact custom_sig_of_not_le_one hvalid hNotLe
    refine Entails.trans (by sep_perm)
      (wp_blk2_custom_handler hCustom hSym10 hSym11 hSym12 hSym13 hSvc20 hab32_ne
        hact_nw hab24_nw hvalid hMemcpy138 hBlk18)

/-- Block 0 (`+0x000`, `act = 0#64`): sign-extend `sig` and jump directly to Block 18. -/
theorem wp_blk0_query {sig oldact : BitVec 64} {P : SepProp}
    (hBlk18 : ∀ x21 : BitVec 64, x21.truncate 32 = sig.truncate 32 →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
        18 [.int .w64 0#64, .int .w64 oldact, .int .w64 x21]) :
    P ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      [.int .w64 sig, .int .w64 0#64, .int .w64 oldact] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[0]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro _
    dsimp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD]
    simp only [BitVec.zero_or]
    exact hBlk18 _ (sxtw_shl_ashr_truncate32 sig)
  · intro h; simp [envGet] at h

/-- Block 0 (`+0x000`, `act ≠ 0#64`): sign-extend `sig` and jump to Block 1. -/
theorem wp_blk0_set {sig act oldact : BitVec 64} {P : SepProp}
    (hact_ne : act ≠ 0#64)
    (hBlk1 : ∀ x21 : BitVec 64, x21.truncate 32 = sig.truncate 32 →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
        1 [.int .w64 sig, .int .w64 act, .int .w64 oldact, .int .w64 x21]) :
    P ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg libcSigaction_l2 ab post tailPost onExit
      [.int .w64 sig, .int .w64 act, .int .w64 oldact] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcSigaction_l2.blocks[0]!) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_)
  · intro h
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool,
      BitVec.zero_or, beq_iff_eq] at h
    exact False.elim (hact_ne h)
  · intro _
    dsimp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD]
    simp only [BitVec.zero_or]
    exact hBlk1 _ (sxtw_shl_ashr_truncate32 sig)

end Blocks

end -- public section

end VerifiedLibraries.MuslRust.SigactionLibcV4Proof
