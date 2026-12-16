/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.Io.ProbeReadV4
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# V4 WP Proofs for `small_probe_read::<Stdin>` (`Io.ProbeReadV4Wp`)

Proves `wpFnTerm` directly against the kernel-checked L2 IR (`small_probe_read_eof_l2` and
`small_probe_read_l2`) for both the EOF (`n0 = 0`) and non-empty (`1 ≤ n0 ≤ 32`) paths of
`std::io::default_read_to_end::small_probe_read::<Stdin>` using `ProofLib.Core.V4.Tactics`
(`wp_erased_*`, `wpOps_call_erased_rule`) and `ProofLib.Arm64.V4.Upper`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.ProbeReadV4Wp

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Io.ProbeReadV4

private theorem wpOps_load_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hFrame : P ⊢ ptsTo addr dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hCont : (ptsTo addr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  Entails.trans hFrame (wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen hCont)

private theorem wpOps_store_full_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hFrame : P ⊢ ptsTo addr .full oldBs ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hCont : (ptsTo addr .full newBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hFrame (wpOps_store_full_erased (A := arm64V4Arch) hAddr hLen (hEnc ▸ hCont))

private theorem wpOps_store_uninit_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {newBs : List (BitVec 8)}
    (hFrame : P ⊢ ptsToUninit addr w.bytes ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hCont : (ptsTo addr .full newBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hFrame (wpOps_store_uninit_erased (A := arm64V4Arch) hAddr (hEnc ▸ hCont))

private theorem wpOps_call_erased_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P0 Frame : SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P0 ⊢ spec.pre args ∗ Frame)
    (hRest : ∀ retVals : List Val,
      (Frame ∗ spec.post args retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    P0 ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (hArgs ▸ hPre) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hArgs ▸ hRest retVals))

private theorem frame_pure_elim {F R G : SepProp} {p : Prop}
    (h : p → (F ∗ R) ⊢ G) : (F ∗ ⌜p⌝ ∗ R) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem split_uninit32_eq (base : BitVec 64) :
    ptsToUninit base 32 = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16) := by
  change ptsToUninit base (16 + 16) = _
  exact ptsToUninit_add (by decide)

private theorem reunite_buf32_bupd (base : BitVec 64) (chunk : List (BitVec 8))
    (hlen : chunk.length ≤ 32) :
    (ptsTo base .full chunk ∗
      ptsToUninit (base + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) ⊢
      |==> ptsToUninit base 32 := by
  have hmerge :
      (ptsToUninit base chunk.length ∗
        ptsToUninit (base + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) =
        ptsToUninit base 32 := by
    conv => rhs; rw [show 32 = chunk.length + (32 - chunk.length) by omega]
    exact (ptsToUninit_add (by omega)).symm
  rw [← hmerge]
  exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full base chunk) (Entails.refl _))
    (bupd_frame_r _ _)

private theorem leBytes128_zero_eq :
    Val.encodeLE .w128 (.v128 0#128) = leBytes128 0#128 := rfl

/-- Shared block 5 (`vec.len := len + n0`, return `[0, n0]`) for both `small_probe_read_eof_l2`
    and `small_probe_read_l2`. -/
private theorem probe_read_blk5_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (vecPtr n0bv : BitVec 64) (bufRes frame postRest : SepProp)
    (hAlloc : fn.allocas = [{ size := 32, align := 8 }])
    (hBlk5 : fn.blocks[5]? = some small_probe_read_eof_l2.blocks[5])
    (hBuf : bufRes ⊢ |==> ptsToUninit (ab 0) 32)
    (hFinish : (ptsToU64 (vecPtr + 16#64) .full n0bv ∗ frame) ⊢ postRest) :
    (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ bufRes ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ ⌜rets = [.int .w64 0#64, .int .w64 n0bv]⌝ ∗ postRest))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ ⌜rets = [.int .w64 0#64, .int .w64 n0bv]⌝ ∗ postRest))
        (fun out _ => onExit out) 5 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk5 ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  dsimp only [ptsToU64]
  refine wpOps_store_full_frame (addr := vecPtr + 16#64) (oldBs := leBytes64 0#64) (newBs := leBytes64 n0bv)
    (by sep_perm) rfl (by simp [leBytes64]) (by simp [envGet, val_encodeLE_w64]) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  rw [hAlloc]
  dsimp only [allocaRes, allocaResAux]
  rw [sepConj_emp]
  have hBufStep := sepConj_mono_left
    (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (vecPtr + 16#64) .full (leBytes64 n0bv) ∗ frame) hBuf
  refine Entails.trans (by sep_perm) (Entails.trans hBufStep ?_)
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hPure : (emp : SepProp) ⊢ ⌜True⌝ := pure_intro trivial
  have hFin' : (ptsTo (vecPtr + 16#64) .full (leBytes64 n0bv) ∗ frame) ⊢ postRest := by
    dsimp only [ptsToU64] at hFinish
    exact hFinish
  have hStep := sepConj_mono_left
    (ptsToUninit (ab 0) 32 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝) hFin'
  refine Entails.trans (by sep_perm) (Entails.trans hStep ?_)
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine Entails.trans (sepConj_mono_left _ hPure) ?_
  sep_perm

/-- Reusable V4 WP proof for `small_probe_read::<Stdin>` on the EOF (`n0 = 0`) path. -/
theorem small_probe_read_eof_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (vecPtr oldPtr : BitVec 64)
    (readPreRest readPostRest : SepProp)
    (readSpec : V4CallSpec SepProp)
    (hCallRead : envCtx.calls 0 (ccId_gpr 3 1) readSpec)
    (hReadPre : (ptsTo (ab 0) .full (leBytes128 0#128) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗ readPreRest) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (hReadPost : ∀ rets, readSpec.post [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToUninit (ab 0) 32 ∗ readPostRest) :
    (ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     readPreRest ∗
     allocaRes small_probe_read_eof_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg small_probe_read_eof_l2 ab
        (fun rets => |==> (allocaRes small_probe_read_eof_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          readPostRest))
        (fun rets => |==> (allocaRes small_probe_read_eof_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          readPostRest))
        (fun out _ => onExit out) [.int .w64 vecPtr] := by
  dsimp only [wpFnTerm]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  have hAllEq : allocaRes small_probe_read_eof_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) := by
    dsimp only [small_probe_read_eof_l2, allocaRes, allocaResAux]
    rw [sepConj_emp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (by rw [hAllEq, split_uninit32_eq (ab 0)]; exact Entails.refl _))))) ?_
  wp_erased_pure
  refine wpOps_store_uninit_frame (addr := ab 0) (newBs := leBytes128 0#128)
    (by sep_perm) (by simp [envGet]) leBytes128_zero_eq ?_
  wp_erased_pure
  refine wpOps_store_uninit_frame (addr := ab 0 + 16#64) (newBs := leBytes128 0#128)
    (by sep_perm) (by simp [envGet]) leBytes128_zero_eq ?_
  refine wpOps_call_erased_frame
    (args := [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (Frame := ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝)
    (by simp [envGetList, envGet]) hCallRead
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hReadPre)) ?_
  intro readRets
  refine Entails.trans (sepConj_mono_right _ (hReadPost readRets)) ?_
  refine frame_pure_elim fun hReadRet => ?_
  subst hReadRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 1
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  -- Block 2: load len (0), load cap (0), 0 >u 0 is false → Block 3
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  dsimp only [ptsToU64]
  refine wpOps_load_frame (addr := vecPtr + 16#64) (dq := .full) (bs := leBytes64 0#64)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  refine wpOps_load_frame (addr := vecPtr) (dq := .full) (bs := leBytes64 0#64)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  simp only [val_decodeLE_w64]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 3: 0 == 0 is true → Block 5
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 5
  refine Entails.trans (by sep_perm)
    (probe_read_blk5_wp onExit envCtx cfg small_probe_read_eof_l2 ab vecPtr 0#64
      (ptsToUninit (ab 0) 32)
      (ptsTo vecPtr .full (leBytes64 0#64) ∗ ptsTo (vecPtr + 8#64) .full (leBytes64 oldPtr) ∗ readPostRest)
      (ptsTo vecPtr .full (leBytes64 0#64) ∗ ptsTo (vecPtr + 8#64) .full (leBytes64 oldPtr) ∗
        ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗ readPostRest)
      rfl rfl (bupd_intro _) (by dsimp only [ptsToU64]; sep_perm))

/-- Reusable V4 WP proof for `small_probe_read::<Stdin>` on the non-empty (`1 ≤ n0 ≤ 32`) path. -/
theorem small_probe_read_nonempty_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (vecPtr oldPtr : BitVec 64) (chunk : List (BitVec 8))
    (hge1 : 1 ≤ chunk.length) (hle32 : chunk.length ≤ 32)
    (readPreRest readPostRest heapPre : SepProp)
    (resPost : BitVec 64 → SepProp) (finalPost : SepProp)
    (readSpec resSpec memcpySpec : V4CallSpec SepProp)
    (hCallRead : envCtx.calls 0 (ccId_gpr 3 1) readSpec)
    (hReadPre : (ptsTo (ab 0) .full (leBytes128 0#128) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗ readPreRest) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (hReadPost : ∀ rets, readSpec.post [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rets ⊢
      ⌜rets = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ptsTo (ab 0) .full chunk ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
        readPostRest)
    (hCallRes : envCtx.calls 2 (ccId_gpr 5 0) resSpec)
    (hResPre : (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ heapPre) ⊢
      resSpec.pre [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length),
        .int .w64 1#64, .int .w64 1#64])
    (hResPost : ∀ rets,
      resSpec.post [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length),
        .int .w64 1#64, .int .w64 1#64] rets ⊢
      ∃ₛ newPtr : BitVec 64,
        ⌜rets = []⌝ ∗
        ptsToU64 (vecPtr + 8#64) .full newPtr ∗
        ptsToUninit newPtr chunk.length ∗
        resPost newPtr)
    (hCallMemcpy : envCtx.calls 1 (ccId_gpr 3 1) memcpySpec)
    (hMemcpyPre : ∀ newPtr : BitVec 64,
      (ptsToUninit newPtr chunk.length ∗ ptsTo (ab 0) .full chunk) ⊢
      memcpySpec.pre [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 chunk.length)])
    (hMemcpyPost : ∀ newPtr rets,
      memcpySpec.post [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 chunk.length)] rets ⊢
      ⌜rets = [.int .w64 newPtr]⌝ ∗ ptsTo newPtr .full chunk ∗ ptsTo (ab 0) .full chunk)
    (hFinal : ∀ newPtr : BitVec 64,
      (ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk.length) ∗
        ptsToU64 (vecPtr + 8#64) .full newPtr ∗
        ptsTo newPtr .full chunk ∗
        resPost newPtr ∗ readPostRest) ⊢ finalPost) :
    (ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     readPreRest ∗ heapPre ∗
     allocaRes small_probe_read_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg small_probe_read_l2 ab
        (fun rets => |==> (allocaRes small_probe_read_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗ finalPost))
        (fun rets => |==> (allocaRes small_probe_read_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗ finalPost))
        (fun out _ => onExit out) [.int .w64 vecPtr] := by
  let n0bv : BitVec 64 := BitVec.ofNat 64 chunk.length
  have hn0_toNat : n0bv.toNat = chunk.length := by
    dsimp only [n0bv]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd1Ne : (n0bv + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have ht : (n0bv + 1#64).toNat = chunk.length + 1 := by
      rw [BitVec.toNat_add, hn0_toNat]
      change (chunk.length + 1) % 2 ^ 64 = chunk.length + 1
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [heq] at ht
    omega
  have hUgeFalse : (33#64).ule n0bv = false := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, hn0_toNat]
    change ¬ (33 ≤ chunk.length)
    omega
  have hUgtTrue : (0#64).ult n0bv = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, hn0_toNat]
    change 0 < chunk.length
    omega
  dsimp only [n0bv] at hAdd1Ne hUgeFalse hUgtTrue
  dsimp only [wpFnTerm]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  have hAllEq : allocaRes small_probe_read_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) := by
    dsimp only [small_probe_read_l2, allocaRes, allocaResAux]
    rw [sepConj_emp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (by rw [hAllEq, split_uninit32_eq (ab 0)]; exact Entails.refl _)))))) ?_
  wp_erased_pure
  refine wpOps_store_uninit_frame (addr := ab 0) (newBs := leBytes128 0#128)
    (by sep_perm) (by simp [envGet]) leBytes128_zero_eq ?_
  wp_erased_pure
  refine wpOps_store_uninit_frame (addr := ab 0 + 16#64) (newBs := leBytes128 0#128)
    (by sep_perm) (by simp [envGet]) leBytes128_zero_eq ?_
  refine wpOps_call_erased_frame
    (args := [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (Frame := ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ heapPre ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝)
    (by simp [envGetList, envGet]) hCallRead
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hReadPre)) ?_
  intro readRets
  refine Entails.trans (sepConj_mono_right _ (hReadPost readRets)) ?_
  refine frame_pure_elim fun hReadRet => ?_
  subst hReadRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by simp [envGet, Val.asBool, hAdd1Ne]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 1: n0bv >=u 33 is false → Block 2
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by simp [envGet, Val.asBool, hUgeFalse]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  -- Block 2: load len (0), load cap (0), n0bv >u 0 is true → Block 8
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  dsimp only [ptsToU64]
  refine wpOps_load_frame (addr := vecPtr + 16#64) (dq := .full) (bs := leBytes64 0#64)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  refine wpOps_load_frame (addr := vecPtr) (dq := .full) (bs := leBytes64 0#64)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  simp only [val_decodeLE_w64]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch)
    (by simp [envGet, Val.asBool, hUgtTrue]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 8: call `do_reserve_and_handle` (`sym 2`, `ccId_gpr 5 0`), reload `vec.len` (0), br 4
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hResPre' :
      (ptsTo vecPtr .full (leBytes64 0#64) ∗ ptsTo (vecPtr + 8#64) .full (leBytes64 oldPtr) ∗ heapPre) ⊢
      resSpec.pre [.int .w64 vecPtr, .int .w64 0#64, .int .w64 n0bv, .int .w64 1#64, .int .w64 1#64] := by
    dsimp only [ptsToU64] at hResPre
    exact hResPre
  refine wpOps_call_erased_frame
    (args := [.int .w64 vecPtr, .int .w64 0#64, .int .w64 n0bv, .int .w64 1#64, .int .w64 1#64])
    (Frame := ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full chunk ∗
      ptsToUninit (ab 0 + n0bv) (32 - chunk.length) ∗ readPostRest)
    (by simp [envGetList, envGet, BitVec.zero_or, n0bv]) hCallRes
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hResPre')) ?_
  intro resRets
  refine Entails.trans (sepConj_mono_right _ (hResPost resRets)) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
  refine sepExists_elim fun newPtr => ?_
  refine frame_pure_elim fun hResRet => ?_
  subst hResRet
  dsimp only [List.reverse, List.reverseAux, List.nil_append]
  wp_erased_pure
  refine wpOps_load_frame (addr := vecPtr + 16#64) (dq := .full) (bs := leBytes64 0#64)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [val_decodeLE_w64]
  -- Block 4: load `newPtr` from `vecPtr + 8`, call `memcpy(newPtr, ab 0, n0bv)`, br 5
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  dsimp only [ptsToU64]
  refine wpOps_load_frame (addr := vecPtr + 8#64) (dq := .full) (bs := leBytes64 newPtr)
    (by sep_perm) rfl (by simp [leBytes64]) ?_
  simp only [val_decodeLE_w64]
  wp_erased_pure
  refine wpOps_call_erased_frame
    (args := [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 n0bv])
    (Frame := ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 newPtr) ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0 + n0bv) (32 - chunk.length) ∗ resPost newPtr ∗ readPostRest)
    (by simp [envGetList, envGet, BitVec.zero_or, n0bv]) hCallMemcpy
    (Entails.trans (by sep_perm) (sepConj_mono_left _ (hMemcpyPre newPtr))) ?_
  intro mcRets
  refine Entails.trans (sepConj_mono_right _ (hMemcpyPost newPtr mcRets)) ?_
  refine frame_pure_elim fun hMcRet => ?_
  subst hMcRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine Entails.trans (by sep_perm)
    (probe_read_blk5_wp onExit envCtx cfg small_probe_read_l2 ab vecPtr n0bv
      (ptsTo (ab 0) .full chunk ∗ ptsToUninit (ab 0 + n0bv) (32 - chunk.length))
      (ptsTo (vecPtr + 8#64) .full (leBytes64 newPtr) ∗ ptsTo newPtr .full chunk ∗
        resPost newPtr ∗ readPostRest)
      finalPost rfl rfl (reunite_buf32_bupd (ab 0) chunk hle32)
      (by
        have hF := hFinal newPtr
        dsimp only [ptsToU64] at hF
        exact Entails.trans (by sep_perm) hF))

end VerifiedLibraries.RustStd.Io.ProbeReadV4Wp
