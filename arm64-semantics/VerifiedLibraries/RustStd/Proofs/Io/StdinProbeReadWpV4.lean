/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Io.StdinProbeReadV4
public import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Erased WP Proofs for `small_probe_read::<Stdin>` (`StdinProbeReadWpV4`)

Reusable, `Arm64CallCfg`-polymorphic V4 erased WP proofs for `stdinSmallProbeRead_l2`:
- `stdinSmallProbeRead_empty_wp`: `rem = []` (`read` returns 0, no allocation, no `memcpy`).
- `stdinSmallProbeRead_nonempty_wp`: `rem ≠ []` (`read` returns `n0 = (rem.take 32).length ∈ [1, 32]`,
  reserves capacity via `do_reserve_and_handle`, copies via `memcpy`, updates `vec.len := n0`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust

private theorem wpBlockTerm_step_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (blk : V4Block)
    (hBlk : fn.blocks[blkId]? = some blk) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

private theorem wpOps_nil_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) h

private theorem wpTerm_ret_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (retVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.ret retVars) env :=
  ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) h

private theorem wpTerm_br_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (tgt : BlockId) (argVars : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) h

private theorem wpTerm_condBr_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (cVar : VarId)
    (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
              else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) h

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by
  decide

private theorem ptsTo_rep16_join32 (addr : BitVec 64) :
    (ptsTo addr .full (List.replicate 16 0#8) ∗
      ptsTo (addr + 16#64) .full (List.replicate 16 0#8)) =
      ptsTo addr .full (List.replicate 32 0#8) := by
  have h : List.replicate 32 (0#8 : BitVec 8) = List.replicate 16 0#8 ++ List.replicate 16 0#8 := rfl
  rw [h, ptsTo_append (by decide)]
  rfl

private theorem ptsToUninit_48_split (addr : BitVec 64) :
    ptsToUninit addr 48 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16) := by
  have h1 : ptsToUninit addr 48 = (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 32) :=
    ptsToUninit_add (addr := addr) (m := 16) (n := 32) (by decide)
  have h2 : ptsToUninit (addr + 16#64) 32 =
      (ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit ((addr + 16#64) + 16#64) 16) :=
    ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 16) (by decide)
  have ha32 : (addr + 16#64) + 16#64 = addr + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha32]

private theorem ptsToUninit_32_16_join (addr : BitVec 64) :
    (ptsToUninit addr 32 ∗ ptsToUninit (addr + 32#64) 16) = ptsToUninit addr 48 :=
  (ptsToUninit_add (addr := addr) (m := 32) (n := 16) (by decide)).symm

private theorem bupd_probe_reclaim_48 (addr : BitVec 64) (chunk : List (BitVec 8))
    (hle : chunk.length ≤ 32) :
    (ptsTo addr .full chunk ∗
     ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
     ptsToUninit (addr + 32#64) 16) ⊢
    |==> ptsToUninit addr 48 := by
  have h1 := ptsTo_uninit_of_full addr chunk
  have h2 : (ptsToUninit addr chunk.length ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) =
      ptsToUninit addr 32 := by
    have heq : 32 = chunk.length + (32 - chunk.length) := by omega
    conv => rhs; rw [heq]
    exact (ptsToUninit_add (by omega)).symm
  refine Entails.trans (sepConj_mono_left _ h1) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  rw [← sepConj_assoc, h2, ptsToUninit_32_16_join]
  exact Entails.rfl

private theorem probe_n0_facts {n0 : Nat} (hle32 : n0 ≤ 32) :
    (BitVec.ofNat 64 n0).toNat = n0 ∧
    BitVec.ofNat 64 n0 + 1#64 ≠ 0#64 ∧
    ¬ (0x21#64 ≤ BitVec.ofNat 64 n0) := by
  have htoNat : (BitVec.ofNat 64 n0).toNat = n0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨htoNat, ?_, ?_⟩
  · intro heq
    have ht : (BitVec.ofNat 64 n0 + 1#64).toNat = n0 + 1 := by
      rw [BitVec.toNat_add, htoNat]; exact Nat.mod_eq_of_lt (by change n0 + 1 < 2 ^ 64; omega)
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [heq] at ht; omega
  · rw [BitVec.le_def, htoNat]; change ¬ (33 ≤ n0); omega

/-! ## 1. Empty `stdin` (`rem = []`) WP Proof -/

theorem stdinSmallProbeRead_empty_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (vecPtr : BitVec 64)
    (readSpec : V4CallSpec SepProp) (frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hReadCall : envCtx.calls 0 (ccId_gpr 3 1) readSpec)
    (hReadPre : (ptsTo (ab 0) .full (List.replicate 32 0#8) ∗ stdinStream []) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (hReadPost : ∀ rv, readSpec.post [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rv ⊢
      ⌜rv = [.int .w64 0#64]⌝ ∗
      ptsToUninit (ab 0) 32 ∗
      stdinStream [])
    (hPost : (ptsToUninit (ab 0) 48 ∗
              ptsToU64 vecPtr .full 0#64 ∗
              ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
              stdinStream [] ∗
              frame) ⊢ post [.int .w64 0#64, .int .w64 0#64]) :
    (ptsToUninit (ab 0) 48 ∗
     ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     stdinStream [] ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
      [.int .w64 vecPtr] := by
  unfold wpFnTerm
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    0 [.int .w64 vecPtr] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr] _
  -- Block 0: zero-init 32B probe buffer at ab 0, call read(0, ab 0, 32)
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 48#64))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.v128 0#128) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 vecPtr)
    (by change Val.int .w64 (0#64 ||| vecPtr) = Val.int .w64 vecPtr; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 32#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 32#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w128 0 10 _ _ _ _ _ (ab 0)
    (List.replicate 16 0#8) rfl encodeLE_w128_zero
    (by rw [ptsToUninit_48_split]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 16#64)) rfl ?_
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w128 0 12 _ _ _ _ _ (ab 0 + 16#64)
    (List.replicate 16 0#8) rfl encodeLE_w128_zero (by sep_frame; exact Entails.rfl) ?_
  let F0 : SepProp :=
    ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 16 [5, 9, 3] _ _ _ readSpec _ F0
    [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rfl hReadCall
    (Entails.trans (by dsimp only [F0]; rw [← ptsTo_rep16_join32 (ab 0)]; sep_cancel)
      (sepConj_mono_left F0 hReadPre)) ?_
  intro rvRead
  refine Entails.trans (sepConj_mono_right F0 (hReadPost rvRead)) ?_
  rw [sepConj_comm F0, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvRead => ?_
  subst hrvRead
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 0#64 :: _) _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 0 _ post tailPost 0 6 [] 1 [4, 15] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 0#64, .int .w64 vecPtr]
  -- Block 1: check 0 >= 33 (false) -> Block 2
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    1 [.int .w64 0#64, .int .w64 vecPtr] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr, .int .w64 0#64] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 (0#64 ||| 0#64) = Val.int .w64 0#64; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 33#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 1 _ post tailPost 0 7 [] 2 [4, 2] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2 [.int .w64 vecPtr, .int .w64 0#64]
  -- Block 2: load len=0, cap=0; check 0 > 0 (false) -> Block 3
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    2 [.int .w64 vecPtr, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by dsimp only [F0]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 4 _ _ _ _ _ vecPtr .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by simp [envGet, envGetList, evalCorePureOp, evalBinOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 2 _ post tailPost 0 8 [7, 6, 3] 3 [7, 6, 3] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 3 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64]
  -- Block 3: check 0 == 0 (true) -> Block 5
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    3 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 0#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 3 _ post tailPost 0 5 [4, 3, 2] 4 [4, 3, 2] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 5 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64]
  -- Block 5: store 0 to vecPtr+16, ret [0, 0]
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    5 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 0#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 2 _ _ _ _ _ (vecPtr + 16#64)
    (leBytes64 0#64) (leBytes64 0#64) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 (0#64 ||| 0#64) = Val.int .w64 0#64; simp) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_ret_erased envCtx 5 _ post tailPost [2, 0] _ _ ?_
  change _ ⊢ post [.int .w64 0#64, .int .w64 0#64]
  refine Entails.trans ?_ hPost
  rw [← ptsToUninit_32_16_join (ab 0)]; sep_cancel

/-! ## 2. Non-Empty `stdin` (`rem ≠ []`) WP Proof -/

theorem stdinSmallProbeRead_nonempty_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (vecPtr oldPtr : BitVec 64) (rem : List (BitVec 8))
    (heap0 heap1 : SepProp) (block : BitVec 64 → Nat → SepProp) (frame : SepProp)
    (readSpec memcpySpec resSpec : V4CallSpec SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hrem_ne : rem ≠ [])
    (hReadCall : envCtx.calls 0 (ccId_gpr 3 1) readSpec)
    (hReadPre : (ptsTo (ab 0) .full (List.replicate 32 0#8) ∗ stdinStream rem) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64])
    (hReadPost : ∀ rv, readSpec.post [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rv ⊢
      let chunk := rem.take 32
      ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
      ptsTo (ab 0) .full chunk ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
      stdinStream (rem.drop 32))
    (hResCall : envCtx.calls 2 (ccId_gpr 5 0) resSpec)
    (hResPre :
      let n0 := (rem.take 32).length
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ heap0) ⊢
      resSpec.pre [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0),
        .int .w64 1#64, .int .w64 1#64])
    (hResPost :
      let n0 := (rem.take 32).length
      let newCap := Pure.rawVecGrowCap 0 n0
      ∀ rv, resSpec.post [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0),
          .int .w64 1#64, .int .w64 1#64] rv ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToUninit newPtr newCap ∗
          block newPtr newCap ∗
          heap1)
    (hMemcpyCall : envCtx.calls 1 (ccId_gpr 3 1) memcpySpec)
    (hMemcpyPre :
      let chunk := rem.take 32
      ∀ newPtr : BitVec 64,
        (ptsToUninit newPtr chunk.length ∗ ptsTo (ab 0) .full chunk) ⊢
        memcpySpec.pre [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 chunk.length)])
    (hMemcpyPost :
      let chunk := rem.take 32
      ∀ newPtr : BitVec 64, ∀ rv,
        memcpySpec.post [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 chunk.length)] rv ⊢
        ⌜rv = [.int .w64 newPtr]⌝ ∗
        ptsTo newPtr .full chunk ∗
        ptsTo (ab 0) .full chunk)
    (hPost :
      let chunk := rem.take 32
      let newCap := Pure.rawVecGrowCap 0 chunk.length
      ∀ newPtr : BitVec 64,
        newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
        newPtr.toNat + newCap ≤ USER_VA_LIMIT → newPtr.toNat + newCap ≤ 2 ^ 64 →
        (ptsTo (ab 0) .full chunk ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
         ptsToUninit (ab 0 + 32#64) 16 ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
         ptsToU64 (vecPtr + 8#64) .full newPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk.length) ∗
         ptsTo newPtr .full chunk ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length) (newCap - chunk.length) ∗
         block newPtr newCap ∗
         stdinStream (rem.drop 32) ∗
         heap1 ∗
         frame) ⊢ post [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]) :
    (ptsToUninit (ab 0) 48 ∗
     ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     stdinStream rem ∗
     heap0 ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
      [.int .w64 vecPtr] := by
  let chunk := rem.take 32
  have hge1 : 1 ≤ chunk.length := by
    cases rem with
    | nil => exact absurd rfl hrem_ne
    | cons x rest =>
      dsimp only [chunk]; simp only [List.take_succ_cons, List.length_cons]; omega
  have hle32 : chunk.length ≤ 32 := List.length_take_le 32 rem
  have ⟨htoNat, hne_m1, hnuge33⟩ := probe_n0_facts hle32
  have hgt0 : 0#64 < BitVec.ofNat 64 chunk.length := by
    rw [BitVec.lt_def, htoNat]; change 0 < chunk.length; omega
  let n0bv := BitVec.ofNat 64 chunk.length
  let newCap := Pure.rawVecGrowCap 0 chunk.length
  have hcap_ge : chunk.length ≤ newCap := Pure.rawVecGrowCap_ge_req 0 chunk.length
  unfold wpFnTerm
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    0 [.int .w64 vecPtr] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr] _
  -- Block 0: zero-init 32B probe buffer, call read(0, ab 0, 32)
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 48#64))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.v128 0#128) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 vecPtr)
    (by change Val.int .w64 (0#64 ||| vecPtr) = Val.int .w64 vecPtr; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 32#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 32#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w128 0 10 _ _ _ _ _ (ab 0)
    (List.replicate 16 0#8) rfl encodeLE_w128_zero
    (by rw [ptsToUninit_48_split]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 16#64)) rfl ?_
  refine wpOps_store_uninit_at envCtx cfg ab onExit .w128 0 12 _ _ _ _ _ (ab 0 + 16#64)
    (List.replicate 16 0#8) rfl encodeLE_w128_zero (by sep_frame; exact Entails.rfl) ?_
  let F0 : SepProp :=
    ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    heap0 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 16 [5, 9, 3] _ _ _ readSpec _ F0
    [.int .w64 0#64, .int .w64 (ab 0), .int .w64 32#64] rfl hReadCall
    (Entails.trans (by dsimp only [F0]; rw [← ptsTo_rep16_join32 (ab 0)]; sep_cancel)
      (sepConj_mono_left F0 hReadPre)) ?_
  intro rvRead
  refine Entails.trans (sepConj_mono_right F0 (hReadPost rvRead)) ?_
  dsimp only
  rw [sepConj_comm F0, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvRead => ?_
  subst hrvRead
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 n0bv :: _) _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (n0bv + 1#64)) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (n0bv + 1#64 == 0#64) = Val.bool false
        rw [beq_eq_false_iff_ne.mpr hne_m1]) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 0 _ post tailPost 0 6 [] 1 [4, 15] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 n0bv, .int .w64 vecPtr]
  -- Block 1: check n0bv >= 33 (false) -> Block 2
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    1 [.int .w64 n0bv, .int .w64 vecPtr] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr, .int .w64 n0bv] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 n0bv)
    (by change Val.int .w64 (0#64 ||| n0bv) = Val.int .w64 n0bv; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 33#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (decide (33#64 ≤ n0bv)) = Val.bool false
        rw [decide_eq_false hnuge33]) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 1 _ post tailPost 0 7 [] 2 [4, 2] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2 [.int .w64 vecPtr, .int .w64 n0bv]
  -- Block 2: load len=0, cap=0; check n0bv > 0 (true) -> Block 8 (reserve)
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    2 [.int .w64 vecPtr, .int .w64 n0bv] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by dsimp only [F0]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 4 _ _ _ _ _ vecPtr .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by simp [envGet, envGetList, evalCorePureOp, evalBinOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
    (by change Val.bool (decide (0#64 < n0bv)) = Val.bool true
        rw [decide_eq_true hgt0]) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 2 _ post tailPost 0 8 [7, 6, 3] 3 [7, 6, 3] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 8 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64]
  -- Block 8: call do_reserve_and_handle(vecPtr, 0, n0bv, 1, 1); load vecPtr+16 -> Block 4
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    8 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 vecPtr)
    (by change Val.int .w64 (0#64 ||| vecPtr) = Val.int .w64 vecPtr; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 (0#64 ||| 0#64) = Val.int .w64 0#64; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 n0bv)
    (by change Val.int .w64 (0#64 ||| n0bv) = Val.int .w64 n0bv; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 1#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 1#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  let F8 : SepProp :=
    ptsTo (ab 0) .full chunk ∗
    ptsToUninit (ab 0 + n0bv) (32 - chunk.length) ∗
    ptsToUninit (ab 0 + 32#64) 16 ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream (rem.drop 32) ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 2 25 [8, 6, 4, 2, 0] _ _ _ resSpec _ F8
    [.int .w64 vecPtr, .int .w64 0#64, .int .w64 n0bv, .int .w64 1#64, .int .w64 1#64] rfl hResCall
    (Entails.trans (by dsimp only [F8]; sep_cancel) (sepConj_mono_left F8 hResPre)) ?_
  intro rvRes
  refine Entails.trans (sepConj_mono_right F8 (hResPost rvRes)) ?_
  dsimp only
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun newPtr => ?_
  rw [sepConj_comm F8, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hrvRes, hnew_ne, hnew_al, hnew_va, hnew_64⟩ => ?_
  subst hrvRes
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 1#64, .int .w32 1#32, .int .w64 1#64, .int .w32 1#32, .int .w64 n0bv,
     .int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 vecPtr, .int .w64 0#64,
     .int .w64 0#64, .int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by dsimp only [F8]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_br_erased envCtx 8 _ post tailPost 4 [15, 14, 0] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 4 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64]
  -- Block 4: load newPtr at vecPtr+8, call memcpy(newPtr, ab 0, n0bv) -> Block 5
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    4 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 8#64)) rfl ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 8#64) .full
    (leBytes64 newPtr) (.int .w64 newPtr) rfl rfl (decodeLE_leBytes64 newPtr)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 n0bv)
    (by change Val.int .w64 (0#64 ||| n0bv) = Val.int .w64 n0bv; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 newPtr)
    (by change Val.int .w64 (newPtr + 0#64) = Val.int .w64 newPtr; simp) ?_
  have hsplitBuf : ptsToUninit newPtr newCap =
      (ptsToUninit newPtr chunk.length ∗ ptsToUninit (newPtr + n0bv) (newCap - chunk.length)) := by
    have heq : newCap = chunk.length + (newCap - chunk.length) := by omega
    conv => lhs; rw [heq]
    exact ptsToUninit_add (by
      have hle : newCap ≤ 2 ^ 64 := by dsimp only [newCap, chunk]; omega
      omega)
  let F4 : SepProp :=
    ptsToUninit (newPtr + n0bv) (newCap - chunk.length) ∗
    ptsToUninit (ab 0 + n0bv) (32 - chunk.length) ∗
    ptsToUninit (ab 0 + 32#64) 16 ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
    ptsToU64 (vecPtr + 8#64) .full newPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    block newPtr newCap ∗
    stdinStream (rem.drop 32) ∗
    heap1 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 1 16 [0, 3, 1] _ _ _ memcpySpec _ F4
    [.int .w64 newPtr, .int .w64 (ab 0), .int .w64 n0bv] rfl hMemcpyCall
    (Entails.trans (by dsimp only [F4]; rw [hsplitBuf]; sep_cancel)
      (sepConj_mono_left F4 (hMemcpyPre newPtr))) ?_
  intro rvMc
  refine Entails.trans (sepConj_mono_right F4 (hMemcpyPost newPtr rvMc)) ?_
  dsimp only
  rw [sepConj_comm F4, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvMc => ?_
  subst hrvMc
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 newPtr, .int .w64 newPtr, .int .w64 n0bv, .int .w64 0#64, .int .w64 (ab 0),
     .int .w64 newPtr, .int .w64 (vecPtr + 8#64), .int .w64 8#64, .int .w64 0#64,
     .int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_br_erased envCtx 4 _ post tailPost 5 [10, 9, 8] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 5 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64]
  -- Block 5: store n0bv at vecPtr+16, ret [0, n0bv]
  refine wpBlockTerm_step_erased envCtx cfg stdinSmallProbeRead_l2 ab post tailPost onExit
    5 [.int .w64 vecPtr, .int .w64 n0bv, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 n0bv, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 n0bv)
    (by change Val.int .w64 (0#64 + n0bv) = Val.int .w64 n0bv; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 2 _ _ _ _ _ (vecPtr + 16#64)
    (leBytes64 0#64) (leBytes64 n0bv) rfl rfl rfl (by dsimp only [F4]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 n0bv)
    (by change Val.int .w64 (0#64 ||| n0bv) = Val.int .w64 n0bv; simp) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_ret_erased envCtx 5 _ post tailPost [2, 0] _ _ ?_
  change _ ⊢ post [.int .w64 0#64, .int .w64 n0bv]
  refine Entails.trans ?_ (hPost newPtr hnew_ne hnew_al hnew_va hnew_64)
  sep_cancel

end VerifiedLibraries.RustStd

end
