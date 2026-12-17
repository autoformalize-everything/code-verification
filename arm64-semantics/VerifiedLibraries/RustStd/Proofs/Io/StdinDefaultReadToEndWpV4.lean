/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndStep
public import VerifiedLibraries.RustStd.Proofs.Io.StdinDefaultReadToEndV4
import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndRead
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Erased WP Proof for `default_read_to_end::<Stdin>` (`StdinDefaultReadToEndWpV4`)

Reusable, `Arm64CallCfg`-polymorphic and heap-generic V4 erased WP proof for the 30-block
`stdinDefaultReadToEnd_l2` loop (`small_probe_read` + clamped `read` + `finish_grow` doubling
loop), parameterized over arbitrary `(initHeap : Nat → Nat → Nat → SepProp)` / `(heap : Nat → Nat → SepProp)`
and `(block : BitVec 64 → Nat → SepProp)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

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

theorem wpOps_pure_skip
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (op : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (h : ∀ v : Val, P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := arm64V4Arch) rfl (h _)

private theorem alloca48_split_dr (addr : BitVec 64) :
    ptsToUninit addr 48 =
      (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗
       ptsToUninit (addr + 16#64) 8 ∗ ptsToUninit (addr + 24#64) 24) := by
  have h1 : ptsToUninit addr 48 = (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 40) :=
    ptsToUninit_add (addr := addr) (m := 8) (n := 40) (by decide)
  have h2 : ptsToUninit (addr + 8#64) 40 =
      (ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit ((addr + 8#64) + 8#64) 32) :=
    ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 32) (by decide)
  have h3 : ptsToUninit (addr + 16#64) 32 =
      (ptsToUninit (addr + 16#64) 8 ∗ ptsToUninit ((addr + 16#64) + 8#64) 24) :=
    ptsToUninit_add (addr := addr + 16#64) (m := 8) (n := 24) (by decide)
  have ha16 : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : (addr + 16#64) + 8#64 = addr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha16, h3, ha24]

private theorem bupd_reclaim_dr_scratch (addr v0 v1 v2 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1 ∗
     ptsToU64 (addr + 16#64) .full v2 ∗ ptsToUninit (addr + 24#64) 24) ⊢
    |==> ptsToUninit addr 48 := by
  have h0 : ptsToU64 addr .full v0 ⊢ |==> ptsToUninit addr 8 := ptsTo_uninit_of_full addr (leBytes64 v0)
  have h1 : ptsToU64 (addr + 8#64) .full v1 ⊢ |==> ptsToUninit (addr + 8#64) 8 :=
    ptsTo_uninit_of_full (addr + 8#64) (leBytes64 v1)
  have h2 : ptsToU64 (addr + 16#64) .full v2 ⊢ |==> ptsToUninit (addr + 16#64) 8 :=
    ptsTo_uninit_of_full (addr + 16#64) (leBytes64 v2)
  refine goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)) ?_
  refine goal_bupd_trans _ _ _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h1))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ h2)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))))
  rw [alloca48_split_dr]; exact Entails.rfl

private theorem bupd_reclaim_out24 (addr v0 v1 v2 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1 ∗ ptsToU64 (addr + 16#64) .full v2) ⊢
    |==> ptsToUninit addr 24 := by
  have h0 : ptsToU64 addr .full v0 ⊢ |==> ptsToUninit addr 8 := ptsTo_uninit_of_full addr (leBytes64 v0)
  have h1 : ptsToU64 (addr + 8#64) .full v1 ⊢ |==> ptsToUninit (addr + 8#64) 8 :=
    ptsTo_uninit_of_full (addr + 8#64) (leBytes64 v1)
  have h2 : ptsToU64 (addr + 16#64) .full v2 ⊢ |==> ptsToUninit (addr + 16#64) 8 :=
    ptsTo_uninit_of_full (addr + 16#64) (leBytes64 v2)
  refine goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)) ?_
  refine goal_bupd_trans _ _ _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h1))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ h2))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)))
  have h12 : ptsToUninit addr 24 =
      (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 16#64) 8) := by
    have a := ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by decide)
    have b := ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 8) (by decide)
    have c : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [a, b, c]
  rw [h12]; exact Entails.rfl

public def drOut24Slot (addr : BitVec 64) : SepProp :=
  ptsToUninit addr 24 ∨ₛ
  (∃ₛ v0 v1 v2 : BitVec 64,
    ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1 ∗ ptsToU64 (addr + 16#64) .full v2)

public theorem drOut24Slot_of_uninit (addr : BitVec 64) :
    ptsToUninit addr 24 ⊢ drOut24Slot addr :=
  sepOr_intro_left _ _

public theorem drOut24Slot_of_u64s (addr v0 v1 v2 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1 ∗ ptsToU64 (addr + 16#64) .full v2) ⊢
    drOut24Slot addr := by
  unfold drOut24Slot
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro
    (fun w0 => ∃ₛ w1 w2 : BitVec 64,
      ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) v0)
  refine Entails.trans ?_ (sepExists_intro
    (fun w1 => ∃ₛ w2 : BitVec 64,
      ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) v1)
  exact sepExists_intro
    (fun w2 => ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1 ∗ ptsToU64 (addr + 16#64) .full w2) v2

public theorem drOut24Slot_bupd_uninit (addr : BitVec 64) :
    drOut24Slot addr ⊢ |==> ptsToUninit addr 24 := by
  refine sepOr_elim (bupd_intro _) ?_
  refine sepExists_elim fun v0 => sepExists_elim fun v1 => sepExists_elim fun v2 => ?_
  exact bupd_reclaim_out24 addr v0 v1 v2

public theorem bupd_reclaim_dr_scratch_slot (ab0 v2 : BitVec 64) :
    (ptsToU64 ab0 .full 0#64 ∗ ptsToU64 (ab0 + 8#64) .full 0#64 ∗
     ptsToU64 (ab0 + 16#64) .full v2 ∗ drOut24Slot (ab0 + 24#64)) ⊢
    |==> ptsToUninit ab0 48 := by
  refine goal_bupd_trans _ _ _
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (drOut24Slot_bupd_uninit (ab0 + 24#64)))))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))) ?_
  exact bupd_reclaim_dr_scratch ab0 0#64 0#64 v2

/-! ## 1. Clamped `read` Step (Block 19 → Block 20 → EOF or Block 17) -/

private theorem defaultRead_blk19_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr ptr readMax : BitVec 64) (cap physCur slotsCur : Nat)
    (origStdin acc rem : List (BitVec 8))
    (readSpec : List (BitVec 8) → BitVec 64 → Nat → V4CallSpec SepProp)
    (frame : SepProp) (post tailPost : List Val → SepProp)
    (hlen_lt : acc.length < cap)
    (hcap_ge8 : 8 ≤ cap)
    (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hacc_rem : acc ++ rem = origStdin)
    (hspare_le_rmax : cap - acc.length ≤ readMax.toNat)
    (hReadCall : ∀ rem' buf' n', envCtx.calls 1 (ccId_gpr 3 1) (readSpec rem' buf' n'))
    (hReadPre : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      (ptsToUninit buf' n' ∗ stdinStream rem') ⊢
      (readSpec rem' buf' n').pre [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')])
    (hReadPost : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ∀ rv, (readSpec rem' buf' n').post [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')] rv ⊢
        let m := min n' MAX_RW_COUNT
        let chunk := rem'.take m
        ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ptsTo buf' .full chunk ∗
        ptsToUninit (buf' + BitVec.ofNat 64 chunk.length) (n' - chunk.length) ∗
        stdinStream (rem'.drop m))
    (hDone :
      origStdin.length ≤ cap →
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
       ptsTo ptr .full origStdin ∗
       ptsToUninit (ptr + BitVec.ofNat 64 origStdin.length) (cap - origStdin.length) ∗
       block ptr cap ∗
       stdinStream [] ∗
       heap physCur slotsCur ∗
       frame) ⊢ post [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)])
    (hCont : ∀ acc' rem',
      acc'.length ≤ cap → acc' ++ rem' = origStdin → rem'.length < rem.length →
      ReadMaxInv cap 0xffffffffffffffff#64 →
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc'.length) ∗
       ptsTo ptr .full acc' ∗
       ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length) ∗
       block ptr cap ∗
       stdinStream rem' ∗
       heap physCur slotsCur ∗
       frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        15 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full ptr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
     ptsTo ptr .full acc ∗
     ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
     block ptr cap ∗
     stdinStream rem ∗
     heap physCur slotsCur ∗
     frame) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      17 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
          .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  let spare := cap - acc.length
  have hspare_pos : 1 ≤ spare := by omega
  have hspare_max : spare ≤ Mallocng.Pure.MAX_MALLOC_REQ := by omega
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hlen_lt64 : acc.length < 2 ^ 64 := by omega
  have hspare_lt64 : spare < 2 ^ 64 := by omega
  have hbv_le : BitVec.ofNat 64 acc.length ≤ BitVec.ofNat 64 cap := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64,
      Nat.mod_eq_of_lt hcap_lt]; omega
  have hspare_bv : BitVec.ofNat 64 cap - BitVec.ofNat 64 acc.length = BitVec.ofNat 64 spare := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hbv_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt, Nat.mod_eq_of_lt hlen_lt64,
      Nat.mod_eq_of_lt hspare_lt64]
  have hnot_lt1 : ¬ (readMax < BitVec.ofNat 64 spare) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspare_lt64]; omega
  have hlt2 : BitVec.ofNat 64 spare < 0x7fffffffffffffff#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspare_lt64]
    change spare < 9223372036854775807; omega
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    17 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
        .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 (BitVec.ofNat 64 acc.length), .int .w64 0#64, .int .w64 0#64,
     .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] _
  -- Op 0: sub [5, 0] = spare
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 spare))
    (by change Val.int .w64 (BitVec.ofNat 64 cap - BitVec.ofNat 64 acc.length) = _; rw [hspare_bv]) ?_
  -- Op 1-3: const 0x7fff..., const 0, or [0, 6] = readMax
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0x7fffffffffffffff#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 readMax)
    (by change Val.int .w64 (0#64 ||| readMax) = _; simp) ?_
  -- Ops 4-9: dead flag ops
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  -- Op 10: add [14, 10] = ptr + len
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _
    (.int .w64 (ptr + BitVec.ofNat 64 acc.length)) rfl ?_
  -- Ops 11-14: const 0s
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  -- Op 15-16: cmp ult [18, 14] = (readMax < spare) = false; select = spare
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (decide (readMax < BitVec.ofNat 64 spare)) = _; rw [decide_eq_false hnot_lt1]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 spare))
    (by simp [envGet, envGetList, evalCorePureOp]) ?_
  -- Ops 17-22: dead flag ops
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  -- Op 23-24: cmp ult [6, 21] = (spare < 0x7fff...) = true; select = spare
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
    (by change Val.bool (decide (BitVec.ofNat 64 spare < 0x7fffffffffffffff#64)) = _; rw [decide_eq_true hlt2]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 spare))
    (by simp [envGet, envGetList, evalCorePureOp]) ?_
  -- Op 25-26: const 0, or [0, 1] = spare
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 spare))
    (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 spare) = _; simp) ?_
  -- Op 27: call read(0, ptr + len, spare)
  let F19 : SepProp :=
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
    ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
    ptsTo ptr .full acc ∗
    block ptr cap ∗
    heap physCur slotsCur ∗
    frame
  refine wpOps_call_at envCtx cfg ab onExit 1 16 [12, 16, 2] _ _ _
    (readSpec rem (ptr + BitVec.ofNat 64 acc.length) spare) _ F19
    [.int .w64 0#64, .int .w64 (ptr + BitVec.ofNat 64 acc.length), .int .w64 (BitVec.ofNat 64 spare)]
    rfl (hReadCall rem (ptr + BitVec.ofNat 64 acc.length) spare)
    (Entails.trans (by dsimp only [F19]; sep_cancel)
      (sepConj_mono_left F19 (hReadPre rem (ptr + BitVec.ofNat 64 acc.length) spare hspare_pos hspare_max))) ?_
  intro rvRead
  refine Entails.trans (sepConj_mono_right F19
    (hReadPost rem (ptr + BitVec.ofNat 64 acc.length) spare hspare_pos hspare_max rvRead)) ?_
  dsimp only
  rw [sepConj_comm F19, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvRead => ?_
  subst hrvRead
  let m := min spare MAX_RW_COUNT
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ MAX_RW_COUNT := by decide
    dsimp only [m]; omega
  have hm_le : m ≤ spare := Nat.min_le_left _ _
  let chunk := rem.take m
  have hchunk_le : chunk.length ≤ spare := Nat.le_trans (List.length_take_le m rem) hm_le
  have hchunk_lt64 : chunk.length < 2 ^ 64 := by omega
  have hne_m1 : BitVec.ofNat 64 chunk.length + 1#64 ≠ 0#64 := by
    intro heq
    have ht : (BitVec.ofNat 64 chunk.length + 1#64).toNat = chunk.length + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk_lt64]
      exact Nat.mod_eq_of_lt (by change chunk.length + 1 < 2 ^ 64; omega)
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [heq] at ht; omega
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 chunk.length) :: _) _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _
    (.int .w64 (BitVec.ofNat 64 chunk.length + 1#64)) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
    (by change Val.bool (BitVec.ofNat 64 chunk.length + 1#64 == 0#64) = Val.bool false
        rw [beq_eq_false_iff_ne.mpr hne_m1]) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 17 _ post tailPost 0 21 [] 18 [4, 38, 28, 37, 34, 33, 32] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 18
    [.int .w64 (BitVec.ofNat 64 chunk.length), .int .w64 vecPtr,
     .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
     .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
  -- Block 20: newLen = acc.length + chunk.length, store to vecPtr+16, branch on chunk.length == 0
  let acc' := acc ++ chunk
  let rem' := rem.drop m
  have hacc'_len : acc'.length = acc.length + chunk.length := List.length_append
  have hacc'_le : acc'.length ≤ cap := by omega
  have hacc'_rem' : acc' ++ rem' = origStdin := by
    dsimp only [acc', rem', chunk]; rw [List.append_assoc, List.take_append_drop]; exact hacc_rem
  have hlen_add : BitVec.ofNat 64 acc.length + BitVec.ofNat 64 chunk.length = BitVec.ofNat 64 acc'.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen_lt64, Nat.mod_eq_of_lt hchunk_lt64,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hacc'_len]
  have hjoin_acc :
      (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk) =
      ptsTo ptr .full acc' :=
    (ptsTo_append (by omega)).symm
  have huninit_addr :
      (ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length =
      ptr + BitVec.ofNat 64 acc'.length := by
    rw [BitVec.add_assoc, hlen_add]
  have huninit_sz : spare - chunk.length = cap - acc'.length := by omega
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    18 [.int .w64 (BitVec.ofNat 64 chunk.length), .int .w64 vecPtr,
        .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
        .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 (BitVec.ofNat 64 acc.length), .int .w64 0#64, .int .w64 0#64,
     .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
     .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 chunk.length)] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 acc'.length))
    (by change Val.int .w64 (BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length) = _
        rw [BitVec.add_comm, hlen_add]) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 2 _ _ _ _ _ (vecPtr + 16#64)
    (leBytes64 (BitVec.ofNat 64 acc.length)) (leBytes64 (BitVec.ofNat 64 acc'.length)) rfl rfl rfl
    (by dsimp only [F19]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  by_cases hrem_nil : rem = []
  · -- EOF! chunk = [], rem' = [], acc' = acc = origStdin
    have hchunk_nil : chunk = [] := by dsimp only [chunk]; rw [hrem_nil, List.take_nil]
    have hrem'_nil : rem' = [] := by dsimp only [rem']; rw [hrem_nil, List.drop_nil]
    have hacc'_eq : acc' = origStdin := by
      have := hacc'_rem'; rw [hrem'_nil, List.append_nil] at this; exact this
    have hclen0 : chunk.length = 0 := by rw [hchunk_nil]; rfl
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
      (by change Val.bool (BitVec.ofNat 64 chunk.length == 0#64) = Val.bool true
          rw [hclen0]; rfl) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 18 _ post tailPost 0 25 [11, 4] 19 [10, 9, 8, 7, 6, 4] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 25 [.int .w64 (BitVec.ofNat 64 chunk.length), .int .w64 (BitVec.ofNat 64 acc'.length)]
    rw [show wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 25
        [.int .w64 (BitVec.ofNat 64 chunk.length), .int .w64 (BitVec.ofNat 64 acc'.length)] =
      wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 25
        [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] by rw [hclen0]]
    -- Block 28: load ab 0 (0#64), sub acc'.length - 0 -> Block 26
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      25 [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 (BitVec.ofNat 64 acc'.length), .int .w64 0#64] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
      (by simp [evalCorePureOp]) ?_
    refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (ab 0) .full
      (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 acc'.length))
      (by change Val.int .w64 (BitVec.ofNat 64 acc'.length - 0#64) = _; simp) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_br_erased envCtx 25 _ post tailPost 24 [4, 0] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 24 [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]
    -- Block 26: ret [0#64, origStdin.length]
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      24 [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 (BitVec.ofNat 64 acc'.length), .int .w64 0#64] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 acc'.length))
      (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 acc'.length) = _; simp) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_ret_erased envCtx 24 _ post tailPost [3, 0] _ _ ?_
    change _ ⊢ post [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]
    have hlen_orig : acc'.length = origStdin.length := by rw [hacc'_eq]
    rw [hlen_orig]
    refine Entails.trans ?_ (hDone (hlen_orig ▸ hacc'_le))
    have hres_merge :
        (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
         ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length) ∗
         stdinStream rem') =
        (ptsTo ptr .full origStdin ∗
         ptsToUninit (ptr + BitVec.ofNat 64 origStdin.length) (cap - origStdin.length) ∗
         stdinStream []) := by
      rw [← sepConj_assoc (ptsTo ptr .full acc), hjoin_acc, huninit_addr, huninit_sz, hacc'_eq, hrem'_nil]
    refine Entails.trans
      (by sep_cancel : _ ⊢
          (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
           ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length) ∗
           stdinStream rem') ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          block ptr cap ∗ heap physCur slotsCur ∗ frame)
      (by rw [hres_merge]; sep_cancel)
  · -- Non-empty rem: chunk.length >= 1, rem'.length < rem.length
    have hrem_pos : 1 ≤ rem.length := by
      cases rem with
      | nil => exact absurd rfl hrem_nil
      | cons _ _ => simp
    have hclen_pos : 1 ≤ chunk.length := by
      dsimp only [chunk]; rw [List.length_take]; omega
    have hrem'_lt : rem'.length < rem.length := by
      dsimp only [rem']; rw [List.length_drop]; omega
    have hclen_ne0 : BitVec.ofNat 64 chunk.length ≠ 0#64 := by
      intro h
      have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk_lt64] at hv
      change chunk.length = 0 at hv; omega
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
      (by change Val.bool (BitVec.ofNat 64 chunk.length == 0#64) = Val.bool false
          rw [beq_eq_false_iff_ne.mpr hclen_ne0]) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 18 _ post tailPost 0 25 [11, 4] 19 [10, 9, 8, 7, 6, 4] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 19
      [.int .w64 vecPtr, .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]
    -- Block 21: compute newReadMax = 0xffffffffffffffff#64, branch on cap == acc'.length -> Block 13 or 22 -> Block 17
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      19 [.int .w64 vecPtr, .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
          .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _
      [.int .w64 (BitVec.ofNat 64 acc'.length), .int .w64 0#64, .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax, .int .w64 vecPtr] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 1#32) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32)
      (by change Val.int .w32 (0#32 &&& 1#32) = Val.int .w32 0#32; simp) ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 0#32) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0xffffffffffffffff#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0xffffffffffffffff#64)
      (by simp [envGet, envGetList, evalCorePureOp]) ?_
    have hmerge_cont :
        (ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
         ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length) ∗
         stdinStream rem' ∗
         (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsTo ptr .full acc ∗ block ptr cap ∗ heap physCur slotsCur ∗ frame) ∗
         ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 acc'.length))) ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (vecPtr + 8#64) .full ptr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc'.length) ∗
         ptsTo ptr .full acc' ∗
         ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length) ∗
         block ptr cap ∗ stdinStream rem' ∗ heap physCur slotsCur ∗ frame) := by
      have hres_m :
          (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
           ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length)) =
          (ptsTo ptr .full acc' ∗ ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length)) := by
        rw [← sepConj_assoc, hjoin_acc, huninit_addr, huninit_sz]
      rw [show (ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
            ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length) ∗
            stdinStream rem' ∗
            (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
             ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
             ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
             ptsTo ptr .full acc ∗ block ptr cap ∗ heap physCur slotsCur ∗ frame) ∗
            ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 acc'.length))) =
          ((ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full chunk ∗
            ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 chunk.length) (spare - chunk.length)) ∗
           ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
           ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
           ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 acc'.length)) ∗
           block ptr cap ∗ stdinStream rem' ∗ heap physCur slotsCur ∗ frame) by sep_perm, hres_m]
      sep_cancel
    have hcont_inst := hCont acc' rem' hacc'_le hacc'_rem' hrem'_lt (Or.inr rfl)
    by_cases hcap_eq : acc'.length = cap
    · refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
        (by change Val.bool (BitVec.ofNat 64 acc'.length == BitVec.ofNat 64 cap) = Val.bool true
            rw [hcap_eq]; simp) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 19 _ post tailPost 0 13 [13, 11, 1, 10, 9, 8] 20 [13, 11, 1, 10, 9, 8] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 13
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]
      -- Block 13: check cap != 0 (true since cap >= 8) -> Block 17
      refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        13 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] _ rfl _ ?_
      change _ ⊢ wpOps _ _ _ _ _ _ _
        [.int .w64 (BitVec.ofNat 64 acc'.length), .int .w64 0#64, .int .w64 0#64,
         .int .w64 0xffffffffffffffff#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] _
      have hcap_ne0 : BitVec.ofNat 64 cap ≠ 0#64 := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt] at hv; change cap = 0 at hv; omega
      refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
        (by change Val.bool (!(BitVec.ofNat 64 cap == 0#64)) = Val.bool true
            rw [beq_eq_false_iff_ne.mpr hcap_ne0]; rfl) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 13 _ post tailPost 0 15 [6, 5, 4, 3, 2, 1] 14 [6, 4, 3, 2] _ _ ?_
      exact Entails.trans (by sep_cancel) (Entails.trans hmerge_cont hcont_inst)
    · have hne_bv : BitVec.ofNat 64 acc'.length ≠ BitVec.ofNat 64 cap := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hcap_lt] at hv; exact hcap_eq hv
      refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
        (by change Val.bool (BitVec.ofNat 64 acc'.length == BitVec.ofNat 64 cap) = Val.bool false
            rw [beq_eq_false_iff_ne.mpr hne_bv]) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 19 _ post tailPost 0 13 [13, 11, 1, 10, 9, 8] 20 [13, 11, 1, 10, 9, 8] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 20
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]
      refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        20 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)] _ rfl _ ?_
      change _ ⊢ wpOps _ _ _ _ _ _ _
        [.int .w64 (BitVec.ofNat 64 acc'.length), .int .w64 0#64, .int .w64 0#64,
         .int .w64 0xffffffffffffffff#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] _
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_br_erased envCtx 20 _ post tailPost 15 [5, 4, 3, 2, 1, 0] _ _ ?_
      exact Entails.trans (by sep_cancel) (Entails.trans hmerge_cont hcont_inst)

/-! ## 2. Capacity-Growth Step (Block 24 → `finish_grow` → Block 25 → Block 19) -/

private theorem defaultRead_blk24_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr ptr readMax : BitVec 64) (cap physCur slotsCur : Nat)
    (acc : List (BitVec 8))
    (fgSpec : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → Nat → V4CallSpec SepProp)
    (frame : SepProp) (post tailPost : List Val → SepProp)
    (_hlen_eq : acc.length = cap)
    (hcap_max_in : cap ≤ Pure.MAX_STDIN_LEN)
    (hFgCall : ∀ ptr' bs' oldCap' newCap' p' s',
      envCtx.calls 2 (ccId_gpr 6 0) (fgSpec ptr' bs' oldCap' newCap' p' s'))
    (hFgPre :
      let newCap := Pure.defaultReadGrowCap cap
      (drOut24Slot (ab 0 + 24#64) ∗ ptsTo ptr .full acc ∗
       block ptr cap ∗ heap physCur slotsCur) ⊢
      (fgSpec ptr acc cap newCap physCur slotsCur).pre
        [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
    (hFgPost :
      let newCap := Pure.defaultReadGrowCap cap
      let physNext := physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap
      let slotsNext := slotsCur - Mallocng.Pure.reallocSlotsCost newCap
      ∀ rv, (fgSpec ptr acc cap newCap physCur slotsCur).post
          [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] rv ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full acc ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
          block newPtr newCap ∗
          heap physNext slotsNext)
    (hNext :
      let newCap := Pure.defaultReadGrowCap cap
      let physNext := physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap
      let slotsNext := slotsCur - Mallocng.Pure.reallocSlotsCost newCap
      ∀ newPtr : BitVec 64,
        newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
        newPtr.toNat + newCap ≤ USER_VA_LIMIT → newPtr.toNat + newCap ≤ 2 ^ 64 →
        (drOut24Slot (ab 0 + 24#64) ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
         ptsToU64 (vecPtr + 8#64) .full newPtr ∗
         ptsTo newPtr .full acc ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
         block newPtr newCap ∗
         heap physNext slotsNext ∗
         frame) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
          17 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr,
              .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)]) :
    (drOut24Slot (ab 0 + 24#64) ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full ptr ∗
     ptsTo ptr .full acc ∗
     block ptr cap ∗
     heap physCur slotsCur ∗
     frame) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      22 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
          .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)] := by
  let newCap := Pure.defaultReadGrowCap cap
  have hgrow_bv := Pure.defaultReadGrowCap_bv_eq hcap_max_in
  dsimp only at hgrow_bv
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    22 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
        .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64, .int .w64 0#64,
     .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] _
  -- Op 0-1: const 1, shl [6, 0] = cap <<< 1
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 cap <<< 1))
    (by simp [envGet, envGetList, evalCorePureOp, evalBinOp]; rfl) ?_
  -- Op 2-3: const 32, add [8, 0] = cap + 32
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 32#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 cap + 32#64)) rfl ?_
  -- Op 4: allocaAddr 0 24 = ab 0 + 24#64
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 24#64))
    (by simp [evalCorePureOp]) ?_
  -- Op 5-8: const 0, or [0, 11] = cap, const 0, or [0, 12] = ptr
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 cap))
    (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 cap) = _; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 ptr)
    (by change Val.int .w64 (0#64 ||| ptr) = _; simp) ?_
  -- Op 9-10: const w32 1, const w64 1
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 1#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  -- Ops 11-16: dead flag ops
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  -- Op 17-18: const w32 1, const w64 1
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w32 1#32) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  -- Op 19: dead cmp ne
  refine wpOps_pure_skip envCtx cfg ab onExit _ _ _ _ _ _ fun _ => ?_
  -- Op 20: cmp ugt [16, 18] = (plus32 > dbl) = decide (dbl < plus32)
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _
    (.bool (decide (BitVec.ofNat 64 cap <<< 1 < BitVec.ofNat 64 cap + 32#64)))
    (by change Val.bool (decide (BitVec.ofNat 64 cap <<< 1 < BitVec.ofNat 64 cap + 32#64)) = _; rfl) ?_
  -- Op 21: select [0, 17, 19] = newCap
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 newCap))
    (by simp only [envGet, envGetList, evalCorePureOp, List.map]
        cases h : decide (BitVec.ofNat 64 cap <<< 1 < BitVec.ofNat 64 cap + 32#64) <;>
          (simp_all [Val.asBool, Val.ty]; rfl)) ?_
  -- Op 22-23: const 0, or [0, 1] = newCap
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 newCap))
    (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 newCap) = _; simp) ?_
  -- Op 24: call finish_grow(ab 0 + 24, cap, ptr, newCap, 1, 1)
  let F24 : SepProp :=
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    frame
  refine wpOps_call_at envCtx cfg ab onExit 2 30 [19, 17, 15, 2, 13, 5] _ _ _
    (fgSpec ptr acc cap newCap physCur slotsCur) _ F24
    [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
     .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64]
    rfl (hFgCall ptr acc cap newCap physCur slotsCur)
    (Entails.trans (by dsimp only [F24]; sep_cancel) (sepConj_mono_left F24 hFgPre)) ?_
  intro rvFg
  refine Entails.trans (sepConj_mono_right F24 (hFgPost rvFg)) ?_
  dsimp only
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun newPtr => ?_
  rw [sepConj_comm F24, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hrvFg, hnew_ne, hnew_al, hnew_va, hnew_64⟩ => ?_
  subst hrvFg
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 newCap) :: _) _
  -- Op 25-28: allocaAddr 0 24, load tag (0#64), cmp eq 1 (false) -> Block 25
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 24#64))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (ab 0 + 24#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 22 _ post tailPost 0 26 [] 23 [34, 6, 31, 30, 29, 28] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 23
    [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap),
     .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)]
  -- Block 25: load newPtr at ab 0 + 32, store newCap to vecPtr, store newPtr to vecPtr+8 -> Block 19
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    23 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap),
        .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64, .int .w64 0#64,
     .int .w64 readMax, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 32#64))
    (by simp [evalCorePureOp]) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (ab 0 + 32#64) .full
    (leBytes64 newPtr) (.int .w64 newPtr) rfl rfl (decodeLE_leBytes64 newPtr)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 newCap))
    (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 newCap) = _; simp) ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 9 8 _ _ _ _ _ vecPtr
    (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 (BitVec.ofNat 64 newCap)) rfl rfl rfl
    (by dsimp only [F24]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 8#64)) rfl ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 4 _ _ _ _ _ (vecPtr + 8#64)
    (leBytes64 ptr) (leBytes64 newPtr) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_br_erased envCtx 23 _ post tailPost 17 [11, 2, 4, 9, 8, 7, 6] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 17
    [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr,
     .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)]
  refine Entails.trans ?_ (hNext newPtr hnew_ne hnew_al hnew_va hnew_64)
  have hslot :
      (ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 (ab 0 + 32#64) .full newPtr ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap)) ⊢ drOut24Slot (ab 0 + 24#64) := by
    have h32 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
    have h40 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [← h32, ← h40]
    exact drOut24Slot_of_u64s (ab 0 + 24#64) 0#64 newPtr (BitVec.ofNat 64 newCap)
  refine Entails.trans (by sep_cancel : _ ⊢
      (ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 (ab 0 + 32#64) .full newPtr ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap)) ∗
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
       ptsToU64 (vecPtr + 8#64) .full newPtr ∗
       ptsTo newPtr .full acc ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
       block newPtr newCap ∗
       heap (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
            (slotsCur - Mallocng.Pure.reallocSlotsCost newCap) ∗
       frame))
    (sepConj_mono_left _ hslot)

/-! ## 3. Strong-Induction Read/Grow Loop (Block 17) -/

private theorem defaultRead_loop_blk17_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (physStart slotsStart physSlack slotsSlack : Nat)
    (origStdin : List (BitVec 8))
    (readSpec : List (BitVec 8) → BitVec 64 → Nat → V4CallSpec SepProp)
    (fgSpec : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → Nat → V4CallSpec SepProp)
    (frame : SepProp) (post tailPost : List Val → SepProp)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    (hReadCall : ∀ rem' buf' n', envCtx.calls 1 (ccId_gpr 3 1) (readSpec rem' buf' n'))
    (hReadPre : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      (ptsToUninit buf' n' ∗ stdinStream rem') ⊢
      (readSpec rem' buf' n').pre [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')])
    (hReadPost : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ∀ rv, (readSpec rem' buf' n').post [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')] rv ⊢
        let m := min n' MAX_RW_COUNT
        let chunk := rem'.take m
        ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ptsTo buf' .full chunk ∗
        ptsToUninit (buf' + BitVec.ofNat 64 chunk.length) (n' - chunk.length) ∗
        stdinStream (rem'.drop m))
    (hFgCall : ∀ ptr' bs' oldCap' newCap' p' s',
      envCtx.calls 2 (ccId_gpr 6 0) (fgSpec ptr' bs' oldCap' newCap' p' s'))
    (hFgPre : ∀ ptr' bs' oldCap' p' s',
      let newCap := Pure.defaultReadGrowCap oldCap'
      8 ≤ oldCap' → oldCap' ≤ origStdin.length → bs'.length = oldCap' →
      ptr' ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ p' →
      Mallocng.Pure.reallocSlotsCost newCap ≤ s' →
      (drOut24Slot (ab 0 + 24#64) ∗ ptsTo ptr' .full bs' ∗
       block ptr' oldCap' ∗ heap p' s') ⊢
      (fgSpec ptr' bs' oldCap' newCap p' s').pre
        [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 oldCap'), .int .w64 ptr',
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
    (hFgPost : ∀ ptr' bs' oldCap' p' s',
      let newCap := Pure.defaultReadGrowCap oldCap'
      let physNext := p' - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund oldCap'
      let slotsNext := s' - Mallocng.Pure.reallocSlotsCost newCap
      8 ≤ oldCap' → oldCap' ≤ origStdin.length → bs'.length = oldCap' →
      ptr' ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ p' →
      Mallocng.Pure.reallocSlotsCost newCap ≤ s' →
      ∀ rv, (fgSpec ptr' bs' oldCap' newCap p' s').post
          [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 oldCap'), .int .w64 ptr',
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] rv ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full bs' ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs'.length) (newCap - bs'.length) ∗
          block newPtr newCap ∗
          heap physNext slotsNext)
    (hDone : ∀ (finalCap physFinal slotsFinal : Nat) (finalPtr : BitVec 64),
      8 ≤ finalCap → finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      origStdin.length ≤ finalCap →
      finalPtr ≠ 0#64 → finalPtr.toNat % 16 = 0 →
      finalPtr.toNat + finalCap ≤ USER_VA_LIMIT → finalPtr.toNat + finalCap ≤ 2 ^ 64 →
      physSlack ≤ physFinal → slotsSlack ≤ slotsFinal →
      physFinal ≤ physStart → slotsFinal ≤ slotsStart →
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
       ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
       ptsTo finalPtr .full origStdin ∗
       ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
       block finalPtr finalCap ∗
       stdinStream [] ∗
       heap physFinal slotsFinal ∗
       frame) ⊢ post [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]) :
    ∀ (fuel cap physCur slotsCur : Nat) (ptr readMax : BitVec 64) (acc rem : List (BitVec 8)),
      acc.length ≤ cap →
      8 ≤ cap →
      cap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ReadMaxInv cap readMax →
      ptr ≠ 0#64 →
      ptr.toNat % 16 = 0 →
      ptr.toNat + cap ≤ USER_VA_LIMIT →
      ptr.toNat + cap ≤ 2 ^ 64 →
      acc ++ rem = origStdin →
      origStdin.length < cap * 2 ^ fuel →
      Pure.growLoopPhysNeed fuel cap origStdin.length + physSlack ≤ physCur →
      Pure.growLoopSlotsNeed fuel cap origStdin.length + slotsSlack ≤ slotsCur →
      physCur ≤ physStart →
      slotsCur ≤ slotsStart →
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
       ptsTo ptr .full acc ∗
       ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
       block ptr cap ∗
       stdinStream rem ∗
       heap physCur slotsCur ∗
       frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        15 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] := by
  have hMain :
      ∀ n : Nat,
      ∀ (fuel cap physCur slotsCur : Nat) (ptr readMax : BitVec 64) (acc rem : List (BitVec 8)),
        fuel + rem.length = n →
        acc.length ≤ cap →
        8 ≤ cap →
        cap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
        ReadMaxInv cap readMax →
        ptr ≠ 0#64 →
        ptr.toNat % 16 = 0 →
        ptr.toNat + cap ≤ USER_VA_LIMIT →
        ptr.toNat + cap ≤ 2 ^ 64 →
        acc ++ rem = origStdin →
        origStdin.length < cap * 2 ^ fuel →
        Pure.growLoopPhysNeed fuel cap origStdin.length + physSlack ≤ physCur →
        Pure.growLoopSlotsNeed fuel cap origStdin.length + slotsSlack ≤ slotsCur →
        physCur ≤ physStart →
        slotsCur ≤ slotsStart →
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (vecPtr + 8#64) .full ptr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
         ptsTo ptr .full acc ∗
         ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
         block ptr cap ∗
         stdinStream rem ∗
         heap physCur slotsCur ∗
         frame) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
          15 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
              .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] := by
    intro n
    refine Nat.strongRecOn n fun n ih => ?_
    intro fuel cap physCur slotsCur ptr readMax acc rem hn
      hlen_le hcap_ge8 hcap_max hinv_rmax hptr_ne0 hptr_al hptr_va hptr_64
      hacc_rem hfuel hphys hslots hphys_le hslots_le
    subst hn
    have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hcap_lt64 : cap < 2 ^ 64 := by omega
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      15 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
          .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _
      [.int .w64 (BitVec.ofNat 64 acc.length), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 8#64)) rfl ?_
    refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 8#64) .full
      (leBytes64 ptr) (.int .w64 ptr) rfl rfl (decodeLE_leBytes64 ptr)
      (by sep_frame; exact Entails.rfl) ?_
    by_cases heq : acc.length = cap
    · -- Grow branch -> Block 24 -> finish_grow -> Block 25 -> Block 19
      cases fuel with
      | zero =>
        exfalso
        have hsum := congrArg List.length hacc_rem
        rw [List.length_append] at hsum
        simp only [Nat.pow_zero, Nat.mul_one] at hfuel
        omega
      | succ f =>
        have hcap_le_orig : cap ≤ origStdin.length := by
          have hsum := congrArg List.length hacc_rem
          rw [List.length_append] at hsum; omega
        let newCap := Pure.defaultReadGrowCap cap
        have hnew_gt : cap < newCap := Pure.defaultReadGrowCap_gt cap
        have hnew_ge8 : 8 ≤ newCap := by omega
        have hnew_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
          Pure.defaultReadGrowCap_le_max_malloc_req hcap_le_orig horig_max
        have ⟨hphys_cost, hphys_next⟩ := Pure.growLoopPhysNeed_step_slack hcap_le_orig hphys
        have ⟨hslots_cost, hslots_next⟩ := Pure.growLoopSlotsNeed_step_slack hcap_le_orig hslots
        have ⟨hphys_step, hslots_step⟩ :=
          Mallocng.Pure.realloc_inplace_budget_le (oldReq := cap) (newReq := newCap)
            (physAvail := physCur) (slotsAvail := slotsCur) (by omega) hphys_cost
        have hfuel_next : origStdin.length < newCap * 2 ^ f :=
          Pure.defaultReadGrowCap_fuel_step hfuel
        have hrmax_next : newCap - acc.length ≤ readMax.toNat :=
          hinv_rmax.spare_le_after_grow hnew_max
        refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
          (by change Val.bool (BitVec.ofNat 64 acc.length == BitVec.ofNat 64 cap) = Val.bool true
              rw [heq]; simp) ?_
        refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
        refine wpTerm_condBr_erased envCtx 15 _ post tailPost 0 22 [9, 8, 1, 7, 6, 5, 4] 16 [9, 1, 7, 6, 5, 4] _ _ ?_
        change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 22
          [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
           .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
        rw [show wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 22
            [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
             .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] =
          wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 22
            [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
             .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)] by rw [heq]]
        have huninit0 : ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) = emp := by
          rw [heq, Nat.sub_self]; exact ptsToUninit_zero _
        let frame24 : SepProp :=
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 16#64) .full 0#64 ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
          stdinStream rem ∗ frame
        refine Entails.trans (by rw [huninit0]; dsimp only [frame24]; sep_cancel)
          (defaultRead_blk24_wp envCtx cfg ab onExit heap block vecPtr ptr readMax
            cap physCur slotsCur acc fgSpec frame24 post tailPost heq
            (Nat.le_trans hcap_le_orig horig_max) hFgCall
            (hFgPre ptr acc cap physCur slotsCur hcap_ge8 hcap_le_orig heq hptr_ne0 hphys_cost hslots_cost)
            (hFgPost ptr acc cap physCur slotsCur hcap_ge8 hcap_le_orig heq hptr_ne0 hphys_cost hslots_cost)
            ?_)
        dsimp only
        intro newPtr hnew_ne hnew_al hnew_va hnew_64
        rw [show wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 17
            [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr,
             .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)] =
          wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit 17
            [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr,
             .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] by rw [heq]]
        refine Entails.trans (by dsimp only [frame24]; sep_cancel)
          (defaultRead_blk19_wp envCtx cfg ab onExit heap block vecPtr newPtr readMax
            newCap
            (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
            (slotsCur - Mallocng.Pure.reallocSlotsCost newCap)
            origStdin acc rem readSpec frame post tailPost
            (by omega) hnew_ge8 hnew_max hacc_rem hrmax_next
            hReadCall hReadPre hReadPost
            (fun horig_le =>
              hDone newCap
                (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
                (slotsCur - Mallocng.Pure.reallocSlotsCost newCap)
                newPtr hnew_ge8 hnew_max horig_le hnew_ne hnew_al hnew_va hnew_64
                (by dsimp only [newCap] at *; omega) (by dsimp only [newCap] at *; omega)
                (by omega) (by omega))
            (fun acc' rem' hle' hacc_rem' hrem'_lt hinv' =>
              ih (f + rem'.length) (by omega) f newCap
                (physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
                (slotsCur - Mallocng.Pure.reallocSlotsCost newCap)
                newPtr 0xffffffffffffffff#64 acc' rem' rfl
                hle' hnew_ge8 hnew_max hinv' hnew_ne hnew_al hnew_va hnew_64
                hacc_rem' hfuel_next hphys_next hslots_next (by omega) (by omega)))
    · -- No-grow branch: acc.length < cap -> Block 18 -> Block 19
      have hlen_lt : acc.length < cap := by omega
      have hne_bv : BitVec.ofNat 64 acc.length ≠ BitVec.ofNat 64 cap := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hcap_lt64] at hv; exact heq hv
      refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
        (by change Val.bool (BitVec.ofNat 64 acc.length == BitVec.ofNat 64 cap) = Val.bool false
            rw [beq_eq_false_iff_ne.mpr hne_bv]) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 15 _ post tailPost 0 22 [9, 8, 1, 7, 6, 5, 4] 16 [9, 1, 7, 6, 5, 4] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 16
        [.int .w64 vecPtr, .int .w64 ptr, .int .w64 readMax,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      -- Block 18: load cap from vecPtr -> Block 19
      refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        16 [.int .w64 vecPtr, .int .w64 ptr, .int .w64 readMax,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] _ rfl _ ?_
      change _ ⊢ wpOps _ _ _ _ _ _ _
        [.int .w64 (BitVec.ofNat 64 acc.length), .int .w64 0#64, .int .w64 0#64,
         .int .w64 readMax, .int .w64 ptr, .int .w64 vecPtr] _
      refine wpOps_load_at envCtx cfg ab onExit .w64 5 _ _ _ _ _ vecPtr .full
        (leBytes64 (BitVec.ofNat 64 cap)) (.int .w64 (BitVec.ofNat 64 cap)) rfl rfl
        (decodeLE_leBytes64 (BitVec.ofNat 64 cap))
        (by sep_frame; exact Entails.rfl) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_br_erased envCtx 16 _ post tailPost 17 [6, 0, 5, 4, 3, 2, 1] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 17
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
         .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      refine Entails.trans (by sep_cancel)
        (defaultRead_blk19_wp envCtx cfg ab onExit heap block vecPtr ptr readMax
          cap physCur slotsCur origStdin acc rem readSpec frame post tailPost
          hlen_lt hcap_ge8 hcap_max hacc_rem (hinv_rmax.spare_le hcap_max)
          hReadCall hReadPre hReadPost
          (fun horig_le =>
            hDone cap physCur slotsCur ptr hcap_ge8 hcap_max horig_le
              hptr_ne0 hptr_al hptr_va hptr_64
              (by omega) (by omega) hphys_le hslots_le)
          (fun acc' rem' hle' hacc_rem' hrem'_lt hinv' =>
            ih (fuel + rem'.length) (by omega) fuel cap physCur slotsCur
              ptr 0xffffffffffffffff#64 acc' rem' rfl
              hle' hcap_ge8 hcap_max hinv' hptr_ne0 hptr_al hptr_va hptr_64
              hacc_rem' hfuel hphys hslots hphys_le hslots_le))
  intro fuel cap physCur slotsCur ptr readMax acc rem
  exact hMain (fuel + rem.length) fuel cap physCur slotsCur ptr readMax acc rem rfl

/-! ## 4. Full Function Erased WP (`stdinDefaultReadToEnd_wp`) -/

/-- Complete `Arm64CallCfg`-polymorphic V4 erased WP proof for `default_read_to_end::<Stdin>`,
parameterized over arbitrary initial/loop heap predicates (`heapIn`, `heapLoop`) and `block`
predicate so it serves both standard `MallocngIface` (`heapIn = heapLoop = m.Heap`) and staged
pool-initialization (`heapIn = initHeap 1`, `heapLoop = initHeap 2`). -/
public theorem stdinDefaultReadToEnd_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (heapIn heapLoop : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr x2Val : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail physSlack slotsSlack : Nat)
    (probeSpec : V4CallSpec SepProp)
    (readSpec : List (BitVec 8) → BitVec 64 → Nat → V4CallSpec SepProp)
    (fgSpec : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → Nat → V4CallSpec SepProp)
    (frame : SepProp) (post tailPost : List Val → SepProp)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    (hbudget_nonempty : origStdin ≠ [] →
      let n0 := (origStdin.take 32).length
      let cap0 := Pure.rawVecGrowCap 0 n0
      Mallocng.Pure.mallocPhysCost cap0 +
        Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + physSlack ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost cap0 +
        Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + slotsSlack ≤ slotsAvail)
    (hProbeCall : envCtx.calls 0 (ccId_gpr 1 2) probeSpec)
    (hProbePre :
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
       heapIn physAvail slotsAvail) ⊢
      probeSpec.pre [.int .w64 vecPtr])
    (hProbePostEmpty : origStdin = [] →
      ∀ rv, probeSpec.post [.int .w64 vecPtr] rv ⊢
        ⌜rv = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗
        heapIn physAvail slotsAvail)
    (hProbePostNonempty : origStdin ≠ [] →
      let chunk0 := origStdin.take 32
      let cap0 := Pure.rawVecGrowCap 0 chunk0.length
      let phys1 := physAvail - Mallocng.Pure.mallocPhysCost cap0
      let slots1 := slotsAvail - Mallocng.Pure.mallocSlotsCost cap0
      ∀ rv, probeSpec.post [.int .w64 vecPtr] rv ⊢
        ∃ₛ ptr0 : BitVec 64,
          ⌜rv = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)] ∧
            ptr0 ≠ 0#64 ∧ ptr0.toNat % 16 = 0 ∧
            ptr0.toNat + cap0 ≤ USER_VA_LIMIT ∧ ptr0.toNat + cap0 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr0 ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk0.length) ∗
          ptsTo ptr0 .full chunk0 ∗
          ptsToUninit (ptr0 + BitVec.ofNat 64 chunk0.length) (cap0 - chunk0.length) ∗
          block ptr0 cap0 ∗
          stdinStream (origStdin.drop 32) ∗
          heapLoop phys1 slots1)
    (hReadCall : ∀ rem' buf' n', envCtx.calls 1 (ccId_gpr 3 1) (readSpec rem' buf' n'))
    (hReadPre : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      (ptsToUninit buf' n' ∗ stdinStream rem') ⊢
      (readSpec rem' buf' n').pre [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')])
    (hReadPost : ∀ rem' buf' n', 1 ≤ n' → n' ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ∀ rv, (readSpec rem' buf' n').post [.int .w64 0#64, .int .w64 buf', .int .w64 (BitVec.ofNat 64 n')] rv ⊢
        let m := min n' MAX_RW_COUNT
        let chunk := rem'.take m
        ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ptsTo buf' .full chunk ∗
        ptsToUninit (buf' + BitVec.ofNat 64 chunk.length) (n' - chunk.length) ∗
        stdinStream (rem'.drop m))
    (hFgCall : ∀ ptr' bs' oldCap' newCap' p' s',
      envCtx.calls 2 (ccId_gpr 6 0) (fgSpec ptr' bs' oldCap' newCap' p' s'))
    (hFgPre : ∀ ptr' bs' oldCap' p' s',
      let newCap := Pure.defaultReadGrowCap oldCap'
      8 ≤ oldCap' → oldCap' ≤ origStdin.length → bs'.length = oldCap' →
      ptr' ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ p' →
      Mallocng.Pure.reallocSlotsCost newCap ≤ s' →
      (drOut24Slot (ab 0 + 24#64) ∗ ptsTo ptr' .full bs' ∗
       block ptr' oldCap' ∗ heapLoop p' s') ⊢
      (fgSpec ptr' bs' oldCap' newCap p' s').pre
        [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 oldCap'), .int .w64 ptr',
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
    (hFgPost : ∀ ptr' bs' oldCap' p' s',
      let newCap := Pure.defaultReadGrowCap oldCap'
      let physNext := p' - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund oldCap'
      let slotsNext := s' - Mallocng.Pure.reallocSlotsCost newCap
      8 ≤ oldCap' → oldCap' ≤ origStdin.length → bs'.length = oldCap' →
      ptr' ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ p' →
      Mallocng.Pure.reallocSlotsCost newCap ≤ s' →
      ∀ rv, (fgSpec ptr' bs' oldCap' newCap p' s').post
          [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 oldCap'), .int .w64 ptr',
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] rv ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full bs' ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs'.length) (newCap - bs'.length) ∗
          block newPtr newCap ∗
          heapLoop physNext slotsNext)
    (hDoneEmpty : origStdin = [] →
      (ptsToUninit (ab 0) 48 ∗
       ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗
       heapIn physAvail slotsAvail ∗ frame) ⊢
      post [.int .w64 0#64, .int .w64 0#64])
    (hDoneNonempty : origStdin ≠ [] →
      ∀ (finalCap physFinal slotsFinal : Nat) (finalPtr : BitVec 64),
        8 ≤ finalCap → finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
        origStdin.length ≤ finalCap →
        finalPtr ≠ 0#64 → finalPtr.toNat % 16 = 0 →
        finalPtr.toNat + finalCap ≤ USER_VA_LIMIT → finalPtr.toNat + finalCap ≤ 2 ^ 64 →
        physSlack ≤ physFinal → slotsSlack ≤ slotsFinal →
        physFinal ≤ physAvail → slotsFinal ≤ slotsAvail →
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64) ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
         ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
         ptsTo finalPtr .full origStdin ∗
         ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
         block finalPtr finalCap ∗
         stdinStream [] ∗
         heapLoop physFinal slotsFinal ∗
         frame) ⊢
        post [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]) :
    (ptsToUninit (ab 0) 48 ∗
     ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
     heapIn physAvail slotsAvail ∗ frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      [.int .w64 vecPtr, .int .w64 0#64, .int .w64 x2Val] := by
  unfold wpFnTerm
  -- Block 0
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    0 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 x2Val] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 x2Val, .int .w64 0#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 5 _ _ _ _ _ vecPtr .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 (0#64 ||| 0#64) = _; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 vecPtr)
    (by change Val.int .w64 (0#64 ||| vecPtr) = _; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 0 _ post tailPost 0 5 [2, 4, 6, 7] 1 [10, 2, 4, 6, 7] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 5 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
  -- Block 5: 0 - 0 < 32 -> Block 6
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    5 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0x2000#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
    (by change Val.int .w64 (0#64 - 0#64) = _; simp) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 32#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
  refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
  refine wpTerm_condBr_erased envCtx 5 _ post tailPost 0 12 [7, 3, 6, 5, 4] 6 [7, 3, 6, 5, 4] _ _ ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 6
    [.int .w64 vecPtr, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
  -- Block 6: call small_probe_read(vecPtr)
  refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
    6 [.int .w64 vecPtr, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0x2000#64, .int .w64 vecPtr] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 vecPtr)
    (by change Val.int .w64 (0#64 ||| vecPtr) = _; simp) ?_
  let F6 : SepProp := ptsToUninit (ab 0) 48 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 7 [0] _ _ _ probeSpec _ F6 [.int .w64 vecPtr]
    rfl hProbeCall
    (Entails.trans (by dsimp only [F6]; sep_cancel) (sepConj_mono_left F6 hProbePre)) ?_
  intro rvProbe
  by_cases hempty : origStdin = []
  · -- Empty stdin: Block 6 -> Block 7 -> Block 10 -> Block 26
    refine Entails.trans (sepConj_mono_right F6 (hProbePostEmpty hempty rvProbe)) ?_
    rw [sepConj_comm F6, sepConj_assoc]
    refine pure_sepConj_elim_left fun hrv => ?_
    subst hrv
    change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 0#64 :: .int .w64 0#64 :: _) _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
      (by change Val.int .w64 (0#64 ||| 0#64) = _; simp) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 6 _ post tailPost 2 24 [5, 0] 7 [12, 0, 11, 10, 9, 8] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 7
      [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      7 [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _
      [.int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 vecPtr] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true) rfl ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 7 _ post tailPost 0 10 [6] 8 [7, 5, 4, 3, 2] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 10 [.int .w64 0#64]
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      10 [.int .w64 0#64] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_br_erased envCtx 10 _ post tailPost 24 [0, 1] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 24 [.int .w64 0#64, .int .w64 0#64]
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      24 [.int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 0#64, .int .w64 0#64] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64)
      (by change Val.int .w64 (0#64 ||| 0#64) = _; simp) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_ret_erased envCtx 24 _ post tailPost [3, 0] _ _ ?_
    change _ ⊢ post [.int .w64 0#64, .int .w64 0#64]
    refine Entails.trans (by dsimp only [F6]; sep_cancel) (hDoneEmpty hempty)
  · -- Non-empty stdin: Block 6 -> Block 7 -> Block 8 -> Block 9/13 -> Block 17 loop
    let chunk0 := origStdin.take 32
    let cap0 := Pure.rawVecGrowCap 0 chunk0.length
    let phys1 := physAvail - Mallocng.Pure.mallocPhysCost cap0
    let slots1 := slotsAvail - Mallocng.Pure.mallocSlotsCost cap0
    have hchunk0_pos : 1 ≤ chunk0.length := by
      dsimp only [chunk0]; cases origStdin with
      | nil => exact absurd rfl hempty
      | cons _ _ => simp
    have hchunk0_le32 : chunk0.length ≤ 32 := by
      dsimp only [chunk0]; rw [List.length_take]; omega
    have hcap0_ge8 : 8 ≤ cap0 := Pure.rawVecGrowCap_ge_eight 0 chunk0.length
    have hcap0_le32 : cap0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hchunk0_le32 (by omega) (by omega)
    have hchunk0_le_cap0 : chunk0.length ≤ cap0 := Pure.rawVecGrowCap_ge_req 0 chunk0.length
    have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hcap0_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by omega
    have hrmax0 : ReadMaxInv cap0 0x2000#64 := ReadMaxInv_init hcap0_le32
    have hfuel0 : origStdin.length < cap0 * 2 ^ Pure.STDIN_GROW_FUEL :=
      Pure.stdin_grow_fuel_init hcap0_ge8 horig_max
    have ⟨hbud_phys, hbud_slots⟩ := hbudget_nonempty hempty
    have hchunk0_ne0 : BitVec.ofNat 64 chunk0.length ≠ 0#64 := by
      intro h; have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; change chunk0.length = 0 at hv; omega
    refine Entails.trans (sepConj_mono_right F6 (hProbePostNonempty hempty rvProbe)) ?_
    dsimp only
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun ptr0 => ?_
    rw [sepConj_comm F6, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hrv, hptr0_ne, hptr0_al, hptr0_va, hptr0_64⟩ => ?_
    subst hrv
    change _ ⊢ wpOps _ _ _ _ _ _ _
      (.int .w64 (BitVec.ofNat 64 chunk0.length) :: .int .w64 0#64 :: _) _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 1#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (BitVec.ofNat 64 chunk0.length))
      (by change Val.int .w64 (0#64 ||| BitVec.ofNat 64 chunk0.length) = _; simp) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 6 _ post tailPost 2 24 [5, 0] 7 [12, 0, 11, 10, 9, 8] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 7
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 chunk0.length),
       .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
    -- Block 7: chunk0.length != 0 -> Block 8
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      7 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 chunk0.length),
         .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _
      [.int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0x2000#64,
       .int .w64 (BitVec.ofNat 64 chunk0.length), .int .w64 vecPtr] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 0#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
      (by change Val.bool (BitVec.ofNat 64 chunk0.length == 0#64) = Val.bool false
          rw [beq_eq_false_iff_ne.mpr hchunk0_ne0]) ?_
    refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
    refine wpTerm_condBr_erased envCtx 7 _ post tailPost 0 10 [6] 8 [7, 5, 4, 3, 2] _ _ ?_
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 8
      [.int .w64 vecPtr, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
    -- Block 8: initialize scratch [ab 0..ab 0+24), load len & cap -> Block 9 or 13 -> Block 17
    refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
      8 [.int .w64 vecPtr, .int .w64 0x2000#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64] _ rfl _ ?_
    change _ ⊢ wpOps _ _ _ _ _ _ _
      [.int .w64 0#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0x2000#64, .int .w64 vecPtr] _
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0))
      (by simp [evalCorePureOp]) ?_
    refine wpOps_store_uninit_at envCtx cfg ab onExit .w64 0 1 _ _ _ _ _ (ab 0)
      (leBytes64 0#64) rfl rfl
      (by dsimp only [F6]; rw [alloca48_split_dr]; sep_frame; exact Entails.rfl) ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 16#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (vecPtr + 16#64)) rfl ?_
    refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
      (leBytes64 (BitVec.ofNat 64 chunk0.length)) (.int .w64 (BitVec.ofNat 64 chunk0.length))
      rfl rfl (decodeLE_leBytes64 _) (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_load_at envCtx cfg ab onExit .w64 8 _ _ _ _ _ vecPtr .full
      (leBytes64 (BitVec.ofNat 64 cap0)) (.int .w64 (BitVec.ofNat 64 cap0))
      rfl rfl (decodeLE_leBytes64 _) (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 8#64))
      (by simp [evalCorePureOp]) ?_
    refine wpOps_store_uninit_at envCtx cfg ab onExit .w64 0 7 _ _ _ _ _ (ab 0 + 8#64)
      (leBytes64 0#64) rfl rfl (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
    refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (ab 0 + 16#64))
      (by change Val.int .w64 ((ab 0 + 8#64) + 8#64) = _; rw [BitVec.add_assoc]; rfl) ?_
    refine wpOps_store_uninit_at envCtx cfg ab onExit .w64 0 10 _ _ _ _ _ (ab 0 + 16#64)
      (leBytes64 0#64) rfl rfl (by sep_frame; exact Entails.rfl) ?_
    have hloop_call :
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsToUninit (ab 0 + 24#64) 24 ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
         ptsToU64 (vecPtr + 8#64) .full ptr0 ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk0.length) ∗
         ptsTo ptr0 .full chunk0 ∗
         ptsToUninit (ptr0 + BitVec.ofNat 64 chunk0.length) (cap0 - chunk0.length) ∗
         block ptr0 cap0 ∗
         stdinStream (origStdin.drop 32) ∗
         heapLoop phys1 slots1 ∗
         frame) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
          15 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 0x2000#64,
              .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)] := by
      refine Entails.trans
        (Entails.trans (by sep_cancel : _ ⊢
            ptsToUninit (ab 0 + 24#64) 24 ∗
            (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
             ptsToU64 (ab 0 + 16#64) .full 0#64 ∗
             ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
             ptsToU64 (vecPtr + 8#64) .full ptr0 ∗
             ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk0.length) ∗
             ptsTo ptr0 .full chunk0 ∗
             ptsToUninit (ptr0 + BitVec.ofNat 64 chunk0.length) (cap0 - chunk0.length) ∗
             block ptr0 cap0 ∗ stdinStream (origStdin.drop 32) ∗ heapLoop phys1 slots1 ∗ frame))
          (Entails.trans (sepConj_mono_left _ (drOut24Slot_of_uninit (ab 0 + 24#64))) (by sep_cancel)))
        (defaultRead_loop_blk17_wp envCtx cfg ab onExit heapLoop block vecPtr
          physAvail slotsAvail physSlack slotsSlack origStdin readSpec fgSpec frame post tailPost
          horig_max hReadCall hReadPre hReadPost hFgCall hFgPre hFgPost
          (hDoneNonempty hempty)
          Pure.STDIN_GROW_FUEL cap0 phys1 slots1 ptr0 0x2000#64 chunk0 (origStdin.drop 32)
          hchunk0_le_cap0 hcap0_ge8 hcap0_max hrmax0 hptr0_ne hptr0_al hptr0_va hptr0_64
          (List.take_append_drop 32 origStdin) hfuel0
          (by dsimp only [phys1, cap0, chunk0] at hbud_phys ⊢; omega)
          (by dsimp only [slots1, cap0, chunk0] at hbud_slots ⊢; omega)
          (by omega) (by omega))
    by_cases hcap0_eq : cap0 = chunk0.length
    · refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
        (by change Val.bool (BitVec.ofNat 64 chunk0.length == BitVec.ofNat 64 cap0) = Val.bool true
            rw [hcap0_eq]; simp) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 8 _ post tailPost 0 13 [13, 4, 12, 11, 10, 5] 9 [13, 4, 12, 11, 10, 5] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 13
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 0x2000#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)]
      refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        13 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 0x2000#64,
            .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)] _ rfl _ ?_
      change _ ⊢ wpOps _ _ _ _ _ _ _
        [.int .w64 (BitVec.ofNat 64 chunk0.length), .int .w64 0#64, .int .w64 0#64,
         .int .w64 0x2000#64, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 vecPtr] _
      have hcap0_ne0 : BitVec.ofNat 64 cap0 ≠ 0#64 := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; change cap0 = 0 at hv; omega
      refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool true)
        (by change Val.bool (!(BitVec.ofNat 64 cap0 == 0#64)) = Val.bool true
            rw [beq_eq_false_iff_ne.mpr hcap0_ne0]; rfl) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 13 _ post tailPost 0 15 [6, 5, 4, 3, 2, 1] 14 [6, 4, 3, 2] _ _ ?_
      exact Entails.trans (by sep_cancel) hloop_call
    · have hne0_bv : BitVec.ofNat 64 chunk0.length ≠ BitVec.ofNat 64 cap0 := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hcap0_eq hv.symm
      refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.bool false)
        (by change Val.bool (BitVec.ofNat 64 chunk0.length == BitVec.ofNat 64 cap0) = Val.bool false
            rw [beq_eq_false_iff_ne.mpr hne0_bv]) ?_
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_condBr_erased envCtx 8 _ post tailPost 0 13 [13, 4, 12, 11, 10, 5] 9 [13, 4, 12, 11, 10, 5] _ _ ?_
      change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 9
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 0x2000#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)]
      refine wpBlockTerm_step_erased envCtx cfg stdinDefaultReadToEnd_l2 ab post tailPost onExit
        9 [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 0x2000#64,
           .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)] _ rfl _ ?_
      change _ ⊢ wpOps _ _ _ _ _ _ _
        [.int .w64 (BitVec.ofNat 64 chunk0.length), .int .w64 0#64, .int .w64 0#64,
         .int .w64 0x2000#64, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 vecPtr] _
      refine wpOps_nil_erased envCtx cfg ab onExit _ _ _ ?_
      refine wpTerm_br_erased envCtx 9 _ post tailPost 15 [5, 4, 3, 2, 1, 0] _ _ ?_
      exact Entails.trans (by sep_cancel) hloop_call

end VerifiedLibraries.RustStd

end
