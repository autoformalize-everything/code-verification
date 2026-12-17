/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.V4.MemsetV4

/-!
# `memset` (`MuslRust` AArch64 `src/string/aarch64/memset.S` Proof — ProofLib V4 Shallow)

Verifies `memsetAtom` (`260` B, `stackNeed := 0`) across all size paths (`n = 0`, `1 ≤ n ≤ 3`,
`4 ≤ n ≤ 7`, `8 ≤ n ≤ 15`, `16 ≤ n ≤ 31`, `32 ≤ n ≤ 63`, `64 ≤ n ≤ 96`, and `n ≥ 97` including
both the `val == 0 ∧ n ≥ 160` `DCZID_EL0` + `64`-byte `dc zva` loop and the 16-byte-aligned
`stp q0, q0` loop) against `memsetUninitSpec` and `memsetSpec` over the kernel-verified ProofLib V4
L2 IR (`memset_l2` / `memset_lower_l2`) using `ProofLib.V4.Shallow` (`WorldState UninitRegion`,
`wpOps_cons_store_world_off_erased`, `wpOps_bupd_left_erased`, `wpOps_materialize_uninit`, and
`RegionLiftTerm`), and registers `@[fn_spec "memset"]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace VerifiedLibraries.MuslRust.MemsetTac

open Arm64
open AtomSep
open VerifiedLibraries.MuslRust

public section

/-- Destination sub-buffer `[dst, dst + m)` whose first `k` bytes (`k ≤ m`) hold
    `List.replicate k b` and whose remaining `m - k` bytes are `ptsToUninit`. -/
@[expose] def FillPrefix (dst : BitVec 64) (b : BitVec 8) (m k : Nat) : SepProp :=
  ptsTo dst .full (List.replicate k b) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)

theorem fillPrefix_zero (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    ptsToUninit dst m = FillPrefix dst b m 0 := by
  unfold FillPrefix
  simp only [List.replicate_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem fillPrefix_full (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    FillPrefix dst b m m = ptsTo dst .full (List.replicate m b) := by
  unfold FillPrefix
  simp only [Nat.sub_self, ptsToUninit_zero, sepConj_emp]

end -- public section

end VerifiedLibraries.MuslRust.MemsetTac

namespace VerifiedLibraries.MuslRust

open _root_.Arm64
open _root_.Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.MemsetTac
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.V4

/-! ## 1. Pure BitVec & SIMD Bridge Helpers -/

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem mapSimdLanes_dup_eq (b : BitVec 8) :
    (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) = dupByte128 b := by
  have h16 : (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) =
      Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
        let outLane := b.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold mapSimdLanes
    simp only [↓reduceIte, Nat.reduceDiv, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]; rfl
  rw [h16]
  exact forall_bv8 (fun x =>
    Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
      let outLane := x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
      Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) = dupByte128 x) (by decide) b

private theorem dupV0_eq (w : BitVec 64) :
    (mapSimdLanes true 8 0#128 fun _ => BitVec.zeroExtend 128 w &&& ((1#128 <<< 8) - 1#128)) =
      dupByte128 (w.truncate 8) := by
  have hmask : ((1#128 <<< 8) - 1#128 : BitVec 128) = 255#128 := by decide
  rw [hmask, zeroExtend128_and_255_eq]
  exact mapSimdLanes_dup_eq (w.truncate 8)

private theorem getSimdLane_dupByte128_0 (b : BitVec 8) :
    (getSimdLane (dupByte128 b) 64 0).truncate 64 = dupByte64 b :=
  forall_bv8 (fun x => (getSimdLane (dupByte128 x) 64 0).truncate 64 = dupByte64 x) (by decide) b

private theorem trunc32_and_ff_eq_zero_iff (c : BitVec 64) :
    ((c.truncate 32 &&& 0xff#32) == 0#32) = true ↔ c.truncate 8 = 0#8 := by
  have h : (c.truncate 32 &&& 0xff#32) = (c.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hff : (0xff#32 : BitVec 32).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hi]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [h8, hff]
    · have hff : (0xff#32 : BitVec 32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp [hi]
        have hpow : 256 ≤ 2 ^ i := by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 255 < 2 ^ i)]
      simp [h8, hff]
  rw [h]
  constructor
  · intro heq
    have h0 : (c.truncate 8).zeroExtend 32 = 0#32 := eq_of_beq heq
    have h1 := congrArg (BitVec.truncate 8) h0
    simpa using h1
  · intro hb
    rw [hb]; decide

private theorem ult_ofNat_iff {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = decide (c < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

private theorem ule_ofNat_iff {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ule (BitVec.ofNat 64 n) = decide (c ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

private theorem bit_and_eq_zero_iff {n k : Nat} (hk : k < 64) :
    ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) == 0#64) = !(BitVec.ofNat 64 n).getLsbD k := by
  have hpow_bit : ∀ i, (BitVec.ofNat 64 (2 ^ k)).getLsbD i = (decide (i < 64) && decide (i = k)) := by
    intro i
    rw [BitVec.getLsbD_ofNat]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      by_cases hik : k = i <;> simp [hik, eq_comm]
    · simp [hi]
  by_cases hb : (BitVec.ofNat 64 n).getLsbD k = true
  · rw [hb, Bool.not_true]
    cases h0 : ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) == 0#64)
    · rfl
    · have heq := congrArg (fun x : BitVec 64 => x.getLsbD k) (eq_of_beq h0)
      simp only [BitVec.getLsbD_and, hb, hpow_bit, hk, decide_true, Bool.true_and,
        BitVec.getLsbD_zero] at heq
      cases heq
  · have hbf : (BitVec.ofNat 64 n).getLsbD k = false := by
      cases h : (BitVec.ofNat 64 n).getLsbD k <;> simp_all
    rw [hbf, Bool.not_false]
    have h0 : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, hpow_bit, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hbf]
      · simp [hik]
    rw [h0]; rfl

private theorem encodeLE_fill_b8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 ((dupByte64 b).truncate 8)) = List.replicate 1 b :=
  encode_fill_b8 b

private theorem encodeLE_fill_h16 (b : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 ((dupByte64 b).truncate 16)) = List.replicate 2 b :=
  encode_fill_h16 b

private theorem encodeLE_fill_w32 (b : BitVec 8) :
    Val.encodeLE .w32 (.int .w32 ((dupByte64 b).truncate 32)) = List.replicate 4 b :=
  encode_fill_w32 b

private theorem encodeLE_fill_x64 (b : BitVec 8) :
    Val.encodeLE .w64 (.int .w64 (dupByte64 b)) = List.replicate 8 b :=
  encode_fill_x64 b

private theorem encodeLE_fill_q128 (b : BitVec 8) :
    Val.encodeLE .w128 (.v128 (dupByte128 b)) = List.replicate 16 b :=
  encode_fill_q128 b

private theorem encodeLE_fill_zero128 {b : BitVec 8} (hb : b = 0#8) :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 b := by
  subst hb; decide

/-! ## 2. ProofLib V4 Shallow `fillWorld` Representation & Store Steppers -/

private abbrev uninitSpec : ShallowState UninitRegion SepProp :=
  Shallow.uninitRegionState (L := arm64V4Arch.logic)

/-- Shallow `WorldState UninitRegion` corresponding to `FillPrefix dst b m k`:
    origin `0` holds the filled prefix `[dst, dst + k)` and `user` holds the trailing
    uninitialized region `[dst + k, dst + m)`. -/
private def fillWorld (dst : BitVec 64) (b : BitVec 8) (m k : Nat) : WorldState UninitRegion :=
  { mem := memStateSingleMut dst (List.replicate k b)
    user := ⟨dst + BitVec.ofNat 64 k, m - k⟩ }

private theorem fillWorld_interp (dst : BitVec 64) (b : BitVec 8) (m k : Nat) :
    Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m k) =
      FillPrefix dst b m k := by
  change (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut dst (List.replicate k b)) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)) = FillPrefix dst b m k
  rw [memStateSingleMut_interp_eq]
  rfl

private theorem spliceBytes_replicate {k off len : Nat} {b : BitVec 8} (h : off + len ≤ k) :
    spliceBytes (List.replicate k b) off len (List.replicate len b) = List.replicate k b := by
  unfold spliceBytes
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega),
      List.replicate_append_replicate, List.replicate_append_replicate,
      show off + len + (k - (off + len)) = k by omega]

private theorem memStateSingleMut_storeVal_replicate {dst : BitVec 64} {b : BitVec 8}
    {k off : Nat} {w : MemW} {v : Val}
    (hEnc : Val.encodeLE w v = List.replicate w.bytes b) (hBnd : off + w.bytes ≤ k) :
    (memStateSingleMut dst (List.replicate k b)).storeVal w ⟨0, off, w.bytes⟩ v =
      memStateSingleMut dst (List.replicate k b) := by
  dsimp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin]
  congr 1
  funext i
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, hEnc]
    exact spliceBytes_replicate hBnd
  | succ _ => rfl

private theorem fillWorld_shrink_bupd {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat}
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64) (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) :
    Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ⊢
      |==> Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m offSlice) := by
  rw [fillWorld_interp, fillWorld_interp]
  unfold FillPrefix
  have hrep : List.replicate kIdx b =
      List.replicate offSlice b ++ List.replicate (kIdx - offSlice) b := by
    rw [List.replicate_append_replicate, show offSlice + (kIdx - offSlice) = kIdx by omega]
  have hsplit : ptsTo dst .full (List.replicate kIdx b) =
      (ptsTo dst .full (List.replicate offSlice b) ∗
       ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate (kIdx - offSlice) b)) := by
    conv => lhs; rw [hrep]
    rw [ptsTo_append (by simp only [List.length_replicate]; omega), List.length_replicate]
  have hmerge :
      (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
       ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx)) =
      ptsToUninit (dst + BitVec.ofNat 64 offSlice) (m - offSlice) := by
    symm
    conv => lhs; rw [show m - offSlice = (kIdx - offSlice) + (m - kIdx) by omega]
    rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
        show offSlice + (kIdx - offSlice) = kIdx by omega]
  rw [hsplit]
  have hlen : (List.replicate (kIdx - offSlice) b).length = kIdx - offSlice := List.length_replicate
  have hstep :
      (ptsTo dst .full (List.replicate offSlice b) ∗
       ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate (kIdx - offSlice) b) ∗
       ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx)) ⊢
      |==> (ptsTo dst .full (List.replicate offSlice b) ∗
        (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
         ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx))) := by
    conv => rhs; arg 1; arg 2; arg 1; arg 2; rw [← hlen]
    sep_frame
  exact Entails.trans (by sep_perm) (Entails.trans hstep (bupd_mono (by rw [hmerge]; sep_perm)))

private theorem fillWorld_alloc_merge {dst : BitVec 64} {b : BitVec 8} {m offSlice len : Nat}
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64) (hbnd : offSlice + len ≤ m) :
    Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
        ⟨((memStateSingleMut dst (List.replicate offSlice b)).alloc
            ⟨.mut, ⟨dst + BitVec.ofNat 64 offSlice, len⟩⟩ (List.replicate len b)).1,
          (fillWorld dst b m offSlice).user.advance len⟩ =
      Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
        (fillWorld dst b m (offSlice + len)) := by
  rw [fillWorld_interp]
  unfold FillPrefix
  change ((ptsTo dst .full (List.replicate offSlice b) ∗
      (ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate len b) ∗ emp)) ∗
    ptsToUninit ((dst + BitVec.ofNat 64 offSlice) + BitVec.ofNat 64 len) ((m - offSlice) - len)) =
    (ptsTo dst .full (List.replicate (offSlice + len) b) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (offSlice + len)) (m - (offSlice + len)))
  rw [sepConj_emp, AtomSep.atomAddr_add_off_add, Nat.sub_sub]
  have happ := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := List.replicate offSlice b) (bs2 := List.replicate len b)
    (by simp only [List.length_replicate]; omega)
  simp only [List.length_replicate, List.replicate_append_replicate] at happ
  rw [← happ]

section V4FillHelpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

/-- Unified Shallow V4 store step over `fillWorld dst b m kIdx`:
    uses `wpOps_cons_store_world_off_erased` for in-prefix overwrites and
    `wpOps_bupd_left_erased` + `wpOps_materialize_uninit` for extensions into `UninitRegion`. -/
private theorem wpOps_store_fillWorld {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 offSlice)
    (hEnc : Val.encodeLE w (envGet env valVar) = List.replicate w.bytes b)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + w.bytes ≤ m)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
          (fillWorld dst b m (max kIdx (offSlice + w.bytes))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  by_cases hinside : offSlice + w.bytes ≤ kIdx
  · have hmax : max kIdx (offSlice + w.bytes) = kIdx := by omega
    refine wpOps_cons_store_world_off_erased (stSpec := uninitSpec)
      (oid := 0) (o := ⟨.mut, ⟨dst, kIdx⟩⟩) (off := offSlice)
      (by simp [fillWorld, memStateSingleMut, memStateOfEntries])
      rfl (show dst.toNat + kIdx ≤ 2 ^ 64 by omega)
      (memStateSingleMut_wellSized dst (List.replicate kIdx b))
      hAddr (by omega) ?_
    have hEq : (fillWorld dst b m kIdx).withMem
        ((fillWorld dst b m kIdx).mem.storeVal w ⟨0, offSlice, w.bytes⟩ (envGet env valVar)) =
        fillWorld dst b m kIdx := by
      dsimp only [WorldState.withMem, fillWorld]
      congr 1
      exact memStateSingleMut_storeVal_replicate hEnc hinside
    rw [hEq, ← hmax]
    exact hCont
  · have hmax : max kIdx (offSlice + w.bytes) = offSlice + w.bytes := by omega
    have hUpd :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ∗ F) ⊢
        |==> (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m offSlice) ∗ F) := by
      refine Entails.trans (sepConj_mono_left F (fillWorld_shrink_bupd hdst_bound hk_le hoff_le_k)) ?_
      exact bupd_frame_r _ _
    refine wpOps_bupd_left_erased hUpd ?_
    refine wpOps_materialize_uninit (ws := fillWorld dst b m offSlice) (F := F)
      hAddr (by dsimp [fillWorld]; omega) ?_
    refine Entails.trans (Entails.of_eq ?_) hCont
    rw [hEnc, hmax]
    exact congrArg (· ∗ F) (fillWorld_alloc_merge hdst_bound hbnd)

private theorem envGet_cons_succ (x : Val) (env : List Val) (i : VarId) :
    envGet (x :: env) (i + 1) = envGet env i := rfl

private theorem wpOps_pure_step {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {v : Val} {k : List Val → SepProp} {P : SepProp}
    (hVal : evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env argVars) = v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k := by
  dsimp only [wpOps]
  rw [wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit pop argVars env]
  change P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
    (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env argVars) :: env) k
  rw [hVal]
  exact hCont

/-- Compound Shallow stepper for `str q0, [base, #offC]` (`3` ops) over `fillWorld`. -/
private theorem wpOps_str_q0_off_fillWorld {baseVar v0Var : VarId} {offC : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst base : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hBase : envGet env baseVar = .int .w64 base)
    (hV0 : envGet env v0Var = .v128 (dupByte128 b))
    (hAddr : base + offC = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 16 ≤ m)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
          (fillWorld dst b m (max kIdx (offSlice + 16))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (.int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] ::
         .pure (.bin .add .w64) [baseVar + 1, 0] ::
         .store .w128 0 (v0Var + 2) :: rest) env k := by
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (base + offC))
    (by simp only [evalCorePureOp, envGetList, List.map, envGet_cons_succ, hBase]; rfl) ?_
  exact wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice)
    (by simp [envGet, Val.as64, hAddr])
    (by rw [show v0Var + 2 = (v0Var + 1) + 1 from rfl, envGet_cons_succ, envGet_cons_succ,
            hV0, encodeLE_fill_q128])
    hdst_bound hk_le hoff_le_k hbnd hCont

/-- Compound Shallow stepper for `stp q0, q0, [base, #offC]` (`6` ops) over `fillWorld`. -/
private theorem wpOps_stp_q0_off_fillWorld {baseVar v0Var : VarId} {offC : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst base : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hBase : envGet env baseVar = .int .w64 base)
    (hV0 : envGet env v0Var = .v128 (dupByte128 b))
    (hAddr : base + offC = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 32 ≤ m)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
          (fillWorld dst b m (max kIdx (offSlice + 32))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (.int .w64 (base + offC + 16#64) :: .int .w64 16#64 ::
           .int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] ::
         .pure (.bin .add .w64) [baseVar + 1, 0] ::
         .store .w128 0 (v0Var + 2) ::
         .pure (.const .w64 16#64) [] ::
         .pure (.bin .add .w64) [1, 0] ::
         .store .w128 0 (v0Var + 4) :: rest) env k := by
  refine wpOps_str_q0_off_fillWorld hBase hV0 hAddr hdst_bound hk_le hoff_le_k (by omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (base + offC + 16#64)) rfl ?_
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice + 16)
    (by simp [envGet, Val.as64, hAddr, add_off_add_lit (a := offSlice) (b := 16) rfl])
    (by rw [show v0Var + 4 = (((v0Var + 1) + 1) + 1) + 1 from rfl,
            envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, hV0,
            encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max kIdx (offSlice + 16)) (offSlice + 16 + 16) = max kIdx (offSlice + 32) by omega]
  exact hCont

/-- Compound Shallow stepper for `dc zva, x3` (`13` ops, 4 × 16B zero stores) over `fillWorld`. -/
private theorem wpOps_dczva_fillWorld {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hb0 : b = 0#8)
    (hAddr : envGet env addrVar = .int .w64 (dst + BitVec.ofNat 64 offSlice))
    (hmod64 : (dst + BitVec.ofNat 64 offSlice).toNat % 64 = 0)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 64 ≤ m)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
          (fillWorld dst b m (max kIdx (offSlice + 64))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (.int .w64 (dst + BitVec.ofNat 64 offSlice + 48#64) :: .int .w64 48#64 ::
           .int .w64 (dst + BitVec.ofNat 64 offSlice + 32#64) :: .int .w64 32#64 ::
           .int .w64 (dst + BitVec.ofNat 64 offSlice + 16#64) :: .int .w64 16#64 ::
           .v128 0#128 ::
           .int .w64 (dst + BitVec.ofNat 64 offSlice) ::
           .int .w64 0xffffffffffffffc0#64 :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b m kIdx) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (.pure (.const .w64 0xffffffffffffffc0#64) [] ::
         .pure (.bin .and .w64) [addrVar + 1, 0] ::
         .pure (.const128 0#128) [] ::
         .store .w128 1 0 ::
         .pure (.const .w64 16#64) [] ::
         .pure (.bin .add .w64) [2, 0] ::
         .store .w128 0 2 ::
         .pure (.const .w64 32#64) [] ::
         .pure (.bin .add .w64) [4, 0] ::
         .store .w128 0 4 ::
         .pure (.const .w64 48#64) [] ::
         .pure (.bin .add .w64) [6, 0] ::
         .store .w128 0 6 :: rest) env k := by
  have hal : (dst + BitVec.ofNat 64 offSlice) &&& 0xffffffffffffffc0#64 =
      dst + BitVec.ofNat 64 offSlice := and_not63_eq_self hmod64
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice))
    (by simp only [evalCorePureOp, envGetList, List.map, envGet_cons_succ, hAddr]; dsimp [envGet, evalBinOp, Val.asInt]; rw [hal]) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice)
    (by rfl) (by exact encodeLE_fill_zero128 hb0)
    hdst_bound hk_le hoff_le_k (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 16#64)) rfl ?_
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice + 16)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 16) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 32#64)) rfl ?_
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice + 32)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 32) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 48#64)) rfl ?_
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := offSlice + 48)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 48) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max (max (max kIdx (offSlice + MemW.w128.bytes)) (offSlice + 16 + MemW.w128.bytes))
        (offSlice + 32 + MemW.w128.bytes)) (offSlice + 48 + MemW.w128.bytes) =
        max kIdx (offSlice + 64) by dsimp [MemW.bytes]; omega]
  exact hCont

/-- V4 `memset` return postcondition. -/
private def memsetV4Post (dst : BitVec 64) (b : BitVec 8) (n : Nat) : List Val → SepProp
  | [.int .w64 rv] => |==> (emp ∗ (ptsTo dst .full (List.replicate n b) ∗ ⌜rv = dst⌝))
  | _ => ⌜False⌝

private theorem wpOps_ret_memset {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {tailPost : List Val → SepProp}
    {v : VarId} {env : List Val}
    (hv : envGet env v = .int .w64 dst) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n n) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump
          (memsetV4Post dst b n) tailPost (.ret [v]) env') := by
  wp_erased_term
  simp only [hv, memsetV4Post, fillWorld_interp, fillPrefix_full]
  refine Entails.trans ?_ (bupd_intro _)
  sep_cancel

private theorem wpOps_isaRaw_det1 {r : RawId} {argVar : VarId} {inVal outVal : Val}
    {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hTab : arm64RawTable r = some (eff, timing, [retTy]))
    (hArg : envGet env argVar = inVal)
    (hRel : ∀ outs, arm64RawRel cfg r [inVal] outs → outs = [outVal])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r [argVar] :: rest) env k := by
  dsimp only [wpOps]
  rw [wpOp_isaRaw_erased_eq arm64V4Arch envCtx cfg ab onExit r eff timing [retTy]
      [argVar] env _ (by rw [arm64V4Arch_rawTable]; exact hTab)]
  change P ⊢ ∀ₛ outs : List Val,
    ⌜arm64V4Arch.rawRel cfg r (envGetList env [argVar]) outs ∧ outs.length = [retTy].length⌝ -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k
  refine sepForall_intro fun outs => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hR, _⟩ => ?_
  simp only [envGetList, List.map, hArg, arm64V4Arch_rawRel] at hR
  rw [hRel outs hR]
  exact hCont

end V4FillHelpers

/-! ## 3. V4 Shallow Block & `RegionLiftTerm` Loop Proofs (`memset_l2`, Blocks `0..22`) -/

section V4Blocks

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

/-! ### 3a. Small Sizes (`0..15`, Blocks `9, 8, 7, 6, 5, 4, 3, 2`) -/

private theorem memset_v4_blk9 {dst : BitVec 64} {b : BitVec 8} {n : Nat} :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n n) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 9 [.int .w64 dst] := by
  wp_erased_enter
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk8 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 2 ≤ n) (hn_hi : n ≤ 3) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 1) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 8
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w16) (b := b) (offSlice := n - 2)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 2) (negLit := 0xfffffffffffffffe#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_h16])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 1 (n - 2 + MemW.w16.bytes) = n by dsimp [MemW.bytes]; omega]
  wp_erased_term
  exact memset_v4_blk9

private theorem memset_v4_blk7 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 3) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 7
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w8) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_b8])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w8.bytes) = 1 from rfl]
  wp_erased_pure
  wp_erased_split hBr
  · rw [bit_and_eq_zero_iff (k := 1) (by omega)] at hBr
    have hn1 := tbz1_true_eq1 hn_lo hn_hi hBr
    subst hn1
    exact memset_v4_blk9
  · rw [bit_and_eq_zero_iff (k := 1) (by omega)] at hBr
    have hn2 := tbz1_false_ge2 hn_lo hn_hi hBr
    exact memset_v4_blk8 hdst_bound hn2 hn_hi

private theorem memset_v4_blk6 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 3) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 6
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_split hBr
  · have hn0 := cbz_true_eq0 hn_hi hBr
    subst hn0
    exact memset_v4_blk9
  · have hn1 := cbz_false_ge1 hn_hi hBr
    exact memset_v4_blk7 hdst_bound hn1 hn_hi

private theorem memset_v4_blk5 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 4 ≤ n) (hn_hi : n ≤ 7) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 5
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w32) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_w32])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w32) (b := b) (offSlice := n - 4)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 4) (negLit := 0xfffffffffffffffc#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_w32])
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max 0 (0 + MemW.w32.bytes)) (n - 4 + MemW.w32.bytes) = n by dsimp [MemW.bytes]; omega]
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk4 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 7) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 4
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_split hBr
  · rw [bit_and_eq_zero_iff (k := 2) (by omega)] at hBr
    exact memset_v4_blk6 hdst_bound (tbz2_true_le3 hn_hi hBr)
  · rw [bit_and_eq_zero_iff (k := 2) (by omega)] at hBr
    exact memset_v4_blk5 hdst_bound (tbz2_false_ge4 hn_hi hBr) hn_hi

private theorem memset_v4_blk3 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 8 ≤ n) (hn_hi : n ≤ 15) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 3
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  wp_erased_enter
  refine wpOps_store_fillWorld (w := .w64) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_x64])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w64) (b := b) (offSlice := n - 8)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 8) (negLit := 0xfffffffffffffff8#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_x64])
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max 0 (0 + MemW.w64.bytes)) (n - 8 + MemW.w64.bytes) = n by dsimp [MemW.bytes]; omega]
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk2 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 b)] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 b) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 15) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 2
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  refine wpOps_isaRaw_det1 (r := 5255) (inVal := .v128 (dupByte128 b))
    (outVal := .int .w64 (dupByte64 b))
    (eff := .pureDet) (timing := .ditSafe) (retTy := .int .w64)
    rfl rfl
    (fun outs hR => by
      rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hR
      rw [hUmov outs hR, getSimdLane_dupByte128_0]) ?_
  wp_erased_pure
  wp_erased_split hBr
  · rw [bit_and_eq_zero_iff (k := 3) (by omega)] at hBr
    exact memset_v4_blk4 hdst_bound (tbz3_true_le7 hn_hi hBr)
  · rw [bit_and_eq_zero_iff (k := 3) (by omega)] at hBr
    exact memset_v4_blk3 hdst_bound (tbz3_false_ge8 hn_hi hBr) hn_hi

/-! ### 3b. Medium Sizes (`16..96`, Blocks `13, 12, 11, 14, 10, 1`) -/

private theorem memset_v4_blk13 {dst : BitVec 64} {b : BitVec 8} {n : Nat} :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n n) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 13 [.int .w64 dst] := by
  wp_erased_enter
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk12 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 32 ≤ n) (hn_hi : n ≤ 63) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) 16) ∗
      ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 12
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  by_cases hge48 : 48 ≤ n
  · have hdst_sub : dst.toNat + (n - 16) ≤ 2 ^ 64 := by omega
    refine wpOps_str_q0_off_fillWorld (baseVar := 2) (v0Var := 0) (offC := 16#64)
      (base := dst) (b := b) (offSlice := 16) rfl rfl rfl
      hdst_sub (by omega) (by omega) (by omega) ?_
    refine wpOps_str_q0_off_fillWorld (baseVar := 3) (v0Var := 2) (offC := 0xffffffffffffffe0#64)
      (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
      (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
      hdst_sub (by omega) (by omega) (by omega) ?_
    rw [show max (max 16 (16 + 16)) (n - 32 + 16) = n - 16 by omega]
    have hcomb :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) (n - 16)) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) =
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n n) ∗ emp) := by
      rw [fillWorld_interp, fillWorld_interp, fillPrefix_full, fillPrefix_full, sepConj_emp]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate (n - 16) b) (bs2 := List.replicate 16 b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate,
        show (n - 16) + 16 = n by omega] at happ
      exact happ.symm
    rw [hcomb]
    wp_erased_term
    exact memset_v4_blk13
  · have hle47 : n ≤ 47 := by omega
    wp_erased_pure
    have hrep16 : List.replicate 16 b =
        List.replicate (48 - n) b ++ List.replicate (n - 32) b := by
      rw [List.replicate_append_replicate, show (48 - n) + (n - 32) = 16 by omega]
    have hpts_split :
        ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) =
        (ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ∗
         ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
      conv => lhs; rw [hrep16]
      rw [ptsTo_append (by simp only [List.length_replicate]; omega),
          List.length_replicate, AtomSep.atomAddr_add_off_add,
          show (n - 16) + (48 - n) = 32 by omega]
    have hBupd :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) 16) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) ⊢
        |==> (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b 32 16) ∗
          ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
      rw [fillWorld_interp, fillWorld_interp, hpts_split]
      unfold FillPrefix
      have hu16 : ptsToUninit (dst + BitVec.ofNat 64 16) (32 - 16) =
          (ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
           ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) (48 - n)) := by
        conv => lhs; arg 2; rw [show 32 - 16 = ((n - 16) - 16) + (48 - n) by omega]
        rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
            show 16 + ((n - 16) - 16) = n - 16 by omega]
      rw [hu16]
      have hlen_f : (List.replicate (48 - n) b).length = 48 - n := List.length_replicate
      have hstep :
          (ptsTo dst .full (List.replicate 16 b) ∗
           ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
           ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ∗
           ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) ⊢
          |==> (ptsTo dst .full (List.replicate 16 b) ∗
            ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) (48 - n) ∗
            ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
        conv => rhs; arg 1; arg 2; arg 2; arg 1; arg 2; rw [← hlen_f]
        sep_frame
      exact Entails.trans (by sep_perm) (Entails.trans hstep (bupd_mono (by sep_perm)))
    refine wpOps_bupd_left_erased hBupd ?_
    refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := 16)
      (by simp [envGet, Val.as64])
      (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
      (by omega) (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
    rw [show max 16 (16 + MemW.w128.bytes) = 32 from rfl]
    have hcomb32 :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b 32 32) ∗
          ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) =
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n n) ∗ emp) := by
      rw [fillWorld_interp, fillWorld_interp, fillPrefix_full, fillPrefix_full, sepConj_emp]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate 32 b) (bs2 := List.replicate (n - 32) b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate,
        show 32 + (n - 32) = n by omega] at happ
      exact happ.symm
    rw [hcomb32]
    refine wpOps_str_q0_off_fillWorld (baseVar := 3) (v0Var := 2) (offC := 0xffffffffffffffe0#64)
      (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
      (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
      hdst_bound (by omega) (by omega) (by omega) ?_
    rw [show max n (n - 32 + 16) = n by omega]
    wp_erased_term
    exact memset_v4_blk13

private theorem memset_v4_blk11 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 16 ≤ n) (hn_hi : n ≤ 63) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 11
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  wp_erased_pure
  have haddr16 : dst + BitVec.ofNat 64 n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n - 16) :=
    add_len_neg_lit (m := 16) (negLit := 0xfffffffffffffff0#64) rfl rfl (by omega) rfl
  by_cases hn31 : n ≤ 31
  · refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := n - 16)
      (by simp [envGet, Val.as64, haddr16])
      (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
      hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
    rw [show max 16 (n - 16 + MemW.w128.bytes) = n by dsimp [MemW.bytes]; omega]
    wp_erased_pure
    wp_erased_split hBr
    · exact memset_v4_blk13
    · exfalso
      rw [bit_and_eq_zero_iff (k := 5) (by omega)] at hBr
      have := tbz5_false_ge32 hn_hi hBr; omega
  · have hge32 : 32 ≤ n := by omega
    have hsplit_tail :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) =
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
            ⟨memStateEmpty, ⟨dst + BitVec.ofNat 64 (n - 16), 16⟩⟩ ∗
          Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) 16)) := by
      rw [fillWorld_interp, fillWorld_interp]
      change ((ptsTo dst .full (List.replicate 16 b) ∗
          ptsToUninit (dst + BitVec.ofNat 64 16) (n - 16)) ∗ emp) =
        ((emp ∗ ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) 16) ∗
          (ptsTo dst .full (List.replicate 16 b) ∗
            ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16)))
      have hrem : n - 16 = (n - 32) + 16 := by omega
      conv => lhs; arg 1; arg 2; rw [hrem, ptsToUninit_add (by omega)]
      rw [AtomSep.atomAddr_add_off_add, show 16 + (n - 32) = n - 16 by omega,
          show (n - 16) - 16 = n - 32 by omega]
      sep_perm
    rw [hsplit_tail]
    refine wpOps_materialize_uninit (ws := ⟨memStateEmpty, ⟨dst + BitVec.ofNat 64 (n - 16), 16⟩⟩)
      (by simp [envGet, Val.as64, haddr16]) (by dsimp [MemW.bytes]; omega) ?_
    have hmat :
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec
            ⟨(memStateEmpty.alloc ⟨.mut, ⟨dst + BitVec.ofNat 64 (n - 16), MemW.w128.bytes⟩⟩
                (Val.encodeLE .w128 (.v128 (dupByte128 b)))).1,
              (UninitRegion.mk (dst + BitVec.ofNat 64 (n - 16)) 16).advance MemW.w128.bytes⟩ ∗
          Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) 16)) =
        (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b (n - 16) 16) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) := by
      rw [encodeLE_fill_q128]
      change (((ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) ∗ emp) ∗
          ptsToUninit ((dst + BitVec.ofNat 64 (n - 16)) + BitVec.ofNat 64 16) (16 - 16)) ∗ _) = _
      rw [Nat.sub_self, ptsToUninit_zero, sepConj_emp, sepConj_emp, sepConj_comm]
    refine Entails.trans (Entails.of_eq hmat) ?_
    wp_erased_pure
    wp_erased_split hBr
    · exfalso
      rw [bit_and_eq_zero_iff (k := 5) (by omega)] at hBr
      have := tbz5_true_le31 hn_hi hBr; omega
    · exact memset_v4_blk12 hdst_bound hge32 hn_hi

private theorem memset_v4_blk14 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 64 ≤ n) (hn_hi : n ≤ 96) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 14
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  refine wpOps_str_q0_off_fillWorld (baseVar := 2) (v0Var := 0) (offC := 16#64)
    (base := dst) (b := b) (offSlice := 16) rfl rfl rfl
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 4) (v0Var := 2) (offC := 32#64)
    (base := dst) (b := b) (offSlice := 32) rfl rfl rfl
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 7) (v0Var := 6) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max (max 16 (16 + 16)) (32 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk10 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 16 ≤ n) (hn_hi : n ≤ 96) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 10
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  refine wpOps_store_fillWorld (w := .w128) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w128.bytes) = 16 from rfl]
  wp_erased_pure
  wp_erased_split hBr
  · have hbit : (BitVec.ofNat 64 n).getLsbD 6 = true := by
      have heq : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = false := by
        cases h : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) <;> simp_all [bne]
      rw [bit_and_eq_zero_iff (k := 6) (by omega)] at heq
      cases hb : (BitVec.ofNat 64 n).getLsbD 6 <;> simp_all
    exact memset_v4_blk14 hdst_bound (tbnz6_true_ge64 hn_hi hbit) hn_hi
  · have hbit : (BitVec.ofNat 64 n).getLsbD 6 = false := by
      have heq : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = true := by
        cases h : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) <;> simp_all [bne]
      rw [bit_and_eq_zero_iff (k := 6) (by omega)] at heq
      cases hb : (BitVec.ofNat 64 n).getLsbD 6 <;> simp_all
    exact memset_v4_blk11 hdst_bound hn_lo (tbnz6_false_le63 hn_hi hbit)

private theorem memset_v4_blk1 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 b)] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 b) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 96) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 1
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_split hBr
  · rw [ule_ofNat_iff (c := 16) (by omega) (by decide)] at hBr
    exact memset_v4_blk10 hdst_bound (of_decide_eq_true hBr) hn_hi
  · rw [ule_ofNat_iff (c := 16) (by omega) (by decide)] at hBr
    exact memset_v4_blk2 hUmov hdst_bound (by have := of_decide_eq_false hBr; omega)

/-! ### 3c. Large Sizes (`97 ≤ n`): `RegionLiftTerm` `stp q0` Loop & `dc zva` Loop (Blocks `22..15`) -/

private theorem memset_v4_blk22 {dst : BitVec 64} {b : BitVec 8} {k n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hk_le : k ≤ n)
    (h64_le_k : n - 64 ≤ k) (hn_lo : 64 ≤ n) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n k) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 22
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  refine wpOps_stp_q0_off_fillWorld (baseVar := 1) (v0Var := 0) (offC := 0xffffffffffffffc0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 64) rfl rfl
    (add_len_neg_lit (m := 64) (negLit := 0xffffffffffffffc0#64) rfl rfl (by omega) rfl)
    hdst_bound hk_le h64_le_k (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 5) (v0Var := 4) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max k (n - 64 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk21_region {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64) :
    let rv : RegionView := { entry := 21, bodyBlocks := [21], exits := [22] }
    let inv : List Val → WorldState UninitRegion → Prop := fun bArgs w =>
      ∃ curOff curRem k : Nat,
        k ≤ n ∧ curOff ≤ k ∧ curOff + 64 + curRem = n ∧ 1 ≤ curRem ∧
        bArgs = [.int .w64 dst, .int .w64 (BitVec.ofNat 64 curRem),
          .int .w64 (dst + BitVec.ofNat 64 curOff - 32#64),
          .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] ∧
        w = fillWorld dst b n k
    let exitPost : RegionPost UninitRegion := fun tgt tArgs w =>
      tgt = 22 ∧ ∃ k : Nat,
        k ≤ n ∧ n - 64 ≤ k ∧ 64 ≤ n ∧
        tArgs = [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] ∧
        w = fillWorld dst b n k
    RegionLiftTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
      (memsetV4Post dst b n) tailPost onExit uninitSpec rv inv exitPost := by
  intro rv inv exitPost
  let meas : List Val → WorldState UninitRegion → Nat := fun bArgs _ =>
    match bArgs with
    | [_, .int .w64 curRem, _, _, _] => curRem.toNat
    | _ => 0
  refine regionLiftTerm_loop_erased (rv := rv) inv meas exitPost rfl ?_
  intro m bArgs w F hInv hMeas hExit
  rcases hInv with ⟨curOff, curRem, k, hk_le, hcur_le_k, hsum, hrem_lo, rfl, rfl⟩
  have hcurRem_lt : curRem < 2 ^ 64 := by omega
  have hm_eq : m = curRem := by
    simp only [meas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurRem_lt] at hMeas
    exact hMeas.symm
  refine wpOps_stp_q0_off_fillWorld (baseVar := 2) (v0Var := 0) (offC := 32#64)
    (base := dst + BitVec.ofNat 64 curOff - 32#64) (b := b) (offSlice := curOff) rfl rfl
    (add_sub32_add_lit (by omega) (by omega))
    hdst_bound hk_le hcur_le_k (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 6) (v0Var := 4) (offC := 64#64)
    (base := dst + BitVec.ofNat 64 curOff - 32#64) (b := b) (offSlice := curOff + 32) rfl rfl
    (add_sub32_add_lit (by omega) (by omega))
    hdst_bound (by omega) (by omega) (by omega) ?_
  wp_erased_pure
  wp_erased_split hBr
  · rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
    have hgt : 64 < curRem := of_decide_eq_true hBr
    rw [bv64_ofNat_sub (by omega), x3_step_64_sub32]
    refine hExit 21 _ (fillWorld dst b n (max (max k (curOff + 32)) (curOff + 32 + 32)))
      (by simp [rv]) (Or.inl ⟨rfl, ?_, ?_⟩)
    · exact ⟨curOff + 64, curRem - 64, max (max k (curOff + 32)) (curOff + 32 + 32),
        by omega, by omega, by omega, by omega, rfl, rfl⟩
    · simp only [meas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curRem - 64 < 2 ^ 64)]
      omega
  · rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
    have hle : curRem ≤ 64 := by have := of_decide_eq_false hBr; omega
    refine hExit 22 _ (fillWorld dst b n (max (max k (curOff + 32)) (curOff + 32 + 32)))
      (by simp [rv]) (Or.inr ⟨by simp [rv], rfl, max (max k (curOff + 32)) (curOff + 32 + 32),
        by omega, by omega, by omega, rfl, rfl⟩)

private theorem memset_v4_blk20 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 20
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  let low16 := dst.toNat % 16
  have hlow_lt : low16 < 16 := Nat.mod_lt _ (by decide)
  have hm_le : n + low16 ≤ 2 ^ 64 := len_add_mod16_le_two_pow_64 hdst_bound
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [end_sub_aligned_sub_const dst (c := 80) (hc := show 80 ≤ n + low16 by omega),
      sub_low16_sub16_eq dst (by omega)]
  let rem := n + low16 - 80
  have hLoop := memset_v4_blk21_region (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (tailPost := tailPost) (onExit := onExit) (dst := dst) (b := b) hdst_bound hn_lt
  refine hLoop _ (fillWorld dst b n 16) emp
    ⟨16 - low16, rem, 16, by omega, by omega, by omega, by omega, rfl, rfl⟩ ?_
  intro tgt tArgs w' _ ⟨hTgt, k, hk_le, h64_le_k, hn64, hArgs, hW⟩
  subst hTgt; subst hArgs; subst hW
  exact memset_v4_blk22 hdst_bound hk_le h64_le_k hn64

private theorem memset_v4_blk19 {dst : BitVec 64} {b : BitVec 8} {k n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hk_le : k ≤ n)
    (h64_le_k : n - 64 ≤ k) (hn_lo : 64 ≤ n) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n k) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 19
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  refine wpOps_stp_q0_off_fillWorld (baseVar := 1) (v0Var := 0) (offC := 0xffffffffffffffc0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 64) rfl rfl
    (add_len_neg_lit (m := 64) (negLit := 0xffffffffffffffc0#64) rfl rfl (by omega) rfl)
    hdst_bound hk_le h64_le_k (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 5) (v0Var := 4) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max k (n - 64 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v4_blk18_region {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8) :
    let rv : RegionView := { entry := 18, bodyBlocks := [18], exits := [19] }
    let inv : List Val → WorldState UninitRegion → Prop := fun bArgs w =>
      ∃ curOff curRem k : Nat,
        k ≤ n ∧ curOff ≤ k ∧ (dst.toNat + curOff) % 64 = 0 ∧
        curOff + 64 + curRem = n ∧ 1 ≤ curRem ∧
        bArgs = [.int .w64 dst, .int .w64 (BitVec.ofNat 64 curRem),
          .int .w64 (dst + BitVec.ofNat 64 curOff - 64#64),
          .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] ∧
        w = fillWorld dst b n k
    let exitPost : RegionPost UninitRegion := fun tgt tArgs w =>
      tgt = 19 ∧ ∃ k : Nat,
        k ≤ n ∧ n - 64 ≤ k ∧ 64 ≤ n ∧
        tArgs = [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] ∧
        w = fillWorld dst b n k
    RegionLiftTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
      (memsetV4Post dst b n) tailPost onExit uninitSpec rv inv exitPost := by
  intro rv inv exitPost
  let meas : List Val → WorldState UninitRegion → Nat := fun bArgs _ =>
    match bArgs with
    | [_, .int .w64 curRem, _, _, _] => curRem.toNat
    | _ => 0
  refine regionLiftTerm_loop_erased (rv := rv) inv meas exitPost rfl ?_
  intro m bArgs w F hInv hMeas hExit
  rcases hInv with ⟨curOff, curRem, k, hk_le, hcur_le_k, hcur_mod, hsum, hrem_lo, rfl, rfl⟩
  have hcurRem_lt : curRem < 2 ^ 64 := by omega
  have hm_eq : m = curRem := by
    simp only [meas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurRem_lt] at hMeas
    exact hMeas.symm
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 curOff))
    (by simp [evalCorePureOp, envGetList, envGet, evalBinOp, Val.asInt]; dsimp [W.bits]; bv_omega) ?_
  have hmod64 : (dst + BitVec.ofNat 64 curOff).toNat % 64 = 0 :=
    mod64_add_ofNat_of_lt hcur_mod (by omega)
  refine wpOps_dczva_fillWorld (addrVar := 0) (b := b) (offSlice := curOff)
    hb0 rfl hmod64 hdst_bound hk_le hcur_le_k (by omega) ?_
  wp_erased_pure
  wp_erased_split hBr
  · rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
    have hgt : 64 < curRem := of_decide_eq_true hBr
    rw [bv64_ofNat_sub (by omega), add_curOff_eq_add64_sub64 dst curOff]
    refine hExit 18 _ (fillWorld dst b n (max k (curOff + 64)))
      (by simp [rv]) (Or.inl ⟨rfl, ?_, ?_⟩)
    · exact ⟨curOff + 64, curRem - 64, max k (curOff + 64),
        by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
    · simp only [meas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curRem - 64 < 2 ^ 64)]
      omega
  · rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
    have hle : curRem ≤ 64 := by have := of_decide_eq_false hBr; omega
    refine hExit 19 _ (fillWorld dst b n (max k (curOff + 64)))
      (by simp [rv]) (Or.inr ⟨by simp [rv], rfl, max k (curOff + 64),
        by omega, by omega, by omega, rfl, rfl⟩)

private theorem memset_v4_blk17 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 160 ≤ n) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 17
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  let low16 := dst.toNat % 16
  let low64 := dst.toNat % 64
  have hlow16_lt : low16 < 16 := Nat.mod_lt _ (by decide)
  have hlow64_lt : low64 < 64 := Nat.mod_lt _ (by decide)
  have hlow16_le_64 : low16 ≤ low64 := by
    have : low16 = low64 % 16 := (Nat.mod_mod_of_dvd dst.toNat (by decide)).symm
    rw [this]; exact Nat.mod_le _ _
  have hx3_16 : dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 low16 := by
    rw [and_not15_eq_sub_and15, bv64_eq_ofNat_toNat (dst &&& 15#64), and_15_toNat_eq_mod]
  have hx3_64 : (dst - BitVec.ofNat 64 low16) &&& 0xffffffffffffffc0#64 =
      dst - BitVec.ofNat 64 low64 := by
    rw [← hx3_16, and_not15_and_not63, and_not63_eq_sub_and63,
        bv64_eq_ofNat_toNat (dst &&& 63#64), and_63_toNat_eq_mod]
  have hm64_le : n + low64 ≤ 2 ^ 64 := len_add_mod64_le_two_pow_64 hdst_bound
  wp_erased_enter
  refine wpOps_str_q0_off_fillWorld (baseVar := 2) (v0Var := 0) (offC := 16#64)
    (base := dst - BitVec.ofNat 64 low16) (b := b) (offSlice := 16 - low16) rfl rfl
    (sub_low_add_lit (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillWorld (baseVar := 4) (v0Var := 2) (offC := 32#64)
    (base := dst - BitVec.ofNat 64 low16) (b := b) (offSlice := 32 - low16) rfl rfl
    (sub_low_add_lit (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  wp_erased_pure
  wp_erased_term
  rw [hx3_64,
      end_sub_aligned_sub_const dst (c := 128) (hc := show 128 ≤ n + low64 by omega),
      sub_low64_eq_add_sub64 dst (by omega)]
  let rem := n + low64 - 128
  have hLoop := memset_v4_blk18_region (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (tailPost := tailPost) (onExit := onExit) (dst := dst) (b := b) hdst_bound hn_lt hb0
  refine hLoop _ (fillWorld dst b n (max (max 16 (16 - low16 + 16)) (32 - low16 + 32))) emp
    ⟨64 - low64, rem, max (max 16 (16 - low16 + 16)) (32 - low16 + 32),
      by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩ ?_
  intro tgt tArgs w' _ ⟨hTgt, k, hk_le, h64_le_k, hn64, hArgs, hW⟩
  subst hTgt; subst hArgs; subst hW
  exact memset_v4_blk19 hdst_bound hk_le h64_le_k hn64

private theorem memset_v4_blk16 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 160 ≤ n) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst b n 16) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst b n) tailPost onExit 16
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  exact memset_v4_blk17 hdst_bound hn_lo hn_lt hb0

private theorem memset_v4_blk15 {dst c : BitVec 64} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst (c.truncate 8) n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst (c.truncate 8) n) tailPost onExit 15
        [.int .w64 dst, .int .w64 c, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 (c.truncate 8))] := by
  have hx3_16 : dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 (dst.toNat % 16) := by
    rw [and_not15_eq_sub_and15, bv64_eq_ofNat_toNat (dst &&& 15#64), and_15_toNat_eq_mod]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_store_fillWorld (w := .w128) (b := c.truncate 8) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w128.bytes) = 16 from rfl]
  wp_erased_pure
  wp_erased_split hBr
  · rw [hx3_16]
    rw [ule_ofNat_iff (c := 160) hn_lt (by decide)] at hBr
    by_cases h160 : 160 ≤ n
    · simp only [h160, decide_true, ↓reduceIte] at hBr
      have hb0 : c.truncate 8 = 0#8 := (trunc32_and_ff_eq_zero_iff c).mp hBr
      exact memset_v4_blk16 hdst_bound h160 hn_lt hb0
    · simp [h160] at hBr
  · rw [hx3_16]
    exact memset_v4_blk20 hdst_bound hn_lo hn_lt

/-! ### 3d. Entry Block (`Block 0`) -/

private theorem memset_v4_blk0 {dst c : BitVec 64} {n : Nat}
    (hDup : ∀ outs, arm64RawSimdRel 5137 [.int .w64 c] outs →
      outs = [.v128 (mapSimdLanes true 8 0#128
        (fun _ => (c.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)))])
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 (c.truncate 8))] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 (c.truncate 8)) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) uninitSpec (fillWorld dst (c.truncate 8) n 0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memset_l2 ab
        (memsetV4Post dst (c.truncate 8) n) tailPost onExit 0
        [.int .w64 dst, .int .w64 c, .int .w64 (BitVec.ofNat 64 n)] := by
  wp_erased_enter
  refine wpOps_isaRaw_det1 (r := 5137) (inVal := .int .w64 c)
    (outVal := .v128 (dupByte128 (c.truncate 8)))
    (eff := .pureDet) (timing := .ditSafe) (retTy := .v128)
    rfl rfl
    (fun outs hR => by
      rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hR
      rw [hDup outs hR, dupV0_eq]) ?_
  wp_erased_pure
  wp_erased_split hBr
  · rw [ult_ofNat_iff (c := 96) hn_lt (by decide)] at hBr
    exact memset_v4_blk15 hdst_bound (by have := of_decide_eq_true hBr; omega) hn_lt
  · rw [ult_ofNat_iff (c := 96) hn_lt (by decide)] at hBr
    exact memset_v4_blk1 hUmov hdst_bound (by have := of_decide_eq_false hBr; omega)

end V4Blocks

/-! ## 4. Top-Level `memset` Contracts & `@[fn_spec]` Registration -/

private def memsetV4Spec : V4CallSpec SepProp where
  cc := 7
  pre
    | [.int .w64 dst, .int .w64 _, .int .w64 nBv] =>
        ⌜dst.toNat + nBv.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst nBv.toNat
    | _ => ⌜False⌝
  post
    | [.int .w64 dst, .int .w64 c, .int .w64 nBv], [.int .w64 rv] =>
        ptsTo dst .full (List.replicate nBv.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝
    | _, _ => ⌜False⌝

private instance sepNoTpidr_memsetV4Spec_pre (args : List Val) :
    SepNoTpidr (memsetV4Spec.pre args) := by
  dsimp only [memsetV4Spec]
  split <;> infer_instance

private instance sepNoTpidr_memsetV4Spec_post (args rets : List Val) :
    SepNoTpidr (memsetV4Spec.post args rets) := by
  dsimp only [memsetV4Spec]
  split <;> infer_instance

/-- Complete, zero-`sorry` V4 Shallow proof of `memsetUninitSpec` parameterized by the two
    `Arm64RawSimd` island characterizations (`dup v0.16b, w1` = `5137` and `mov x1, v0.d[0]` = `5255`). -/
private theorem memset_uninit_atom_ok_of_simd (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hDup : ∀ (xn : BitVec 64) (outs : List Val),
      arm64RawSimdRel 5137 [.int .w64 xn] outs →
      outs = [.v128 (mapSimdLanes true 8 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)))])
    (hUmov : ∀ (vn : BitVec 128) (outs : List Val),
      arm64RawSimdRel 5255 [.v128 vn] outs →
      outs = [.int .w64 ((getSimdLane vn 64 0).truncate 64)]) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := memset_lower_l2 (onExit := onExit) pl (CodeAtomLoaded memsetAtom pl) envCtx Entails.rfl
  refine abiCallOk_of_v4_tpidr (envCtx := envCtx) (cc := cc3_1) (stackNeed := 0)
    (fn := memset_l2) (v4Spec := memsetV4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    simp only [memsetUninitSpec, memsetV4Spec, readCallConvArgs, cc3_1, aapcs64CallConv]
    exact Entails.rfl
  · intro rb rb'
    simp only [memsetUninitSpec, memsetV4Spec, readCallConvArgs, readCallConvRets, cc3_1,
      aapcs64CallConv]
    exact Entails.rfl
  · intro tp args ab
    dsimp only [memsetV4Spec]
    split
    · rename_i dst c nBv
      simp only [allocaRes, allocaResAux, memset_l2, wpFnTerm]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hdst_bound => ?_
      have hn_lt : nBv.toNat < 2 ^ 64 := nBv.isLt
      have hn_eq : nBv = BitVec.ofNat 64 nBv.toNat := bv64_eq_ofNat_toNat nBv
      have hpost_le : ∀ rets,
          memsetV4Post dst (c.truncate 8) nBv.toNat rets ⊢
            |==> (emp ∗ memsetV4Spec.post
              [.int .w64 dst, .int .w64 c, .int .w64 nBv] rets) := by
        intro rets
        dsimp only [memsetV4Post]
        split
        · exact Entails.rfl
        · exact false_elim _
      refine Entails.trans ?_
        (wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } memset_l2 ab
          hpost_le (fun _ => Entails.rfl) (fun _ _ h => h) 0 _)
      rw [fillPrefix_zero dst (c.truncate 8) nBv.toNat, ← fillWorld_interp]
      conv => rhs; arg 11; rw [hn_eq]
      exact memset_v4_blk0 (hDup c) (hUmov (dupByte128 (c.truncate 8))) hdst_bound hn_lt
    · exact pure_sepConj_elim_left False.elim

public section

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec :=
  memset_uninit_atom_ok_of_simd onExit pl
    (fun xn outs h =>
      (arm64RawSimdRel_insDup_dupGpr (q := true) (op := false) (imm5 := 1#5) (imm4 := 1#4)
        rfl xn outs).mp h)
    (fun vn outs h =>
      (arm64RawSimdRel_insDup_umov (q := true) (op := false) (imm5 := 8#5) (imm4 := 7#4)
        rfl vn outs).mp h)

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full oldBs)) := by
    sep_perm
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, hbound⟩ => ?_
  have hupd :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full oldBs) ⊢
      |==> (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (memset_uninit_atom_ok onExit pl rb cap hsp hcap)

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]
  exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]
  exact memset_atom_ok onExit pl oldBs

end -- public section

end VerifiedLibraries.MuslRust
