/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsBase
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsLoop
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsV4

/-!
# `std::env::args_os` Verification (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOs`)

Verifies `_RNvNtCsiKaSbYLw9fL_3std3env7args_os` (`rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom`, `480` B)
via ProofLib V4 (`EnvV4.argsOs_lower_l2`) for arbitrary command-line argument lists
`args : List (List (BitVec 8))` (`args.length < 2 ^ 31`, covering both `args = []` and
`1 ≤ args.length` with `arg.length ≤ MAX_ARG_STRLEN` and `0#8 ∉ arg`):
1. `argsOsStateSpec` + `args_os_state_atom_ok` / `args_os_state_sym_ok`: generic state-threaded
   verification over any `rustAllocStateSpec` provider,
2. `argsOsSpec` + `args_os_atom_ok` / `@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"] args_os_sym_ok`:
   standard `(heap : Nat → Nat → SepProp)` + `(block : BitVec 64 → Nat → SepProp)` verification with
   exact `argsOsPhysCost args` and `argsOsSlotsCost args` budgets,
3. `args_os_mallocng_sym_ok`: turnkey composition over
   `m : MallocngIface onExit pl` and crate-local `___rust_alloc` / `___rust_no_alloc_shim_is_unstable_v2`
   shim atoms.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Top-Level `std::env::args_os` Specifications -/

/-- Generic state-threaded AAPCS64 specification for `std::env::args_os() -> ArgsOs` (returned via
    32-byte `sret` pointer in `rb.x8`) reading `ARGC` (`unixGlobalsAddr pl + 24#64`) and `ARGV`
    (`unixGlobalsAddr pl + 32#64`). -/
@[expose] def argsOsStateSpec {State : Type} (pl : LinkPlacement)
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State) : AbiSpec where
  stackNeed := 128 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x8 ≠ 0#64 ∧
      rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
      args.length < 2 ^ 31 ∧
      (0 < args.length →
        argvPtr ≠ 0#64 ∧
        argvPtr.toNat % 8 = 0 ∧
        argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
      (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
      argsOsStateValid stepAlloc validAlloc args st⌝ ∗
    ptsToUninit rb.x8 32 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    pool st
  post := fun rb _rb' =>
    ArgsOsOwn block rb.x8 args ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    pool (argsOsStepState stepAlloc args st)

#derive_abi_frames argsOsStateSpec

/-- Standard `Mallocng`-budgeted AAPCS64 specification for `std::env::args_os() -> ArgsOs` over
    arbitrary `args : List (List (BitVec 8))` (`args.length < 2 ^ 31`, `24 * args.length ≤ MAX_MALLOC_REQ`). -/
@[expose] def argsOsSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 128 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x8 ≠ 0#64 ∧
      rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
      args.length < 2 ^ 31 ∧
      24 * args.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      (0 < args.length →
        argvPtr ≠ 0#64 ∧
        argvPtr.toNat % 8 = 0 ∧
        argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
      (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
      argsOsPhysCost args ≤ physAvail ∧
      argsOsSlotsCost args ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x8 32 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    ArgsOsOwn block rb.x8 args ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    heap (physAvail - argsOsPhysCost args) (slotsAvail - argsOsSlotsCost args)

#derive_abi_frames argsOsSpec

/-! ## 2. Private V4 Bit-Vector, Spatial, Epilogue, & Loop Helpers -/

private theorem bv64_adrp_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    have h1 : (a &&& 0xfff#64) = (a.truncate 12).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth]
      by_cases h12 : i < 12
      · have hmask : (0xfff#64 : BitVec 64).getLsbD i = true := by revert i; decide
        simp [h12, hmask, hi]
      · have hmask : (0xfff#64 : BitVec 64).getLsbD i = false := by revert i; decide
        simp [h12, hmask]
    rw [h1]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    have : a.toNat % 2 ^ 12 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    have h1 : (a &&& 0xfffffffffffff000#64) = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases h12 : i < 12
      · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
          revert i; decide
        simp [h12, hmask]
      · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
          revert i; decide
        have hlt : 12 + (i - 12) = i := by omega
        rw [hmask, Bool.and_true, hlt]
        simp [h12, hi]
    rw [h1]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlt : (a.toNat / 4096) * 4096 < 2 ^ 64 := by omega
    simpa [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] using Nat.mod_eq_of_lt hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hdm : (a.toNat / 4096) * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdm, Nat.mod_eq_of_lt ha]

private theorem argsOs_insert1 :
    ProofLib.V4.bvInsertBits 0 16 0x5555555555555555#64 0x0000000000005556#64 =
      0x5555555555555556#64 := by decide

private theorem argsOs_insert2 :
    ProofLib.V4.bvInsertBits 48 16 0x5555555555555556#64 0x0000000000000555#64 =
      0x0555555555555556#64 := by decide

private theorem argsOs_sub1 :
    (0x0555555555555556#64 : BitVec 64) - 1#64 = 0x0555555555555555#64 := by decide

private theorem argsOs_n_ule_max {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 64 n).ule 0x0555555555555555#64 = true := by
  rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
  have hmax : (0x0555555555555555#64 : BitVec 64).toNat = 384307168202282325 := rfl
  rw [hmax, Nat.mod_eq_of_lt (by omega)]; omega

private theorem argsOs_mul24_shl {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hn64 : n < 2 ^ 64 := by omega
  have h2n : n * 2 < 2 ^ 64 := by omega
  have h3n : n + n * 2 < 2 ^ 64 := by omega
  have h24n : (n + n * 2) * 8 < 2 ^ 64 := by omega
  have hl1 : (BitVec.ofNat 64 n <<< 1).toNat = n * 2 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, Nat.shiftLeft_eq]
    change (n * 2) % 2 ^ 64 = n * 2
    exact Nat.mod_eq_of_lt h2n
  have hadd : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = n + n * 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hl1]
    exact Nat.mod_eq_of_lt h3n
  rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  change ((n + n * 2) * 8) % 2 ^ 64 = (24 * n) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h24n, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem argsOs_mul24_bv {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem argsOs_lsl3_eq_mul8 {i : Nat} (hi : i < 2 ^ 31) :
    (BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  have hi64 : i < 2 ^ 64 := by omega
  have h8i : i * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi64, Nat.shiftLeft_eq]
  change (i * 8) % 2 ^ 64 = (8 * i) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h8i, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptsToUninit_split_32_4x8 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8) := by
  have h1 := ptsToUninit_split p 8 24 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 16 (by decide)
  have h3 := ptsToUninit_split (p + 16#64) 8 8 (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : (p + 16#64) + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h16, h3, h24]

private theorem ptsToUninit_split_24_3x8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 8 (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h16]

private theorem reclaim_alloca24_3x8 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split_24_3x8 p]
  have h1 : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 a)
  have h2 : ptsToU64 (p + 8#64) .full b ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 b)
  have h3 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 c)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private theorem reclaim_alloca24_16_8 (p : BitVec 64) (v128 : BitVec 128) (c : BitVec 64) :
    (ptsTo p .full (ProofLib.V4.Val.encodeLE .w128 (.v128 v128)) ∗
      ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split p 16 8 (by decide)]
  have hlen16 : (ProofLib.V4.Val.encodeLE .w128 (.v128 v128)).length = 16 := by
    simp [ProofLib.V4.Val.encodeLE]
  have h1 : ptsTo p .full (ProofLib.V4.Val.encodeLE .w128 (.v128 v128)) ⊢
      |==> ptsToUninit p 16 := by
    simpa [hlen16] using ptsTo_uninit_of_full p (ProofLib.V4.Val.encodeLE .w128 (.v128 v128))
  have h2 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 c)
  exact Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

private theorem split_cstr_for_memcpy {ptr : BitVec 64} {s pad : List (BitVec 8)}
    (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64) :
    ptsTo ptr .discarded (s ++ [0#8] ++ pad) =
      (ptsTo ptr .discarded s ∗
        ptsTo (ptr + BitVec.ofNat 64 s.length) .discarded ([0#8] ++ pad)) := by
  rw [List.append_assoc]
  exact ptsTo_append (addr := ptr) (dq := .discarded) (bs1 := s) (bs2 := [0#8] ++ pad)
    (by simp; omega)

private def evalPureOps (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) :
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) →
      List ProofLib.V4.Val → List ProofLib.V4.Val
  | [], env => env
  | (pop, args) :: rest, env =>
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env)

private theorem evalPureOps_nil (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls [] env = env := rfl

private theorem evalPureOps_step (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (pop : ProofLib.V4.CorePureOp) (args : List ProofLib.V4.VarId)
    (rest : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls ((pop, args) :: rest) env =
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env) := rfl

private def splitPureOps : List ProofLib.V4.Op →
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) × List ProofLib.V4.Op
  | .pure pop args :: rest =>
      match splitPureOps rest with
      | (ps, tl) => ((pop, args) :: ps, tl)
  | ops => ([], ops)

private theorem wpOps_skipPure {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List ProofLib.V4.Op}
    {pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : ∀ env', env' = evalPureOps envCtx.symAddr ab cfg.tlsBase pures env →
      P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures env with
  | nil =>
      simp only [splitPureOps, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl⟩
      exact hCont env rfl
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          simp only [splitPureOps] at hSplit
          rcases hTl : splitPureOps tl with ⟨ps', rest'⟩
          rw [hTl] at hSplit
          injection hSplit with hp hr
          subst hp; subst hr
          exact ProofLib.V4.Tactics.wpOps_pure_erased_step ProofLib.Arm64.V4.arm64V4Arch
            envCtx cfg ab onExit (ih hTl (fun env' h => hCont env' h))
      | _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont env rfl

private theorem wpBlockTerm_step_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (fn : ProofLib.V4.V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post tailPost : List ProofLib.V4.Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : ProofLib.V4.BlockId) (blk : ProofLib.V4.V4Block) (args : List ProofLib.V4.Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
        (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hBlk hCont

private theorem wpOps_cons_load_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (ProofLib.V4.Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs) ∗ F ⊢
      ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq addr bs
  rw [← memStateSingleImmut_interp_eq dq addr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNoWrap (memStateSingleImmut_wellSized dq addr bs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, 0, w.bytes⟩ = ProofLib.V4.Val.decodeLE w bs := by
    simp only [st, ProofLib.V4.Shallow.MemState.loadVal, ProofLib.V4.Shallow.MemState.readSlice,
      memStateSingleImmut, memStateOfEntries, List.getElem?_cons_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hLen)]
  rw [hVal]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_full_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := .full) (bs := oldBs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .full oldBs) ∗ F ⊢
      ⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr .full oldBs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleMut addr oldBs
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl rfl hNoWrap (memStateSingleMut_wellSized addr oldBs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  have hNew : ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
      (st.storeVal w ⟨0, 0, w.bytes⟩ (ProofLib.V4.envGet env valVar)) =
      ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar)) := by
    change (ptsTo addr .full (List.take 0 oldBs ++
      ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar) ++
      List.drop (0 + w.bytes) oldBs) ∗ emp) = _
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (Nat.le_of_eq hLen), List.append_nil, sepConj_emp]
  rw [hNew]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_uninit_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp) (addr : BitVec 64) {n : Nat}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit addr n ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  subst hn
  exact ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_call_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp)
    (spec : ProofLib.V4.V4CallSpec SepProp) (F : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hCont : ∀ retVals : List ProofLib.V4.Val,
      (F ∗ spec.post (ProofLib.V4.envGetList env argVars) retVals) ⊢
        ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
          (retVals.reverse ++ env) k) :
    (spec.pre (ProofLib.V4.envGetList env argVars) ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule ProofLib.Arm64.V4.arm64V4Arch envCtx cfg ab onExit
    hCall (Entails.refl _) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hCont retVals))

private theorem envGet_zero_bool_asBool (b : Bool) (xs : List ProofLib.V4.Val) :
    (ProofLib.V4.envGet (.bool b :: xs) 0).asBool = b := rfl

private theorem eval_argsOs_block1_env (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (sretPtr argvPtr : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (h10 : symAddr 10 = symAddr 10) :
    evalPureOps symAddr ab tls
      [(ProofLib.V4.CorePureOp.const .w64 0x5555555555555555#64, []),
       (ProofLib.V4.CorePureOp.const .w64 0x0000000000005556#64, []),
       (ProofLib.V4.CorePureOp.insertBits .w64 0 16, [1, 0]),
       (ProofLib.V4.CorePureOp.const .w64 1#64, []),
       (ProofLib.V4.CorePureOp.bin .shl .w64, [4, 0]),
       (ProofLib.V4.CorePureOp.bin .add .w64, [5, 0]),
       (ProofLib.V4.CorePureOp.const .w64 0x0000000000000555#64, []),
       (ProofLib.V4.CorePureOp.insertBits .w64 48 16, [4, 0]),
       (ProofLib.V4.CorePureOp.const .w64 1#64, []),
       (ProofLib.V4.CorePureOp.bin .sub .w64, [1, 0]),
       (ProofLib.V4.CorePureOp.const .w64 3#64, []),
       (ProofLib.V4.CorePureOp.bin .shl .w64, [5, 0]),
       (ProofLib.V4.CorePureOp.cmp .ule .w64, [12, 2])]
      (.int .w64 (BitVec.ofNat 64 n) ::
        .int .w64 (symAddr 10) ::
        .int .w64 (symAddr 10 &&& 0xfff#64) ::
        .int .w64 0xfff#64 ::
        .int .w64 (symAddr 10) ::
        .int .w64 (symAddr 10 &&& 0xfffffffffffff000#64) ::
        .int .w64 0xfffffffffffff000#64 ::
        .int .w64 (symAddr 10) ::
        .int .w64 argvPtr ::
        .int .w64 sretPtr :: []) =
    [.bool true,
     .int .w64 (BitVec.ofNat 64 (24 * n)),
     .int .w64 3#64,
     .int .w64 0x0555555555555555#64,
     .int .w64 1#64,
     .int .w64 0x0555555555555556#64,
     .int .w64 0x0000000000000555#64,
     .int .w64 (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)),
     .int .w64 (BitVec.ofNat 64 n <<< 1),
     .int .w64 1#64,
     .int .w64 0x5555555555555556#64,
     .int .w64 0x0000000000005556#64,
     .int .w64 0x5555555555555555#64,
     .int .w64 (BitVec.ofNat 64 n),
     .int .w64 (symAddr 10),
     .int .w64 (symAddr 10 &&& 0xfff#64),
     .int .w64 0xfff#64,
     .int .w64 (symAddr 10),
     .int .w64 (symAddr 10 &&& 0xfffffffffffff000#64),
     .int .w64 0xfffffffffffff000#64,
     .int .w64 (symAddr 10),
     .int .w64 argvPtr,
     .int .w64 sretPtr] := by
  let _ := h10
  open ProofLib.V4 ProofLib.Arm64.V4 in
  have hsh1 : ((1#64 : BitVec 64).toNat % W.w64.bits) = 1 := rfl
  have hsh3 : ((3#64 : BitVec 64).toNat % W.w64.bits) = 3 := rfl
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte,
    argsOs_insert1]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte, hsh1]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte,
    argsOs_insert2]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte,
    argsOs_sub1]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte,
    hsh3, argsOs_mul24_shl hn]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte,
    argsOs_n_ule_max hn]
  rw [evalPureOps_nil]

private theorem argsOs_block1_args (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ProofLib.V4.Val) :
    ProofLib.V4.envGetList
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]
      [1, 22, 21, 13] =
    [a1, a22, a21, a13] := rfl

/-- Shared V4 epilogue helper at Block 5 of `EnvV4.argsOs_l2`: writes `[bufPtr, bufPtr, capBv,
    bufPtr + lenBv * 24]` into `ptsToUninit sretPtr 32` and returns `[]`. -/
private theorem argsOsV4_block5_wp
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    (capBv sretPtr bufPtr lenBv : BitVec 64) (R : SepProp)
    (hPost : (ptsToU64 sretPtr .full bufPtr ∗
        ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
        ptsToU64 (sretPtr + 16#64) .full capBv ∗
        ptsToU64 (sretPtr + 24#64) .full (bufPtr + lenBv * 24#64) ∗ R) ⊢ post []) :
    (ptsToUninit sretPtr 32 ∗ R) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        EnvV4.argsOs_l2 ab post tailPost onExit 5
        [.int .w64 capBv, .int .w64 sretPtr, .int .w64 bufPtr, .int .w64 lenBv] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  rw [ptsToUninit_split_32_4x8 sretPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env5a hEnv5a => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sretPtr 8 ∗
    (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 3 2 _ env5a _ _ sretPtr
    (by subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hsv1 : Val.encodeLE .w64 (envGet env5a 2) = leBytes64 bufPtr := by
    subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
      List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv1]
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env5b hEnv5b => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 8#64) 8 ∗
    (ptsToU64 sretPtr .full bufPtr ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env5b _ _ (sretPtr + 8#64)
    (by subst hEnv5b; subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
      evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
      Val.as64]) ?_
  have hsv2 : Val.encodeLE .w64 (envGet env5b 4) = leBytes64 bufPtr := by
    subst hEnv5b; subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
      evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
      Val.encodeLE]
  rw [hsv2]
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env5c hEnv5c => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 16#64) 8 ∗
    (ptsToU64 sretPtr .full bufPtr ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 10 _ env5c _ _ (sretPtr + 16#64)
    (by subst hEnv5c; subst hEnv5b; subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse,
      List.reverseAux, List.getD, Val.as64]) ?_
  have hsv3 : Val.encodeLE .w64 (envGet env5c 10) = leBytes64 capBv := by
    subst hEnv5c; subst hEnv5b; subst hEnv5a; simp [evalPureOps_step, evalPureOps_nil,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse,
      List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv3]
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env5d hEnv5d => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 24#64) 8 ∗
    (ptsToU64 sretPtr .full bufPtr ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full capBv ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env5d _ _ (sretPtr + 24#64)
    (by subst hEnv5d; subst hEnv5c; subst hEnv5b; subst hEnv5a
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.as64, BitVec.add_assoc]) ?_
  have hsv4 : Val.encodeLE .w64 (envGet env5d 4) = leBytes64 (bufPtr + lenBv * 24#64) := by
    subst hEnv5d; subst hEnv5c; subst hEnv5b; subst hEnv5a
    simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv4]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  dsimp only [envGetList, List.map]
  refine Entails.trans ?_ hPost
  have hpt : ptsTo (sretPtr + 24#64) .full (leBytes64 (bufPtr + lenBv * 24#64)) =
      ptsToU64 (sretPtr + 24#64) .full (bufPtr + lenBv * 24#64) := rfl
  rw [hpt]; sep_perm

/-- Inductive V4 loop verification starting at Block 11 of `EnvV4.argsOs_l2` for `arg :: rest`
    at index `i` (`i + 1 + rest.length = n < 2 ^ 31`), landing at Block 20 with `[sretPtr, n]`. -/
private theorem argsOsV4_loop_wp {State : Type}
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (shimV4 : ProofLib.V4.V4CallSpec SepProp)
    (allocV4 : State → ProofLib.V4.V4CallSpec SepProp)
    (strlenV4 : BitVec 64 → List (BitVec 8) → List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp)
    (memcpyV4 : List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp)
    (hShimCall : envCtx.calls 0 (ccId_gpr 0 0) shimV4)
    (hShimDef : shimV4 =
      { cc := ccId_gpr 0 0
        pre := fun args => match args with | [] => emp | _ => ⌜False⌝
        post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ })
    (hAllocCall : ∀ s, envCtx.calls 1 (ccId_gpr 2 1) (allocV4 s))
    (hAllocDef : ∀ s, allocV4 s =
      { cc := ccId_gpr 2 1
        pre := fun args =>
          match args with
          | [.int .w64 reqBv, .int .w64 alignBv] => ⌜validAlloc reqBv.toNat alignBv.toNat s⌝ ∗ pool s
          | _ => ⌜False⌝
        post := fun args rets =>
          match args, rets with
          | [.int .w64 reqBv, .int .w64 _], [.int .w64 ptr] =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ pool (stepAlloc reqBv.toNat s)
          | _, _ => ⌜False⌝ })
    (hStrlenCall : ∀ ptr s pad, envCtx.calls 2 (ccId_gpr 1 1) (strlenV4 ptr s pad))
    (hStrlenDef : ∀ ptr s pad, strlenV4 ptr s pad =
      { cc := ccId_gpr 1 1
        pre := fun args =>
          match args with
          | [.int .w64 x0] => ⌜x0 = ptr⌝ ∗ cstrPaddedPtsTo ptr .discarded s pad
          | _ => ⌜False⌝
        post := fun _ rets =>
          match rets with
          | [.int .w64 ret0] =>
            ⌜ret0 = BitVec.ofNat 64 s.length⌝ ∗ cstrPaddedPtsTo ptr .discarded s pad
          | _ => ⌜False⌝ })
    (hMemcpyCall : ∀ srcBs, envCtx.calls 3 (ccId_gpr 3 1) (memcpyV4 srcBs))
    (hMemcpyDef : ∀ srcBs, memcpyV4 srcBs =
      { cc := ccId_gpr 3 1
        pre := fun args =>
          match args with
          | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
            ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 x2.toNat ∗ ptsTo x1 .discarded srcBs
          | _ => ⌜False⌝
        post := fun args rets =>
          match args, rets with
          | [.int .w64 x0, .int .w64 x1, .int .w64 _], [.int .w64 ret0] =>
            ptsTo x0 .full srcBs ∗ ptsTo x1 .discarded srcBs ∗ ⌜ret0 = x0⌝
          | _, _ => ⌜False⌝ })
    (sretPtr bufPtr argvPtr : BitVec 64) (dqArr : Dfrac) (n : Nat)
    (hn_lt : n < 2 ^ 31)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 16 = 0)
    (hbuf_64 : bufPtr.toNat + 24 * n ≤ 2 ^ 64)
    (rest : List (List (BitVec 8))) :
    ∀ (arg : List (BitVec 8)) (i : Nat) (st : State) (R : SepProp),
      i + 1 + rest.length = n →
      (∀ a ∈ arg :: rest, a.length ≤ Arm64.Process.MAX_ARG_STRLEN) →
      argsOsElemsValid stepAlloc validAlloc (arg :: rest) st →
      ((ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (arg :: rest) ∗
        OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) (arg :: rest) ∗
        pool (argsOsStepElems stepAlloc (arg :: rest) st) ∗ R) ⊢
        ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          EnvV4.argsOs_l2 ab post tailPost onExit 20
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 n)]) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (arg :: rest) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * (1 + rest.length)) ∗
        pool st ∗ R) ⊢
        ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          EnvV4.argsOs_l2 ab post tailPost onExit 11
          [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argvPtr,
           .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 (24 * i))] := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  induction rest with
  | nil =>
    intro arg i st R hi hmax hval hExit
    -- Unpack ArgvCstrsOwn for singleton [arg]
    simp only [ArgvCstrsOwn_cons, ArgvCstrsOwn_nil]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ (argPtr : BitVec 64) (pad : List (BitVec 8)),
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad) ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * 1) ∗ pool st ∗ R)) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun argPtr => ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun pad => ?_)
    -- Extract pure facts from cstrPaddedPtsTo without losing cstrPaddedPtsTo
    have hcstr_pure : cstrPaddedPtsTo argPtr .discarded arg pad ⊢
        ⌜argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧ argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
        cstrPaddedPtsTo argPtr .discarded arg pad := by
      unfold cstrPaddedPtsTo
      refine pure_sepConj_elim_left fun hp => ?_
      exact pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
    refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗
      (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ pool st ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hcstr_pure) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧ argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ pool st ∗ R)) ?_
    refine pure_sepConj_elim_left fun ⟨hargPtr_nz, harg_nul, hpad_len, harg_bnd⟩ => ?_
    have hi_lt : i < 2 ^ 31 := by omega
    have harg_max : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hmax arg List.mem_cons_self
    have hmax_lt64 : arg.length < 2 ^ 64 := by
      have := max_arg_strlen_le_max_malloc_req; omega
    have hlen_toNat : (BitVec.ofNat 64 arg.length).toNat = arg.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax_lt64]
    have hslot_facts :
        (bufPtr + BitVec.ofNat 64 (24 * i)) ≠ 0#64 ∧
        (bufPtr + BitVec.ofNat 64 (24 * i)).toNat % 8 = 0 ∧
        (bufPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
      have hbuf_pos : 0 < bufPtr.toNat :=
        Nat.pos_of_ne_zero fun hz => hbuf_nz (BitVec.eq_of_toNat_eq hz)
      have h24i_lt : 24 * i < 2 ^ 64 := by omega
      have hadd : (bufPtr + BitVec.ofNat 64 (24 * i)).toNat = bufPtr.toNat + 24 * i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24i_lt,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h0 => by have := congrArg BitVec.toNat h0; rw [hadd] at this; change _ = 0 at this; omega,
        by rw [hadd]; omega, by rw [hadd]; omega⟩
    have hi_ne_n : (BitVec.ofNat 64 i != BitVec.ofNat 64 n) = true := by
      refine bne_iff_ne.mpr fun hEq => ?_
      have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    -- Shared Block 10 join for final iteration (`i + 1 = n` → Block 20)
    have hBlock10 : ∀ (elemPtr : BitVec 64) (st' : State),
        st' = argsOsStepElem stepAlloc arg st →
        ((ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 arg.length) ∗
          ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full elemPtr ∗
          ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad ∗
          OsStringBufOwn block elemPtr arg ∗
          pool st' ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } EnvV4.argsOs_l2 ab
            post tailPost onExit 20 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 n)]) →
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad ∗
          OsStringBufOwn block elemPtr arg ∗
          pool st' ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } EnvV4.argsOs_l2 ab
            post tailPost onExit 10
            [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
             .int .w64 elemPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
             .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] :=
      fun elemPtr st' _hst' hAfter => by
        let slotPtr := bufPtr + BitVec.ofNat 64 (24 * i)
        rw [ptsToUninit_split_24_3x8 slotPtr]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10a hEnv10a => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit slotPtr 8 ∗
          (ptsToUninit (slotPtr + 8#64) 8 ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 3 11 _ env10a _ _ slotPtr
          (by subst hEnv10a; simp [slotPtr, evalPureOps_step, evalPureOps_nil, evalCorePureOp,
            evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
            List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10a : Val.encodeLE .w64 (envGet env10a 11) = leBytes64 (BitVec.ofNat 64 arg.length) := by
          subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
            evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
            List.getD, Val.encodeLE]
        rw [hsv10a]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10b hEnv10b => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (slotPtr + 8#64) 8 ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 12 _ env10b _ _ (slotPtr + 8#64)
          (by subst hEnv10b; subst hEnv10a; simp [slotPtr, evalPureOps_step, evalPureOps_nil,
            evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10b : Val.encodeLE .w64 (envGet env10b 12) = leBytes64 elemPtr := by
          subst hEnv10b; subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
            evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
            List.reverseAux, List.getD, Val.encodeLE]
        rw [hsv10b]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10c hEnv10c => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (slotPtr + 16#64) 8 ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 15 _ env10c _ _ (slotPtr + 16#64)
          (by subst hEnv10c; subst hEnv10b; subst hEnv10a; simp [slotPtr, evalPureOps_step,
            evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList,
            envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10c : Val.encodeLE .w64 (envGet env10c 15) = leBytes64 (BitVec.ofNat 64 arg.length) := by
          subst hEnv10c; subst hEnv10b; subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil,
            evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, Val.encodeLE]
        rw [hsv10c]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10d hEnv10d => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_full_erased _ _ _ _ .w64 0 9 _ env10d _ _ (ab 0 + 16#64)
          (leBytes64 (BitVec.ofNat 64 i))
          (by subst hEnv10d; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
            List.getD, Val.as64])
          (by simp [leBytes64]) ?_
        have hsv10d : Val.encodeLE .w64 (envGet env10d 9) = leBytes64 (BitVec.ofNat 64 n) := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.encodeLE,
            hi_add1]
        rw [hsv10d]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have h10cond : (envGet env10d 5).asBool = true := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
            hi_add1]
        have h10args : envGetList env10d [18, 13] = [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 n)] := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
        simp only [h10cond, ↓reduceIte, h10args]
        refine Entails.trans ?_ hAfter
        have hpt16 : ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 n)) =
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) := rfl
        rw [hpt16]; sep_perm
    -- Block 11: load argPtr at argvPtr + (i <<< 3), check != 0 → Block 12
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11a hEnv11a => ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env11a _ _
      (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (leBytes64 argPtr)
      (by
        subst hEnv11a
        have hsh3 : (3 % 2 ^ W.w64.bits % W.w64.bits) = 3 := rfl
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.as64, hsh3,
          argsOs_lsl3_eq_mul8 hi_lt])
      (by simp [leBytes64]) ?_
    have hptArgv : ptsTo (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (leBytes64 argPtr) =
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr := rfl
    have hdecArg : Val.decodeLE .w64 (leBytes64 argPtr) = .int .w64 argPtr := by simp [Val.decodeLE]
    rw [hptArgv, hdecArg]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env11b hEnv11b => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h11cond : (envGet env11b 0).asBool = false := by
      subst hEnv11b
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
        Val.asBool, envGetList, envGet, List.getD, beq_eq_false_iff_ne.mpr hargPtr_nz]
    have h11args : envGetList env11b [11, 10, 2, 9, 8, 7, 6] =
        [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argPtr, .int .w64 argvPtr,
         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (24 * i))] := by
      subst hEnv11b; subst hEnv11a
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
    simp only [h11cond, Bool.false_eq_true, ↓reduceIte, h11args]
    -- Block 12: call strlen(argPtr) → branch on len == 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12a hEnv12a => ?_
    have hstrArgs : envGetList env12a [0] = [.int .w64 argPtr] := by
      subst hEnv12a
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
    refine Entails.trans (Q := (strlenV4 argPtr arg pad).pre (envGetList env12a [0]) ∗
        (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ pool st ∗ R))
      (by
        rw [hstrArgs, hStrlenDef]; dsimp only
        refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗
          (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ pool st ∗ R)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)) ?_
    refine wpOps_cons_call_erased _ _ _ _ 2 (ccId_gpr 1 1) [0] _ env12a _
      (strlenV4 argPtr arg pad) _ (hStrlenCall argPtr arg pad) fun strRets => ?_
    rw [hStrlenDef]
    rcases strRets with _ | ⟨sr0, _ | _⟩
    · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · cases sr0 with
      | int srw lenRet => cases srw with
        | w64 =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜lenRet = BitVec.ofNat 64 arg.length⌝ ∗
            (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
              cstrPaddedPtsTo argPtr .discarded arg pad ∗
              ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ pool st ∗ R)) ?_
          refine pure_sepConj_elim_left fun hlenRet => ?_
          subst hlenRet
          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env12b hEnv12b => ?_
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          have h12cond : (envGet env12b 0).asBool = (BitVec.ofNat 64 arg.length == 0#64) := by
            subst hEnv12b
            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
              Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
              List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
          by_cases harg_nil : arg.length = 0
          · -- Empty argument (`arg = []`) → Block 16 → Block 10
            have harg_eq : arg = [] := List.eq_nil_of_length_eq_zero harg_nil
            have h12true : (envGet env12b 0).asBool = true := by rw [h12cond, harg_nil]; rfl
            have h12args : envGetList env12b [13, 12, 2, 10, 9, 8, 7] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 0#64, .int .w64 argvPtr,
                 .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
                 .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv12b; subst hEnv12a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                List.cons_append, List.nil_append, List.getD, BitVec.zero_or, harg_nil]
            simp only [h12true, ↓reduceIte, h12args]
            -- Block 16: load cap from ab 0, check i != n → Block 10
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
            refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env16a hEnv16a => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ _) ?_
            refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env16a _ _ (ab 0) .full
              (leBytes64 (BitVec.ofNat 64 n))
              (by subst hEnv16a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                List.reverse, List.reverseAux, List.getD, Val.as64,
                ])
              (by simp [leBytes64]) ?_
            have hdecN : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) = .int .w64 (BitVec.ofNat 64 n) := by
              simp [Val.decodeLE]
            rw [hdecN]
            refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env16b hEnv16b => ?_
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            have h16cond : (envGet env16b 0).asBool = true := by
              subst hEnv16b; subst hEnv16a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                List.getD, hi_ne_n]
            have h16args : envGetList env16b [10, 9, 8, 3, 7, 6, 5, 4] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                 .int .w64 1#64, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                 .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv16b; subst hEnv16a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, harg_nil]
            simp only [h16cond, ↓reduceIte, h16args]
            refine Entails.trans ?_ (hBlock10 1#64 st (by simp [argsOsStepElem, harg_nil]) ?_)
            · have hbuf_emp : emp ⊢ OsStringBufOwn block 1#64 arg := by
                unfold OsStringBufOwn; simp [harg_eq]; exact Entails.rfl
              refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
              refine Entails.trans (sepConj_mono_left _ hbuf_emp) ?_
              have hpt0 : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                  ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
              rw [hpt0]; sep_perm
            · refine Entails.trans ?_ hExit
              simp only [OsStringArrayOwn_cons, OsStringArrayOwn_nil, argsOsStepElems,
                argsOsStepElem, harg_nil, Nat.lt_irrefl, ↓reduceIte]
              have hslot_own :
                  (ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full 0#64 ∗
                    ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full 1#64 ∗
                    ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full 0#64) ⊢
                  OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg := by
                rw [harg_eq]
                exact OsStringOwn_nil_intro hslot_facts.1 hslot_facts.2.1 hslot_facts.2.2
              have hargv_own :
                  (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                    cstrPaddedPtsTo argPtr .discarded arg pad) ⊢
                  ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr [arg] := by
                have h := ArgvCstrsOwn_cons_intro (argvPtr := argvPtr + BitVec.ofNat 64 (8 * i))
                  (argPtr := argPtr) (dqArr := dqArr) (arg := arg) (pad := pad) (rest := [])
                simpa using h
              have hdrop_buf : OsStringBufOwn block 1#64 arg ⊢ emp := affine_elim _
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full 0#64 ∗
                  ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full 1#64 ∗
                  ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full 0#64) ∗
                (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                  cstrPaddedPtsTo argPtr .discarded arg pad) ∗
                OsStringBufOwn block 1#64 arg ∗
                (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                  ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗ pool st ∗ R)) ?_
              refine Entails.trans (sepConj_mono hslot_own (sepConj_mono hargv_own
                (sepConj_mono_left _ hdrop_buf))) ?_
              sep_perm
          · -- Non-empty argument (`0 < arg.length`) → Block 13 → Block 14 → Block 10
            have harg_pos : 0 < arg.length := Nat.pos_of_ne_zero harg_nil
            have hlen_ne0 : (BitVec.ofNat 64 arg.length == 0#64) = false := by
              refine beq_eq_false_iff_ne.mpr fun h0 => ?_
              have := congrArg BitVec.toNat h0
              rw [hlen_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
            have h12false : (envGet env12b 0).asBool = false := by rw [h12cond, hlen_ne0]
            have h12args : envGetList env12b [13, 12, 2, 11, 10, 9, 8, 7] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                 .int .w64 argPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                 .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv12b; subst hEnv12a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
            simp only [h12false, Bool.false_eq_true, ↓reduceIte, h12args]
            -- Block 13: call shim, call rust_alloc(arg.length, 1), check != 0 → Block 14
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 13 _ _ rfl _ ?_
            refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
            have hshim_pre : emp ⊢ shimV4.pre [] := by rw [hShimDef]; exact Entails.rfl
            refine Entails.trans (sepConj_mono_left _ hshim_pre) ?_
            refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 0 0) [] _ _ _ shimV4 _
              hShimCall fun shimRets => ?_
            rw [hShimDef]
            rcases shimRets with _ | _
            · refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
              refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env13a hEnv13a => ?_
              have hallocArgs : envGetList env13a [2, 0] =
                  [.int .w64 (BitVec.ofNat 64 arg.length), .int .w64 1#64] := by
                subst hEnv13a
                simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                  Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                  BitVec.zero_or]
              refine Entails.trans (Q := (allocV4 st).pre (envGetList env13a [2, 0]) ∗
                  (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                    cstrPaddedPtsTo argPtr .discarded arg pad ∗
                    ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ R))
                (by
                  rw [hallocArgs, hAllocDef]
                  refine Entails.trans (by sep_perm : _ ⊢ pool st ∗ _) ?_
                  refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
                  rw [hlen_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
                  exact hval.1 harg_pos) ?_
              refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 2 1) [2, 0] _ env13a _
                (allocV4 st) _ (hAllocCall st) fun allocRets => ?_
              rw [hallocArgs, hAllocDef]
              rcases allocRets with _ | ⟨ar0, _ | _⟩
              · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              · cases ar0 with
                | int arw elemPtr => cases arw with
                  | w64 =>
                    dsimp only
                    rw [hlen_toNat]
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜elemPtr ≠ 0#64 ∧ elemPtr.toNat % 16 = 0 ∧
                        elemPtr.toNat + arg.length ≤ USER_VA_LIMIT ∧
                        elemPtr.toNat + arg.length ≤ 2 ^ 64⌝ ∗
                      (ptsToUninit elemPtr arg.length ∗ block elemPtr arg.length ∗
                        pool (stepAlloc arg.length st) ∗
                        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                        cstrPaddedPtsTo argPtr .discarded arg pad ∗
                        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ R)) ?_
                    refine pure_sepConj_elim_left fun ⟨helem_nz, helem_al, helem_va, helem_64⟩ => ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env13b hEnv13b => ?_
                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    have h13cond : (envGet env13b 0).asBool = false := by
                      subst hEnv13b
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                        Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                        List.cons_append, List.nil_append, List.getD, beq_eq_false_iff_ne.mpr helem_nz]
                    have h13args : envGetList env13b [2, 14, 13, 12, 11, 10, 9, 8, 7] =
                        [.int .w64 elemPtr, .int .w64 sretPtr, .int .w64 bufPtr,
                         .int .w64 (BitVec.ofNat 64 arg.length), .int .w64 argPtr, .int .w64 argvPtr,
                         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
                         .int .w64 (BitVec.ofNat 64 (24 * i))] := by
                      subst hEnv13b; subst hEnv13a
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                        evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
                        List.reverseAux, List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
                    simp only [h13cond, Bool.false_eq_true, ↓reduceIte, h13args]
                    -- Block 14: call memcpy(elemPtr, argPtr, len), load cap, check i != n → Block 10
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env14a hEnv14a => ?_
                    have hmcArgs : envGetList env14a [14, 4, 2] =
                        [.int .w64 elemPtr, .int .w64 argPtr, .int .w64 (BitVec.ofNat 64 arg.length)] := by
                      subst hEnv14a
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                        BitVec.zero_or]
                    -- Duplicate persistent cstrPaddedPtsTo .discarded and split for memcpy
                    have hcstr_extract : cstrPaddedPtsTo argPtr .discarded arg pad ⊢
                        ptsTo argPtr .discarded arg ∗ cstrPaddedPtsTo argPtr .discarded arg pad := by
                      have hd : cstrPaddedPtsTo argPtr .discarded arg pad =
                          (cstrPaddedPtsTo argPtr .discarded arg pad ∗
                            cstrPaddedPtsTo argPtr .discarded arg pad) := pers_dup _
                      conv => lhs; rw [hd]
                      refine sepConj_mono_left _ ?_
                      unfold cstrPaddedPtsTo
                      refine pure_sepConj_elim_left fun ⟨_, _, _, hb⟩ => ?_
                      rw [split_cstr_for_memcpy hb]
                      exact sepConj_elim_left _ _
                    refine Entails.trans (Q := (memcpyV4 arg).pre (envGetList env14a [14, 4, 2]) ∗
                        (block elemPtr arg.length ∗ pool (stepAlloc arg.length st) ∗
                          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                          cstrPaddedPtsTo argPtr .discarded arg pad ∗
                          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ R))
                      (by
                        rw [hmcArgs, hMemcpyDef]; dsimp only; rw [hlen_toNat]
                        refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ hcstr_extract) ?_
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToUninit elemPtr arg.length ∗ ptsTo argPtr .discarded arg) ∗
                          (block elemPtr arg.length ∗ pool (stepAlloc arg.length st) ∗
                            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                            cstrPaddedPtsTo argPtr .discarded arg pad ∗
                            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ R)) ?_
                        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, helem_64, by omega⟩ Entails.rfl)) ?_
                    refine wpOps_cons_call_erased _ _ _ _ 3 (ccId_gpr 3 1) [14, 4, 2] _ env14a _
                      (memcpyV4 arg) _ (hMemcpyCall arg) fun mcRets => ?_
                    rw [hmcArgs, hMemcpyDef]
                    rcases mcRets with _ | ⟨mr0, _ | _⟩
                    · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · cases mr0 with
                      | int mrw mcRet => cases mrw with
                        | w64 =>
                          dsimp only
                          refine Entails.trans (by sep_perm : _ ⊢ ⌜mcRet = elemPtr⌝ ∗
                            ptsTo argPtr .discarded arg ∗
                            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
                              ptsTo elemPtr .full arg ∗ block elemPtr arg.length ∗
                              pool (stepAlloc arg.length st) ∗
                              ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                              cstrPaddedPtsTo argPtr .discarded arg pad ∗
                              ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗ R)) ?_
                          refine pure_sepConj_elim_left fun hmcEq => ?_
                          refine Entails.trans (sepConj_elim_right _ _) ?_
                          rw [hmcEq]
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env14b hEnv14b => ?_
                          refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env14b _ _ (ab 0) .full
                            (leBytes64 (BitVec.ofNat 64 n))
                            (by subst hEnv14b; simp [evalPureOps_step, evalPureOps_nil,
                              evalCorePureOp, envGet, List.getD, Val.as64,
                              ])
                            (by simp [leBytes64]) ?_
                          have hdecN : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) =
                              .int .w64 (BitVec.ofNat 64 n) := by simp [Val.decodeLE]
                          rw [hdecN]
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env14c hEnv14c => ?_
                          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          have h14cond : (envGet env14c 0).asBool = true := by
                            subst hEnv14c; subst hEnv14b; subst hEnv14a
                            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                              evalCmpPred, argAt, Val.asInt, Val.asBool, envGetList, envGet,
                              List.reverse, List.reverseAux, List.cons_append, List.nil_append,
                              List.getD, hi_ne_n]
                          have h14args : envGetList env14c [17, 16, 15, 4, 13, 12, 11, 10] =
                              [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                               .int .w64 elemPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                               .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
                            subst hEnv14c; subst hEnv14b; subst hEnv14a
                            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                              evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
                              List.reverseAux, List.cons_append, List.nil_append, List.getD]
                          simp only [h14cond, ↓reduceIte, h14args]
                          refine Entails.trans ?_
                            (hBlock10 elemPtr (stepAlloc arg.length st)
                              (by simp [argsOsStepElem, harg_pos]) ?_)
                          · have helem_pos : 0 < elemPtr.toNat :=
                              Nat.pos_of_ne_zero fun hz => helem_nz (BitVec.eq_of_toNat_eq hz)
                            have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
                            have helem_lt63 : elemPtr.toNat < 2 ^ 63 := by omega
                            have hbuf_own :
                                (ptsTo elemPtr .full arg ∗ block elemPtr arg.length) ⊢
                                  OsStringBufOwn block elemPtr arg := by
                              unfold OsStringBufOwn; simp only [harg_pos, ↓reduceIte]
                              exact pure_sepConj_intro_left
                                ⟨helem_nz, helem_pos, helem_lt63, helem_al, helem_va, helem_64⟩ Entails.rfl
                            have hpt0 : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                                ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
                            rw [hpt0]
                            refine Entails.trans (by sep_perm : _ ⊢
                              (ptsTo elemPtr .full arg ∗ block elemPtr arg.length) ∗ _) ?_
                            refine Entails.trans (sepConj_mono_left _ hbuf_own) ?_
                            sep_perm
                          · refine Entails.trans ?_ hExit
                            simp only [OsStringArrayOwn_cons, OsStringArrayOwn_nil, argsOsStepElems,
                              argsOsStepElem, harg_pos, ↓reduceIte]
                            have hslot_own :
                                (ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 arg.length) ∗
                                  ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full elemPtr ∗
                                  ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
                                  OsStringBufOwn block elemPtr arg) ⊢
                                OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg := by
                              unfold OsStringOwn
                              refine Entails.trans ?_ (sepExists_intro _ elemPtr)
                              exact pure_sepConj_intro_left
                                ⟨hslot_facts.1, hslot_facts.2.1, hslot_facts.2.2, harg_max, harg_nul⟩
                                Entails.rfl
                            have hargv_own :
                                (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                                  cstrPaddedPtsTo argPtr .discarded arg pad) ⊢
                                ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr [arg] := by
                              have h := ArgvCstrsOwn_cons_intro (argvPtr := argvPtr + BitVec.ofNat 64 (8 * i))
                                (argPtr := argPtr) (dqArr := dqArr) (arg := arg) (pad := pad) (rest := [])
                              simpa using h
                            refine Entails.trans (by sep_perm : _ ⊢
                              (ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 arg.length) ∗
                                ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full elemPtr ∗
                                ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
                                OsStringBufOwn block elemPtr arg) ∗
                              (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                                cstrPaddedPtsTo argPtr .discarded arg pad) ∗
                              (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                                ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗
                                pool (stepAlloc arg.length st) ∗ R)) ?_
                            refine Entails.trans (sepConj_mono hslot_own (sepConj_mono_left _ hargv_own)) ?_
                            sep_perm
                        | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                      | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                  | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
            · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  | cons next tail ih =>
    intro arg i st R hi hmax hval hExit
    -- Unpack ArgvCstrsOwn and split 24-byte slot from remaining uninit buffer
    have hargv_step : (argvPtr + BitVec.ofNat 64 (8 * i)) + 8#64 =
        argvPtr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hbuf_step : (bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64 =
        bufPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have huninit_split :
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * (1 + (next :: tail).length)) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length))) := by
      have hlen : 24 * (1 + (next :: tail).length) = 24 + 24 * (1 + tail.length) := by
        simp; omega
      rw [hlen, ptsToUninit_split _ 24 (24 * (1 + tail.length)) (by omega), hbuf_step]
    rw [huninit_split, ArgvCstrsOwn_cons, hargv_step]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ (argPtr : BitVec 64) (pad : List (BitVec 8)),
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad) ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
        pool st ∗ R)) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun argPtr => ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun pad => ?_)
    have hcstr_pure : cstrPaddedPtsTo argPtr .discarded arg pad ⊢
        ⌜argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧ argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
        cstrPaddedPtsTo argPtr .discarded arg pad := by
      unfold cstrPaddedPtsTo
      refine pure_sepConj_elim_left fun hp => ?_
      exact pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
    refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗
      (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
        pool st ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hcstr_pure) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧ argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
        pool st ∗ R)) ?_
    refine pure_sepConj_elim_left fun ⟨hargPtr_nz, harg_nul, hpad_len, harg_bnd⟩ => ?_
    have hi_lt : i < 2 ^ 31 := by omega
    have harg_max : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hmax arg List.mem_cons_self
    have htail_max : ∀ a ∈ next :: tail, a.length ≤ Arm64.Process.MAX_ARG_STRLEN :=
      fun a ha => hmax a (List.mem_cons_of_mem arg ha)
    have hmax_lt64 : arg.length < 2 ^ 64 := by
      have := max_arg_strlen_le_max_malloc_req; omega
    have hlen_toNat : (BitVec.ofNat 64 arg.length).toNat = arg.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax_lt64]
    have hslot_facts :
        (bufPtr + BitVec.ofNat 64 (24 * i)) ≠ 0#64 ∧
        (bufPtr + BitVec.ofNat 64 (24 * i)).toNat % 8 = 0 ∧
        (bufPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
      have hbuf_pos : 0 < bufPtr.toNat :=
        Nat.pos_of_ne_zero fun hz => hbuf_nz (BitVec.eq_of_toNat_eq hz)
      have h24i_lt : 24 * i < 2 ^ 64 := by omega
      have hadd : (bufPtr + BitVec.ofNat 64 (24 * i)).toNat = bufPtr.toNat + 24 * i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24i_lt,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h0 => by have := congrArg BitVec.toNat h0; rw [hadd] at this; change _ = 0 at this; omega,
        by rw [hadd]; omega, by rw [hadd]; omega⟩
    have hi_ne_n : (BitVec.ofNat 64 i != BitVec.ofNat 64 n) = true := by
      refine bne_iff_ne.mpr fun hEq => ?_
      have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hoff_add24 : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have h24i : 24 * i < 2 ^ 64 := by omega
      have h24i1 : 24 * (i + 1) < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h24i, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 24 * i + 24 < 2 ^ 64), Nat.mod_eq_of_lt h24i1]
      omega
    have hn_eq_i1_false : (BitVec.ofNat 64 n == BitVec.ofNat 64 (i + 1)) = false := by
      refine beq_eq_false_iff_ne.mpr fun hEq => ?_
      have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      simp at hi; omega
    -- Shared Block 10 join for non-final iteration (`n != i + 1` → recursive call `ih` at Block 11)
    have hBlock10 : ∀ (elemPtr : BitVec 64) (st' : State),
        st' = argsOsStepElem stepAlloc arg st →
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad ∗
          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
          OsStringBufOwn block elemPtr arg ∗
          pool st' ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } EnvV4.argsOs_l2 ab
            post tailPost onExit 10
            [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
             .int .w64 elemPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
             .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] :=
      fun elemPtr st' hst' => by
        let slotPtr := bufPtr + BitVec.ofNat 64 (24 * i)
        rw [ptsToUninit_split_24_3x8 slotPtr]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10a hEnv10a => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit slotPtr 8 ∗
          (ptsToUninit (slotPtr + 8#64) 8 ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 3 11 _ env10a _ _ slotPtr
          (by subst hEnv10a; simp [slotPtr, evalPureOps_step, evalPureOps_nil, evalCorePureOp,
            evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
            List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10a : Val.encodeLE .w64 (envGet env10a 11) = leBytes64 (BitVec.ofNat 64 arg.length) := by
          subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
            evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
            List.getD, Val.encodeLE]
        rw [hsv10a]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10b hEnv10b => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (slotPtr + 8#64) 8 ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 12 _ env10b _ _ (slotPtr + 8#64)
          (by subst hEnv10b; subst hEnv10a; simp [slotPtr, evalPureOps_step, evalPureOps_nil,
            evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10b : Val.encodeLE .w64 (envGet env10b 12) = leBytes64 elemPtr := by
          subst hEnv10b; subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
            evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
            List.reverseAux, List.getD, Val.encodeLE]
        rw [hsv10b]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10c hEnv10c => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (slotPtr + 16#64) 8 ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 15 _ env10c _ _ (slotPtr + 16#64)
          (by subst hEnv10c; subst hEnv10b; subst hEnv10a; simp [slotPtr, evalPureOps_step,
            evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList,
            envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
        have hsv10c : Val.encodeLE .w64 (envGet env10c 15) = leBytes64 (BitVec.ofNat 64 arg.length) := by
          subst hEnv10c; subst hEnv10b; subst hEnv10a; simp [evalPureOps_step, evalPureOps_nil,
            evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, Val.encodeLE]
        rw [hsv10c]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env10d hEnv10d => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            OsStringBufOwn block elemPtr arg ∗ pool st' ∗ R)) ?_
        refine wpOps_cons_store_full_erased _ _ _ _ .w64 0 9 _ env10d _ _ (ab 0 + 16#64)
          (leBytes64 (BitVec.ofNat 64 i))
          (by subst hEnv10d; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
            List.getD, Val.as64])
          (by simp [leBytes64]) ?_
        have hsv10d : Val.encodeLE .w64 (envGet env10d 9) = leBytes64 (BitVec.ofNat 64 (i + 1)) := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.encodeLE,
            hi_add1]
        rw [hsv10d]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have h10cond : (envGet env10d 5).asBool = false := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
            hi_add1, hn_eq_i1_false]
        have h10args : envGetList env10d [18, 17, 14, 13, 9, 6] =
            [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argvPtr,
             .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (i + 1)),
             .int .w64 (BitVec.ofNat 64 (24 * (i + 1)))] := by
          subst hEnv10d; subst hEnv10c; subst hEnv10b; subst hEnv10a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, hi_add1,
            hoff_add24]
        simp only [h10cond, Bool.false_eq_true, ↓reduceIte, h10args]
        let R' : SepProp :=
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad ∗
          OsStringOwn block slotPtr arg ∗ R
        have hslot_own :
            (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
              ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
              ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
              OsStringBufOwn block elemPtr arg) ⊢
            OsStringOwn block slotPtr arg := by
          unfold OsStringOwn
          refine Entails.trans ?_ (sepExists_intro _ elemPtr)
          exact pure_sepConj_intro_left
            ⟨hslot_facts.1, hslot_facts.2.1, hslot_facts.2.2, harg_max, harg_nul⟩ Entails.rfl
        have hpt16 : ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (i + 1))) =
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (i + 1)) := rfl
        rw [hpt16]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
            ptsToU64 (slotPtr + 8#64) .full elemPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
            OsStringBufOwn block elemPtr arg) ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (i + 1)) ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            pool st' ∗
            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗ R)) ?_
        refine Entails.trans (sepConj_mono_left _ hslot_own) ?_
        refine Entails.trans (by dsimp only [R']; sep_perm : _ ⊢
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (i + 1)) ∗
          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
          pool st' ∗ R') ?_
        refine ih next (i + 1) st' R' (by simp at hi; omega) htail_max
          (by rw [hst']; exact hval.2) ?_
        refine Entails.trans ?_ hExit
        dsimp only [R', slotPtr]
        have hosa : OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) (arg :: next :: tail) =
            (OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg ∗
              OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (next :: tail)) := by
          rw [OsStringArrayOwn_cons, hbuf_step]
        have hstep_cons : argsOsStepElems stepAlloc (arg :: next :: tail) st =
            argsOsStepElems stepAlloc (next :: tail) st' := by
          dsimp only [argsOsStepElems]; rw [← hst']
        rw [hosa, hstep_cons]
        have hargv_cons := ArgvCstrsOwn_cons_intro (argvPtr := argvPtr + BitVec.ofNat 64 (8 * i))
          (argPtr := argPtr) (dqArr := dqArr) (arg := arg) (pad := pad) (rest := next :: tail)
        rw [hargv_step] at hargv_cons
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            cstrPaddedPtsTo argPtr .discarded arg pad ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail)) ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗
            OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg ∗
            OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (next :: tail) ∗
            pool (argsOsStepElems stepAlloc (next :: tail) st') ∗ R)) ?_
        refine Entails.trans (sepConj_mono_left _ hargv_cons) ?_
        sep_perm
    -- Block 11: load argPtr, check != 0 → Block 12
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11a hEnv11a => ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env11a _ _
      (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (leBytes64 argPtr)
      (by
        subst hEnv11a
        have hsh3 : (3 % 2 ^ W.w64.bits % W.w64.bits) = 3 := rfl
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.as64, hsh3,
          argsOs_lsl3_eq_mul8 hi_lt])
      (by simp [leBytes64]) ?_
    have hptArgv : ptsTo (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (leBytes64 argPtr) =
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr := rfl
    have hdecArg : Val.decodeLE .w64 (leBytes64 argPtr) = .int .w64 argPtr := by simp [Val.decodeLE]
    rw [hptArgv, hdecArg]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env11b hEnv11b => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h11cond : (envGet env11b 0).asBool = false := by
      subst hEnv11b
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
        Val.asBool, envGetList, envGet, List.getD, beq_eq_false_iff_ne.mpr hargPtr_nz]
    have h11args : envGetList env11b [11, 10, 2, 9, 8, 7, 6] =
        [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argPtr, .int .w64 argvPtr,
         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (24 * i))] := by
      subst hEnv11b; subst hEnv11a
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
    simp only [h11cond, Bool.false_eq_true, ↓reduceIte, h11args]
    -- Block 12: call strlen(argPtr) → branch on len == 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12a hEnv12a => ?_
    have hstrArgs : envGetList env12a [0] = [.int .w64 argPtr] := by
      subst hEnv12a
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
    refine Entails.trans (Q := (strlenV4 argPtr arg pad).pre (envGetList env12a [0]) ∗
        (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
          pool st ∗ R))
      (by
        rw [hstrArgs, hStrlenDef]; dsimp only
        refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗
          (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
            pool st ∗ R)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)) ?_
    refine wpOps_cons_call_erased _ _ _ _ 2 (ccId_gpr 1 1) [0] _ env12a _
      (strlenV4 argPtr arg pad) _ (hStrlenCall argPtr arg pad) fun strRets => ?_
    rw [hStrlenDef]
    rcases strRets with _ | ⟨sr0, _ | _⟩
    · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · cases sr0 with
      | int srw lenRet => cases srw with
        | w64 =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜lenRet = BitVec.ofNat 64 arg.length⌝ ∗
            (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
              cstrPaddedPtsTo argPtr .discarded arg pad ∗
              ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
              ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗
              pool st ∗ R)) ?_
          refine pure_sepConj_elim_left fun hlenRet => ?_
          subst hlenRet
          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env12b hEnv12b => ?_
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          have h12cond : (envGet env12b 0).asBool = (BitVec.ofNat 64 arg.length == 0#64) := by
            subst hEnv12b
            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
              Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
              List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
          by_cases harg_nil : arg.length = 0
          · -- Empty argument → Block 16 → Block 10
            have harg_eq : arg = [] := List.eq_nil_of_length_eq_zero harg_nil
            have h12true : (envGet env12b 0).asBool = true := by rw [h12cond, harg_nil]; rfl
            have h12args : envGetList env12b [13, 12, 2, 10, 9, 8, 7] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 0#64, .int .w64 argvPtr,
                 .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
                 .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv12b; subst hEnv12a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                List.cons_append, List.nil_append, List.getD, BitVec.zero_or, harg_nil]
            simp only [h12true, ↓reduceIte, h12args]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
            refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env16a hEnv16a => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ _) ?_
            refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env16a _ _ (ab 0) .full
              (leBytes64 (BitVec.ofNat 64 n))
              (by subst hEnv16a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                List.reverse, List.reverseAux, List.getD, Val.as64,
                ])
              (by simp [leBytes64]) ?_
            have hdecN : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) = .int .w64 (BitVec.ofNat 64 n) := by
              simp [Val.decodeLE]
            rw [hdecN]
            refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env16b hEnv16b => ?_
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            have h16cond : (envGet env16b 0).asBool = true := by
              subst hEnv16b; subst hEnv16a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                List.getD, hi_ne_n]
            have h16args : envGetList env16b [10, 9, 8, 3, 7, 6, 5, 4] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                 .int .w64 1#64, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                 .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv16b; subst hEnv16a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, harg_nil]
            simp only [h16cond, ↓reduceIte, h16args]
            refine Entails.trans ?_ (hBlock10 1#64 st (by simp [argsOsStepElem, harg_nil]))
            have hbuf_emp : emp ⊢ OsStringBufOwn block 1#64 arg := by
              unfold OsStringBufOwn; simp [harg_eq]; exact Entails.rfl
            refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
            refine Entails.trans (sepConj_mono_left _ hbuf_emp) ?_
            have hpt0 : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
            rw [hpt0]; sep_perm
          · -- Non-empty argument → Block 13 → Block 14 → Block 10
            have harg_pos : 0 < arg.length := Nat.pos_of_ne_zero harg_nil
            have hlen_ne0 : (BitVec.ofNat 64 arg.length == 0#64) = false := by
              refine beq_eq_false_iff_ne.mpr fun h0 => ?_
              have := congrArg BitVec.toNat h0
              rw [hlen_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
            have h12false : (envGet env12b 0).asBool = false := by rw [h12cond, hlen_ne0]
            have h12args : envGetList env12b [13, 12, 2, 11, 10, 9, 8, 7] =
                [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                 .int .w64 argPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                 .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
              subst hEnv12b; subst hEnv12a
              simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
            simp only [h12false, Bool.false_eq_true, ↓reduceIte, h12args]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 13 _ _ rfl _ ?_
            refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
            have hshim_pre : emp ⊢ shimV4.pre [] := by rw [hShimDef]; exact Entails.rfl
            refine Entails.trans (sepConj_mono_left _ hshim_pre) ?_
            refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 0 0) [] _ _ _ shimV4 _
              hShimCall fun shimRets => ?_
            rw [hShimDef]
            rcases shimRets with _ | _
            · refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
              refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env13a hEnv13a => ?_
              have hallocArgs : envGetList env13a [2, 0] =
                  [.int .w64 (BitVec.ofNat 64 arg.length), .int .w64 1#64] := by
                subst hEnv13a
                simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                  Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                  BitVec.zero_or]
              refine Entails.trans (Q := (allocV4 st).pre (envGetList env13a [2, 0]) ∗
                  (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                    cstrPaddedPtsTo argPtr .discarded arg pad ∗
                    ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                    ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗ R))
                (by
                  rw [hallocArgs, hAllocDef]
                  refine Entails.trans (by sep_perm : _ ⊢ pool st ∗ _) ?_
                  refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
                  rw [hlen_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
                  exact hval.1 harg_pos) ?_
              refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 2 1) [2, 0] _ env13a _
                (allocV4 st) _ (hAllocCall st) fun allocRets => ?_
              rw [hallocArgs, hAllocDef]
              rcases allocRets with _ | ⟨ar0, _ | _⟩
              · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              · cases ar0 with
                | int arw elemPtr => cases arw with
                  | w64 =>
                    dsimp only
                    rw [hlen_toNat]
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜elemPtr ≠ 0#64 ∧ elemPtr.toNat % 16 = 0 ∧
                        elemPtr.toNat + arg.length ≤ USER_VA_LIMIT ∧
                        elemPtr.toNat + arg.length ≤ 2 ^ 64⌝ ∗
                      (ptsToUninit elemPtr arg.length ∗ block elemPtr arg.length ∗
                        pool (stepAlloc arg.length st) ∗
                        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                        cstrPaddedPtsTo argPtr .discarded arg pad ∗
                        ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗ R)) ?_
                    refine pure_sepConj_elim_left fun ⟨helem_nz, helem_al, helem_va, helem_64⟩ => ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env13b hEnv13b => ?_
                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    have h13cond : (envGet env13b 0).asBool = false := by
                      subst hEnv13b
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
                        Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                        List.cons_append, List.nil_append, List.getD, beq_eq_false_iff_ne.mpr helem_nz]
                    have h13args : envGetList env13b [2, 14, 13, 12, 11, 10, 9, 8, 7] =
                        [.int .w64 elemPtr, .int .w64 sretPtr, .int .w64 bufPtr,
                         .int .w64 (BitVec.ofNat 64 arg.length), .int .w64 argPtr, .int .w64 argvPtr,
                         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 i),
                         .int .w64 (BitVec.ofNat 64 (24 * i))] := by
                      subst hEnv13b; subst hEnv13a
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                        evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
                        List.reverseAux, List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
                    simp only [h13cond, Bool.false_eq_true, ↓reduceIte, h13args]
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env14a hEnv14a => ?_
                    have hmcArgs : envGetList env14a [14, 4, 2] =
                        [.int .w64 elemPtr, .int .w64 argPtr, .int .w64 (BitVec.ofNat 64 arg.length)] := by
                      subst hEnv14a
                      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                        BitVec.zero_or]
                    have hcstr_extract : cstrPaddedPtsTo argPtr .discarded arg pad ⊢
                        ptsTo argPtr .discarded arg ∗ cstrPaddedPtsTo argPtr .discarded arg pad := by
                      have hd : cstrPaddedPtsTo argPtr .discarded arg pad =
                          (cstrPaddedPtsTo argPtr .discarded arg pad ∗
                            cstrPaddedPtsTo argPtr .discarded arg pad) := pers_dup _
                      conv => lhs; rw [hd]
                      refine sepConj_mono_left _ ?_
                      unfold cstrPaddedPtsTo
                      refine pure_sepConj_elim_left fun ⟨_, _, _, hb⟩ => ?_
                      rw [split_cstr_for_memcpy hb]
                      exact sepConj_elim_left _ _
                    refine Entails.trans (Q := (memcpyV4 arg).pre (envGetList env14a [14, 4, 2]) ∗
                        (block elemPtr arg.length ∗ pool (stepAlloc arg.length st) ∗
                          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                          cstrPaddedPtsTo argPtr .discarded arg pad ∗
                          ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
                          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
                          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗ R))
                      (by
                        rw [hmcArgs, hMemcpyDef]; dsimp only; rw [hlen_toNat]
                        refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo argPtr .discarded arg pad ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ hcstr_extract) ?_
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToUninit elemPtr arg.length ∗ ptsTo argPtr .discarded arg) ∗
                          (block elemPtr arg.length ∗ pool (stepAlloc arg.length st) ∗
                            ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                            cstrPaddedPtsTo argPtr .discarded arg pad ∗
                            ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                            ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
                            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
                            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗ R)) ?_
                        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, helem_64, by omega⟩ Entails.rfl)) ?_
                    refine wpOps_cons_call_erased _ _ _ _ 3 (ccId_gpr 3 1) [14, 4, 2] _ env14a _
                      (memcpyV4 arg) _ (hMemcpyCall arg) fun mcRets => ?_
                    rw [hmcArgs, hMemcpyDef]
                    rcases mcRets with _ | ⟨mr0, _ | _⟩
                    · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · cases mr0 with
                      | int mrw mcRet => cases mrw with
                        | w64 =>
                          dsimp only
                          refine Entails.trans (by sep_perm : _ ⊢ ⌜mcRet = elemPtr⌝ ∗
                            ptsTo argPtr .discarded arg ∗
                            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
                              ptsTo elemPtr .full arg ∗ block elemPtr arg.length ∗
                              pool (stepAlloc arg.length st) ∗
                              ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
                              cstrPaddedPtsTo argPtr .discarded arg pad ∗
                              ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 i) ∗
                              ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (next :: tail) ∗
                              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
                              ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (1 + tail.length)) ∗ R)) ?_
                          refine pure_sepConj_elim_left fun hmcEq => ?_
                          refine Entails.trans (sepConj_elim_right _ _) ?_
                          rw [hmcEq]
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env14b hEnv14b => ?_
                          refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env14b _ _ (ab 0) .full
                            (leBytes64 (BitVec.ofNat 64 n))
                            (by subst hEnv14b; simp [evalPureOps_step, evalPureOps_nil,
                              evalCorePureOp, envGet, List.getD, Val.as64,
                              ])
                            (by simp [leBytes64]) ?_
                          have hdecN : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) =
                              .int .w64 (BitVec.ofNat 64 n) := by simp [Val.decodeLE]
                          rw [hdecN]
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env14c hEnv14c => ?_
                          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          have h14cond : (envGet env14c 0).asBool = true := by
                            subst hEnv14c; subst hEnv14b; subst hEnv14a
                            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                              evalCmpPred, argAt, Val.asInt, Val.asBool, envGetList, envGet,
                              List.reverse, List.reverseAux, List.cons_append, List.nil_append,
                              List.getD, hi_ne_n]
                          have h14args : envGetList env14c [17, 16, 15, 4, 13, 12, 11, 10] =
                              [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 arg.length),
                               .int .w64 elemPtr, .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n),
                               .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (24 * i))] := by
                            subst hEnv14c; subst hEnv14b; subst hEnv14a
                            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
                              evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.reverse,
                              List.reverseAux, List.cons_append, List.nil_append, List.getD]
                          simp only [h14cond, ↓reduceIte, h14args]
                          refine Entails.trans ?_
                            (hBlock10 elemPtr (stepAlloc arg.length st)
                              (by simp [argsOsStepElem, harg_pos]))
                          have helem_pos : 0 < elemPtr.toNat :=
                            Nat.pos_of_ne_zero fun hz => helem_nz (BitVec.eq_of_toNat_eq hz)
                          have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
                          have helem_lt63 : elemPtr.toNat < 2 ^ 63 := by omega
                          have hbuf_own :
                              (ptsTo elemPtr .full arg ∗ block elemPtr arg.length) ⊢
                                OsStringBufOwn block elemPtr arg := by
                            unfold OsStringBufOwn; simp only [harg_pos, ↓reduceIte]
                            exact pure_sepConj_intro_left
                              ⟨helem_nz, helem_pos, helem_lt63, helem_al, helem_va, helem_64⟩ Entails.rfl
                          have hpt0 : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                              ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
                          rw [hpt0]
                          refine Entails.trans (by sep_perm : _ ⊢
                            (ptsTo elemPtr .full arg ∗ block elemPtr arg.length) ∗ _) ?_
                          refine Entails.trans (sepConj_mono_left _ hbuf_own) ?_
                          sep_perm
                        | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                      | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                  | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
            · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)

/-! ## 3. Generic State-Threaded Verification (`args_os_state_atom_ok`) -/

/-- Atom-level verification of `rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom` against
    `argsOsStateSpec` for arbitrary `args : List (List (BitVec 8))` (`args.length < 2 ^ 31`). -/
theorem args_os_state_atom_ok {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.atomAddr stdEnvArgsOsAtom.id) ctx
      (argsOsStateSpec pl pool block stepAlloc validAlloc allocStackNeed
        argvPtr dqArgc dqArgv dqArr args st) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.EnvV4 in
  let shimV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }
  let allocV4 : State → V4CallSpec SepProp := fun s =>
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 reqBv, .int .w64 alignBv] => ⌜validAlloc reqBv.toNat alignBv.toNat s⌝ ∗ pool s
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 reqBv, .int .w64 _], [.int .w64 ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ pool (stepAlloc reqBv.toNat s)
        | _, _ => ⌜False⌝ }
  let strlenV4 : BitVec 64 → List (BitVec 8) → List (BitVec 8) → V4CallSpec SepProp := fun ptr s pad =>
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [.int .w64 x0] => ⌜x0 = ptr⌝ ∗ cstrPaddedPtsTo ptr .discarded s pad
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ret0] =>
          ⌜ret0 = BitVec.ofNat 64 s.length⌝ ∗ cstrPaddedPtsTo ptr .discarded s pad
        | _ => ⌜False⌝ }
  let memcpyV4 : List (BitVec 8) → V4CallSpec SepProp := fun srcBs =>
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
          ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit x0 x2.toNat ∗ ptsTo x1 .discarded srcBs
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 _], [.int .w64 ret0] =>
          ptsTo x0 .full srcBs ∗ ptsTo x1 .discarded srcBs ∗ ⌜ret0 = x0⌝
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 10 then unixGlobalsAddr pl + 24#64
        else if s = 11 then unixGlobalsAddr pl + 32#64
        else 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 0 0 ∧ spec = shimV4) ∨
        (sym = 1 ∧ ccId = ccId_gpr 2 1 ∧ ∃ s, spec = allocV4 s) ∨
        (sym = 2 ∧ ccId = ccId_gpr 1 1 ∧ ∃ ptr s pad, spec = strlenV4 ptr s pad) ∨
        (sym = 3 ∧ ccId = ccId_gpr 3 1 ∧ ∃ srcBs, spec = memcpyV4 srcBs)
      callsInd := fun _ _ _ => False }
  have hShimFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustNoAllocShimSym)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) shimV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0)
      (callConvToCallSig?_cc0_0 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim_ok
  have hAllocFn : ∀ s : State,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustAllocSym)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 allocStackNeed .sysv) (allocV4 s)) :=
    fun s =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := allocStackNeed)
        (callConvToCallSig?_cc2_1 allocStackNeed .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (halloc_ok s)
  have hStrlenFn : ∀ ptr s pad,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "strlen")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 0 .sysv) (strlenV4 ptr s pad)) :=
    fun ptr s pad =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 0)
        (callConvToCallSig?_cc1_1 0 .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hstrlen ptr s pad)
  have hMemcpyFn : ∀ srcBs,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) (memcpyV4 srcBs)) :=
    fun srcBs =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
        (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmemcpy srcBs)
  have hLower := argsOs_lower_l2 (envCtx := envCtx) allocStackNeed hcode hven rfl rfl
    (fun spec h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hShimFn
      · contradiction
      · contradiction
      · contradiction)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, s, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · contradiction
      · exact hAllocFn s
      · contradiction
      · contradiction)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, ptr, s, pad, rfl⟩ | ⟨h3, _⟩
      · contradiction
      · contradiction
      · exact hStrlenFn ptr s pad
      · contradiction)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, srcBs, rfl⟩
      · contradiction
      · contradiction
      · contradiction
      · exact hMemcpyFn srcBs)
  intro rb cap hsp hcap
  let n := args.length
  let sretPtr := rb.x8
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] =>
      ArgsOsOwn block sretPtr args ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
      ArgvCstrsOwn argvPtr dqArr args ∗
      pool (argsOsStepState stepAlloc args st)
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [argsOsStateSpec, allocaRes, allocaResAux, wpFnTerm]
    change (((⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
          (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
          n < 2 ^ 31 ∧
          (0 < n → argvPtr ≠ 0#64 ∧ argvPtr.toNat % 8 = 0 ∧ argvPtr.toNat + 8 * n ≤ 2 ^ 64) ∧
          (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
          argsOsStateValid stepAlloc validAlloc args st⌝ ∗
        ptsToUninit sretPtr 32 ∗
        ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
        ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
        ArgvCstrsOwn argvPtr dqArr args ∗ pool st)) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } argsOs_l2 ab
        _ _ _ 0 [.int .w64 sretPtr]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
        n < 2 ^ 31 ∧
        (0 < n → argvPtr ≠ 0#64 ∧ argvPtr.toNat % 8 = 0 ∧ argvPtr.toNat + 8 * n ≤ 2 ^ 64) ∧
        (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
        argsOsStateValid stepAlloc validAlloc args st⌝ ∗
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
      ptsToUninit sretPtr 32 ∗
      ptsToUninit (ab 0) 24 ∗
      ArgvCstrsOwn argvPtr dqArr args ∗
      pool st) ?_
    refine pure_sepConj_elim_left fun ⟨hsret_nz, hsret_al, hsret_bnd, _, _, hn_lt,
      hargv_pos, hmax, hstate_valid⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    -- Block 0: load argvPtr from unixGlobalsAddr pl + 32, check == 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env0a hEnv0a => ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env0a _ _
      (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr)
      (by
        subst hEnv0a
        simp [envCtx, evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
          Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, Val.as64,
          bv64_adrp_add_lo12])
      (by simp [leBytes64]) ?_
    have hdecArgv : Val.decodeLE .w64 (leBytes64 argvPtr) = .int .w64 argvPtr := by simp [Val.decodeLE]
    rw [hdecArgv]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0b hEnv0b => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h0cond : (envGet env0b 0).asBool = (argvPtr == 0#64) := by
      subst hEnv0b
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
        Val.asBool, envGetList, envGet, List.getD]
    by_cases hargv_z : argvPtr = 0#64
    · -- `argvPtr = 0#64` (forces `args = []`) → Block 4 → Block 5
      have hn_z : n = 0 :=
        Nat.eq_zero_of_not_pos fun hpos => (hargv_pos hpos).1 hargv_z
      have hargs_nil : args = [] := List.eq_nil_of_length_eq_zero hn_z
      have h0true : (envGet env0b 0).asBool = true := by rw [h0cond, hargv_z]; rfl
      have h0args : envGetList env0b [7] = [.int .w64 sretPtr] := by
        subst hEnv0b; subst hEnv0a
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
          Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
      simp only [h0true, ↓reduceIte, h0args]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
      refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env4 hEnv4 => ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      have hbr5 : envGetList env4 [1, 3, 0, 2] =
          [.int .w64 0#64, .int .w64 sretPtr, .int .w64 8#64, .int .w64 0#64] := by
        subst hEnv4
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGetList, envGet,
          List.reverse, List.reverseAux, List.getD]
      rw [hbr5]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sretPtr 32 ∗ _) ?_
      refine argsOsV4_block5_wp 0#64 sretPtr 8#64 0#64 _ ?_
      refine Entails.trans ?_ (bupd_intro _)
      have halloca_eq : allocaResAux 0 EnvV4.argsOs_l2.allocas ab =
          (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) := rfl
      rw [halloca_eq]
      dsimp only [postV4, argsOsStepState]
      rw [hargs_nil, ArgsOsOwn_nil]
      simp only [show (8#64 : BitVec 64) + 0#64 * 24#64 = 8#64 from rfl, List.length_nil,
        Nat.lt_irrefl, ↓reduceIte, ArgvCstrsOwn_nil]
      have hpt32 : ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) =
          ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr := rfl
      rw [hpt32, hn_z]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0) 24 ∗
        (ptsToU64 sretPtr .full 8#64 ∗ ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
          ptsToU64 (sretPtr + 16#64) .full 0#64 ∗ ptsToU64 (sretPtr + 24#64) .full 8#64) ∗
        (ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗ emp ∗ pool st)) ?_
      exact sepConj_mono
        (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
        (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hsret_nz, hsret_al, hsret_bnd⟩ Entails.rfl))
    · -- `argvPtr ≠ 0#64` → Block 1 (load argc, compute 24*n, check ule) → Block 6
      have h0false : (envGet env0b 0).asBool = false := by
        rw [h0cond]; exact beq_eq_false_iff_ne.mpr hargv_z
      have h0args : envGetList env0b [7, 2] = [.int .w64 sretPtr, .int .w64 argvPtr] := by
        subst hEnv0b; subst hEnv0a
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
          Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
      simp only [h0false, Bool.false_eq_true, ↓reduceIte, h0args]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
      refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1a hEnv1a => ?_
      have hEnv1a' : env1a =
          [.int .w64 (envCtx.symAddr 10),
           .int .w64 (envCtx.symAddr 10 &&& 0xfff#64),
           .int .w64 0xfff#64,
           .int .w64 (envCtx.symAddr 10),
           .int .w64 (envCtx.symAddr 10 &&& 0xfffffffffffff000#64),
           .int .w64 0xfffffffffffff000#64,
           .int .w64 (envCtx.symAddr 10),
           .int .w64 argvPtr,
           .int .w64 sretPtr] := by
        subst hEnv1a
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD, bv64_adrp_add_lo12]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗ _) ?_
      refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1a _ _
        (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n))
        (by rw [hEnv1a']; rfl) (by simp [leBytes64]) ?_
      have hdecN : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) = .int .w64 (BitVec.ofNat 64 n) := by
        simp [Val.decodeLE]
      rw [hdecN, hEnv1a']
      refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1b hEnv1b => ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      rw [hEnv1b, eval_argsOs_block1_env _ _ _ sretPtr argvPtr n hn_lt rfl,
        envGet_zero_bool_asBool]
      simp only [↓reduceIte, argsOs_block1_args]
      -- Block 6: branch on (24 * n == 0)
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
      refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env6 hEnv6 => ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      have h6cond : (envGet env6 0).asBool = (BitVec.ofNat 64 (24 * n) == 0#64) := by
        subst hEnv6
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
          Val.asBool, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
      cases hargs_cases : args with
      | nil =>
        -- `args = []`, `argvPtr ≠ 0` → Block 18 → Block 19 → Block 5
        have hn_z : n = 0 := by simp [n, hargs_cases]
        have h6true : (envGet env6 0).asBool = true := by rw [h6cond, hn_z]; rfl
        have h6args : envGetList env6 [4, 3, 2] =
            [.int .w64 sretPtr, .int .w64 argvPtr, .int .w64 0#64] := by
          subst hEnv6
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
            envGetList, envGet, List.reverse, List.reverseAux, List.getD, hn_z]
        simp only [h6true, ↓reduceIte, h6args]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 18 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env18a hEnv18a => ?_
        rw [ptsToUninit_split (ab 0) 16 8 (by decide)]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 16 ∗
          (ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
            ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
            ptsToUninit sretPtr 32 ∗ ArgvCstrsOwn argvPtr dqArr [] ∗ pool st)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 5 0 _ env18a _ _ (ab 0)
          (by subst hEnv18a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred,
            argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
            Val.as64]) ?_
        have hsv18a : envGet env18a 0 = .v128 0x00000000000000080000000000000000#128 := by
          subst hEnv18a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred,
            argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
        rw [hsv18a]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 16#64) 8 ∗
          (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 0x00000000000000080000000000000000#128)) ∗
            ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
            ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
            ptsToUninit sretPtr 32 ∗ ArgvCstrsOwn argvPtr dqArr [] ∗ pool st)) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 4 3 _ env18a _ _ (ab 0 + 16#64)
          (by subst hEnv18a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred,
            argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
            Val.as64]) ?_
        have hsv18b : Val.encodeLE .w64 (envGet env18a 3) = leBytes64 0#64 := by
          subst hEnv18a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred,
            argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
            Val.encodeLE]
        rw [hsv18b]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have h18cond : (envGet env18a 1).asBool = false := by
          subst hEnv18a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
            Val.asBool, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
        have h18args : envGetList env18a [7, 10, 6] =
            [.int .w64 0#64, .int .w64 sretPtr, .int .w64 8#64] := by
          subst hEnv18a
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
            envGetList, envGet, List.reverse, List.reverseAux, List.getD]
        simp only [h18cond, Bool.false_eq_true, ↓reduceIte, h18args]
        -- Block 19: push 0, br 5 [0, sretPtr, 8, 0]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 19 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env19 hEnv19 => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have hbr5 : envGetList env19 [3, 2, 1, 0] =
            [.int .w64 0#64, .int .w64 sretPtr, .int .w64 8#64, .int .w64 0#64] := by
          subst hEnv19
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD]
        rw [hbr5]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sretPtr 32 ∗ _) ?_
        refine argsOsV4_block5_wp 0#64 sretPtr 8#64 0#64 _ ?_
        have hrecl := reclaim_alloca24_16_8 (ab 0) 0x00000000000000080000000000000000#128 0#64
        have hpt16 : ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (ab 0 + 16#64) .full 0#64 := rfl
        have hpt24 : ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) =
            ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) := rfl
        have hpt32 : ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) =
            ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr := rfl
        rw [hpt16, hpt24, hpt32]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 0x00000000000000080000000000000000#128)) ∗
            ptsToU64 (ab 0 + 16#64) .full 0#64) ∗
          (ptsToU64 sretPtr .full 8#64 ∗ ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
            ptsToU64 (sretPtr + 16#64) .full 0#64 ∗ ptsToU64 (sretPtr + 24#64) .full (8#64 + 0#64 * 24#64) ∗
            ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
            ArgvCstrsOwn argvPtr dqArr [] ∗ pool st)) ?_
        refine Entails.trans (sepConj_mono_left _ hrecl) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have halloca_eq : allocaResAux 0 EnvV4.argsOs_l2.allocas ab =
            (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) := rfl
        rw [halloca_eq]
        dsimp only [postV4, argsOsStepState]
        rw [hargs_cases, ArgsOsOwn_nil]
        simp only [show (8#64 : BitVec 64) + 0#64 * 24#64 = 8#64 from rfl, List.length_nil,
          Nat.lt_irrefl, ↓reduceIte, ArgvCstrsOwn_nil]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0) 24 ∗
          (ptsToU64 sretPtr .full 8#64 ∗ ptsToU64 (sretPtr + 8#64) .full 8#64 ∗
            ptsToU64 (sretPtr + 16#64) .full 0#64 ∗ ptsToU64 (sretPtr + 24#64) .full 8#64) ∗
          (ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗ emp ∗ pool st)) ?_
        exact sepConj_mono
          (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
          (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨hsret_nz, hsret_al, hsret_bnd⟩ Entails.rfl))
      | cons arg0 rest =>
        -- `args = arg0 :: rest` (`0 < n`) → Block 7 → Block 8 → Block 9 → Loop at Block 11 → Block 20 → Block 21 → Block 5
        have hn_eq : n = 1 + rest.length := by simp [n, hargs_cases]; omega
        have hn_pos : 0 < n := by omega
        have h24n_lt : 24 * n < 2 ^ 64 := by omega
        have h24n_toNat : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24n_lt]
        have h24n_ne0 : (BitVec.ofNat 64 (24 * n) == 0#64) = false := by
          refine beq_eq_false_iff_ne.mpr fun h0 => ?_
          have := congrArg BitVec.toNat h0
          rw [h24n_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
        have hn_ne0 : (BitVec.ofNat 64 n == 0#64) = false := by
          refine beq_eq_false_iff_ne.mpr fun h0 => ?_
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
        have h6false : (envGet env6 0).asBool = false := by rw [h6cond, h24n_ne0]
        have h6args : envGetList env6 [5, 4, 3, 2] =
            [.int .w64 (BitVec.ofNat 64 (24 * n)), .int .w64 sretPtr,
             .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n)] := by
          subst hEnv6
          simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
            envGetList, envGet, List.reverse, List.reverseAux, List.getD]
        simp only [h6false, Bool.false_eq_true, ↓reduceIte, h6args]
        dsimp only [argsOsStateValid] at hstate_valid
        rw [hargs_cases] at hstate_valid
        have hpos_cons : 0 < (arg0 :: rest).length := by simp
        simp only [hpos_cons, ↓reduceIte] at hstate_valid
        obtain ⟨hbuf_valid, helems_valid⟩ := hstate_valid
        -- Block 7: call shim, call rust_alloc(24 * n, 8), check bufPtr != 0 → Block 8
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7a hEnv7a => ?_
        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
        refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 0 0) [] _ env7a _ shimV4 _
          (Or.inl ⟨rfl, rfl, rfl⟩) fun shimRets => ?_
        rcases shimRets with _ | _
        · dsimp only [shimV4]
          refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
          refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7b hEnv7b => ?_
          have hallocArgs : envGetList env7b [2, 0] =
              [.int .w64 (BitVec.ofNat 64 (24 * n)), .int .w64 8#64] := by
            subst hEnv7b; subst hEnv7a
            simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
              envGetList, envGet, List.reverse, List.reverseAux, List.nil_append,
              List.getD, BitVec.zero_or]
          refine Entails.trans (Q := (allocV4 st).pre (envGetList env7b [2, 0]) ∗
              (ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
                ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
                ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 24 ∗
                ArgvCstrsOwn argvPtr dqArr (arg0 :: rest)))
            (by
              rw [hallocArgs]; dsimp only [allocV4]
              refine Entails.trans (by sep_perm : _ ⊢ pool st ∗
                (ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
                  ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
                  ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 24 ∗
                  ArgvCstrsOwn argvPtr dqArr (arg0 :: rest))) ?_
              refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
              rw [h24n_toNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
              simpa [n, hargs_cases] using hbuf_valid) ?_
          refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 2 1) [2, 0] _ env7b _
            (allocV4 st) _ (Or.inr (Or.inl ⟨rfl, rfl, st, rfl⟩)) fun allocRets => ?_
          rw [hallocArgs]
          rcases allocRets with _ | ⟨ar0, _ | _⟩
          · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
          · cases ar0 with
            | int arw bufPtr => cases arw with
              | w64 =>
                dsimp only [allocV4]
                rw [h24n_toNat]
                refine Entails.trans (by sep_perm : _ ⊢
                  ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                    bufPtr.toNat + 24 * n ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 24 * n ≤ 2 ^ 64⌝ ∗
                  (ptsToUninit (ab 0) 24 ∗
                    ptsToUninit bufPtr (24 * n) ∗ block bufPtr (24 * n) ∗
                    pool (stepAlloc (24 * n) st) ∗
                    ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
                    ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
                    ptsToUninit sretPtr 32 ∗ ArgvCstrsOwn argvPtr dqArr (arg0 :: rest))) ?_
                refine pure_sepConj_elim_left fun ⟨hbuf_nz, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env7c hEnv7c => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have h7cond : (envGet env7c 0).asBool = false := by
                  subst hEnv7c
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                    argAt, Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                    List.cons_append, List.nil_append, List.getD, BitVec.zero_or,
                    beq_eq_false_iff_ne.mpr hbuf_nz]
                have h7args : envGetList env7c [2, 15, 4, 14, 13] =
                    [.int .w64 (BitVec.ofNat 64 n), .int .w64 sretPtr, .int .w64 bufPtr,
                     .int .w64 argvPtr, .int .w64 (BitVec.ofNat 64 n)] := by
                  subst hEnv7c; subst hEnv7b; subst hEnv7a
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                    argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                    List.cons_append, List.nil_append, List.getD, BitVec.zero_or]
                simp only [h7cond, Bool.false_eq_true, ↓reduceIte, h7args]
                -- Block 8: store [n, bufPtr, 0] into ab 0 + {0, 8, 16}, check n == 0 (false) → Block 9
                rw [ptsToUninit_split_24_3x8 (ab 0)]
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env8a hEnv8a => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 8 ∗ _) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ env8a _ _ (ab 0)
                  (by subst hEnv8a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                    List.reverse, List.reverseAux, List.getD, Val.as64,
                    ]) ?_
                have hsv8a : Val.encodeLE .w64 (envGet env8a 5) = leBytes64 (BitVec.ofNat 64 n) := by
                  subst hEnv8a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                    List.reverse, List.reverseAux, List.getD, Val.encodeLE]
                rw [hsv8a]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env8b hEnv8b => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 8#64) 8 ∗ _) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ env8b _ _ (ab 0 + 8#64)
                  (by subst hEnv8b; subst hEnv8a; simp [evalPureOps_step, evalPureOps_nil,
                    evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.as64]) ?_
                have hsv8b : Val.encodeLE .w64 (envGet env8b 5) = leBytes64 bufPtr := by
                  subst hEnv8b; subst hEnv8a; simp [evalPureOps_step, evalPureOps_nil,
                    evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.encodeLE]
                rw [hsv8b]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env8c hEnv8c => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 16#64) 8 ∗ _) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 1 0 _ env8c _ _ (ab 0 + 16#64)
                  (by subst hEnv8c; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                    List.getD, Val.as64]) ?_
                have hsv8c : Val.encodeLE .w64 (envGet env8c 0) = leBytes64 0#64 := by
                  subst hEnv8c; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
                    List.getD, Val.encodeLE]
                rw [hsv8c]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env8d hEnv8d => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have h8cond : (envGet env8d 0).asBool = false := by
                  subst hEnv8d; subst hEnv8c; subst hEnv8b; subst hEnv8a
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                    argAt, Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux,
                    List.getD, hn_ne0]
                have h8args : envGetList env8d [10, 9, 8, 7] =
                    [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argvPtr,
                     .int .w64 (BitVec.ofNat 64 n)] := by
                  subst hEnv8d; subst hEnv8c; subst hEnv8b; subst hEnv8a
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
                    argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
                simp only [h8cond, Bool.false_eq_true, ↓reduceIte, h8args]
                -- Block 9: br 11 [sretPtr, bufPtr, argvPtr, n, 0, 0]
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env9 hEnv9 => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hbr11 : envGetList env9 [5, 4, 3, 2, 0, 1] =
                    [.int .w64 sretPtr, .int .w64 bufPtr, .int .w64 argvPtr,
                     .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 0),
                     .int .w64 (BitVec.ofNat 64 (24 * 0))] := by
                  subst hEnv9
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGetList, envGet,
                    List.reverse, List.reverseAux, List.getD]
                rw [hbr11]
                -- Invoke inductive V4 loop helper from Block 11 → Block 20
                let R_loop : SepProp :=
                  block bufPtr (24 * n) ∗
                  ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) ∗
                  ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) ∗
                  ptsToUninit sretPtr 32
                have hpt0 : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                    ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
                have hpt8 : ptsTo (ab 0 + 8#64) .full (leBytes64 bufPtr) =
                    ptsToU64 (ab 0 + 8#64) .full bufPtr := rfl
                have hpt16 : ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) =
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 0) := rfl
                rw [hpt0, hpt8, hpt16]
                refine Entails.trans ?_ (argsOsV4_loop_wp pool block stepAlloc validAlloc
                  shimV4 allocV4 strlenV4 memcpyV4
                  (Or.inl ⟨rfl, rfl, rfl⟩) rfl
                  (fun s => Or.inr (Or.inl ⟨rfl, rfl, s, rfl⟩)) (fun _ => rfl)
                  (fun ptr s pad => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, s, pad, rfl⟩))) (fun _ _ _ => rfl)
                  (fun srcBs => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, srcBs, rfl⟩))) (fun _ => rfl)
                  sretPtr bufPtr argvPtr dqArr n hn_lt hbuf_nz hbuf_al hbuf_64 rest arg0 0
                  (stepAlloc (24 * n) st) R_loop (by omega) (by rw [← hargs_cases]; exact hmax)
                  (by simpa [n, hargs_cases] using helems_valid) ?_)
                · dsimp only [R_loop]
                  rw [show argvPtr + BitVec.ofNat 64 (8 * 0) = argvPtr from by simp,
                    show bufPtr + BitVec.ofNat 64 (24 * 0) = bufPtr from by simp, ← hn_eq]
                  sep_perm
                -- Block 20 → Block 21 → Block 5
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 20 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env20 hEnv20 => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hbr21 : envGetList env20 [3, 0] =
                    [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 n)] := by
                  subst hEnv20
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                    Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                    BitVec.zero_or]
                rw [hbr21]
                -- Block 21: load cap (n) from ab 0, load bufPtr from ab 0 + 8, br 5 [n, sretPtr, bufPtr, n]
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env21a hEnv21a => ?_
                refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env21a _ _ (ab 0) .full
                  (leBytes64 (BitVec.ofNat 64 n))
                  (by subst hEnv21a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
                    envGet, List.reverse, List.reverseAux, List.getD, Val.as64,
                    ])
                  (by simp [leBytes64]) ?_
                have hdecCap : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 n)) =
                    .int .w64 (BitVec.ofNat 64 n) := by simp [Val.decodeLE]
                rw [hdecCap]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env21b hEnv21b => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ _) ?_
                refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env21b _ _ (ab 0 + 8#64) .full
                  (leBytes64 bufPtr)
                  (by subst hEnv21b; subst hEnv21a; simp [evalPureOps_step, evalPureOps_nil,
                    evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.as64])
                  (by simp [leBytes64]) ?_
                have hdecBuf : Val.decodeLE .w64 (leBytes64 bufPtr) = .int .w64 bufPtr := by
                  simp [Val.decodeLE]
                rw [hdecBuf]
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hbr5 : envGetList (.int .w64 bufPtr :: env21b) [3, 6, 0, 5] =
                    [.int .w64 (BitVec.ofNat 64 n), .int .w64 sretPtr,
                     .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 n)] := by
                  subst hEnv21b; subst hEnv21a
                  simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt,
                    Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
                rw [hbr5]
                refine Entails.trans (by dsimp only [R_loop]; sep_perm : _ ⊢ ptsToUninit sretPtr 32 ∗ _) ?_
                refine argsOsV4_block5_wp (BitVec.ofNat 64 n) sretPtr bufPtr (BitVec.ofNat 64 n) _ ?_
                have hrecl := reclaim_alloca24_3x8 (ab 0) (BitVec.ofNat 64 n) bufPtr (BitVec.ofNat 64 n)
                have hpt0' : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 n)) =
                    ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) := rfl
                have hpt8' : ptsTo (ab 0 + 8#64) .full (leBytes64 bufPtr) =
                    ptsToU64 (ab 0 + 8#64) .full bufPtr := rfl
                have hpt24 : ptsTo (unixGlobalsAddr pl + 24#64) dqArgc (leBytes64 (BitVec.ofNat 64 n)) =
                    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) := rfl
                have hpt32 : ptsTo (unixGlobalsAddr pl + 32#64) dqArgv (leBytes64 argvPtr) =
                    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr := rfl
                rw [hpt0', hpt8', hpt24, hpt32, argsOs_mul24_bv hn_lt,
                  show argvPtr + BitVec.ofNat 64 (8 * 0) = argvPtr from by simp,
                  show bufPtr + BitVec.ofNat 64 (24 * 0) = bufPtr from by simp]
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
                    ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n)) ∗
                  ((ptsToU64 sretPtr .full bufPtr ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
                    ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗
                    OsStringArrayOwn block bufPtr (arg0 :: rest) ∗ block bufPtr (24 * n)) ∗
                  (ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
                    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
                    ArgvCstrsOwn argvPtr dqArr (arg0 :: rest) ∗
                    pool (argsOsStepElems stepAlloc (arg0 :: rest) (stepAlloc (24 * n) st))))) ?_
                refine Entails.trans (sepConj_mono_left _ hrecl) ?_
                refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                have halloca_eq : allocaResAux 0 EnvV4.argsOs_l2.allocas ab =
                    (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) := rfl
                rw [halloca_eq]
                dsimp only [postV4, argsOsStepState]
                rw [hargs_cases]
                simp only [show (arg0 :: rest).length = n from by simp [n, hargs_cases], hn_pos, ↓reduceIte]
                have hbuf_pos : 0 < bufPtr.toNat :=
                  Nat.pos_of_ne_zero fun hz => hbuf_nz (BitVec.eq_of_toNat_eq hz)
                have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
                have hbuf_lt63 : bufPtr.toNat < 2 ^ 63 := by omega
                have hown_intro :
                    (ptsToU64 sretPtr .full bufPtr ∗
                      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
                      ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗
                      OsStringArrayOwn block bufPtr (arg0 :: rest) ∗
                      block bufPtr (24 * n)) ⊢
                    ArgsOsOwn block sretPtr (arg0 :: rest) := by
                  unfold ArgsOsOwn
                  simp only [show (arg0 :: rest).length = n from by simp [n, hargs_cases], hn_pos, ↓reduceIte]
                  refine pure_sepConj_intro_left ⟨hsret_nz, hsret_al, hsret_bnd⟩ ?_
                  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
                  exact pure_sepConj_intro_left
                    ⟨hbuf_nz, hbuf_pos, hbuf_lt63, hbuf_al, hbuf_va, hbuf_64⟩ Entails.rfl
                exact sepConj_mono
                  (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
                  (sepConj_mono_left _ hown_intro)
              | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
            | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
          · dsimp only [allocV4]; simp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        · dsimp only [shimV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · intro pc'
    dsimp only [argsOsStateSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-- Symbol-addressed companion to `args_os_state_atom_ok`. -/
theorem args_os_state_sym_ok {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State)
    (hsym : pl.symAddr stdEnvArgsOsSym = pl.atomAddr stdEnvArgsOsAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr stdEnvArgsOsSym) ctx
      (argsOsStateSpec pl pool block stepAlloc validAlloc allocStackNeed
        argvPtr dqArgc dqArgv dqArr args st) := by
  rw [hsym]
  exact args_os_state_atom_ok pool block stepAlloc validAlloc allocStackNeed
    argvPtr dqArgc dqArgv dqArr args st hcode hven hshim_ok halloc_ok hstrlen hmemcpy

/-! ## 4. Standard `Mallocng`-Budgeted Verification (`@[fn_spec] args_os_sym_ok`) -/

/-- Atom-level verification of `rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom` against `argsOsSpec`
    over `rdlAllocSpec` on `___rust_alloc`. -/
theorem args_os_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ p s : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block p s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.atomAddr stdEnvArgsOsAtom.id) ctx
      (argsOsSpec pl heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) := by
  have hstate := args_os_state_atom_ok
    (fun ps : Nat × Nat => heap ps.1 ps.2) block argsOsHeapStep argsOsHeapValid allocStackNeed
    argvPtr dqArgc dqArgv dqArr args (physAvail, slotsAvail)
    hcode hven hshim_ok
    (fun ps => by rw [rustAllocStateSpec_heap_eq]; exact halloc_ok ps.1 ps.2)
    hstrlen hmemcpy
  refine AbiCallOk.conseq
    (spec := argsOsStateSpec pl (fun ps : Nat × Nat => heap ps.1 ps.2) block
      argsOsHeapStep argsOsHeapValid allocStackNeed argvPtr dqArgc dqArgv dqArr
      args (physAvail, slotsAvail))
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hstate
  · dsimp only [argsOsSpec, argsOsStateSpec]
    refine pure_sepConj_elim_left
      fun ⟨h1, h2, h3, h4, h5, h6, hbuf_max, h7, h8, hphys, hslots⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, argsOsStateValid_heap hbuf_max h8 hphys hslots⟩
      Entails.rfl
  · dsimp only [argsOsSpec, argsOsStateSpec]
    rw [argsOsStepState_heap]
    exact Entails.rfl

/-- `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`. -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"]
theorem args_os_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std3env7args_os" =
      pl.atomAddr rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ p s : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block p s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std3env7args_os") ctx
      (argsOsSpec pl heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) := by
  rw [hsym]
  exact args_os_atom_ok heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
    args physAvail slotsAvail hcode hven hshim_ok halloc_ok hstrlen hmemcpy

/-- Turnkey composition of `args_os_sym_ok` with `m : MallocngIface onExit pl` and crate-local
    `___rust_alloc` / `___rust_no_alloc_shim_is_unstable_v2` shim atoms. -/
theorem args_os_mallocng_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocShimAtom noAllocShimAtom : CodeAtom}
    (m : MallocngIface onExit pl)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr stdEnvArgsOsSym = pl.atomAddr stdEnvArgsOsAtom.id)
    (hsym_alloc_shim : pl.symAddr rustAllocSym = pl.atomAddr allocShimAtom.id)
    (hsym_no_alloc_shim : pl.symAddr rustNoAllocShimSym = pl.atomAddr noAllocShimAtom.id)
    (hsym_rdl : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (halloc_shim : ctx ⊢ CodeAtomLoaded allocShimAtom pl)
    (hno_alloc_shim : ctx ⊢ CodeAtomLoaded noAllocShimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel_alloc : relocSiteAt allocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlAllocSym false, addend := 0 } := by decide)
    (hw0_alloc : (word32OfBytesLE allocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign_alloc : Nat.max allocShimAtom.align 4 % 4 = 0 := by decide)
    (hbnd_no_alloc : 4 ≤ noAllocShimAtom.bytes.length := by decide)
    (hnone_no_alloc : relocSiteAt noAllocShimAtom.relocs 0 = none := by decide)
    (halign_no_alloc : Nat.max noAllocShimAtom.align 4 % 4 = 0 := by decide)
    (hw0_no_alloc : word32OfBytesLE noAllocShimAtom.bytes 0 = 0xd65f03c0#32 := by decide)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hven_alloc_shim : pl.veneerAt allocShimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr stdEnvArgsOsSym) ctx
      (argsOsSpec pl m.Heap m.Block m.mallocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) :=
  args_os_sym_ok m.Heap m.Block m.mallocStackNeed argvPtr dqArgc dqArgv dqArr
    args physAvail slotsAvail hsym hcode hven
    (rust_no_alloc_shim_sym_ok hsym_no_alloc_shim hno_alloc_shim
      hbnd_no_alloc hnone_no_alloc halign_no_alloc hw0_no_alloc)
    (fun p s => rust_alloc_shim_ok m p s hsym_alloc_shim hsym_rdl
      halloc_shim hrdl hm hrel_alloc hw0_alloc halign_alloc hven_alloc_shim hven_rdl)
    hstrlen hmemcpy

end VerifiedLibraries.RustStd
end
