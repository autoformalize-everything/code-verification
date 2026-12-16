/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.RustMain
public import CaseStudies.Hashbrown.Proofs.MapSpecs
public import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
public import CaseStudies.Hashbrown.Generated.V4.CliRustMainV4
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
public meta import Lean

/-!
# Shared ProofLib V4 `Shallow` Environment & Call Bridges for `hashbrown_cli::main`

Defines the `wp_l2_enter` / `wp_l2_steps` tactic for `raiseFn`-defined `cliRustMain_l2`,
the `Arm64EnvCtx` (`rustMainEnvCtx`) and `cliRustMain_lowerSoundWith` bridge (`rustMainLower`),
stack-alloca geometry (`RustMainAllocaInvsV4`), the 1-origin `WorldState SepProp` stdin buffer
model (`stdinBufMem`, `wpOps_load_bufByte`, `parseCommandSummary` / `wpOps_call_parseCommand_world`),
compact `AbiCallOk` → V4 call bridges, and exact block argument tuples for
`CaseStudies.Hashbrown.Generated.V4.CliRustMainV4.cliRustMain_l2`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow CaseStudies.Hashbrown.Generated.V4.CliRustMainV4

/-! ## 1. `raiseFn`-Safe L2 Block Entry (`wp_l2_enter` / `wp_l2_steps`) -/

open Lean Meta Elab Tactic in
public meta partial def rmWhnfList (e : Expr) (f : Expr → MetaM Expr := pure) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  if e'.isAppOfArity ``List.cons 3 then
    let args := e'.getAppArgs
    return mkApp3 e'.getAppFn args[0]! (← f args[1]!) (← rmWhnfList args[2]! f)
  else
    return e'

open Lean Meta Elab Tactic in
public meta def rmWhnfCorePureOp (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.CorePureOp.const then
    if args.size == 2 then
      return mkApp2 fn (← withTransparency .default <| whnf args[0]!) args[1]!
    return e'
  else
    let args' ← args.mapM fun a => withTransparency .default <| whnf a
    return mkAppN fn args'

open Lean Meta Elab Tactic in
public meta def rmWhnfOp (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.Op.pure && args.size == 2 then
    return mkApp2 fn (← rmWhnfCorePureOp args[0]!) (← rmWhnfList args[1]! (withTransparency .default <| whnf ·))
  else if fn.isConstOf ``ProofLib.V4.Op.call && args.size == 3 then
    return mkApp3 fn (← withTransparency .default <| whnf args[0]!)
      (← withTransparency .default <| whnf args[1]!)
      (← rmWhnfList args[2]! (withTransparency .default <| whnf ·))
  else
    let args' ← args.mapM fun a => withTransparency .default <| whnf a
    return mkAppN fn args'

open Lean Meta Elab Tactic in
public meta def rmWhnfTerm (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.Term.condBr && args.size == 5 then
    return mkAppN fn #[← withTransparency .default <| whnf args[0]!,
      ← withTransparency .default <| whnf args[1]!,
      ← rmWhnfList args[2]! (withTransparency .default <| whnf ·),
      ← withTransparency .default <| whnf args[3]!,
      ← rmWhnfList args[4]! (withTransparency .default <| whnf ·)]
  else if fn.isConstOf ``ProofLib.V4.Term.br && args.size == 2 then
    return mkApp2 fn (← withTransparency .default <| whnf args[0]!)
      (← rmWhnfList args[1]! (withTransparency .default <| whnf ·))
  else if fn.isConstOf ``ProofLib.V4.Term.ret && args.size == 1 then
    return mkApp fn (← rmWhnfList args[0]! (withTransparency .default <| whnf ·))
  else
    return e'

open Lean Meta Elab Tactic in
/-- Enter a `wpBlockTerm` on `cliRustMain_l2` by reducing the looked-up `V4Block`'s `ops` spine
    and `term` constructor (preserving `BitVec` literals), without unfolding `BitVec` constants. -/
public meta def wpL2EnterCore : TacticM Unit := do
  let g ← getMainGoal
  let ok ← g.withContext do
    let tgt ← whnfR (← g.getType)
    let (lhs, rhs0) ←
      if tgt.isAppOfArity ``AtomSep.Entails 2 then pure (tgt.getAppArgs[0]!, tgt.getAppArgs[1]!)
      else if tgt.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then pure (tgt.getAppArgs[2]!, tgt.getAppArgs[3]!)
      else return false
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    if !rhs.isAppOfArity ``ProofLib.V4.wpBlockTerm 12 then return false
    let args := rhs.getAppArgs
    let fnExpr := args[5]!
    let blkIdExpr := args[10]!
    let blocksExpr := mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fnExpr
    let lookupExpr ← mkAppM ``GetElem?.getElem? #[blocksExpr, blkIdExpr]
    let lookupWhnf ← withTransparency .default <| whnf lookupExpr
    if !lookupWhnf.isAppOfArity ``Option.some 2 then return false
    let blkWhnf ← withTransparency .default <| whnf lookupWhnf.getAppArgs[1]!
    if !blkWhnf.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then return false
    let bArgs := blkWhnf.getAppArgs
    let opsRed ← rmWhnfList bArgs[1]! rmWhnfOp
    let termRed ← rmWhnfTerm bArgs[2]!
    let blkRed := mkApp3 blkWhnf.getAppFn bArgs[0]! opsRed termRed
    let someRed ← mkAppM ``Option.some #[blkRed]
    let eqTy ← mkEq lookupExpr someRed
    let hBlk ← mkExpectedTypeHint (← mkEqRefl someRed) eqTy
    let pf ← mkAppOptM ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      #[some args[0]!, some args[1]!, some args[3]!, some args[4]!, some fnExpr,
        some args[6]!, some args[7]!, some args[8]!, some args[9]!, some blkIdExpr,
        some blkRed, some args[11]!, some lhs, some hBlk]
    let newGoals ← g.apply pf
    replaceMainGoal newGoals
    return true
  if !ok then throwError "wp_l2_enter: expected `P ⊢ wpBlockTerm ...`"
  evalTactic (← `(tactic| dsimp only [List.reverse, List.reverseAux]))

scoped elab "rm_l2_enter" : tactic => wpL2EnterCore
scoped macro "rm_l2_steps" : tactic => `(tactic| (rm_l2_enter; wp_erased_steps))

public section

abbrev rmAtomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

/-! ## 2. Callee Stack Table, `Arm64EnvCtx`, & `cliRustMain_lowerSoundWith` Bridge -/

@[expose] def rustMainCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : SymId → Nat
  | 0  => 192 + ta.allocStackNeed
  | 1  => 336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed
  | 2  => 0
  | 3  => rs.deallocStackNeed
  | 4  => 0
  | 8  => 0
  | 9  => 256
  | 10 => 0
  | 11 => 48 + stdioPrintCliStackNeed rs
  | 12 => 256
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 48 + stdioPrintCliStackNeed rs
  | 17 => 256 + Nat.max m.mallocStackNeed m.freeStackNeed
  | 18 => 64
  | 19 => 64 + m.freeStackNeed
  | 20 => 128 + m.mallocStackNeed
  | 21 => 48 + stdioPrintCliStackNeed rs
  | _  => 0

@[expose] def rustMainEnvCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (calleeStack : SymId → Nat) : Arm64EnvCtx where
  symAddr
    | 5  => pl.resolveTarget (.sym "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" false) 0
    | 6  => pl.resolveTarget (.atom lanon_d36d2eed9b662d3db7870aca30fd1475_11AtomId 0) 0
    | 7  => pl.resolveTarget (.atom lanon_d36d2eed9b662d3db7870aca30fd1475_12AtomId 0) 0
    | 22 => pl.resolveTarget (.atom lanon_d36d2eed9b662d3db7870aca30fd1475_13AtomId 0) 0
    | _  => 0#64
  calls sym cc spec :=
    match sym, cc with
    | 0, 1 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 0 1 (calleeStack 0) .sysv) spec)
    | 1, 2 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 (calleeStack 1) .sysv) spec)
    | 3, 4 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 3 0 (calleeStack 3) .sysv) spec)
    | 4, 5 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_new" false) 0)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 0 (calleeStack 4) .sysv) spec)
    | 8, 2 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_remove" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 (calleeStack 8) .sysv) spec)
    | 9, 6 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.atom rNvCsgSBH4q8JdHO_13hashbrown_cli13parse_commandAtomId 0) 0)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 (calleeStack 9) .sysv) spec)
    | 10, 7 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_is_empty" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 (calleeStack 10) .sysv) spec)
    | 11, 3 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.atom rNvCsgSBH4q8JdHO_13hashbrown_cli10print_boolAtomId 0) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 (calleeStack 11) .sysv) spec)
    | 12, 8 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 3 1 (calleeStack 12) .sysv) spec)
    | 13, 2 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_get" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 (calleeStack 13) .sysv) spec)
    | 14, 9 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_contains_key" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 (calleeStack 14) .sysv) spec)
    | 15, 7 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_len" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 (calleeStack 15) .sysv) spec)
    | 16, 3 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.atom rNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64AtomId 0) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 (calleeStack 16) .sysv) spec)
    | 17, 10 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_insert" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 3 2 (calleeStack 17) .sysv) spec)
    | 18, 3 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_clear" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 (calleeStack 18) .sysv) spec)
    | 19, 3 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_drop" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 (calleeStack 19) .sysv) spec)
    | 20, 11 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "hashbrown_with_capacity" false) 0)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 1 (calleeStack 20) .sysv) spec)
    | 21, 12 => ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6__print" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 2 0 (calleeStack 21) .sysv) spec)
    | _, _ => False
  callsInd := fun _ _ _ => False
  callConvs := cliRustMain_ccTable

theorem rustMainEnvCtx_symAddr_5 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (cs : SymId → Nat) (hpl : RustMainPlacement pl) :
    arm64V4Arch.symAddr (rustMainEnvCtx onExit pl ctx cs) 5 = pl.atomAddr stderrInstanceDataAtom.id := by
  change pl.symAddr "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" + 0#64 = _
  rw [BitVec.add_zero, hpl.sym_stderr_instance]

theorem rustMainEnvCtx_symAddr_6 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (cs : SymId → Nat) :
    arm64V4Arch.symAddr (rustMainEnvCtx onExit pl ctx cs) 6 = pl.atomAddr invalidCmdMsgAtom.id := by
  simp [arm64V4Arch, rustMainEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, invalidCmdMsgAtom]; rfl

theorem rustMainEnvCtx_symAddr_7 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (cs : SymId → Nat) :
    arm64V4Arch.symAddr (rustMainEnvCtx onExit pl ctx cs) 7 = pl.atomAddr noneLitAtom.id := by
  simp [arm64V4Arch, rustMainEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, noneLitAtom]; rfl

theorem rustMainEnvCtx_symAddr_22 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (cs : SymId → Nat) :
    arm64V4Arch.symAddr (rustMainEnvCtx onExit pl ctx cs) 22 = pl.atomAddr lineTooLongMsgAtom.id := by
  simp [arm64V4Arch, rustMainEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, lineTooLongMsgAtom]; rfl

theorem rustMainLower {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (hCode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded rustMainAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rustMainAtom.id) ctx
      (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cliRustMain_cc
      (224 + rustMainCallStackMax m ta rs) .sysv
      (FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks) cliRustMain_l2 := by
  refine cliRustMain_lowerSoundWith onExit pl ctx
    (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs))
    (rustMainCallStackMax m ta rs) (fun d => rustMainCalleeStack m ta rs d.sym)
    hCode hVen ?_ ?_ ?_
  · intro d hd
    simp only [cliRustMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_callMax_stdinFirst m ta rs
    · exact le_callMax_stdinRead m ta rs
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_dealloc m ta rs
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_256 m ta rs (Nat.le_refl _)
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_print m ta rs (Nat.le_refl _)
    · exact le_callMax_256 m ta rs (Nat.le_refl _)
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_256 m ta rs (Nat.zero_le _)
    · exact le_callMax_print m ta rs (Nat.le_refl _)
    · exact le_callMax_ops m ta rs (Nat.le_refl _)
    · exact le_callMax_256 m ta rs (by change 64 ≤ 256; decide)
    · exact le_callMax_ops m ta rs (Nat.add_le_add (by decide) (Nat.le_max_right _ _))
    · exact le_callMax_ops m ta rs (Nat.add_le_add (by decide) (Nat.le_max_left _ _))
    · exact le_callMax_print m ta rs (Nat.le_refl _)
  · intro d calleeCc sig spec hd hcc hsig hcall
    simp only [cliRustMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · have hcc' : some _ = some calleeCc := hcc
      cases hcc'
      have hsig' : some _ = some sig := hsig
      cases hsig'
      first | exact False.elim hcall | exact ⟨rfl, hcall⟩
  · intro d hd
    simp only [cliRustMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rfl

/-! ## 3. Alloca Geometry & Address Arithmetic -/

/-- Base address of the 120-byte `Vec`/`Map`/`CliCmd`/temp region (`ab 0 + 8#64`). -/
@[expose] def rmBase (ab : AllocaId → BitVec 64) : BitVec 64 := ab 0 + 8#64

/-- Alloca alignment, non-null, bound, and `ab 1` offset invariants derived once from
    `FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks ab` and
    `(ab 0).toNat + 128 ≤ 2 ^ 64`. -/
structure RustMainAllocaInvsV4 (ab : AllocaId → BitVec 64) : Prop where
  vec_al8 : (rmBase ab).toNat % 8 = 0
  vec_bnd : (rmBase ab).toNat + 24 ≤ 2 ^ 64
  map_ne  : rmBase ab + 24#64 ≠ 0#64
  map_al8 : (rmBase ab + 24#64).toNat % 8 = 0
  map_bnd : (rmBase ab + 24#64).toNat + 32 ≤ 2 ^ 64
  cmd_al8 : (rmBase ab + 64#64).toNat % 8 = 0
  cmd_bnd : (rmBase ab + 64#64).toNat + 24 ≤ 2 ^ 64
  tmp_ne  : rmBase ab + 88#64 ≠ 0#64
  tmp_al8 : (rmBase ab + 88#64).toNat % 8 = 0
  tmp_bnd : (rmBase ab + 88#64).toNat + 32 ≤ 2 ^ 64
  err_al8 : (ab 1).toNat % 8 = 0
  ab1_eq  : (ab 0 + 128#64) + 0x18#64 = ab 1

theorem rustMainAllocaInvsV4_of_layout {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) :
    RustMainAllocaInvsV4 ab := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have h0_eq : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-224) := rfl
  have h1_eq : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1 =
      sp0 + BitVec.ofInt 64 (-72) := rfl
  have h0_al8 : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat % 8 = 0 := by
    have hc : (BitVec.ofInt 64 (-224)).toNat = 2 ^ 64 - 224 := by decide
    rw [h0_eq, BitVec.toNat_add, hc]; omega
  have h1_al8 : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1).toNat % 8 = 0 := by
    have hc : (BitVec.ofInt 64 (-72)).toNat = 2 ^ 64 - 72 := by decide
    rw [h1_eq, BitVec.toNat_add, hc]; omega
  have hab1 : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 128#64) + 0x18#64 =
      frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1 := by
    rw [h0_eq, h1_eq, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hadd : ∀ k : Nat, k < 128 →
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + BitVec.ofNat 64 k).toNat =
        (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + k := by
    intro k hk; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h8 : (rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks)).toNat =
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + 8 := by
    exact hadd 8 (by decide)
  have h32 : (rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 24#64).toNat =
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + 32 := by
    have heq : rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 24#64 =
        frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + BitVec.ofNat 64 32 := by
      simp only [rmBase, BitVec.add_assoc]; rfl
    rw [heq]; exact hadd 32 (by decide)
  have h72 : (rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 64#64).toNat =
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + 72 := by
    have heq : rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 64#64 =
        frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + BitVec.ofNat 64 72 := by
      simp only [rmBase, BitVec.add_assoc]; rfl
    rw [heq]; exact hadd 72 (by decide)
  have h96 : (rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 88#64).toNat =
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + 96 := by
    have heq : rmBase (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks) + 88#64 =
        frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + BitVec.ofNat 64 96 := by
      simp only [rmBase, BitVec.add_assoc]; rfl
    rw [heq]; exact hadd 96 (by decide)
  exact
    { vec_al8 := by rw [h8]; omega
      vec_bnd := by rw [h8]; omega
      map_ne  := fun h => by have ht := congrArg BitVec.toNat h; rw [h32] at ht; simp at ht
      map_al8 := by rw [h32]; omega
      map_bnd := by rw [h32]; omega
      cmd_al8 := by rw [h72]; omega
      cmd_bnd := by rw [h72]; omega
      tmp_ne  := fun h => by have ht := congrArg BitVec.toNat h; rw [h96] at ht; simp at ht
      tmp_al8 := by rw [h96]; omega
      tmp_bnd := by rw [h96]; omega
      err_al8 := h1_al8
      ab1_eq  := hab1 }

theorem ab0_add_8 (ab : AllocaId → BitVec 64) : ab 0 + BitVec.ofInt 64 8 = rmBase ab := rfl
theorem ab0_add_16 (ab : AllocaId → BitVec 64) : ab 0 + 16#64 = rmBase ab + 8#64 := by
  simp only [rmBase, BitVec.add_assoc]; rfl
theorem ab0_add_24 (ab : AllocaId → BitVec 64) : ab 0 + 24#64 = rmBase ab + 16#64 := by
  simp only [rmBase, BitVec.add_assoc]; rfl
theorem ab0_add_32 (ab : AllocaId → BitVec 64) : ab 0 + 32#64 = rmBase ab + 24#64 := by
  simp only [rmBase, BitVec.add_assoc]; rfl
theorem ab0_add_128 (ab : AllocaId → BitVec 64) : ab 0 + BitVec.ofInt 64 128 = ab 0 + 128#64 := rfl
theorem ab0_128_sub_38 (ab : AllocaId → BitVec 64) : (ab 0 + 128#64) - 56#64 = rmBase ab + 64#64 := by
  simp only [rmBase]; bv_omega
theorem ab0_128_neg38 (ab : AllocaId → BitVec 64) :
    (ab 0 + 128#64) + 18446744073709551560#64 = rmBase ab + 64#64 := by
  simp only [rmBase]; bv_omega
theorem ab0_128_neg30 (ab : AllocaId → BitVec 64) :
    (ab 0 + 128#64) + 18446744073709551568#64 = rmBase ab + 72#64 := by
  simp only [rmBase]; bv_omega
theorem ab0_128_sub_20 (ab : AllocaId → BitVec 64) : (ab 0 + 128#64) - 32#64 = rmBase ab + 88#64 := by
  simp only [rmBase]; bv_omega
theorem ab0_128_neg20 (ab : AllocaId → BitVec 64) :
    (ab 0 + 128#64) + 18446744073709551584#64 = rmBase ab + 88#64 := by
  simp only [rmBase]; bv_omega
theorem ab0_128_add_24 (ab : AllocaId → BitVec 64) :
    (ab 0 + 128#64) + 24#64 = (ab 0 + 128#64) + 0x18#64 := rfl
theorem ab0_rmBase_add_8 (ab : AllocaId → BitVec 64) :
    rmBase ab + 8#64 = (ab 0 + BitVec.ofInt 64 8) + 8#64 := rfl

theorem ptsToUninit_split_8_120 (a : BitVec 64) :
    ptsToUninit a 128 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 120 := by
  rw [ptsToUninit_split a 8 120 (by decide)]; exact Entails.refl _

theorem ptsToUninit_merge_8_120 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 120) ⊢ ptsToUninit a 128 := by
  rw [ptsToUninit_split a 8 120 (by decide)]; exact Entails.refl _

theorem rm_ptsToU64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; exact bupd_reclaim_ptsTo_len (L := rmAtomIpm) p (leBytes64 v) 8 (by simp [leBytes64])

theorem bupd_sepConj_both {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
  rw [bupd_trans]; exact Entails.refl _

theorem bupd_uninit24_of_u64_uninit16 (p tag : BitVec 64) :
    (ptsToU64 p .full tag ∗ ptsToUninit (p + 8#64) 16) ⊢ |==> ptsToUninit p 24 := by
  rw [uninit24_of_8_16 p]
  exact Entails.trans (sepConj_mono_left _ (rm_ptsToU64_to_uninit p tag)) (bupd_frame_r _ _)

theorem bupd_uninit24_of_u64_u64_uninit8 (p tag k : BitVec 64) :
    (ptsToU64 p .full tag ∗ ptsToU64 (p + 8#64) .full k ∗ ptsToUninit (p + 16#64) 8) ⊢
      |==> ptsToUninit p 24 := by
  rw [uninit24_of_8_8_8 p]
  exact Entails.trans (bupd_sepConj_both (rm_ptsToU64_to_uninit p tag)
    (Entails.trans (sepConj_mono_left _ (rm_ptsToU64_to_uninit (p + 8#64) k)) (bupd_frame_r _ _)))
    (Entails.refl _)

theorem bupd_uninit24_of_u64_u64_u64 (p tag k v : BitVec 64) :
    (ptsToU64 p .full tag ∗ ptsToU64 (p + 8#64) .full k ∗ ptsToU64 (p + 16#64) .full v) ⊢
      |==> ptsToUninit p 24 := by
  rw [uninit24_of_8_8_8 p]
  exact bupd_sepConj_both (rm_ptsToU64_to_uninit p tag)
    (bupd_sepConj_both (rm_ptsToU64_to_uninit (p + 8#64) k) (rm_ptsToU64_to_uninit (p + 16#64) v))

/-! ## 4. Shallow `WorldState SepProp` Stdin Buffer & `parse_command` `CallSummary` -/

/-- Mutable `Origins` descriptor for the heap-allocated `Vec<u8>` stdin buffer `[ptr, ptr + len)`. -/
@[expose] def stdinBufOrigin (ptr : BitVec 64) (len : Nat) : Origin :=
  { ext := { base := ptr, len := len }, kind := .mut }

/-- 1-origin `MemState` holding the stdin buffer `origStdin` at `finalPtr` as Origin 0. -/
@[expose] def stdinBufMem (ptr : BitVec 64) (bs : List (BitVec 8)) : MemState :=
  mkMem1 (stdinBufOrigin ptr bs.length) bs

theorem stdinBufMem_wellSized (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (stdinBufMem ptr bs).WellSized :=
  wellSized_mkMem1 rfl

theorem interp_stdinBufMem_eq (ptr : BitVec 64) (bs : List (BitVec 8)) :
    interp (L := rmAtomIpm) (stdinBufMem ptr bs) = ptsTo ptr .full bs := by
  simp [stdinBufMem, interp_mkMem1_eq, stdinBufOrigin, Kind.dq]

/-- Step a `.load .w8` directly against Origin 0 of `w.mem = stdinBufMem base bs` via
    `wpOps_load_world`, preserving `w` and `F` untouched. -/
theorem wpOps_load_bufByte {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {u F : SepProp} {off : Nat}
    (hBnd : base.toNat + bs.length ≤ 2 ^ 64)
    (hOff : off < bs.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hCont : (interpWorld (L := rmAtomIpm) sepPropState ⟨stdinBufMem base bs, u⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (bs[off]'hOff) :: env) k) :
    (interpWorld (L := rmAtomIpm) sepPropState ⟨stdinBufMem base bs, u⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  let o := stdinBufOrigin base bs.length
  let s : Slice := { origin := 0, off := off, len := 1 }
  have hRes : Resolves (stdinBufMem base bs).origins (base + BitVec.ofNat 64 off) MemW.w8.bytes s :=
    ⟨rfl, o, rfl, hBnd, by simp only [s, o, stdinBufOrigin]; omega, by simp [s, o, stdinBufOrigin]⟩
  refine wpOps_load_world (stSpec := sepPropState) (w := ⟨stdinBufMem base bs, u⟩)
    (wMem := .w8) (s := s) (o := o) hAddr rfl hRes (stdinBufMem_wellSized base bs) ?_
  have hDec : Val.decodeLE .w8 ((stdinBufMem base bs).readSlice s) = .int .w8 (bs[off]'hOff) := by
    change Val.decodeLE .w8 ((bs.drop off).take 1) = _
    rw [List.drop_eq_getElem_cons hOff]
    rfl
  rw [hDec]
  exact hCont

/-- Shallow `CallSummary` for `parse_command(linePtr, lineLen, outPtr)` framing `w.mem` by `rfl`. -/
@[expose] def parseCommandSummary (outPtr : BitVec 64) : CallSummary RegWidth where
  params := [false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 linePtr, .int .w64 lineLen, .int .w64 x8], [es] =>
        linePtr = es.base ∧ lineLen.toNat = es.len ∧ x8 = outPtr
    | _, _ => False
  post := fun _ _ _ rets outs fresh =>
    rets = [] ∧ outs = [] ∧ fresh = []

/-- `V4CallSpec` pairing `V4CallSpec.ofShallowSummaryAt` for `parseCommandSummary` with the
    24-byte `sret` stack slot transition `(|==> ptsToUninit outPtr 24) ↦ CliCmdSlotOwn`. -/
@[expose] def parseCommandWorldSpec (ccId : CallConvId) (outPtr : BitVec 64)
    (st : MemState) (s : Slice) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    (V4CallSpec.ofShallowSummaryAt ccId (parseCommandSummary outPtr) st [s]).pre args ∗
    (|==> ptsToUninit outPtr 24)
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ interp (L := rmAtomIpm) st ∗
    CliCmdSlotOwn outPtr (Pure.parseCliCommand (st.readSlice s))

/-! ## 5. Shared Exit/Loop Resource Predicates & Exact Generated Block Arg Tuples -/

abbrev RustMainExitRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) : SepProp :=
  StdinInstanceReady pl m ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
  stdinStream [] ∗
  stderrStream (errInit ++ cliFinalErr origStdin) ∗
  (|==> m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)

/-- Return postcondition matching `abiCallOk_of_regionLiftTerm_noTpidrWith` directly. -/
abbrev rustMainRetPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (allocaRes cliRustMain_l2.allocas ab ∗
    ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliRustMain_cc rb' = rets⌝ -∗
      ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream (errInit ++ cliFinalErr origStdin) ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)

abbrev RustMainLoopRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ab : AllocaId → BitVec 64) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (L : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
    (outInit outAcc errInit errAcc : List (BitVec 8)) : SepProp :=
  U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
  ptsToUninit (rmBase ab + 56#64) 8 ∗
  (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
  (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
  (|==> ptsToUninit (ab 1) 8) ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  stderrStream (errInit ++ errAcc) ∗
  ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc

/-- Exact Block 11 args in `Generated.CliRustMainV4`: `[x29, x8=nextRemLen, x9=origPtr, x10=nextRemPtr, x11=done, x22=origBodyLen, x12=lineLen]`. -/
abbrev blk11ArgsV4 (ab : AllocaId → BitVec 64)
    (nextRemLen origPtr nextRemPtr done origBodyLen lineLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64), .int .w64 nextRemLen, .int .w64 origPtr,
   .int .w64 nextRemPtr, .int .w64 done, .int .w64 origBodyLen, .int .w64 lineLen]

/-- Exact Block 12 args in `Generated.CliRustMainV4`: `[x29, x8=remLen, x9=origPtr, x10=remPtr, x11=done, x22=origBodyLen]`. -/
abbrev blk12ArgsV4 (ab : AllocaId → BitVec 64)
    (remLen origPtr remPtr done origBodyLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64), .int .w64 remLen, .int .w64 origPtr,
   .int .w64 remPtr, .int .w64 done, .int .w64 origBodyLen]

/-- Exact Block 14 args in `Generated.CliRustMainV4`: `[x29, x8=remLen, x9=origPtr, x10=remPtr, x22=origBodyLen, x12=idx]`. -/
abbrev blk14ArgsV4 (ab : AllocaId → BitVec 64)
    (remLen origPtr remPtr origBodyLen idx : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64), .int .w64 remLen, .int .w64 origPtr,
   .int .w64 remPtr, .int .w64 origBodyLen, .int .w64 idx]

/-- Exact Block 21 args in `Generated.CliRustMainV4`: `[x29, x19=invalidMsg, x22=nextLen, x20=noneLit, x23=stderr, x24=tmp88, x25=3, x26=done, x27=nextPtr]`. -/
abbrev blk21ArgsV4 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (nextPtr done nextLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (rmBase ab + 88#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

/-- Exact Block 22 args in `Generated.CliRustMainV4`: `[x29, x19=invalidMsg, x22=remLen, x0=remPtr, x20=noneLit, x23=stderr, x24=tmp88, x25=3]`. -/
abbrev blk22ArgsV4 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (remPtr remLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 remLen,
   .int .w64 remPtr,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (rmBase ab + 88#64),
   .int .w64 3#64]

/-- Exact Block 23 args in `Generated.CliRustMainV4`: `[x29, x1=idx, x19=invalidMsg, x22=remLen, x0=remPtr, x20=noneLit, x23=stderr, x24=tmp88, x25=3]`. -/
abbrev blk23ArgsV4 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (remPtr remLen idx : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 idx,
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 remLen,
   .int .w64 remPtr,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (rmBase ab + 88#64),
   .int .w64 3#64]

/-- Exact Block 28 args in `Generated.CliRustMainV4`: `[x29, x1=lineLen, x19=invalidMsg, x22=nextLen, x0=linePtr, x20=noneLit, x23=stderr, x24=tmp88, x25=3, x26=done, x27=nextPtr]`. -/
abbrev blk28ArgsV4 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (linePtr lineLen nextPtr done nextLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 lineLen,
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 linePtr,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (rmBase ab + 88#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

/-- Exact Block 45 / 44 / 47 / 32 args (`x0` inserted at index 3 right after `x22`). -/
abbrev blkWithX0ArgsV4 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (x0Val nextPtr done nextLen : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 x0Val,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (rmBase ab + 88#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

/-! ## 6. Compact `AbiCallOk` → V4 Call Bridges & `parseCommandWorldSpec` Stepper -/

/-- Lift any `AbiCallOk` whose precondition is met under `|==>` into `FnSpecAt` for a `V4CallSpec`. -/
private theorem rm_fnSpecAt_of_abiCallOk_v4_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig} {v4Spec : V4CallSpec SepProp} {abiSpec : AbiSpec}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  have hOk' : AbiCallOk onExit entry ctx (V4CallSpec.toCallSpec sig v4Spec).toAbiSpec flavor := by
    rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
    rw [AbiCallOk.def_iff] at hOk ⊢
    intro rb cap hsp hcap
    have hrun := hOk rb cap hsp (Nat.le_trans hStack hcap)
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ?_
      (Reaches.mono_post ?_ hrun)
    · dsimp only [V4CallSpec.toAbiSpec]
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb)
        (sepConj_mono_right (StackBelow rb.sp cap) (hPre rb)))) ?_
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) (bupd_frame_l _ _))) ?_
      refine Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _)
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec]
      exact hPost rb rb'
  have hflav : sig.flavor = flavor := by
    simp only [callConvToCallSig?, callConvToCallSigAux] at hSig
    cases h1 : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases h2 : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [h1, h2] at hSig
    subst hSig; rfl
  exact fnSpecAt_of_abiCallOk (by simpa [V4CallSpec.toCallSpec, hflav] using hOk')

/-- Frame an extra resource across an `AbiCallOk` while allowing a `|==>` postcondition update. -/
theorem abiCallOk_frame_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hOk : AbiCallOk onExit entry ctx spec flavor) (F Q : SepProp) (hFQ : F ⊢ |==> Q) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => spec.pre rb ∗ F
        post := fun rb rb' => spec.post rb rb' ∗ Q } flavor := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only
  have hrun := ReachesAt.frame F (hOk rb cap hsp hcap)
  refine Reaches.bupd_post (Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hrun))
  intro pc'
  refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗ F)) (by sep_perm) ?_
  refine Entails.trans ?_ (bupd_frame_l ⌜pc' = rb.x30⌝ _)
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine Entails.trans ?_ (bupd_sepExists _)
  refine sepExists_mono fun rb' => ?_
  refine Entails.trans (Q := (⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp cap ∗ spec.post rb rb') ∗ F) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ hFQ) (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))

/-- Lift `parse_command_atom_ok` directly into `FnSpecAt` for `parseCommandWorldSpec`,
    borrowing the line slice `[s.off, s.off + s.len)` from `interp st` via `interp_focus_read`
    and restoring `interp st` unchanged. -/
theorem fnSpecAt_parseCommandWorldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) (outPtr : BitVec 64) (st : MemState) (s : Slice) (o : Origin)
    (ho : st.origins[s.origin]? = some (some o))
    (hNoWrap : o.ext.NoWrap) (hBound : s.off + s.len ≤ o.ext.len) (hWs : st.WellSized)
    (hLineNe : (o.ext.base + BitVec.ofNat 64 s.off) ≠ 0#64)
    (hLineBnd : (o.ext.base + BitVec.ofNat 64 s.off).toNat + s.len < 2 ^ 64)
    (hOutAl : outPtr.toNat % 8 = 0) (hOutBnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr parseCommandAtom.id)
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 256 .sysv)
        (parseCommandWorldSpec ccId outPtr st s)) := by
  let linePtr := o.ext.base + BitVec.ofNat 64 s.off
  let line := st.readSlice s
  have hRes : Resolves st.origins linePtr s.len s :=
    ⟨rfl, o, ho, hNoWrap, hBound, rfl⟩
  have hLineLen : line.length = s.len := readSlice_length_of_resolves hRes hWs
  have hExt : sliceExtent st.origins s = { base := linePtr, len := s.len } := by
    simp [sliceExtent, sliceExtentAux, ho, linePtr]
  have hFoc : interp (L := rmAtomIpm) st ⊢
      ptsTo linePtr o.kind.dq line ∗ (ptsTo linePtr o.kind.dq line -∗ interp (L := rmAtomIpm) st) :=
    interp_focus_read (L := rmAtomIpm) ho hRes hWs
  let wandRest : SepProp := ptsTo linePtr o.kind.dq line -∗ interp (L := rmAtomIpm) st
  have hOk := parse_command_atom_ok (onExit := onExit) outPtr linePtr o.kind.dq line hpl_cli hctx_cli
  have hFramed := abiCallOk_frame_bupd hOk wandRest wandRest (bupd_intro _)
  refine rm_fnSpecAt_of_abiCallOk_v4_bupd (cc := aapcs64Sret 2) (stackNeed := 256)
    (callConvToCallSig?_aapcs64Sret2 256 .sysv) (by dsimp [parseCommandSpec]; decide)
    (fun rb => ?_) (fun rb rb' => ?_) hFramed
  · dsimp only [parseCommandWorldSpec, V4CallSpec.ofShallowSummaryAt, parseCommandSummary,
      readCallConvArgs, aapcs64Sret, Arm64Loc.readMachineRegs, sliceExtents, List.map]
    rw [hExt]
    change ((⌜InstOk st (parseCommandSummary outPtr) [s] ∧
        rb.x0 = linePtr ∧ rb.x1.toNat = s.len ∧ rb.x8 = outPtr⌝ ∗
      interp (L := rmAtomIpm) st) ∗ (|==> ptsToUninit outPtr 24)) ⊢ _
    refine Entails.trans (Q := ⌜InstOk st (parseCommandSummary outPtr) [s] ∧
        rb.x0 = linePtr ∧ rb.x1.toNat = s.len ∧ rb.x8 = outPtr⌝ ∗
      (interp (L := rmAtomIpm) st ∗ (|==> ptsToUninit outPtr 24))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨_, hx0, hx1_nat, hx8⟩ => ?_
    have hx1 : rb.x1 = BitVec.ofNat 64 line.length := by
      apply BitVec.eq_of_toNat_eq; rw [hx1_nat, hLineLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    refine Entails.trans (sepConj_mono_left _ hFoc) ?_
    refine Entails.trans (Q := (ptsTo linePtr o.kind.dq line ∗ wandRest) ∗ |==> ptsToUninit outPtr 24)
      (by sep_perm) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    dsimp only [parseCommandSpec]
    refine Entails.trans (Q := (ptsTo linePtr o.kind.dq line ∗ ptsToUninit outPtr 24) ∗ wandRest)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx8, hLineNe, by rw [hLineLen]; exact hLineBnd, hOutAl, hOutBnd⟩ (Entails.refl _))
  · dsimp only [parseCommandWorldSpec, parseCommandSpec, readCallConvRets, aapcs64Sret]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := (wandRest ∗ ptsTo linePtr o.kind.dq line) ∗
      CliCmdSlotOwn outPtr (Pure.parseCliCommand line)) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepImp_elim (Entails.refl _))

/-- Step `.call 9 6 [linePtr, lineLen, outPtr]` (`parse_command`) directly on `WorldState SepProp`,
    framing `w.mem` untouched by `rfl` via `InstOk.of_params1_immut` and transitioning
    `|==> ptsToUninit outPtr 24` → `CliCmdSlotOwn outPtr (Pure.parseCliCommand (st.readSlice s))`. -/
theorem wpOps_call_parseCommand_world {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {outPtr : BitVec 64} {s : Slice} {o : Origin} {uRest F : SepProp}
    (ho : st.origins[s.origin]? = some (some o))
    (hNoWrap : o.ext.NoWrap) (hBound : s.off + s.len ≤ o.ext.len) (hWs : st.WellSized)
    (hLineNe : (o.ext.base + BitVec.ofNat 64 s.off) ≠ 0#64)
    (hLineBnd : (o.ext.base + BitVec.ofNat 64 s.off).toNat + s.len < 2 ^ 64)
    (hOutAl : outPtr.toNat % 8 = 0) (hOutBnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hArgs : envGetList env argVars =
      [.int .w64 (o.ext.base + BitVec.ofNat 64 s.off), .int .w64 (BitVec.ofNat 64 s.len), .int .w64 outPtr])
    (hCont : (interpWorld (L := rmAtomIpm) sepPropState
        ⟨st, CliCmdSlotOwn outPtr (Pure.parseCliCommand (st.readSlice s)) ∗ uRest⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs))
        cfg ab (fun out _ => onExit out) rest env k) :
    (interpWorld (L := rmAtomIpm) sepPropState ⟨st, (|==> ptsToUninit outPtr 24) ∗ uRest⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs))
        cfg ab (fun out _ => onExit out) (.call 9 6 argVars :: rest) env k := by
  have hCall : (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)).calls 9 6
      (parseCommandWorldSpec 6 outPtr st s) := by
    have hid : parseCommandAtom.id = rNvCsgSBH4q8JdHO_13hashbrown_cli13parse_commandAtomId := by decide
    have hSpec := fnSpecAt_parseCommandWorldSpec (onExit := onExit) 6 outPtr st s o ho hNoWrap hBound hWs
      hLineNe hLineBnd hOutAl hOutBnd hpl_cli hctx_cli
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero, hid] using hSpec
  have hInst : InstOk st (parseCommandSummary outPtr) [s] :=
    InstOk.of_params1_immut s rfl rfl
  have hPre : (parseCommandSummary outPtr).pre (envGetList env argVars)
      (sliceExtents st.origins [s]) ([s].map st.readSlice) := by
    rw [hArgs]
    simp only [parseCommandSummary, sliceExtents, List.map, sliceExtent, sliceExtentAux, ho,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s.len < 2 ^ 64), and_self]
  refine wpOps_call_erased_rule arm64V4Arch _ cfg ab _ hCall (F := uRest ∗ F) ?_ fun rets => ?_
  · dsimp only [parseCommandWorldSpec, V4CallSpec.ofShallowSummaryAt]
    rw [interpWorld_atom_eq, sepPropState_interp]
    change ((interp (L := rmAtomIpm) st ∗ ((|==> ptsToUninit outPtr 24) ∗ uRest)) ∗ F) ⊢
      (((⌜InstOk st (parseCommandSummary outPtr) [s] ∧
          (parseCommandSummary outPtr).pre (envGetList env argVars)
            (sliceExtents st.origins [s]) ([s].map st.readSlice)⌝ ∗
        interp (L := rmAtomIpm) st) ∗ (|==> ptsToUninit outPtr 24)) ∗ (uRest ∗ F))
    refine Entails.trans (Q := (interp (L := rmAtomIpm) st ∗ (|==> ptsToUninit outPtr 24)) ∗ (uRest ∗ F))
      (by sep_perm) ?_
    refine sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hInst, hPre⟩ Entails.rfl))
  · dsimp only [parseCommandWorldSpec]
    change ((⌜rets = []⌝ ∗ interp (L := rmAtomIpm) st ∗
        CliCmdSlotOwn outPtr (Pure.parseCliCommand (st.readSlice s))) ∗ (uRest ∗ F)) ⊢ _
    refine Entails.trans (Q := ⌜rets = []⌝ ∗
        (interpWorld (L := rmAtomIpm) sepPropState
          ⟨st, CliCmdSlotOwn outPtr (Pure.parseCliCommand (st.readSlice s)) ∗ uRest⟩ ∗ F))
      (by rw [interpWorld_atom_eq, sepPropState_interp]; dsimp only; sep_perm) ?_
    exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont

/-- Generic `AbiCallOk` → V4 `.call` rule parameterized by exact calling convention `cc` and
    return-value continuation `Q : List Val → SepProp`. Handles all C and `sret` arities uniformly. -/
theorem wpOps_call_v4_abi {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {entry : BitVec 64}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P preP F : SepProp} {Q : List Val → SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hSlot : ∀ spec : V4CallSpec SepProp,
      (ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec)) →
      envCtx.calls sym ccId spec)
    (hOk : AbiCallOk onExit entry ctx abiSpec)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hSplit : P ⊢ preP ∗ F)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = envGetList env argVars → preP ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ Q (readCallConvRets cc rb'))
    (hCont : ∀ rets : List Val, (Q rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
      (.call sym ccId argVars :: rest) env k := by
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId
      pre := fun args => ⌜args = envGetList env argVars⌝ ∗ preP
      post := fun _ rets => Q rets }
  have hCall : envCtx.calls sym ccId v4Spec :=
    hSlot v4Spec (rm_fnSpecAt_of_abiCallOk_v4_bupd hSig hStack
      (fun rb => pure_sepConj_elim_left (hPre rb)) hPost hOk)
  exact wpOps_call_erased_rule arm64V4Arch envCtx cfg ab (fun out _ => onExit out) hCall (F := F)
    (Entails.trans hSplit (sepConj_mono_left F (pure_sepConj_intro_left rfl (Entails.refl _))))
    hCont

/-- Void-return specialization of `wpOps_call_v4_abi` (`readCallConvRets cc rb' = []`). -/
theorem wpOps_call_abi0 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {entry : BitVec 64}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P preP Q F : SepProp}
    (hRetLocs : cc.retLocs = [] := by rfl)
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hSlot : ∀ spec : V4CallSpec SepProp,
      (ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec)) →
      envCtx.calls sym ccId spec)
    (hOk : AbiCallOk onExit entry ctx abiSpec)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hSplit : P ⊢ preP ∗ F)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = envGetList env argVars → preP ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ Q)
    (hCont : (Q ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
      (.call sym ccId argVars :: rest) env k := by
  refine wpOps_call_v4_abi (cc := cc) (Q := fun rets => ⌜rets = []⌝ ∗ Q)
    hSig hSlot hOk hStack hSplit hPre
    (fun rb rb' => by
      have hnil : readCallConvRets cc rb' = [] := by simp [readCallConvRets, hRetLocs]
      rw [hnil]; exact pure_sepConj_intro_left rfl (hPost rb rb'))
    (fun rets => by
      refine Entails.trans (by sep_perm : (⌜rets = []⌝ ∗ Q) ∗ F ⊢ ⌜rets = []⌝ ∗ (Q ∗ F)) ?_
      exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont)

/-- Single `x0` return specialization of `wpOps_call_v4_abi` (`readCallConvRets cc rb' = [.int .w64 rb'.x0]`). -/
theorem wpOps_call_abi1 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {entry : BitVec 64}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P preP F : SepProp} {Q : BitVec 64 → SepProp}
    (hRetLocs : cc.retLocs = [Arm64Loc.x0] := by rfl)
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hSlot : ∀ spec : V4CallSpec SepProp,
      (ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec)) →
      envCtx.calls sym ccId spec)
    (hOk : AbiCallOk onExit entry ctx abiSpec)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hSplit : P ⊢ preP ∗ F)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = envGetList env argVars → preP ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ Q rb'.x0)
    (hCont : ∀ r0 : BitVec 64, (Q r0 ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
      (.call sym ccId argVars :: rest) env k := by
  refine wpOps_call_v4_abi (cc := cc)
    (Q := fun rets => ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0]⌝ ∗ Q r0)
    hSig hSlot hOk hStack hSplit hPre
    (fun rb rb' => by
      have hr : readCallConvRets cc rb' = [.int .w64 rb'.x0] := by
        unfold readCallConvRets; rw [hRetLocs]; rfl
      refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
      exact pure_sepConj_intro_left hr (hPost rb rb'))
    (fun rets => by
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun r0 => ?_
      refine Entails.trans (by sep_perm : (⌜rets = [.int .w64 r0]⌝ ∗ Q r0) ∗ F ⊢
        ⌜rets = [.int .w64 r0]⌝ ∗ (Q r0 ∗ F)) ?_
      exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont r0)

/-- Two-register `(x0, x1)` return specialization of `wpOps_call_v4_abi`. -/
theorem wpOps_call_abi2 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {entry : BitVec 64}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P preP F : SepProp} {Q : BitVec 64 → BitVec 64 → SepProp}
    (hRetLocs : cc.retLocs = [Arm64Loc.x0, Arm64Loc.x1] := by rfl)
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hSlot : ∀ spec : V4CallSpec SepProp,
      (ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec)) →
      envCtx.calls sym ccId spec)
    (hOk : AbiCallOk onExit entry ctx abiSpec)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hSplit : P ⊢ preP ∗ F)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = envGetList env argVars → preP ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ Q rb'.x0 rb'.x1)
    (hCont : ∀ r0 r1 : BitVec 64, (Q r0 r1 ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) rest
        (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
      (.call sym ccId argVars :: rest) env k := by
  refine wpOps_call_v4_abi (cc := cc)
    (Q := fun rets => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64,
      ⌜rets = [.int .w64 r0, .int .w64 r1]⌝ ∗ Q r0 r1)
    hSig hSlot hOk hStack hSplit hPre
    (fun rb rb' => by
      have hr : readCallConvRets cc rb' = [.int .w64 rb'.x0, .int .w64 rb'.x1] := by
        unfold readCallConvRets; rw [hRetLocs]; rfl
      refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
      refine Entails.trans ?_ (sepExists_intro _ rb'.x1)
      exact pure_sepConj_intro_left hr (hPost rb rb'))
    (fun rets => by
      rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
      refine Entails.trans (by sep_perm : (⌜rets = [.int .w64 r0, .int .w64 r1]⌝ ∗ Q r0 r1) ∗ F ⊢
        ⌜rets = [.int .w64 r0, .int .w64 r1]⌝ ∗ (Q r0 r1 ∗ F)) ?_
      exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont r0 r1)

theorem readArgs_c1 {rb : MachineRegs} {a0 : BitVec 64}
    (h : readCallConvArgs (aapcs64CallConv 1 0 0 0 false) rb = [.int .w64 a0] ∨
         readCallConvArgs (aapcs64CallConv 1 1 0 0 false) rb = [.int .w64 a0]) :
    rb.x0 = a0 := by
  rcases h with h | h <;> (change [Val.int .w64 rb.x0] = _ at h; injection (List.cons.inj h).1)

theorem readArgs_c2 {rb : MachineRegs} {a0 a1 : BitVec 64}
    (h : readCallConvArgs (aapcs64CallConv 2 0 0 0 false) rb = [.int .w64 a0, .int .w64 a1] ∨
         readCallConvArgs (aapcs64CallConv 2 1 0 0 false) rb = [.int .w64 a0, .int .w64 a1] ∨
         readCallConvArgs (aapcs64CallConv 2 2 0 0 false) rb = [.int .w64 a0, .int .w64 a1]) :
    rb.x0 = a0 ∧ rb.x1 = a1 := by
  rcases h with h | h | h <;>
    (change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at h
     rcases List.cons.inj h with ⟨h0, h1⟩
     exact ⟨by injection h0, by injection (List.cons.inj h1).1⟩)

theorem readArgs_c3 {rb : MachineRegs} {a0 a1 a2 : BitVec 64}
    (h : readCallConvArgs (aapcs64CallConv 3 0 0 0 false) rb = [.int .w64 a0, .int .w64 a1, .int .w64 a2] ∨
         readCallConvArgs (aapcs64CallConv 3 1 0 0 false) rb = [.int .w64 a0, .int .w64 a1, .int .w64 a2] ∨
         readCallConvArgs (aapcs64CallConv 3 2 0 0 false) rb = [.int .w64 a0, .int .w64 a1, .int .w64 a2]) :
    rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = a2 := by
  rcases h with h | h | h <;>
    (change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _ at h
     rcases List.cons.inj h with ⟨h0, h12⟩
     rcases List.cons.inj h12 with ⟨h1, h2⟩
     exact ⟨by injection h0, by injection h1, by injection (List.cons.inj h2).1⟩)

theorem readArgs_sret0 {rb : MachineRegs} {x8 : BitVec 64}
    (h : readCallConvArgs (aapcs64Sret 0) rb = [.int .w64 x8]) : rb.x8 = x8 := by
  change [Val.int .w64 rb.x8] = _ at h; injection (List.cons.inj h).1

theorem readArgs_sret1 {rb : MachineRegs} {a0 x8 : BitVec 64}
    (h : readCallConvArgs (aapcs64Sret 1) rb = [.int .w64 a0, .int .w64 x8]) :
    rb.x0 = a0 ∧ rb.x8 = x8 := by
  change [Val.int .w64 rb.x0, Val.int .w64 rb.x8] = _ at h
  rcases List.cons.inj h with ⟨h0, h8⟩
  exact ⟨by injection h0, by injection (List.cons.inj h8).1⟩

end

end CaseStudies.Hashbrown.Proofs.V4
