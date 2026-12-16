/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement

/-!
# ProofLib V4 Synthetic CISC Fixture ISA & Adversarial Shape Suite (`ProofLib.Core.Testing.V4.CiscFixture`)

- **Layer / Role**: Untrusted regression & architecture-neutrality fixture (`prooflib-core`,
  `Role::Proof`, zero target-ISA imports).
- **Purpose**: Exercises the frozen ProofLib V4 core contracts (`V4Fn`, `CallConvTable`,
  `IsaIslandSpec`, `SyscallContract`, `V4Arch`, `wpOp`, `FnRefines`) on a synthetic CISC
  fixture machine (`CiscReg`, `CiscLoc`, `CiscInsn`, `CiscState`, `ciscCallConvTable`,
  `ciscIslandSpec`, `ciscSyscallContract`, `ciscArch`) and statically verifies all 8 adversarial
  CISC IR shapes plus `Term.switch` / `Term.unreachable` / `Op.storeExcl`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.CiscFixture

open ProofLib.V4
open AtomSep
open AtomSep.IPM

/-! ## 1. Synthetic CISC Fixture Machine -/

/-- Architectural registers of the synthetic CISC fixture machine. -/
inductive CiscReg where
  | rax
  | rbx
  | rcx
  | rdx
  | rsi
  | rdi
  | rbp
  | rsp
  | r8
  | r9
  | r10
  | r11
  | xmm0
  | xmm1
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Condition flags of the synthetic CISC fixture machine. -/
inductive CiscFlag where
  | cf
  | zf
  | sf
  | of
  | pf
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Architectural state locations of the synthetic CISC fixture machine. -/
inductive CiscLoc where
  | reg (r : CiscReg)
  | flag (f : CiscFlag)
  | pc
  | df
  | mxcsr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Division width tags for `AsmCore.Effect` traces in the CISC fixture machine. -/
inductive CiscDivW where
  | w8
  | w16
  | w32
  | w64
  | w128
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-call runtime configuration for the synthetic CISC fixture machine. -/
structure CiscCallCfg where
  tlsBase : BitVec 64 := 0#64
  ditEnabled : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Architectural machine state for the synthetic CISC fixture machine. -/
structure CiscState where
  gpr : CiscReg → BitVec 64
  xmm : CiscReg → BitVec 128
  flags : CiscFlag → Bool
  pc : BitVec 64
  df : Bool
  mxcsr : BitVec 32
  tlsBase : BitVec 64

/-- Whether a `CiscReg` is a 128-bit vector register. -/
@[expose, reducible] def ciscIsXmm : CiscReg → Bool
  | .xmm0 | .xmm1 => true
  | _ => false

/-- Read one architectural location from `CiscState` into a V4 `Val`. -/
@[expose] def ciscReadLoc (s : CiscState) : CiscLoc → Val
  | .reg r => if ciscIsXmm r then .v128 (s.xmm r) else .int .w64 (s.gpr r)
  | .flag f => .bool (s.flags f)
  | .pc => .int .w64 s.pc
  | .df => .bool s.df
  | .mxcsr => .int .w32 s.mxcsr

/-- Write one `(loc, val)` pair into `CiscState`. -/
@[expose] def ciscWriteOneLoc (s : CiscState) (loc : CiscLoc) (v : Val) : CiscState :=
  match loc with
  | .reg r =>
      if ciscIsXmm r then
        { s with xmm := fun r' => if r' == r then v.as128 else s.xmm r' }
      else
        { s with gpr := fun r' => if r' == r then v.as64 else s.gpr r' }
  | .flag f =>
      { s with flags := fun f' => if f' == f then v.asBool else s.flags f' }
  | .pc => { s with pc := v.as64 }
  | .df => { s with df := v.asBool }
  | .mxcsr => { s with mxcsr := v.asInt .w32 }

/-- Apply an ordered list of architectural location updates to `CiscState`. -/
@[expose] def ciscWriteLocs (s : CiscState) (updates : List (CiscLoc × Val)) : CiscState :=
  updates.foldl (fun st (l, v) => ciscWriteOneLoc st l v) s

/-! ## 2. Calling Convention Table (`ciscCallConvTable`) -/

/-- Callee-saved GPRs shared across all fixture CISC calling conventions. -/
@[expose] def ciscPreservedLocs : List CiscLoc :=
  [.reg .rbx, .reg .rbp, .reg .rsp]

/-- Registered fixture calling conventions indexed by `CallConvId`. -/
@[expose] def ciscCallConvs : List (CallConv CiscLoc) :=
  [ -- cc = 0: System-V-like 6-arg CISC calling convention (`rdi..r9` → `rax`)
    { argLocs := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9]
      retLocs := [.reg .rax]
      preservedLocs := ciscPreservedLocs
      argTys := List.replicate 6 (.int .w64)
      retTys := [.int .w64]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 1: 2-arg helper convention (`rdi, rsi` → `rax`)
    { argLocs := [.reg .rdi, .reg .rsi]
      retLocs := [.reg .rax]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64, .int .w64]
      retTys := [.int .w64]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 2: 1-arg / 2-ret value+flag convention (`rdi` → `rax, cf`)
    { argLocs := [.reg .rdi]
      retLocs := [.reg .rax, .flag .cf]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64]
      retTys := [.int .w64, .bool]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 3: 128-bit vector load/compute convention (`rdi` → `xmm0`)
    { argLocs := [.reg .rdi]
      retLocs := [.reg .xmm0]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64]
      retTys := [.v128]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 4: 2-arg RMW + exploded-flag convention (`rdi, rax` → `eax, cf, of, zf, sf, pf`)
    { argLocs := [.reg .rdi, .reg .rax]
      retLocs := [.reg .rax, .flag .cf, .flag .of, .flag .zf, .flag .sf, .flag .pf]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64, .int .w64]
      retTys := [.int .w32, .bool, .bool, .bool, .bool, .bool]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 5: 3-arg flag tri-state convention (`rdi, rcx, cf` → `cf, of, zf`)
    { argLocs := [.reg .rdi, .reg .rcx, .flag .cf]
      retLocs := [.flag .cf, .flag .of, .flag .zf]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64, .int .w64, .bool]
      retTys := [.bool, .bool, .bool]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 6: 128-by-64 division convention (`rdx, rax, rcx` → `rax, rdx`)
    { argLocs := [.reg .rdx, .reg .rax, .reg .rcx]
      retLocs := [.reg .rax, .reg .rdx]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64, .int .w64, .int .w64]
      retTys := [.int .w64, .int .w64]
      stackAlign := 16
      callerReturnSlot := true },
    -- cc = 7: 3-arg string-loop convention (`rdi, rsi, rcx` → `rax`)
    { argLocs := [.reg .rdi, .reg .rsi, .reg .rcx]
      retLocs := [.reg .rax]
      preservedLocs := ciscPreservedLocs
      argTys := [.int .w64, .int .w64, .int .w64]
      retTys := [.int .w64]
      stackAlign := 16
      callerReturnSlot := true } ]

/-- Synthetic CISC calling convention lookup table. -/
@[expose] def ciscCallConvTable : CallConvTable CiscLoc :=
  ⟨fun id => ciscCallConvs[id]?⟩

private instance {Loc : Type} (cc : CallConv Loc) : Decidable cc.wf := by
  unfold CallConv.wf
  infer_instance

/-- Every registered CISC calling convention satisfies `CallConv.wf` (checked by `decide`). -/
theorem ciscCallConvs_wf : ∀ cc ∈ ciscCallConvs, cc.wf := by
  decide

/-- Whole-table well-formedness of `ciscCallConvTable`. -/
theorem ciscCallConvTable_wf : ciscCallConvTable.wf := by
  intro id cc h
  exact ciscCallConvs_wf cc (List.mem_of_getElem? h)

/-! ## 3. Pure Island Specification (`ciscIslandSpec`) -/

/-- Pure-island `RawId` for a data-independent-timing 128-bit AES round fixture. -/
@[expose] def rawAesRound : RawId := 0

/-- Pure-island `RawId` for a 128-by-64 division step leaking its operand values. -/
@[expose] def rawDiv128Step : RawId := 1

/-- Pure-island `RawId` for a variable-time 128-bit floating-point add fixture. -/
@[expose] def rawFpAdd : RawId := 2

/-- Pure-island `RawId` for a bit-scan-forward with undefined output on zero input. -/
@[expose] def rawBsfUndef : RawId := 3

/-- Synthetic CISC fixture instruction set exercising all three `RawTiming` classes. -/
inductive CiscInsn where
  | aesRound (dst src : CiscReg)
  | div128Step (divisor : CiscReg)
  | fpAdd (dst src : CiscReg)
  | bsfUndef (dst src : CiscReg)
  | nop
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Static `(RawEffect × RawTiming × List Ty)` metadata table for `ciscIslandSpec`. -/
@[expose] def ciscRawTable : RawId → Option (RawEffect × RawTiming × List Ty)
  | 0 => some (.pureDet, .ditSafe, [.v128])
  | 1 => some (.pureDet, .leakInputs, [.int .w64, .int .w64])
  | 2 => some (.pureDet, .varTime, [.v128])
  | 3 => some (.pureUndef, .ditSafe, [.int .w64])
  | _ => none

/-- Eligibility predicate excluding control/system locations (`rsp`, `pc`, `df`, `mxcsr`). -/
@[expose] def ciscEligibleLoc : CiscLoc → Bool
  | .reg .rsp => false
  | .reg _ => true
  | .flag _ => true
  | .pc | .df | .mxcsr => false

/-- Eligibility predicate over a list of architectural locations. -/
@[expose] def ciscEligibleLocs (locs : List CiscLoc) : Bool :=
  locs.all ciscEligibleLoc

/-- Pure-island instruction classifier for the synthetic CISC fixture ISA. -/
@[expose] def ciscClassify : CiscInsn → Option (RawId × List CiscLoc × List CiscLoc)
  | .aesRound dst src =>
      if ciscIsXmm dst && ciscIsXmm src then
        some (rawAesRound, [.reg dst, .reg src], [.reg dst])
      else none
  | .div128Step divisor =>
      if divisor != .rsp && !ciscIsXmm divisor then
        some (rawDiv128Step, [.reg .rdx, .reg .rax, .reg divisor], [.reg .rax, .reg .rdx])
      else none
  | .fpAdd dst src =>
      if ciscIsXmm dst && ciscIsXmm src then
        some (rawFpAdd, [.reg dst, .reg src], [.reg dst])
      else none
  | .bsfUndef dst src =>
      if dst != .rsp && src != .rsp && !ciscIsXmm dst && !ciscIsXmm src then
        some (rawBsfUndef, [.reg src], [.reg dst])
      else none
  | .nop => none

/-- Pure input-output relation for the 4 fixture `RawId` islands. -/
@[expose] def ciscRawRel (_cfg : CiscCallCfg) (r : RawId) (ins outs : List Val) : Prop :=
  match r with
  | 0 =>
      let a := (argAt ins 0).as128
      let b := (argAt ins 1).as128
      outs = [.v128 (BitVec.rotateLeft (a ^^^ b) 7)]
  | 1 =>
      let hi := (argAt ins 0).as64.toNat
      let lo := (argAt ins 1).as64.toNat
      let d := (argAt ins 2).as64.toNat
      let dividend := hi * 2 ^ 64 + lo
      let q := if d = 0 then 0 else dividend / d
      let rem := if d = 0 then 0 else dividend % d
      outs = [.int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 rem)]
  | 2 =>
      let a := (argAt ins 0).as128
      let b := (argAt ins 1).as128
      outs = [.v128 (a + b)]
  | 3 =>
      let x := (argAt ins 0).as64
      if x == 0#64 then
        ∃ anyVal : BitVec 64, outs = [.int .w64 anyVal]
      else
        outs = [.int .w64 (BitVec.ofNat 64 (bvCtz x))]
  | _ => False

/-- Single-step architectural relation for the synthetic CISC fixture ISA. -/
@[expose] def ciscStep (cfg : CiscCallCfg) (insn : CiscInsn) (s s' : CiscState)
    (effs : List (AsmCore.Effect CiscDivW)) : Prop :=
  match insn with
  | .aesRound dst src =>
      ciscIsXmm dst = true ∧ ciscIsXmm src = true ∧
      ∃ outs,
        ciscRawRel cfg rawAesRound ([.reg dst, .reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocs s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc]
  | .div128Step divisor =>
      divisor ≠ .rsp ∧ ciscIsXmm divisor = false ∧
      ∃ outs,
        ciscRawRel cfg rawDiv128Step
          ([.reg .rdx, .reg .rax, .reg divisor].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocs s ([.reg .rax, .reg .rdx].zip outs) ∧
        effs = [.pc s.pc, .divOp .w128 false (s.gpr .rdx) (s.gpr divisor)]
  | .fpAdd dst src =>
      ciscIsXmm dst = true ∧ ciscIsXmm src = true ∧
      ∃ outs,
        ciscRawRel cfg rawFpAdd ([.reg dst, .reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocs s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc, .varTime]
  | .bsfUndef dst src =>
      dst ≠ .rsp ∧ src ≠ .rsp ∧ ciscIsXmm dst = false ∧ ciscIsXmm src = false ∧
      ∃ outs,
        ciscRawRel cfg rawBsfUndef ([.reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocs s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc]
  | .nop =>
      s' = s ∧ effs = [.pc s.pc]

/-- Complete zero-`sorry` `IsaIslandSpec` for the synthetic CISC fixture ISA. -/
@[expose] def ciscIslandSpec :
    IsaIslandSpec CiscInsn CiscState CiscCallCfg CiscLoc CiscDivW where
  table := ciscRawTable
  classify := ciscClassify
  rawRel := ciscRawRel
  rawRel_len := by
    intro cfg r ins outs hRel
    match r with
    | 0 =>
        simp only [ciscRawRel] at hRel
        subst hRel
        rfl
    | 1 =>
        simp only [ciscRawRel] at hRel
        subst hRel
        rfl
    | 2 =>
        simp only [ciscRawRel] at hRel
        subst hRel
        rfl
    | 3 =>
        simp only [ciscRawRel] at hRel
        split at hRel
        · obtain ⟨_, rfl⟩ := hRel
          rfl
        · subst hRel
          rfl
    | _ + 4 =>
        simp only [ciscRawRel] at hRel
  eligibleLocs := ciscEligibleLocs
  readLoc := ciscReadLoc
  writeLocs := ciscWriteLocs
  step := ciscStep
  classify_eligible := by
    intro insn r inLocs outLocs hCls
    cases insn with
    | aesRound dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          cases dst <;> cases src <;> simp_all [ciscIsXmm, ciscEligibleLocs, ciscEligibleLoc]
        · cases hCls
    | div128Step divisor =>
        simp only [ciscClassify] at hCls
        split at hCls
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          cases divisor <;> revert hCond <;> decide
        · cases hCls
    | fpAdd dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          cases dst <;> cases src <;> simp_all [ciscIsXmm, ciscEligibleLocs, ciscEligibleLoc]
        · cases hCls
    | bsfUndef dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          cases dst <;> cases src <;> revert hCond <;> decide
        · cases hCls
    | nop =>
        simp only [ciscClassify] at hCls
        cases hCls
  classify_table := by
    intro insn r inLocs outLocs hCls
    cases insn with
    | aesRound dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          exact ⟨.pureDet, .ditSafe, [.v128], rfl, rfl⟩
        · cases hCls
    | div128Step divisor =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          exact ⟨.pureDet, .leakInputs, [.int .w64, .int .w64], rfl, rfl⟩
        · cases hCls
    | fpAdd dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          exact ⟨.pureDet, .varTime, [.v128], rfl, rfl⟩
        · cases hCls
    | bsfUndef dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          exact ⟨.pureUndef, .ditSafe, [.int .w64], rfl, rfl⟩
        · cases hCls
    | nop =>
        simp only [ciscClassify] at hCls
        cases hCls
  classify_sound := by
    intro cfg insn r inLocs outLocs s s' effs hCls hStep
    cases insn with
    | aesRound dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
          refine ⟨outs, hRel, hState, ?_⟩
          intro _ e he
          simp only [List.mem_singleton] at he
          subst he
          trivial
        · cases hCls
    | div128Step divisor =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
          refine ⟨outs, hRel, hState, ?_⟩
          intro hDit
          simp [rawTiming?, ciscRawTable, rawDiv128Step] at hDit
        · cases hCls
    | fpAdd dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
          refine ⟨outs, hRel, hState, ?_⟩
          intro hDit
          simp [rawTiming?, ciscRawTable, rawFpAdd] at hDit
        · cases hCls
    | bsfUndef dst src =>
        simp only [ciscClassify] at hCls
        split at hCls
        · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          rcases hStep with ⟨_, _, _, _, outs, hRel, hState, rfl⟩
          refine ⟨outs, hRel, hState, ?_⟩
          intro _ e he
          simp only [List.mem_singleton] at he
          subst he
          trivial
        · cases hCls
    | nop =>
        simp only [ciscClassify] at hCls
        cases hCls

/-- A `.ditSafe` `aesRound` step produces a constant-time-safe trace via `ditSafe_ctTrace?`. -/
theorem ciscAesRound_ditSafe_ctTrace?
    (cfg : CiscCallCfg) (s s' : CiscState) (effs : List (AsmCore.Effect CiscDivW))
    (hStep : ciscIslandSpec.step cfg (.aesRound .xmm0 .xmm1) s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  ciscIslandSpec.ditSafe_ctTrace?
    (r := rawAesRound) (inLocs := [.reg .xmm0, .reg .xmm1]) (outLocs := [.reg .xmm0])
    rfl hStep rfl

/-- A `.ditSafe` `bsfUndef` step also produces a constant-time-safe trace via `ditSafe_ctTrace?`. -/
theorem ciscBsfUndef_ditSafe_ctTrace?
    (cfg : CiscCallCfg) (s s' : CiscState) (effs : List (AsmCore.Effect CiscDivW))
    (hStep : ciscIslandSpec.step cfg (.bsfUndef .rax .rdi) s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  ciscIslandSpec.ditSafe_ctTrace?
    (r := rawBsfUndef) (inLocs := [.reg .rdi]) (outLocs := [.reg .rax])
    rfl hStep rfl

/-! ## 4. Whitelisted Linux Syscall Contract (`ciscSyscallContract`) & `ciscArch` -/

/-- Whitelist mapping CISC Linux syscall numbers to the allowed `SyscallId` subset. -/
@[expose] def ciscSyscallWhitelist (nr : BitVec 64) : Option SyscallId :=
  match nr.toNat with
  | 0 => some .read
  | 1 => some .write
  | 3 => some .close
  | 5 => some .fstat
  | 8 => some .lseek
  | 9 => some .mmap
  | 10 => some .mprotect
  | 11 => some .munmap
  | 12 => some .brk
  | 13 => some .rtSigaction
  | 14 => some .rtSigprocmask
  | 17 => some .pread64
  | 19 => some .readv
  | 20 => some .writev
  | 25 => some .mremap
  | 28 => some .madvise
  | 39 => some .getpid
  | 60 => some .exit
  | 131 => some .sigaltstack
  | 186 => some .gettid
  | 202 => some .futex
  | 204 => some .schedGetaffinity
  | 218 => some .setTidAddress
  | 228 => some .clockGettime
  | 231 => some .exitGroup
  | 257 => some .openat
  | 271 => some .ppoll
  | 318 => some .getrandom
  | _ => none

/-- Five-part Linux syscall contract for the synthetic CISC fixture ISA. -/
@[expose] def ciscSyscallContract : SyscallContract CiscLoc where
  whitelist := ciscSyscallWhitelist
  argLocs := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .r10, .reg .r8, .reg .r9]
  retLoc := .reg .rax
  killedLocs := [.reg .rcx, .reg .r11]
  preservesTlsBase := true

theorem ciscSyscall_rejects_clone : ciscSyscallContract.whitelist 56#64 = none := rfl
theorem ciscSyscall_rejects_vfork : ciscSyscallContract.whitelist 58#64 = none := rfl
theorem ciscSyscall_rejects_execve : ciscSyscallContract.whitelist 59#64 = none := rfl
theorem ciscSyscall_rejects_rtSigreturn : ciscSyscallContract.whitelist 15#64 = none := rfl
theorem ciscSyscall_rejects_archPrctl : ciscSyscallContract.whitelist 158#64 = none := rfl

theorem ciscSyscall_accepts_read : ciscSyscallContract.whitelist 0#64 = some .read := rfl
theorem ciscSyscall_accepts_write : ciscSyscallContract.whitelist 1#64 = some .write := rfl
theorem ciscSyscall_accepts_mmap : ciscSyscallContract.whitelist 9#64 = some .mmap := rfl
theorem ciscSyscall_accepts_brk : ciscSyscallContract.whitelist 12#64 = some .brk := rfl
theorem ciscSyscall_accepts_exit : ciscSyscallContract.whitelist 60#64 = some .exit := rfl
theorem ciscSyscall_accepts_exitGroup :
    ciscSyscallContract.whitelist 231#64 = some .exitGroup := rfl

/-- Symbol and call-specification environment context for `ciscArch`. -/
structure CiscEnvCtx (Prop_ : Type) where
  symAddr : SymId → BitVec 64
  calls : SymId → CallConvId → V4CallSpec Prop_ → Prop
  callsInd : BitVec 64 → CallConvId → V4CallSpec Prop_ → Prop

/-- Concrete `V4Arch` instance for the synthetic CISC fixture ISA over any `IpmLogic Prop_`. -/
@[expose] def ciscArch {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (emitLeakTraced : LeakEvent → Prop_ := fun ev => L.pure ev.preservesCT) :
    V4Arch Prop_ where
  logic := L
  DivW := CiscDivW
  EnvCtx := CiscEnvCtx Prop_
  CallCfg := CiscCallCfg
  Loc := CiscLoc
  tlsBase := fun cfg => cfg.tlsBase
  symAddr := fun env sym => env.symAddr sym
  hasCall := fun env sym cc spec => env.calls sym cc spec
  hasCallInd := fun env addr cc spec => env.callsInd addr cc spec
  rawTable := ciscIslandSpec.table
  rawRel := ciscIslandSpec.rawRel
  emitLeak := fun lm ev =>
    match lm with
    | .erased => L.emp
    | .traced => emitLeakTraced ev
  emitLeak_erased := fun _ => rfl
  ditInv := fun lm =>
    match lm with
    | .erased => L.emp
    | .traced => L.pure True
  ditInv_erased := rfl
  ditInv_pers := fun lm => by
    cases lm with
    | erased => exact L.persistent_of_pers_eq L.emp L.pers_emp
    | traced => exact L.persistent_of_pers_eq (L.pure True) (L.pers_pure True)
  exclFuel := fun _ => L.emp
  wpSyscall := fun _lm _cfg onExit nr _args k =>
    match ciscSyscallContract.whitelist nr with
    | none => L.pure False
    | some sc =>
        if sc.isExiting then
          L.pure (∀ out : AsmCore.Process.ProcessOutcome, onExit out [])
        else
          L.sepForallT fun r : BitVec 64 => k (.int .w64 r)
  wpSyscall_mono := by
    intro lm cfg onExit1 onExit2 nr args k1 k2 hExit hk
    cases hWl : ciscSyscallContract.whitelist nr with
    | none => exact L.entails_refl _
    | some sc =>
        simp only
        split
        · exact L.pure_elim fun h => L.pure_intro (fun out => hExit _ _ (h out))
        · exact L.sepForallT_intro fun r =>
            L.entails_trans (L.sepForallT_elim _ r) (hk (.int .w64 r))

/-! ## 5. Adversarial CISC Shapes (Shapes 1–8 + Switch/StoreExcl Bonus) -/

/-- Convenience shorthand for static WF checking against `ciscIslandSpec` and `ciscCallConvTable`. -/
@[expose] def ciscFnWf (fn : V4Fn) : Bool :=
  V4Fn.wf ciscIslandSpec.table ciscCallConvTable.sigOf fn

/-! ### Shape 1: Multi-effect single step (`add [rdi], eax`) -/

/-- Shape 1 (`add [rdi], eax`): loads `.w32` from `[rdi]`, truncates `rax` to `w32`, adds,
    stores `.w32` back to `[rdi]`, and explodes `CF`, `OF`, `ZF`, `SF`, `PF` as `bool` SSA values. -/
@[expose] def shape1_addMem32 : V4Fn where
  cc := 4
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rax, 1: rdi]
        ops :=
          [ .load .w32 1,                     -- 0: mem32 (i32)
            .pure (.trunc .w64 .w32) [1],     -- 0: eax (i32), 1: mem32, 2: rax, 3: rdi
            .pure (.bin .add .w32) [1, 0],    -- 0: sum (i32), 1: eax, 2: mem32, 3: rax, 4: rdi
            .store .w32 4 0,                  -- store sum to [rdi]
            .pure (.ovf .addU .w32) [2, 1],   -- 0: cf, 1: sum, 2: eax, 3: mem32
            .pure (.ovf .addS .w32) [3, 2],   -- 0: of, 1: cf, 2: sum
            .pure (.const .w32 0#32) [],      -- 0: zero32, 1: of, 2: cf, 3: sum
            .pure (.cmp .eq .w32) [3, 0],     -- 0: zf, 1: zero32, 2: of, 3: cf, 4: sum
            .pure (.cmp .slt .w32) [4, 1],    -- 0: sf, 1: zf, 2: zero32, 3: of, 4: cf, 5: sum
            .pure (.trunc .w32 .w8) [5],      -- 0: low8, 1: sf, 2: zf, 3: zero32, 4: of, 5: cf, 6: sum
            .pure .parity8 [0] ]              -- 0: pf, 1: low8, 2: sf, 3: zf, 4: zero32, 5: of, 6: cf, 7: sum
        term := .ret [7, 6, 5, 3, 2, 0] } ]

theorem shape1_addMem32_wf : ciscFnWf shape1_addMem32 = true := by decide

/-! ### Shape 2: Partial-register write (`mov al, bl`) + L2 `insertBits` fold -/

/-- Shape 2 (lowered L1): `mov al, bl` via `trunc`/`zext`/`insertBits` followed by reading `al`. -/
@[expose] def shape2_movAlBl_lo : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rbx, 1: rax]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],          -- 0: bl (i8), 1: rbx, 2: rax
            .pure (.zext .w8 .w64) [0],           -- 0: zbl (i64), 1: bl, 2: rbx, 3: rax
            .pure (.insertBits .w64 0 8) [3, 0],  -- 0: rax', 1: zbl, 2: bl, 3: rbx, 4: rax
            .pure (.trunc .w64 .w8) [0],          -- 0: al', 1: rax', ...
            .pure (.zext .w8 .w64) [0] ]          -- 0: res (i64)
        term := .ret [0] } ]

/-- Shape 2 (L2-canonicalized): folds away `insertBits` and `rax`, reading `bl` directly. -/
@[expose] def shape2_movAlBl_hi : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rbx, 1: rax]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],   -- 0: bl (i8)
            .pure (.zext .w8 .w64) [0] ]   -- 0: res (i64)
        term := .ret [0] } ]

theorem shape2_movAlBl_lo_wf : ciscFnWf shape2_movAlBl_lo = true := by decide
theorem shape2_movAlBl_hi_wf : ciscFnWf shape2_movAlBl_hi = true := by decide

/-- L2 partial-register `insertBits` folding refinement holds generically for ANY `V4Arch` and
    simultaneously in both `LeakModel.erased` and `LeakModel.traced`. -/
theorem shape2_insertBits_fold_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers shape2_movAlBl_hi shape2_movAlBl_lo := by
  refine FnRefines.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    cases blkId with
    | zero => simp [shape2_movAlBl_hi] at hNone
    | succ n => simp [shape2_movAlBl_lo]
  · intro blkId bHi hHi
    cases blkId with
    | succ n => simp [shape2_movAlBl_hi] at hHi
    | zero =>
        simp only [shape2_movAlBl_hi, List.getElem?_cons_zero, Option.some.injEq] at hHi
        subst hHi
        refine ⟨{ params := [.int .w64, .int .w64]
                  ops :=
                    [ .pure (.trunc .w64 .w8) [0],
                      .pure (.zext .w8 .w64) [0],
                      .pure (.insertBits .w64 0 8) [3, 0],
                      .pure (.trunc .w64 .w8) [0],
                      .pure (.zext .w8 .w64) [0] ]
                  term := .ret [0] }, rfl, ?_⟩
        intro envCtx cfg ab onExit jump post tailPost args
        simp only [wpOps, wpOp, wpTerm, evalCorePureOp,
          envGetList, envGet, argAt, Val.asInt, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
        rw [zext_trunc_insertBits_low8]
        exact A.logic.entails_refl _

/-! ### Shape 3: Flag tri-state (preserved / undefined / conditionally-unchanged) -/

/-- Shape 3: demonstrates all three CISC flag-update behaviors in one function:
    (a) `inc`-style preserved `CF` (`oldCf` untouched),
    (b) `imul`/`bsf`-style undefined flag (`Op.undef .bool`),
    (c) `shl`-with-count-0 conditionally-unchanged flag (`select .bool (shAmt == 0) oldCf newCf`). -/
@[expose] def shape3_flagTriState : V4Fn where
  cc := 5
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .bool]
        -- initial tenv: [0: oldCf, 1: shAmt, 2: x]
        ops :=
          [ .pure (.const .w64 1#64) [],       -- 0: one, 1: oldCf, 2: shAmt, 3: x
            .pure (.bin .add .w64) [3, 0],     -- 0: incVal, 1: one, 2: oldCf, 3: shAmt, 4: x
            .pure (.const .w64 0#64) [],       -- 0: zero, 1: incVal, 2: one, 3: oldCf, 4: shAmt, 5: x
            .pure (.cmp .eq .w64) [1, 0],      -- 0: incZf, 1: zero, 2: incVal, 3: one, 4: oldCf, 5: shAmt, 6: x
            .pure (.ovf .addS .w64) [6, 3],    -- 0: incOf, 1: incZf, 2: zero, 3: incVal, 4: one, 5: oldCf, 6: shAmt, 7: x
            .undef .bool,                      -- 0: undefFlag, 1: incOf, 2: incZf, 3: zero, 4: incVal, 5: one, 6: oldCf, 7: shAmt, 8: x
            .pure (.cmp .eq .w64) [7, 3],      -- 0: cntIsZero, 1: undefFlag, 2: incOf, 3: incZf, 4: zero, 5: incVal, 6: one, 7: oldCf, 8: shAmt, 9: x
            .pure (.bin .shl .w64) [9, 8],     -- 0: shifted, 1: cntIsZero, 2: undefFlag, ..., 5: zero, ..., 8: oldCf, 9: shAmt, 10: x
            .pure (.cmp .slt .w64) [0, 5],     -- 0: newCf, 1: shifted, 2: cntIsZero, 3: undefFlag, ..., 9: oldCf
            .pure (.select .bool) [2, 9, 0] ]  -- 0: shlCf, ..., 4: undefFlag, ..., 10: oldCf
        term := .ret [10, 4, 0] } ]

theorem shape3_flagTriState_wf : ciscFnWf shape3_flagTriState = true := by decide

/-! ### Shape 4: Self-looping string op (`rep movsq`) + overlap semantics proof -/

/-- Shape 4 (`rep movsq`): explicit loop (`blocks[0]` header checking `cnt == 0`, `blocks[1]`
    body loading/storing `.w64` and advancing `dst + 8`, `src + 8`, `cnt - 1`, `blocks[2]` exit). -/
@[expose] def shape4_repMovsq : V4Fn where
  cc := 7
  entry := 0
  blocks :=
    [ -- blocks[0]: header (params: dst, src, cnt -> initial tenv: [0: cnt, 1: src, 2: dst])
      { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 0#64) [],    -- 0: zero, 1: cnt, 2: src, 3: dst
            .pure (.cmp .eq .w64) [1, 0] ]  -- 0: done, 1: zero, 2: cnt, 3: src, 4: dst
        term := .condBr 0 2 [4] 1 [4, 3, 2] },
      -- blocks[1]: loop body (params: dst, src, cnt -> initial tenv: [0: cnt, 1: src, 2: dst])
      { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          [ .load .w64 1,                   -- 0: word, 1: cnt, 2: src, 3: dst
            .store .w64 3 0,                -- store word to [dst]
            .pure (.const .w64 8#64) [],    -- 0: eight, 1: word, 2: cnt, 3: src, 4: dst
            .pure (.bin .add .w64) [4, 0],  -- 0: dst', 1: eight, 2: word, 3: cnt, 4: src, 5: dst
            .pure (.bin .add .w64) [4, 1],  -- 0: src', 1: dst', 2: eight, 3: word, 4: cnt, 5: src, 6: dst
            .pure (.const .w64 1#64) [],    -- 0: one, 1: src', 2: dst', 3: eight, 4: word, 5: cnt, 6: src, 7: dst
            .pure (.bin .sub .w64) [5, 0] ] -- 0: cnt', 1: one, 2: src', 3: dst', ...
        term := .br 0 [3, 2, 0] },
      -- blocks[2]: exit (params: dst)
      { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

theorem shape4_repMovsq_wf : ciscFnWf shape4_repMovsq = true := by decide

/-- Read `n` bytes starting at `off` from a byte buffer. -/
@[expose] def readBytesSlice (buf : List (BitVec 8)) (off n : Nat) : List (BitVec 8) :=
  (buf.drop off).take n

/-- Overwrite `bs.length` bytes starting at `off` in a byte buffer. -/
@[expose] def writeBytesSlice (buf : List (BitVec 8)) (off : Nat) (bs : List (BitVec 8)) :
    List (BitVec 8) :=
  buf.take off ++ bs ++ buf.drop (off + bs.length)

/-- Executable 8-byte-stride `rep movsq` semantics on a byte buffer. -/
@[expose] def execRepMovsq (buf : List (BitVec 8)) (dst src : Nat) : Nat → List (BitVec 8)
  | 0 => buf
  | k + 1 =>
      let w := readBytesSlice buf src 8
      execRepMovsq (writeBytesSlice buf dst w) (dst + 8) (src + 8) k

/-- Executable forward 1-byte-stride copy semantics on a byte buffer. -/
@[expose] def execForwardByteCopy (buf : List (BitVec 8)) (dst src : Nat) : Nat → List (BitVec 8)
  | 0 => buf
  | k + 1 =>
      let b := readBytesSlice buf src 1
      execForwardByteCopy (writeBytesSlice buf dst b) (dst + 1) (src + 1) k

/-- 10-byte fixture buffer witnessing overlapping `rep movsq` vs. forward byte-wise copy. -/
@[expose] def overlapFixtureBuf : List (BitVec 8) :=
  [10#8, 11#8, 12#8, 13#8, 14#8, 15#8, 16#8, 17#8, 18#8, 19#8]

theorem shape4_repMovsq_overlap_result :
    execRepMovsq overlapFixtureBuf 1 0 1 =
      [10#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8, 16#8, 17#8, 19#8] := by
  decide

theorem shape4_bytewise_overlap_result :
    execForwardByteCopy overlapFixtureBuf 1 0 8 =
      [10#8, 10#8, 10#8, 10#8, 10#8, 10#8, 10#8, 10#8, 10#8, 19#8] := by
  decide

/-- Overlapping 8-byte `rep movsq` diverges from forward byte-wise copy, confirming `rep movsq`
    must lower to a stride-8 loop rather than an abstract byte-wise copy intrinsic. -/
theorem shape4_repMovsq_overlap_ne_bytewise :
    execRepMovsq overlapFixtureBuf 1 0 1 ≠ execForwardByteCopy overlapFixtureBuf 1 0 8 := by
  decide

/-! ### Shape 5: Implicit-stack `push`/`pop`/`call`/`ret` -/

/-- Shape 5: explicit frame slot (`alloca 0`) under a calling convention with
    `callerReturnSlot := true`, saving a register across `Op.call` and reloading before `ret`. -/
@[expose] def shape5_implicitStackCall : V4Fn where
  cc := 1
  entry := 0
  allocas := [{ size := 16, align := 8 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: rsi, 1: rdi]
        ops :=
          [ .pure (.allocaAddr 0 0) [],    -- 0: slotPtr, 1: rsi, 2: rdi
            .store .w64 0 2,               -- spill rdi to [alloca 0 + 0]
            .call 10 1 [2, 1],             -- 0: calleeRet, 1: slotPtr, 2: rsi, 3: rdi
            .load .w64 1,                  -- 0: savedRdi, 1: calleeRet, 2: slotPtr, 3: rsi, 4: rdi
            .pure (.bin .add .w64) [1, 0] ] -- 0: sum
        term := .ret [0] } ]

theorem shape5_implicitStackCall_wf : ciscFnWf shape5_implicitStackCall = true := by decide

theorem shape5_uses_callerReturnSlot :
    (ciscCallConvTable.lookup shape5_implicitStackCall.cc).map (·.callerReturnSlot) = some true :=
  rfl

/-! ### Shape 6: Faulting 128-by-64 `div` + `.divOp` leakage -/

/-- Shape 6a: 128-by-64 division asserting both `divisor ≠ 0` and `hi <u divisor` (no quotient
    overflow) before invoking `rawDiv128Step` (`RawTiming.leakInputs`). -/
@[expose] def shape6_div128By64 : V4Fn where
  cc := 6
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .int .w64]
        -- initial tenv: [0: divisor, 1: lo, 2: hi]
        ops :=
          [ .pure (.const .w64 0#64) [],       -- 0: zero, 1: divisor, 2: lo, 3: hi
            .pure (.cmp .ne .w64) [1, 0],      -- 0: divNz, 1: zero, 2: divisor, 3: lo, 4: hi
            .assert 0,                         -- assert divisor ≠ 0
            .pure (.cmp .ult .w64) [4, 2],     -- 0: noOvf, 1: divNz, 2: zero, 3: divisor, 4: lo, 5: hi
            .assert 0,                         -- assert hi <u divisor
            .isaRaw rawDiv128Step [5, 4, 3] ]  -- 0: rem, 1: quot, ...
        term := .ret [1, 0] } ]

/-- Shape 6b: 64-bit unsigned division asserting `divisor ≠ 0` before `CorePureOp.bin .udiv .w64`. -/
@[expose] def shape6_coreUdiv64 : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial tenv: [0: divisor, 1: dividend]
        ops :=
          [ .pure (.const .w64 0#64) [],       -- 0: zero, 1: divisor, 2: dividend
            .pure (.cmp .ne .w64) [1, 0],      -- 0: divNz, 1: zero, 2: divisor, 3: dividend
            .assert 0,                         -- assert divisor ≠ 0
            .pure (.bin .udiv .w64) [3, 2] ]   -- 0: quot
        term := .ret [0] } ]

theorem shape6_div128By64_wf : ciscFnWf shape6_div128By64 = true := by decide
theorem shape6_coreUdiv64_wf : ciscFnWf shape6_coreUdiv64 = true := by decide

/-- `wpOp` on `CorePureOp.bin .udiv .w64` emits `A.emitLeak .traced (.divOp .w64 false a b)` in
    traced mode and collapses to zero leakage (`emp` eliminated) in erased mode. -/
theorem shape6_coreUdiv64_emits_divOp_in_traced {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (a b : BitVec 64) (env : List Val) (k : List Val → Prop_) :
    (wpOp A .traced envCtx cfg ab onExit (.pure (.bin .udiv .w64) [1, 0])
        (.int .w64 b :: .int .w64 a :: env) k =
      A.logic.sepConj (A.emitLeak .traced (.divOp .w64 false a b))
        (k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env))) ∧
    (wpOp A .erased envCtx cfg ab onExit (.pure (.bin .udiv .w64) [1, 0])
        (.int .w64 b :: .int .w64 a :: env) k =
      k (.int .w64 (evalBinOp .udiv .w64 a b) :: .int .w64 b :: .int .w64 a :: env)) := by
  constructor
  · simp [wpOp, BinOp.isDiv, BinOp.isSignedDiv, evalCorePureOp, envGetList, envGet,
      argAt, Val.asInt]
  · rw [wpOp_pure_erased_eq]
    simp [evalCorePureOp, envGetList, envGet, argAt, Val.asInt]

/-! ### Shape 7: Aligned 128-bit vector load (`movaps`/`movdqa` fixture) -/

/-- Shape 7: asserts 16-byte alignment `(addr &&& 15#64) == 0#64` before `Op.load .w128`. -/
@[expose] def shape7_alignedVecLoad128 : V4Fn where
  cc := 3
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        -- initial tenv: [0: addr]
        ops :=
          [ .pure (.const .w64 15#64) [],    -- 0: mask15, 1: addr
            .pure (.bin .and .w64) [1, 0],   -- 0: low4, 1: mask15, 2: addr
            .pure (.const .w64 0#64) [],     -- 0: zero, 1: low4, 2: mask15, 3: addr
            .pure (.cmp .eq .w64) [1, 0],    -- 0: aligned, 1: zero, 2: low4, 3: mask15, 4: addr
            .assert 0,                       -- assert 16-byte alignment
            .load .w128 4 ]                  -- 0: vec (v128)
        term := .ret [0] } ]

theorem shape7_alignedVecLoad128_wf : ciscFnWf shape7_alignedVecLoad128 = true := by decide

/-! ### Shape 8: Syscall killing `rcx` & `r11` + `tlsBase` + `onExit` + whitelist -/

/-- Shape 8: reads `CorePureOp.tlsBase`, issues a 6-argument `Op.syscall`, immediately kills
    `rcx` and `r11` via `Op.undef (.int .w64)`, and returns the `i64` syscall result. -/
@[expose] def shape8_syscallKillAndTls : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        -- initial tenv: [0: a5, 1: a4, 2: a3, 3: a2, 4: a1, 5: a0]
        ops :=
          [ .pure .tlsBase [],                 -- 0: tls, 1: a5, ..., 6: a0
            .pure (.const .w64 1#64) [],       -- 0: nrWrite, 1: tls, 2: a5, ..., 7: a0
            .syscall 0 [7, 6, 5, 4, 3, 2],     -- 0: sysRet, 1: nrWrite, 2: tls, ...
            .undef (.int .w64),                -- 0: killedRcx, 1: sysRet, ...
            .undef (.int .w64) ]               -- 0: killedR11, 1: killedRcx, 2: sysRet, ...
        term := .ret [2] } ]

theorem shape8_syscallKillAndTls_wf : ciscFnWf shape8_syscallKillAndTls = true := by decide

/-- On an exiting syscall (`exit = 60`), `ciscArch.wpSyscall` routes directly to `onExit`. -/
theorem shape8_ciscArch_exit_uses_onExit {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (cfg : CiscCallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (args : List Val) (k : Val → Prop_) :
    (ciscArch L).wpSyscall .erased cfg onExit 60#64 args k =
      L.pure (∀ out : AsmCore.Process.ProcessOutcome, onExit out []) :=
  rfl

/-! ### Bonus WF Check: `Term.switch` (default unreachable) + `Term.unreachable` + `Op.storeExcl` -/

/-- Bonus fixture exercising `Term.switch` with `defaultTarget := none`, `Op.storeExcl`, and
    `Term.unreachable` trap blocks. -/
@[expose] def shape_switch_and_storeExcl : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ -- blocks[0]: switch on idx (params: addr, idx -> initial tenv: [0: idx, 1: addr])
      { params := [.int .w64, .int .w64]
        ops := []
        term := .switch 0 [(1, [1]), (2, [])] none },
      -- blocks[1]: storeExcl arm (params: addr -> initial tenv: [0: addr])
      { params := [.int .w64]
        ops :=
          [ .pure (.const .w64 42#64) [],            -- 0: val42, 1: addr
            .storeExcl .w64 .release 1 0,            -- 0: committed, 1: val42, 2: addr
            .pure (.const .w64 1#64) [],             -- 0: one, 1: committed, ...
            .pure (.const .w64 0#64) [],             -- 0: zero, 1: one, 2: committed, ...
            .pure (.select (.int .w64)) [2, 1, 0] ]  -- 0: status64
        term := .ret [0] },
      -- blocks[2]: trap arm (`udf`/`ud2`/`int3`)
      { params := []
        ops := []
        term := .unreachable } ]

theorem shape_switch_and_storeExcl_wf : ciscFnWf shape_switch_and_storeExcl = true := by decide

end ProofLib.Core.Testing.V4.CiscFixture
