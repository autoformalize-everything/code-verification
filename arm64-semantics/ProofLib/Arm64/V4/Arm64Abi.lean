/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4
public import ProofLib.Core.V4
public import ProofLib.ABI.V2.FnSpecAt
public import ProofLib.Logic.ABI

import ProofLib.Sep.Tactics

/-!
# AArch64 ABI & Shallow Upper-Layer Bridge (`ProofLib.Arm64.V4.Arm64Abi`)

- **Layer / Role**: AArch64 ProofLib V4 upper-layer ABI and shallow-lifting bridge
  (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Scope**:
  1. `Val ↔ AbiVal` and `CallConv Arm64Loc ↔ MachineRegs`/`CallSig` projections, plus
     `CallConvPreserved → CalleeSavedPreserved`/`CalleeSavedPreservedFor` bridges.
  2. `V4CallSpec ↔ CallSpec`/`AbiSpec` conversions and `Arm64EnvCtx` builders.
  3. `Arm64CcCallOk`, `Arm64FnLowerSound` (with `FnRefines` composition), and
     `wpFn → Arm64CcCallOk → AbiCallOk → FnSpecAt` discharge theorems.
  4. Shallow `Origins`, `CallSummary`, `WorldState`, `RegionLift`, and `FlatFallback`
     entry/exit lift combinators.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open AtomSep
open AtomSep.ABI.V2
open _root_.Arm64 (RegWidth)

public section

/-! ## 1. Value & Calling-Convention Projections (`Val ↔ AbiVal`, `CallConv ↔ MachineRegs`/`CallSig`) -/

/-- Project a V4 SSA `Val` to a register-level `AbiVal` (`BitVec 64` or `BitVec 128`). -/
@[expose] def valToAbiVal : Val → AbiVal
  | .int .w64 v => .gpr v
  | .int _ v    => .gpr (v.zeroExtend 64)
  | .v128 v     => .simd v
  | .bool b     => .gpr (if b then 1#64 else 0#64)

/-- Lift a register-level `AbiVal` into a typed V4 SSA `Val`. -/
@[expose] def abiValToVal : Ty → AbiVal → Val
  | .int .w64, v => .int .w64 v.as64
  | .int w,    v => .int w (v.as64.truncate w.bits)
  | .v128,     v => .v128 v.as128
  | .bool,     v => .bool (v.as64 != 0#64)

/-- Width-preserving lift from `AbiVal` to `Val` (`.gpr ↦ .int .w64`, `.simd ↦ .v128`). -/
@[expose] def abiValToValExact : AbiVal → Val
  | .gpr v  => .int .w64 v
  | .simd v => .v128 v

@[simp] theorem abiValToVal_w64_valToAbiVal (v : BitVec 64) :
    abiValToVal (.int .w64) (valToAbiVal (.int .w64 v)) = .int .w64 v := rfl
@[simp] theorem abiValToVal_v128_valToAbiVal (v : BitVec 128) :
    abiValToVal .v128 (valToAbiVal (.v128 v)) = .v128 v := rfl
@[simp] theorem valToAbiVal_abiValToVal_gpr (v : BitVec 64) :
    valToAbiVal (abiValToVal (.int .w64) (.gpr v)) = .gpr v := rfl
@[simp] theorem valToAbiVal_abiValToVal_simd (v : BitVec 128) :
    valToAbiVal (abiValToVal .v128 (.simd v)) = .simd v := rfl
@[simp] theorem valToAbiVal_abiValToValExact (v : AbiVal) :
    valToAbiVal (abiValToValExact v) = v := by cases v <;> rfl
@[simp] theorem abiValToVal_ty (t : Ty) (v : AbiVal) : (abiValToVal t v).ty = t := by
  cases t with | int w => cases w <;> rfl | v128 => rfl | bool => rfl

/-- Read incoming calling-convention argument values from `MachineRegs`. -/
@[expose] def readCallConvArgs (cc : CallConv Arm64Loc) (rb : MachineRegs) : List Val :=
  cc.argLocs.map (Arm64Loc.readMachineRegs rb)

/-- Read outgoing calling-convention return values from `MachineRegs`. -/
@[expose] def readCallConvRets (cc : CallConv Arm64Loc) (rb' : MachineRegs) : List Val :=
  cc.retLocs.map (Arm64Loc.readMachineRegs rb')

@[simp] theorem readCallConvArgs_length (cc : CallConv Arm64Loc) (rb : MachineRegs) :
    (readCallConvArgs cc rb).length = cc.argLocs.length := List.length_map _
@[simp] theorem readCallConvRets_length (cc : CallConv Arm64Loc) (rb' : MachineRegs) :
    (readCallConvRets cc rb').length = cc.retLocs.length := List.length_map _

/-- Write one V4 value into an architectural location of `MachineRegs`. -/
@[expose] def writeMachineRegsLoc (rb : MachineRegs) (loc : Arm64Loc) (v : Val) : MachineRegs :=
  Arm64Loc.writeMachineRegs rb loc v

/-- Write a list of calling-convention locations and corresponding values into `MachineRegs`. -/
@[expose] def writeCallConvLocs (rb : MachineRegs) (locs : List Arm64Loc) (vals : List Val) :
    MachineRegs :=
  Arm64Loc.writeMachineRegsList rb (locs.zip vals)

@[simp] theorem writeCallConvLocs_nil_left (rb : MachineRegs) (vals : List Val) :
    writeCallConvLocs rb [] vals = rb := rfl
@[simp] theorem writeCallConvLocs_nil_right (rb : MachineRegs) (locs : List Arm64Loc) :
    writeCallConvLocs rb locs [] = rb := by cases locs <;> rfl
@[simp] theorem writeCallConvLocs_cons (rb : MachineRegs) (l : Arm64Loc) (ls : List Arm64Loc)
    (v : Val) (vs : List Val) :
    writeCallConvLocs rb (l :: ls) (v :: vs) =
      writeCallConvLocs (writeMachineRegsLoc rb l v) ls vs := rfl

/-- Callee-saved location preservation predicate parameterized by any `CallConv Arm64Loc`. -/
@[expose] def CallConvPreserved (cc : CallConv Arm64Loc) (rb rb' : MachineRegs) : Prop :=
  ∀ loc ∈ cc.preservedLocs, Arm64Loc.readMachineRegs rb' loc = Arm64Loc.readMachineRegs rb loc

namespace CallConvPreserved
@[refl] theorem refl (cc : CallConv Arm64Loc) (rb : MachineRegs) :
    CallConvPreserved cc rb rb := fun _ _ => rfl
theorem trans {cc : CallConv Arm64Loc} {rb₁ rb₂ rb₃ : MachineRegs}
    (h₁ : CallConvPreserved cc rb₁ rb₂) (h₂ : CallConvPreserved cc rb₂ rb₃) :
    CallConvPreserved cc rb₁ rb₃ := fun loc hm => (h₂ loc hm).trans (h₁ loc hm)
theorem of_subset {cc₁ cc₂ : CallConv Arm64Loc} {rb rb' : MachineRegs}
    (hSub : ∀ l ∈ cc₁.preservedLocs, l ∈ cc₂.preservedLocs)
    (hPres : CallConvPreserved cc₂ rb rb') :
    CallConvPreserved cc₁ rb rb' := fun loc hm => hPres loc (hSub loc hm)
end CallConvPreserved

private theorem gpr_eq_of_readMachineRegs {rb rb' : MachineRegs} {n : Fin 31}
    (h : Arm64Loc.readMachineRegs rb' (.x n) = Arm64Loc.readMachineRegs rb (.x n)) :
    rb'.readGpr (BitVec.ofNat 5 n.val) = rb.readGpr (BitVec.ofNat 5 n.val) := by
  simpa [Arm64Loc.readMachineRegs] using h

private theorem vreg_trunc64_eq_of_readMachineRegs {rb rb' : MachineRegs} {n : Fin 32}
    (h : Arm64Loc.readMachineRegs rb' (.v n) = Arm64Loc.readMachineRegs rb (.v n)) :
    (rb'.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
      (rb.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 :=
  congrArg (BitVec.truncate 64) (by simpa [Arm64Loc.readMachineRegs] using h)

private theorem sp_eq_of_readMachineRegs {rb rb' : MachineRegs}
    (h : Arm64Loc.readMachineRegs rb' .sp = Arm64Loc.readMachineRegs rb .sp) :
    rb'.sp = rb.sp := by
  simpa [Arm64Loc.readMachineRegs] using h

/-- Any `CallConv Arm64Loc` preserving `Arm64Loc.aapcs64Preserved` satisfies
    `AtomSep.CalleeSavedPreserved`. -/
theorem calleeSavedPreserved_of_aapcs64Preserved {cc : CallConv Arm64Loc} {rb rb' : MachineRegs}
    (hSub : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hPres : CallConvPreserved cc rb rb') : CalleeSavedPreserved rb rb' := by
  have g := fun loc (hm : loc ∈ Arm64Loc.aapcs64Preserved) => hPres loc (hSub loc hm)
  exact
    { x19_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x19 (by simp [Arm64Loc.aapcs64Preserved]))
      x20_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x20 (by simp [Arm64Loc.aapcs64Preserved]))
      x21_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x21 (by simp [Arm64Loc.aapcs64Preserved]))
      x22_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x22 (by simp [Arm64Loc.aapcs64Preserved]))
      x23_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x23 (by simp [Arm64Loc.aapcs64Preserved]))
      x24_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x24 (by simp [Arm64Loc.aapcs64Preserved]))
      x25_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x25 (by simp [Arm64Loc.aapcs64Preserved]))
      x26_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x26 (by simp [Arm64Loc.aapcs64Preserved]))
      x27_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x27 (by simp [Arm64Loc.aapcs64Preserved]))
      x28_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x28 (by simp [Arm64Loc.aapcs64Preserved]))
      x29_eq := gpr_eq_of_readMachineRegs (g Arm64Loc.x29 (by simp [Arm64Loc.aapcs64Preserved]))
      sp_eq  := sp_eq_of_readMachineRegs  (g .sp          (by simp [Arm64Loc.aapcs64Preserved]))
      d8_eq  := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v8  (by simp [Arm64Loc.aapcs64Preserved]))
      d9_eq  := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v9  (by simp [Arm64Loc.aapcs64Preserved]))
      d10_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v10 (by simp [Arm64Loc.aapcs64Preserved]))
      d11_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v11 (by simp [Arm64Loc.aapcs64Preserved]))
      d12_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v12 (by simp [Arm64Loc.aapcs64Preserved]))
      d13_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v13 (by simp [Arm64Loc.aapcs64Preserved]))
      d14_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v14 (by simp [Arm64Loc.aapcs64Preserved]))
      d15_eq := vreg_trunc64_eq_of_readMachineRegs (g Arm64Loc.v15 (by simp [Arm64Loc.aapcs64Preserved])) }

/-- Flavor-parameterized bridge from `CallConvPreserved` to `CalleeSavedPreservedFor`. -/
theorem calleeSavedPreservedFor_of_preserved {cc : CallConv Arm64Loc}
    {rb rb' : MachineRegs} {flavor : AbiFlavor}
    (hSub : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hX18 : flavor = .fixedX18 → Arm64Loc.x18 ∈ cc.preservedLocs)
    (hPres : CallConvPreserved cc rb rb') : CalleeSavedPreservedFor flavor rb rb' := by
  cases flavor with
  | sysv => exact calleeSavedPreserved_of_aapcs64Preserved hSub hPres
  | fixedX18 =>
      exact ⟨calleeSavedPreserved_of_aapcs64Preserved hSub hPres,
        gpr_eq_of_readMachineRegs (hPres Arm64Loc.x18 (hX18 rfl))⟩

theorem calleeSavedPreserved_of_aapcs64CallConv (gprArgs gprRets vArgs vRets : Nat)
    (usesSret : Bool := false) {rb rb' : MachineRegs}
    (hPres : CallConvPreserved (aapcs64CallConv gprArgs gprRets vArgs vRets usesSret) rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64Preserved (fun _ h => h) hPres

theorem calleeSavedPreserved_of_aapcs64Default {rb rb' : MachineRegs}
    (hPres : CallConvPreserved aapcs64Default rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64CallConv 2 1 0 0 false hPres

theorem calleeSavedPreserved_of_aapcs64Sret (gprArgs : Nat) (vArgs : Nat := 0)
    {rb rb' : MachineRegs} (hPres : CallConvPreserved (aapcs64Sret gprArgs vArgs) rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64CallConv gprArgs 0 vArgs 0 true hPres

private theorem mem_drop_gprs0To29 {args : Nat} (hArgs : args ≤ 3) {n : Fin 31}
    (hn : 18 ≤ n.val) (hn29 : n.val < 30) :
    Arm64Loc.x n ∈ (((List.finRange 31).take 30).map Arm64Loc.x).drop args := by
  have hIdx : n.val - args < ((((List.finRange 31).take 30).map Arm64Loc.x).drop args).length := by
    simp; omega
  have hGet : ((((List.finRange 31).take 30).map Arm64Loc.x).drop args)[n.val - args]'hIdx =
      Arm64Loc.x n := by
    simp only [List.getElem_drop, List.getElem_map, List.getElem_take, List.getElem_finRange]
    congr 1; ext; dsimp; omega
  rw [← hGet]; exact List.getElem_mem hIdx

private theorem outlineAtomic_preserved_sub (argCount : Nat) :
    (∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ (outlineAtomicCallConv argCount).preservedLocs) ∧
    Arm64Loc.x18 ∈ (outlineAtomicCallConv argCount).preservedLocs := by
  have hArgs : max 1 (min argCount 3) ≤ 3 := by omega
  constructor
  · intro l hl
    simp only [outlineAtomicCallConv, mkArm64CallConv, List.mem_append, List.mem_singleton]
    simp only [Arm64Loc.aapcs64Preserved, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl (Or.inl (mem_drop_gprs0To29 hArgs (by decide) (by decide)))
      | exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
      | exact Or.inr rfl
  · simp only [outlineAtomicCallConv, mkArm64CallConv, List.mem_append]
    exact Or.inl (Or.inl (mem_drop_gprs0To29 hArgs (by decide) (by decide)))

/-- Outline-atomic conventions preserve `x3..x29` (including `x18`) and `v0..v31`, satisfying
    `CalleeSavedPreservedFor` under both `.sysv` and `.fixedX18`. -/
theorem calleeSavedPreservedFor_of_outlineAtomicCallConv (argCount : Nat) (flavor : AbiFlavor)
    {rb rb' : MachineRegs} (hPres : CallConvPreserved (outlineAtomicCallConv argCount) rb rb') :
    CalleeSavedPreservedFor flavor rb rb' :=
  let ⟨hSub, hX18⟩ := outlineAtomic_preserved_sub argCount
  calleeSavedPreservedFor_of_preserved hSub (fun _ => hX18) hPres

theorem calleeSavedPreserved_of_outlineAtomicCallConv (argCount : Nat) {rb rb' : MachineRegs}
    (hPres : CallConvPreserved (outlineAtomicCallConv argCount) rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreservedFor_of_outlineAtomicCallConv argCount .sysv hPres

theorem calleeSavedPreserved_of_customKernel2PtrCallConv {rb rb' : MachineRegs}
    (hPres : CallConvPreserved customKernel2PtrCallConv rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64Preserved (fun _ h => h) hPres

theorem calleeSavedPreserved_of_customKernel3PtrCallConv {rb rb' : MachineRegs}
    (hPres : CallConvPreserved customKernel3PtrCallConv rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64Preserved (fun _ h => h) hPres

theorem calleeSavedPreserved_of_customSimd3PtrCallConv {rb rb' : MachineRegs}
    (hPres : CallConvPreserved customSimd3PtrCallConv rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64Preserved (fun _ h => h) hPres

theorem calleeSavedPreserved_of_customSimdCoreCallConv {rb rb' : MachineRegs}
    (hPres : CallConvPreserved customSimdCoreCallConv rb rb') :
    CalleeSavedPreserved rb rb' := calleeSavedPreserved_of_aapcs64Preserved (fun _ h => h) hPres

/-- Map a V4 `Arm64Loc` into an ABI V2 `RegLoc` (`x0..x7`, `x8` as `.sret`, `v0..v7`). -/
@[expose] def arm64LocToRegLoc? : Arm64Loc → Option RegLoc
  | .x n => if h : n.val < 8 then some (.x ⟨n.val, h⟩) else if n.val == 8 then some .sret else none
  | .v n => if h : n.val < 8 then some (.v ⟨n.val, h⟩) else none
  | _ => none

@[expose] def callConvToCallSigAux (stackNeed : Nat) (flavor : AbiFlavor) :
    Option (List RegLoc) → Option (List RegLoc) → Option CallSig
  | some argLocs, some retLocs =>
      some { argLocs := argLocs, retLocs := retLocs, stackNeed := stackNeed, flavor := flavor }
  | _, _ => none

/-- Project a V4 `CallConv Arm64Loc` into an ABI V2 `CallSig` when all argument and return
    locations lie in `{x0..x8, v0..v7}`. -/
@[expose] def callConvToCallSig? (cc : CallConv Arm64Loc) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : Option CallSig :=
  callConvToCallSigAux stackNeed flavor
    (cc.argLocs.mapM arm64LocToRegLoc?) (cc.retLocs.mapM arm64LocToRegLoc?)

/-- Exact `CallSig` matching `aapcs64Sret gprArgs 0` (`x0..x(gprArgs-1), x8` args, void ret). -/
@[expose] def aapcs64SretCallSig (gprArgs : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs := RegLoc.gprs gprArgs ++ [.sret]; retLocs := []
  stackNeed := stackNeed; flavor := flavor

/-- Exact `CallSig` matching `customSimdCoreCallConv` (`v0, x2` args, `v0` ret). -/
@[expose] def customSimdCoreCallSig (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs := [.v ⟨0, by omega⟩, .x ⟨2, by omega⟩]; retLocs := [.v ⟨0, by omega⟩]
  stackNeed := stackNeed; flavor := flavor

@[simp] theorem callConvToCallSig?_aapcs64Default (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? aapcs64Default stackNeed flavor = some (CallSig.c 2 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_aapcs64Sret0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (aapcs64Sret 0) stackNeed flavor = some (CallSig.sret 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_aapcs64Sret2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (aapcs64Sret 2) stackNeed flavor = some (aapcs64SretCallSig 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_outlineAtomic1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (outlineAtomicCallConv 1) stackNeed flavor = some (CallSig.c 1 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_outlineAtomic2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (outlineAtomicCallConv 2) stackNeed flavor = some (CallSig.c 2 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_outlineAtomic3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (outlineAtomicCallConv 3) stackNeed flavor = some (CallSig.c 3 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_customKernel2Ptr (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? customKernel2PtrCallConv stackNeed flavor = some (CallSig.c 2 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_customKernel3Ptr (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? customKernel3PtrCallConv stackNeed flavor = some (CallSig.c 3 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_customSimd3Ptr (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? customSimd3PtrCallConv stackNeed flavor = some (CallSig.c 3 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_customSimdCore (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? customSimdCoreCallConv stackNeed flavor = some (customSimdCoreCallSig stackNeed flavor) := rfl

private theorem valToAbiVal_readMachineRegs_of_regLoc {loc : Arm64Loc} {rl : RegLoc}
    (rb : MachineRegs) (h : arm64LocToRegLoc? loc = some rl) :
    valToAbiVal (Arm64Loc.readMachineRegs rb loc) = rl.read rb := by
  cases loc with
  | x n =>
      rcases n with ⟨k, hk⟩; simp only [arm64LocToRegLoc?] at h
      split at h
      · injection h with hrl; subst hrl
        match k, ‹k < 8› with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · split at h
        · rename_i heq; have hk8 : k = 8 := by simpa using heq
          subst hk8; injection h with hrl; subst hrl; rfl
        · cases h
  | v n =>
      rcases n with ⟨k, hk⟩; simp only [arm64LocToRegLoc?] at h
      split at h
      · injection h with hrl; subst hrl
        match k, ‹k < 8› with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · cases h
  | sp | flagN | flagZ | flagC | flagV => simp [arm64LocToRegLoc?] at h

private theorem abiValToValExact_readRegLoc_of_regLoc {loc : Arm64Loc} {rl : RegLoc}
    (rb : MachineRegs) (h : arm64LocToRegLoc? loc = some rl) :
    abiValToValExact (rl.read rb) = Arm64Loc.readMachineRegs rb loc := by
  rw [← valToAbiVal_readMachineRegs_of_regLoc rb h]
  cases loc with
  | x _ | v _ => rfl
  | sp | flagN | flagZ | flagC | flagV => simp [arm64LocToRegLoc?] at h

private theorem map_of_mapM {α : Type} {f : Arm64Loc → α} {g : RegLoc → α}
    (hStep : ∀ l rl, arm64LocToRegLoc? l = some rl → f l = g rl) :
    ∀ {locs : List Arm64Loc} {rls : List RegLoc},
      locs.mapM arm64LocToRegLoc? = some rls → locs.map f = rls.map g
  | [], rls, h => by cases h; rfl
  | l :: ls, rls, h => by
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases h1 : arm64LocToRegLoc? l with
      | none => rw [h1] at h; cases h
      | some rl =>
          rw [h1] at h
          cases h2 : ls.mapM arm64LocToRegLoc? with
          | none => rw [h2] at h; cases h
          | some rls' =>
              rw [h2] at h; injection h with hrls; subst hrls
              simp only [List.map_cons, hStep l rl h1, map_of_mapM hStep h2]

private theorem callConvToCallSig?_unpack {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) :
    cc.argLocs.mapM arm64LocToRegLoc? = some sig.argLocs ∧
    cc.retLocs.mapM arm64LocToRegLoc? = some sig.retLocs ∧
    sig.stackNeed = stackNeed ∧ sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? with
  | none => rw [hA] at hSig; cases hSig
  | some aLocs =>
      rw [hA] at hSig
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? with
      | none => rw [hR] at hSig; cases hSig
      | some rLocs =>
          rw [hR] at hSig; dsimp only [callConvToCallSigAux] at hSig
          injection hSig with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `readCallConvArgs` mapped by `valToAbiVal` agrees identically with `CallSig.readArgs`. -/
theorem readCallConvArgs_map_valToAbiVal_eq {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (rb : MachineRegs) :
    (readCallConvArgs cc rb).map valToAbiVal = sig.readArgs rb := by
  rw [readCallConvArgs, List.map_map]
  exact map_of_mapM (fun _ _ h => valToAbiVal_readMachineRegs_of_regLoc rb h)
    (callConvToCallSig?_unpack hSig).1

/-- `readCallConvRets` mapped by `valToAbiVal` agrees identically with `CallSig.readRets`. -/
theorem readCallConvRets_map_valToAbiVal_eq {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (rb' : MachineRegs) :
    (readCallConvRets cc rb').map valToAbiVal = sig.readRets rb' := by
  rw [readCallConvRets, List.map_map]
  exact map_of_mapM (fun _ _ h => valToAbiVal_readMachineRegs_of_regLoc rb' h)
    (callConvToCallSig?_unpack hSig).2.1

/-! ## 2. `V4CallSpec` ↔ `CallSpec` / `AbiSpec` Conversions & `Arm64EnvCtx` Builders -/

/-- Lift an ABI V2 `CallSpec` into a V4 `V4CallSpec` under calling convention `ccId`. -/
@[expose] def V4CallSpec.ofCallSpec (ccId : CallConvId) (spec : CallSpec) : V4CallSpec SepProp where
  cc   := ccId
  pre  := fun args => spec.pre (args.map valToAbiVal)
  post := fun args rets => spec.post (args.map valToAbiVal) (rets.map valToAbiVal)

/-- Lower a V4 `V4CallSpec` into an ABI V2 `CallSpec` under signature `sig`. -/
@[expose] def V4CallSpec.toCallSpec (sig : CallSig) (spec : V4CallSpec SepProp) : CallSpec where
  sig  := sig
  pre  := fun args => spec.pre (args.map abiValToValExact)
  post := fun args rets => spec.post (args.map abiValToValExact) (rets.map abiValToValExact)

/-- Lower any V4 `V4CallSpec` into a V1 `AbiSpec` under an arbitrary `CallConv Arm64Loc`
    (covering custom `.S` conventions and `outlineAtomicCallConv` without `RegLoc` restrictions). -/
@[expose] def V4CallSpec.toAbiSpec (cc : CallConv Arm64Loc) (stackNeed : Nat := 0)
    (spec : V4CallSpec SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre       := fun rb => spec.pre (readCallConvArgs cc rb)
  post      := fun rb rb' => spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')

/-- Lift a V1 `AbiSpec` into a V4 `V4CallSpec` by populating calling-convention locations into
    a fresh `MachineRegs` record. -/
@[expose] def V4CallSpec.ofAbiSpec (ccId : CallConvId) (cc : CallConv Arm64Loc)
    (abi : AbiSpec) : V4CallSpec SepProp where
  cc   := ccId
  pre  := fun args => abi.pre (writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    abi.post (writeCallConvLocs {} cc.argLocs args) (writeCallConvLocs {} cc.retLocs rets)

theorem V4CallSpec.toCallSpec_ofCallSpec (ccId : CallConvId) (spec : CallSpec) :
    V4CallSpec.toCallSpec spec.sig (V4CallSpec.ofCallSpec ccId spec) = spec := by
  cases spec with
  | mk sig pre post =>
      simp only [V4CallSpec.toCallSpec, V4CallSpec.ofCallSpec]
      congr 1
      · funext args; simp [List.map_map, Function.comp_def]
      · funext args rets; simp [List.map_map, Function.comp_def]

theorem V4CallSpec.toCallSpec_toAbiSpec_eq {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (spec : V4CallSpec SepProp) :
    (V4CallSpec.toCallSpec sig spec).toAbiSpec = V4CallSpec.toAbiSpec cc stackNeed spec := by
  rcases callConvToCallSig?_unpack hSig with ⟨hA, hR, hNeed, _⟩
  have hArgs : ∀ rb, (sig.readArgs rb).map abiValToValExact = readCallConvArgs cc rb := fun rb => by
    rw [CallSig.readArgs, List.map_map]
    exact (map_of_mapM (fun _ _ h => (abiValToValExact_readRegLoc_of_regLoc rb h).symm) hA).symm
  have hRets : ∀ rb', (sig.readRets rb').map abiValToValExact = readCallConvRets cc rb' := fun rb' => by
    rw [CallSig.readRets, List.map_map]
    exact (map_of_mapM (fun _ _ h => (abiValToValExact_readRegLoc_of_regLoc rb' h).symm) hR).symm
  simp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, V4CallSpec.toAbiSpec, hNeed]
  congr 1
  · funext rb; exact congrArg spec.pre (hArgs rb)
  · funext rb rb'; rw [hArgs rb, hRets rb']

/-- Construct an empty `Arm64EnvCtx` with the given symbol address resolver and convention table. -/
@[expose] def Arm64EnvCtx.empty (symAddr : SymId → BitVec 64)
    (callConvs : CallConvTable Arm64Loc := arm64DefaultCallConvTable) : Arm64EnvCtx where
  symAddr := symAddr; calls := fun _ _ _ => False; callsInd := fun _ _ _ => False
  callConvs := callConvs

/-- Register a direct symbol call specification `(sym, cc, spec)` in `Arm64EnvCtx`. -/
@[expose] def Arm64EnvCtx.withCall (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with calls := fun s c sp => (s = sym ∧ c = cc ∧ sp = spec) ∨ env.calls s c sp }

theorem Arm64EnvCtx.withCall_hasCall_self (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall (env.withCall sym cc spec) sym cc spec := Or.inl ⟨rfl, rfl, rfl⟩

theorem Arm64EnvCtx.withCall_hasCall_prev {env : Arm64EnvCtx} {sym sym' : SymId}
    {cc cc' : CallConvId} {spec spec' : V4CallSpec SepProp}
    (h : arm64V4Arch.hasCall env sym' cc' spec') :
    arm64V4Arch.hasCall (env.withCall sym cc spec) sym' cc' spec' := Or.inr h

/-- Register an indirect function-pointer call specification `(tgt, cc, spec)` in `Arm64EnvCtx`. -/
@[expose] def Arm64EnvCtx.withCallInd (env : Arm64EnvCtx) (tgt : BitVec 64) (cc : CallConvId)
    (spec : V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with callsInd := fun a c sp => (a = tgt ∧ c = cc ∧ sp = spec) ∨ env.callsInd a c sp }

theorem Arm64EnvCtx.withCallInd_hasCallInd_self (env : Arm64EnvCtx) (tgt : BitVec 64)
    (cc : CallConvId) (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd (env.withCallInd tgt cc spec) tgt cc spec := Or.inl ⟨rfl, rfl, rfl⟩

theorem Arm64EnvCtx.withCallInd_hasCallInd_prev {env : Arm64EnvCtx} {tgt tgt' : BitVec 64}
    {cc cc' : CallConvId} {spec spec' : V4CallSpec SepProp}
    (h : arm64V4Arch.hasCallInd env tgt' cc' spec') :
    arm64V4Arch.hasCallInd (env.withCallInd tgt cc spec) tgt' cc' spec' := Or.inr h

/-! ## 3. General Calling-Convention Contract (`Arm64CcCallOk`) & `wpFn → AbiCallOk`/`FnSpecAt` -/

/-- General AArch64 procedure-call contract parameterized by any `CallConv Arm64Loc`, preserving
    every location in `cc.preservedLocs`. -/
@[expose] def Arm64CcCallOk (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (spec : V4CallSpec SepProp) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat), rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    Reaches onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))

/-- Discharge V1 `AtomSep.AbiCallOk` from `Arm64CcCallOk` for any ABI flavor implied by `cc`. -/
theorem abiCallOk_of_arm64CcCallOk {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {spec : V4CallSpec SepProp} {flavor : AbiFlavor}
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hok : Arm64CcCallOk onExit entry ctx cc stackNeed spec) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    (hok rb cap hsp hcap)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_left _ (pure_elim fun h => pure_intro (hPres rb rb' h))

/-- Discharge persistent ABI V2 `FnSpecAt` from `Arm64CcCallOk`. -/
theorem fnSpecAt_of_arm64CcCallOk {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hok : Arm64CcCallOk onExit entry ctx cc stackNeed spec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_arm64CcCallOk hPres hok

theorem fnSpecAt_of_arm64CcCallOk_default {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {spec : V4CallSpec SepProp} (hok : Arm64CcCallOk onExit entry ctx aapcs64Default stackNeed spec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv) spec) :=
  fnSpecAt_of_arm64CcCallOk (callConvToCallSig?_aapcs64Default stackNeed .sysv)
    (fun _ _ h => calleeSavedPreserved_of_aapcs64Default h) hok

theorem fnSpecAt_of_arm64CcCallOk_sret {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {spec : V4CallSpec SepProp} (hok : Arm64CcCallOk onExit entry ctx (aapcs64Sret 2) stackNeed spec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 stackNeed .sysv) spec) :=
  fnSpecAt_of_arm64CcCallOk (callConvToCallSig?_aapcs64Sret2 stackNeed .sysv)
    (fun _ _ h => calleeSavedPreserved_of_aapcs64Sret 2 0 h) hok

theorem abiCallOk_of_arm64CcCallOk_outlineAtomic {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} (argCount : Nat) (flavor : AbiFlavor) {stackNeed : Nat}
    {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx (outlineAtomicCallConv argCount) stackNeed spec) :
    AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec (outlineAtomicCallConv argCount) stackNeed spec) flavor :=
  abiCallOk_of_arm64CcCallOk
    (fun _ _ h => calleeSavedPreservedFor_of_outlineAtomicCallConv argCount flavor h) hok

theorem fnSpecAt_of_arm64CcCallOk_outlineAtomic2 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] (flavor : AbiFlavor) {stackNeed : Nat}
    {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx (outlineAtomicCallConv 2) stackNeed spec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed flavor) spec) :=
  fnSpecAt_of_arm64CcCallOk (callConvToCallSig?_outlineAtomic2 stackNeed flavor)
    (fun _ _ h => calleeSavedPreservedFor_of_outlineAtomicCallConv 2 flavor h) hok

theorem abiCallOk_of_arm64CcCallOk_customKernel2Ptr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat} {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx customKernel2PtrCallConv stackNeed spec) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec customKernel2PtrCallConv stackNeed spec) .sysv :=
  abiCallOk_of_arm64CcCallOk (fun _ _ h => calleeSavedPreserved_of_customKernel2PtrCallConv h) hok

theorem abiCallOk_of_arm64CcCallOk_customKernel3Ptr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat} {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx customKernel3PtrCallConv stackNeed spec) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec customKernel3PtrCallConv stackNeed spec) .sysv :=
  abiCallOk_of_arm64CcCallOk (fun _ _ h => calleeSavedPreserved_of_customKernel3PtrCallConv h) hok

theorem abiCallOk_of_arm64CcCallOk_customSimd3Ptr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat} {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx customSimd3PtrCallConv stackNeed spec) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec customSimd3PtrCallConv stackNeed spec) .sysv :=
  abiCallOk_of_arm64CcCallOk (fun _ _ h => calleeSavedPreserved_of_customSimd3PtrCallConv h) hok

theorem abiCallOk_of_arm64CcCallOk_customSimdCore {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat} {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx customSimdCoreCallConv stackNeed spec) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec customSimdCoreCallConv stackNeed spec) .sysv :=
  abiCallOk_of_arm64CcCallOk (fun _ _ h => calleeSavedPreserved_of_customSimdCoreCallConv h) hok

theorem fnSpecAt_of_arm64CcCallOk_customSimdCore {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx customSimdCoreCallConv stackNeed spec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (customSimdCoreCallSig stackNeed .sysv) spec) :=
  fnSpecAt_of_arm64CcCallOk (callConvToCallSig?_customSimdCore stackNeed .sysv)
    (fun _ _ h => calleeSavedPreserved_of_customSimdCoreCallConv h) hok

/-- Soundness certificate connecting a lowered V4 function `fn` (`wpFn` in `.erased` mode) to
    AArch64 machine `Reaches` at `entry` under calling convention `cc`. -/
@[expose] def Arm64FnLowerSound (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  ∀ (onExit : AsmCore.Process.ProcessOutcome → Prop) (rb : MachineRegs) (cap : Nat)
    (post tailPost : List Val → SepProp), rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          wpFn arm64V4Arch .erased envCtx cfg fn ab post tailPost
            (fun out _ => onExit out) (readCallConvArgs cc rb))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Compose an `.erased` `FnRefines` optimization pass with `Arm64FnLowerSound`. -/
theorem Arm64FnLowerSound.of_refines {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fnHi fnLo : V4Fn} (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefines arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fnLo) :
    Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fnHi := by
  intro onExit rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := hLower onExit rb cap post tailPost hsp hcap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFn arm64V4Arch .erased envCtx cfg fnHi ab post tailPost
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFn arm64V4Arch .erased envCtx cfg fnLo ab post tailPost
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx cfg ab post tailPost (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hStep))))

/-- Lift a V4 `wpFn` proof into `Arm64CcCallOk` via `Arm64FnLowerSound`. -/
theorem arm64CcCallOk_of_wpFn {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFn arm64V4Arch .erased envCtx cfg fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    Arm64CcCallOk onExit entry ctx cc stackNeed spec := by
  intro rb cap hsp hcap
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hReach⟩ := hLower onExit rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hWp args ab))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift a V4 `wpFn` proof directly into V1 `AtomSep.AbiCallOk`. -/
theorem abiCallOk_of_wpFn {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFn arm64V4Arch .erased envCtx cfg fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_arm64CcCallOk hPres (arm64CcCallOk_of_wpFn hLower hWp)

/-- Lift a V4 `wpFn` proof directly into persistent ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_wpFn {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFn arm64V4Arch .erased envCtx cfg fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_arm64CcCallOk hSig hPres (arm64CcCallOk_of_wpFn hLower hWp)

/-! ## 4. Shallow `Origins` / `CallSummary` / `WorldState` / `RegionLift` / `FlatFallback` Combinators -/

@[expose] def sliceExtentAux (s : Shallow.Slice) : Option (Option Shallow.Origin) → Shallow.Extent
  | some (some o) => ⟨o.ext.base + BitVec.ofNat 64 s.off, s.len⟩
  | _             => ⟨0#64, s.len⟩

/-- Resolve the concrete address extent `(base + s.off, s.len)` of slice `s` in `os`. -/
@[expose] def sliceExtent (os : Shallow.Origins) (s : Shallow.Slice) : Shallow.Extent :=
  sliceExtentAux s os[s.origin]?

/-- Resolve the list of concrete slice extents for `σ` in `os`. -/
@[expose] def sliceExtents (os : Shallow.Origins) (σ : List Shallow.Slice) : List Shallow.Extent :=
  σ.map (sliceExtent os)

@[simp] theorem sliceExtents_length (os : Shallow.Origins) (σ : List Shallow.Slice) :
    (sliceExtents os σ).length = σ.length := List.length_map _

theorem sliceExtent_of_resolves {os : Shallow.Origins} {addr : BitVec 64} {n : Nat}
    {s : Shallow.Slice} (h : Shallow.Resolves os addr n s) : sliceExtent os s = ⟨addr, n⟩ := by
  rcases h with ⟨hlen, o, ho, _, _, haddr⟩
  simp [sliceExtent, sliceExtentAux, ho, hlen, haddr]

/-- Package a shallow `CallSummary` instantiated at `(st, σ)` as a `V4CallSpec AtomSep.SepProp`
    so callers holding `Shallow.interp st ∗ F` can invoke `v4_call_with`, frame untouched origins
    with `v4_frame`, and rewrite updated slices with `v4_origin_rw`. -/
@[expose] def V4CallSpec.ofShallowSummaryAt (ccId : CallConvId)
    (S : Shallow.CallSummary RegWidth) (st : Shallow.MemState) (σ : List Shallow.Slice) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    ⌜Shallow.InstOk st S σ ∧ S.pre args (sliceExtents st.origins σ) (σ.map st.readSlice)⌝ ∗
    Shallow.interp st
  post := fun args rets =>
    ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
      ⌜S.post args (sliceExtents st.origins σ) (σ.map st.readSlice) rets outs fresh⌝ ∗
      Shallow.interp (st.applyCall S.params σ outs S.consumed fresh)

/-- Package a shallow `CallSummary` over `Shallow.WorldState U` as a `V4CallSpec AtomSep.SepProp`,
    automatically framing user-defined state `w.user` across the call via `Shallow.interpWorld`. -/
@[expose] def V4CallSpec.ofShallowWorldAt {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) (S : Shallow.CallSummary RegWidth)
    (w : Shallow.WorldState U) (σ : List Shallow.Slice) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    ⌜Shallow.InstOk w.mem S σ ∧ S.pre args (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice)⌝ ∗
    Shallow.interpWorld spec w
  post := fun args rets =>
    ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
      ⌜S.post args (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice) rets outs fresh⌝ ∗
      Shallow.interpWorld spec (w.withMem (w.mem.applyCall S.params σ outs S.consumed fresh))

/-- Package a user-state-updating `Shallow.WorldCallSummary` over `Shallow.WorldState U` as a
    `V4CallSpec AtomSep.SepProp`, threading both `w.mem` (via `applyCall`) and `w.user ↦ u'`
    across the call through `Shallow.interpWorld`. -/
@[expose] def V4CallSpec.ofWorldSummaryAt {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) (S : Shallow.WorldCallSummary U RegWidth)
    (w : Shallow.WorldState U) (σ : List Shallow.Slice) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    ⌜S.instOk w σ ∧
      S.pre args (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice) w.user⌝ ∗
    Shallow.interpWorld spec w
  post := fun args rets =>
    ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes), ∃ₛ u' : U,
      ⌜S.post args (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice) w.user
        rets outs fresh u'⌝ ∗
      Shallow.interpWorld spec ⟨w.mem.applyCall S.params σ outs S.consumed fresh, u'⟩

/-- Entry/exit combinator lifting a whole-function `Shallow.RegionLift` to `wpFn arm64V4Arch`
    in either `.erased` or `.traced` leakage mode. -/
theorem arm64WpFn_of_regionLift {U : Type} {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {spec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLift : Shallow.RegionLift arm64V4Arch lm envCtx cfg fn ab post tailPost onExit
      spec rv pre exitPost)
    {args : List Val} {w : Shallow.WorldState U} {F : SepProp} (hPre : pre args w) :
    (Shallow.interpWorld spec w ∗ F) ⊢
      wpFn arm64V4Arch lm envCtx cfg fn ab post tailPost onExit args :=
  Shallow.wpFn_of_regionLift hEntry hExits hLift hPre

/-- One-step shallow lift from `Shallow.RegionLift` + `Arm64FnLowerSound` to `Arm64CcCallOk`. -/
theorem arm64CcCallOk_of_regionLift {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLift arm64V4Arch .erased envCtx cfg fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv pre exitPost) :
    Arm64CcCallOk onExit entry ctx cc stackNeed callSpec := by
  refine arm64CcCallOk_of_wpFn hLower (fun args ab => Entails.trans (hPre args)
    (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (arm64WpFn_of_regionLift hEntry hExits (hLift args ab) hPreW)

/-- One-step shallow lift from `Shallow.RegionLift` + `Arm64FnLowerSound` to V1 `AbiCallOk`. -/
theorem abiCallOk_of_regionLift {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView} {pre : List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLift arm64V4Arch .erased envCtx cfg fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv pre exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor :=
  abiCallOk_of_arm64CcCallOk hPres (arm64CcCallOk_of_regionLift hEntry hExits hLower hPre hLift)

/-- One-step shallow lift from `Shallow.RegionLift` + `Arm64FnLowerSound` to persistent `FnSpecAt`. -/
theorem fnSpecAt_of_regionLift {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView} {pre : List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLift arm64V4Arch .erased envCtx cfg fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv pre exitPost) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) :=
  fnSpecAt_of_arm64CcCallOk hSig hPres (arm64CcCallOk_of_regionLift hEntry hExits hLower hPre hLift)

/-- Entry lift for allocator-carving functions: carves `[off, off + n)` out of a `FlatSlab` into
    a fresh mutable `Origin` in `Origins` and delegates directly to `wpFn arm64V4Arch`. -/
theorem arm64WpFn_of_flatFallback_carve {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {s : Shallow.FlatSlab}
    {off n : Nat} (h : off + n ≤ s.len) {F : SepProp}
    (hBody :
      let c := s.carve off n h
      let o : Shallow.Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
      (Shallow.interp (st.alloc o c.2.1.toBytes).1 ∗ (c.1.interp ∗ c.2.2.interp) ∗ F) ⊢
        wpFn arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs) :
    (Shallow.interp st ∗ s.interp ∗ F) ⊢
      wpFn arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs := by
  have hCarve : (Shallow.interp st ∗ s.interp) ⊢
      (Shallow.interp (st.alloc ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
          (s.carve off n h).2.1.toBytes).1 ∗
        ((s.carve off n h).1.interp ∗ (s.carve off n h).2.2.interp)) :=
    Shallow.interp_malloc_carve st s off n h
  dsimp only at hBody
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left F hCarve) (Entails.trans (by sep_perm) hBody))

/-- Scoped entry/exit lift for raw-pointer functions: opens mutable origin `oid` into a `FlatSlab`
    while framing `st.free oid`, runs `wpFn`, and re-folds any returned `FlatSlab` `s'` (with
    `s'.base = o.ext.base`) back into `st.writeOrigin oid s'.toBytes`. -/
theorem arm64WpFn_of_flatFallback_scoped {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {oid : Shallow.OriginId} {o : Shallow.Origin}
    {F : SepProp} {postRets tailRets : List Val → Shallow.FlatSlab → SepProp}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64)
    (hBody :
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp ∗
        Shallow.interp (st.free oid) ∗ F) ⊢
        wpFn arm64V4Arch lm envCtx cfg fn ab
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ postRets rets s')
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ tailRets rets s')
          onExit entryArgs) :
    (Shallow.interp st ∗ F) ⊢
      wpFn arm64V4Arch lm envCtx cfg fn ab
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ postRets rets s')
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ tailRets rets s')
        onExit entryArgs := by
  have hOpen : Shallow.interp st =
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp ∗
        Shallow.interp (st.free oid)) := by
    rw [Shallow.interp_free_eq ho, hmut]
    exact congrArg (fun p => p ∗ Shallow.interp (st.free oid))
      (Shallow.interp_mmap_slab_eq o.ext.base (st.bytes oid) hnw)
  have hFold : ∀ (R : List Val → Shallow.FlatSlab → SepProp) (rets : List Val),
      (∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
        s'.interp ∗ Shallow.interp (st.free oid) ∗ R rets s') ⊢
      (∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
        Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ R rets s') := fun R rets =>
    sepExists_elim fun s' => pure_sepConj_elim_left fun hbase => by
      have hEq : (Shallow.interp (st.free oid) ∗ s'.interp) =
          Shallow.interp (st.writeOrigin oid s'.toBytes) :=
        Shallow.interp_flat_to_origin_eq ho hmut s' hbase
      refine Entails.trans ?_ (sepExists_intro _ s')
      exact pure_sepConj_intro_left hbase
        (Entails.trans (by sep_perm) (sepConj_mono_left (R rets s') (Entails.of_eq hEq)))
  refine Entails.trans ?_ (wpFn_mono arm64V4Arch lm envCtx cfg fn ab
    (hFold postRets) (hFold tailRets) (fun _ _ h => h) entryArgs)
  rw [hOpen]; exact Entails.trans (by sep_perm) hBody

/-- Entry lift for deallocating a mutable origin back into surrounding prefix/suffix `FlatSlab`s
    before continuing with `wpFn arm64V4Arch`. -/
theorem arm64WpFn_of_flatFallback_absorb {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {oid : Shallow.OriginId} {o : Shallow.Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized)
    (pre suf : Shallow.FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) {F : SepProp}
    (hBody :
      let hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
      let merged := pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
      (Shallow.interp (st.free oid) ∗ merged.interp ∗ F) ⊢
        wpFn arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs) :
    (Shallow.interp st ∗ (pre.interp ∗ suf.interp) ∗ F) ⊢
      wpFn arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs := by
  have hAbs : (Shallow.interp st ∗ (pre.interp ∗ suf.interp)) ⊢
      (Shallow.interp (st.free oid) ∗
        (pre.absorb (st.bytes oid) suf (by rw [hws oid o ho]; exact hsuf)
          (by rw [hws oid o ho]; omega)).interp) :=
    Shallow.interp_free_absorb ho hmut hws pre suf hbase hsuf hnw
  dsimp only at hBody
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left F hAbs) (Entails.trans (by sep_perm) hBody))

/-! ## 5. Cyclic Total-Correctness Lowering (`Arm64FnLowerSoundTerm`) & `RegionLiftTerm` -/

/-- Uninitialized byte ownership for all stack allocas declared in `allocas`, plus non-wrap
    bounds `(ab i).toNat + d.size ≤ 2^64` for every slot. -/
@[expose] def allocaResAux (idx : Nat) : List AllocaSlot → (AllocaId → BitVec 64) → SepProp
  | [], _ => emp
  | d :: rest, ab =>
      ⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗
        allocaResAux (idx + 1) rest ab

@[expose] def allocaRes (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : SepProp :=
  allocaResAux 0 allocas ab

@[simp] theorem allocaRes_nil (ab : AllocaId → BitVec 64) : allocaRes [] ab = emp := rfl

@[simp] theorem allocaRes_singleton (d : AllocaSlot) (ab : AllocaId → BitVec 64) :
    allocaRes [d] ab = (⌜(ab 0).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) d.size ∗ emp) := rfl

/-- Cyclic total-correctness soundness certificate connecting a lowered V4 function `fn`
    (`wpFnTerm` in `.erased` mode, with automatic stack-alloca carving/reclamation) to
    AArch64 machine `Reaches` at `entry` under calling convention `cc`. -/
@[expose] def Arm64FnLowerSoundTerm (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  ∀ (onExit : AsmCore.Process.ProcessOutcome → Prop) (rb : MachineRegs) (cap : Nat)
    (post tailPost : List Val → SepProp), rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
              (fun rets => allocaRes fn.allocas ab ∗ post rets)
              (fun rets => allocaRes fn.allocas ab ∗ tailPost rets)
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64FnLowerSoundTerm`. -/
theorem Arm64FnLowerSoundTerm.of_refines {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fnHi fnLo : V4Fn} (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64FnLowerSoundTerm entry ctx envCtx cfg cc stackNeed fnLo) :
    Arm64FnLowerSoundTerm entry ctx envCtx cfg cc stackNeed fnHi := by
  intro onExit rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := hLower onExit rb cap post tailPost hsp hcap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx cfg fnHi ab
      (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
      (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fnLo ab
        (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
        (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx cfg ab
      (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
      (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx cfg fnHi ab
          (fun rets => allocaRes fnHi.allocas ab ∗ post rets)
          (fun rets => allocaRes fnHi.allocas ab ∗ tailPost rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx cfg fnLo ab
          (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
          (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) hStep
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift a cyclic `wpFnTerm` proof (with alloca ownership) into `Arm64CcCallOk`. -/
theorem arm64CcCallOk_of_wpFnTerm {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64FnLowerSoundTerm entry ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
        (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
        (fun out _ => onExit out) args) :
    Arm64CcCallOk onExit entry ctx cc stackNeed spec := by
  intro rb cap hsp hcap
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hReach⟩ := hLower onExit rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (hWp args ab)))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift a cyclic `wpFnTerm` proof directly into persistent ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_wpFnTerm {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSoundTerm entry ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
        (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
        (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_arm64CcCallOk hSig hPres (arm64CcCallOk_of_wpFnTerm hLower hWp)

/-- One-step cyclic shallow lift from `Shallow.RegionLiftTerm` + `Arm64FnLowerSoundTerm` to
    persistent `FnSpecAt`. -/
theorem fnSpecAt_of_regionLiftTerm {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView} {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSoundTerm entry ctx envCtx cfg cc stackNeed fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => allocaRes fn.allocas ab ∗ callSpec.post args rets)
        (fun rets => allocaRes fn.allocas ab ∗ callSpec.post args rets)
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_wpFnTerm hSig hPres hLower (fun args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

/-- Cyclic total-correctness soundness certificate threading a universally quantified discarded
    `tpidrOwn .discarded tp` (matching `arm64L0Machine`'s `arm64StateOwn`) across execution.
    Eliminated cleanly into standard `tpidr`-free `FnSpecAt` via `reaches_elim_tpidr_discarded`. -/
@[expose] def Arm64FnLowerSoundTermTpidr (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx)
    (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  ∀ (onExit : AsmCore.Process.ProcessOutcome → Prop) (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => allocaRes fn.allocas ab ∗ post rets)
              (fun rets => allocaRes fn.allocas ab ∗ tailPost rets)
              (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64FnLowerSoundTermTpidr`. -/
theorem Arm64FnLowerSoundTermTpidr.of_refines {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fnHi fnLo : V4Fn} (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64FnLowerSoundTermTpidr entry ctx envCtx cc stackNeed fnLo) :
    Arm64FnLowerSoundTermTpidr entry ctx envCtx cc stackNeed fnHi := by
  intro onExit tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := hLower onExit tp rb cap post tailPost hsp hcap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
      (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
        (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
      (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
      (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
          (fun rets => allocaRes fnHi.allocas ab ∗ post rets)
          (fun rets => allocaRes fnHi.allocas ab ∗ tailPost rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
          (fun rets => allocaRes fnLo.allocas ab ∗ post rets)
          (fun rets => allocaRes fnLo.allocas ab ∗ tailPost rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) hStep
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift a cyclic `wpFnTerm` proof + `Arm64FnLowerSoundTermTpidr` into standard `tpidr`-free
    `Arm64CcCallOk` when `spec.pre` and `spec.post` do not depend on `tpidr`. -/
theorem arm64CcCallOk_of_wpFnTerm_tpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64FnLowerSoundTermTpidr entry ctx envCtx cc stackNeed fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun out _ => onExit out) args) :
    Arm64CcCallOk onExit entry ctx cc stackNeed spec := by
  intro rb cap hsp hcap
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hReach⟩ := hLower onExit tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (hWp tp args ab))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift a cyclic `wpFnTerm` proof + `Arm64FnLowerSoundTermTpidr` directly into persistent
    `tpidr`-free ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_wpFnTerm_tpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSoundTermTpidr entry ctx envCtx cc stackNeed fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_arm64CcCallOk hSig hPres (arm64CcCallOk_of_wpFnTerm_tpidr hLower hWp)

/-- One-step cyclic shallow lift from `Shallow.RegionLiftTerm` + `Arm64FnLowerSoundTermTpidr`
    to persistent `tpidr`-free `FnSpecAt`. -/
theorem fnSpecAt_of_regionLiftTerm_tpidr {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView} {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor flavor rb rb')
    (hLower : Arm64FnLowerSoundTermTpidr entry ctx envCtx cc stackNeed fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => allocaRes fn.allocas ab ∗ callSpec.post args rets)
        (fun rets => allocaRes fn.allocas ab ∗ callSpec.post args rets)
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_wpFnTerm_tpidr hSig hPres hLower (fun tp args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab) hPreW)

end

end ProofLib.Arm64.V4
