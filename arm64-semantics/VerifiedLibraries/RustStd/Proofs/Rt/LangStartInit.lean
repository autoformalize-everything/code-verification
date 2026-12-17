/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Poll
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Relax
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup

/-! # Rust `std::rt::lang_start_internal` Shared Definitions & Pure Invariants (`LangStartInit`)

Defines atom aliases, `RtSimdCalleeSaved`, `langStartSigActionsPost`, `stdioUfdsBs`,
`handlerActBytes`, and `altStackInstalled` shared by `LangStartV4*`, `LangStartCleanup`,
`LangStart`, and `LangStartAt`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

abbrev langStartInternalAtom : CodeAtom := rNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internalAtom
abbrev signalHandlerAtomId : AtomId :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp14signal_handlerAtomId

/-- Preservation of callee-saved SIMD registers `d8..d15` across mid-function segments. -/
structure RtSimdCalleeSaved (pre post : MachineRegs) : Prop where
  d8_eq  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9_eq  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

theorem RtSimdCalleeSaved.refl (rb : MachineRegs) : RtSimdCalleeSaved rb rb := {}
theorem RtSimdCalleeSaved.of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) : RtSimdCalleeSaved a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩
theorem RtSimdCalleeSaved.trans {a b c : MachineRegs}
    (h1 : RtSimdCalleeSaved a b) (h2 : RtSimdCalleeSaved b c) : RtSimdCalleeSaved a c :=
  ⟨h2.d8_eq.trans h1.d8_eq, h2.d9_eq.trans h1.d9_eq, h2.d10_eq.trans h1.d10_eq, h2.d11_eq.trans h1.d11_eq,
   h2.d12_eq.trans h1.d12_eq, h2.d13_eq.trans h1.d13_eq, h2.d14_eq.trans h1.d14_eq, h2.d15_eq.trans h1.d15_eq⟩
theorem RtSimdCalleeSaved.step_cs {a pre post b : MachineRegs}
    (h1 : RtSimdCalleeSaved a pre) (hcs : CalleeSavedPreserved pre post) (h2 : RtSimdCalleeSaved post b) :
    RtSimdCalleeSaved a b := (h1.trans (of_cs hcs)).trans h2

/-- Existentially quantified kernel signal-disposition ownership after `lang_start_internal`
    installs `SIGPIPE`, `SIGSEGV`, and `SIGBUS` dispositions, preserving `LINUX_SIGABRT` at `{}`. -/
@[expose] def langStartSigActionsPost : SepProp :=
  ∃ₛ acts : BitVec 32 → SigAction, ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts

theorem langStartSigActionsPost_def :
    langStartSigActionsPost =
      ∃ₛ acts : BitVec 32 → SigAction, ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts := rfl

@[expose] def stdioUfdsBs : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64
@[expose] def zeroBytes120 : List (BitVec 8) := List.replicate 120 0#8
@[expose] def zeroBytes12 : List (BitVec 8) := List.replicate 12 0#8

/-- `152`-byte musl `struct sigaction` installed by `lang_start_internal` (`SA_SIGINFO | SA_ONSTACK`). -/
@[expose] def handlerActBytes (handler mask : BitVec 64) : List (BitVec 8) :=
  (leBytes64 handler ++ leBytes64 mask) ++ (zeroBytes120 ++ (leBytes32 0x08000004#32 ++ zeroBytes12))

@[simp] theorem length_handlerActBytes (h m : BitVec 64) : (handlerActBytes h m).length = 152 := by
  simp [handlerActBytes, zeroBytes120, zeroBytes12, leBytes64, leBytes32]

theorem validMuslSigactionSet_handler {signum : BitVec 32} (h m : BitVec 64)
    (hsig : signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS) :
    ValidMuslSigactionSet signum (handlerActBytes h m) := by
  refine ⟨length_handlerActBytes h m, ?_, ?_⟩
  · rcases hsig with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
  · rcases hsig with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem handlerActBytes_slices (h m : BitVec 64) :
    ((handlerActBytes h m).drop 16).take 120 = zeroBytes120 ∧ (handlerActBytes h m).drop 140 = zeroBytes12 := by
  simp [handlerActBytes, zeroBytes120, zeroBytes12, leBytes64, leBytes32]

/-- Installed alternate-signal-stack resources produced by `make_handler(true)`. -/
@[expose] def altStackInstalled (base : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
  anonRange base (altStackTotalPgLen auxPairs)

end VerifiedLibraries.RustStd

end
