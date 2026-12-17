/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Pure
public import ProofLib.VDec.Extract.SoundW
public import ProofLib.VDec.IR.WP

/-!
# Once-and-for-All Soundness of `VDec.Extract.Pure` (`VDec.Extract.Sound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Instantiates the world-parametric soundness theorems of `VDec.Extract.SoundW`
  at `arm64VDecWorld` (`AtomSep.SepProp`), connecting `evalPureOps`, `evalPureFuel`, and
  `evalPure` directly to `VDec.IR.wpOps` and `VDec.IR.IRReaches`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open Arm64 AtomSep VDec.IR

/-- Separating conjunction of read-only byte-slice ownership over a list of `SepRegion`s. -/
@[expose] def regionsOwn : List SepRegion → SepProp
  | [] => emp
  | (base, dq, bs) :: rest => ptsTo base dq bs ∗ regionsOwn rest

theorem regionsOwnW_arm64_eq (regs : List SepRegion) :
    regionsOwnW arm64VDecWorld regs = regionsOwn regs := by
  induction regs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      simp only [regionsOwnW, regionsOwn, ih]
      rfl

/-- Every successful read from `readMemRegions` can be focused out of `regionsOwn` and
    restored unchanged into `regionsOwn`. -/
theorem readMemRegions_sound {regs : List SepRegion} {addr : BitVec 64} {w : MemWidth}
    {slice : List (BitVec 8)}
    (hread : readMemRegions (sepRegionsToMem regs) addr w = some slice) :
    ∃ (dq : Dfrac) (R : SepProp),
      slice.length = w.bytes ∧
      (regionsOwn regs ⊢ ptsTo addr dq slice ∗ R) ∧
      (ptsTo addr dq slice ∗ R ⊢ regionsOwn regs) := by
  have h := readMemRegions_soundW (W := arm64VDecWorld) hread
  rwa [regionsOwnW_arm64_eq] at h

/-- Every successful 16-byte read from `readMemRegions16` focuses two adjacent 8-byte slices
    under a single fractional permission `dq` out of `regionsOwn` and restores `regionsOwn`
    unchanged. -/
theorem readMemRegions16_sound {regs : List SepRegion} {addr : BitVec 64}
    {slice : List (BitVec 8)}
    (hread : readMemRegions16 (sepRegionsToMem regs) addr = some slice) :
    ∃ (dq : Dfrac) (R : SepProp),
      (slice.take 8).length = 8 ∧
      (slice.drop 8).length = 8 ∧
      (regionsOwn regs ⊢ ptsTo addr dq (slice.take 8) ∗ ptsTo (addr + 8#64) dq (slice.drop 8) ∗ R) ∧
      (ptsTo addr dq (slice.take 8) ∗ ptsTo (addr + 8#64) dq (slice.drop 8) ∗ R ⊢ regionsOwn regs) := by
  have h := readMemRegions16_soundW (W := arm64VDecWorld) hread
  rwa [regionsOwnW_arm64_eq] at h

/-- Every successful 32-byte read from `readMemRegions32` focuses two adjacent 16-byte slices
    under a single fractional permission `dq` out of `regionsOwn` and restores `regionsOwn`
    unchanged. -/
theorem readMemRegions32_sound {regs : List SepRegion} {addr : BitVec 64}
    {slice : List (BitVec 8)}
    (hread : readMemRegions32 (sepRegionsToMem regs) addr = some slice) :
    ∃ (dq : Dfrac) (R : SepProp),
      (slice.take 16).length = 16 ∧
      (slice.drop 16).length = 16 ∧
      (regionsOwn regs ⊢ ptsTo addr dq (slice.take 16) ∗ ptsTo (addr + 16#64) dq (slice.drop 16) ∗ R) ∧
      (ptsTo addr dq (slice.take 16) ∗ ptsTo (addr + 16#64) dq (slice.drop 16) ∗ R ⊢ regionsOwn regs) := by
  have h := readMemRegions32_soundW (W := arm64VDecWorld) hread
  rwa [regionsOwnW_arm64_eq] at h

/-- Every successful `len`-byte read from `readMemRegionsN` focuses a single contiguous `len`-byte
    slice under a fractional permission `dq` out of `regionsOwn` and restores `regionsOwn` unchanged. -/
theorem readMemRegionsN_sound {regs : List SepRegion} {addr : BitVec 64} {len : Nat}
    {slice : List (BitVec 8)}
    (hread : readMemRegionsN (sepRegionsToMem regs) addr len = some slice) :
    ∃ (dq : Dfrac) (R : SepProp),
      slice.length = len ∧
      (regionsOwn regs ⊢ ptsTo addr dq slice ∗ R) ∧
      (ptsTo addr dq slice ∗ R ⊢ regionsOwn regs) := by
  have h := readMemRegionsN_soundW (W := arm64VDecWorld) hread
  rwa [regionsOwnW_arm64_eq] at h

/-- Soundness of straight-line pure / read-only operation evaluation into `wpOps`. -/
theorem evalPureOps_sound {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {regs : List SepRegion} {ops : List Op} {env env' : List Val}
    {R : SepProp} {k : List Val → SepProp → Prop}
    (heval : evalPureOps callees.symAddr (sepRegionsToMem regs) ops env = some env')
    (hk : wpOps callees ab [] env' (regionsOwn regs ∗ R) k) :
    wpOps callees ab ops env (regionsOwn regs ∗ R) k := by
  rw [← regionsOwnW_arm64_eq] at hk ⊢
  exact wpOps_of_W (evalPureOps_soundW (W := arm64VDecWorld) (callees := callees.toW)
    heval (wpOpsW_of_wpOps hk))

/-- Reduce a `wpSwitch` obligation to the unique matching `lookupSwitch` arm. -/
theorem wpSwitch_of_lookupSwitch {onJump : BlockId → List Val → SepProp → Prop}
    {env : List Val} {v : BitVec 64} {P : SepProp}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    {tgt : BlockId} {jargs : List Nat}
    (hlu : lookupSwitch v cases = some (tgt, jargs))
    (hjump : onJump tgt (envGetList env jargs) P) :
    wpSwitch onJump env v P cases :=
  wpSwitch_of_W (wpSwitchW_of_lookupSwitch (W := arm64VDecWorld) hlu hjump)

/-- Once-and-for-all soundness of `evalPureFuel` into `IRReaches` (covers both DAGs and loops). -/
theorem evalPureFuel_sound {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {regs : List SepRegion} {post : List Val → SepProp}
    {fuel : Nat} {bid : BlockId} {args retVals : List Val} {R : SepProp}
    (heval : evalPureFuel fn callees.symAddr (sepRegionsToMem regs) fuel bid args = some retVals)
    (hpost : regionsOwn regs ∗ R ⊢ post retVals) :
    IRReaches fn callees ab post bid args (regionsOwn regs ∗ R) := by
  rw [← regionsOwnW_arm64_eq] at hpost ⊢
  exact irReaches_of_W (evalPureFuel_soundW (W := arm64VDecWorld) (callees := callees.toW)
    heval hpost)

/-- Soundness corollary for acyclic functions certified by `extractPure`. -/
theorem extractPure_sound {fn : IRFn} {p : PureProg} {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {regs : List SepRegion} {post : List Val → SepProp}
    {args retVals : List Val} {R : SepProp}
    (hextract : extractPure fn = some p)
    (heval : evalPure p callees.symAddr (sepRegionsToMem regs) args = some retVals)
    (hpost : regionsOwn regs ∗ R ⊢ post retVals) :
    IRReaches fn callees ab post fn.entry args (regionsOwn regs ∗ R) := by
  rw [← regionsOwnW_arm64_eq] at hpost ⊢
  exact irReaches_of_W (extractPure_soundW (W := arm64VDecWorld) (callees := callees.toW)
    hextract heval hpost)

end VDec.Extract
