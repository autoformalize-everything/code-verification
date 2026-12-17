/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State

/-!
# Tier 1 Hot AArch64 Memory Instruction Partial Evaluator (`ProofLib.Arm64.FastExec.EvalHotMem`)

- **Layer / Role**: AArch64 fast-execution hot-path evaluator (`ProofLibFastExecArm64`,
  `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Addressing-Mode Resolution & Partial Writeback (`resolveAddrMode`, `applyPartialWriteback`)**:
     Resolves all AArch64 addressing modes (`.Offset`, `.UnscaledOffset`, `.PreIndex`,
     `.PostIndex`, and `.RegOffset`) against concrete and relocatable `.relPtr` base registers,
     propagating writeback provenance tags cleanly (including `SP` and `.relPtr` pointer bumps).
  2. **Sized & SIMD Partial Load/Store Primitives (`readMemSizedPartial`, `writeMemSizedPartial`,
     `readMemSimdPartial`, `writeMemSimdPartial`)**:
     Dispatches 1/2/4/8/16-byte loads and stores over `readMemPartial{1,2,4,8,16}` and
     `writeMemPartial{1,2,4,8,16}`, preserving byte-granular `RegTag` / `VRegTag` provenance
     across spills, fills, and vector copies, and handling unsigned zero-extension and signed
     sign-extension (`LDRSB`, `LDRSH`, `LDRSW`, `LDPSW`).
  3. **Tier 1 Hot Memory Evaluator (`evalHotMemPartial`) & Master Soundness Theorem
     (`evalHotMemPartial_sound`)**:
     Evaluates `LDR*`, `LDR (literal)`, `STR*`, `LDP`/`LDPSW`, `STP`, `LDNP`/`STNP`,
     `PRFM`/`PRFM (literal)`, and SIMD `LDR`/`STR`/`LDR (literal)`/`LDP`/`STP`/`LDNP`/`STNP`
     directly on `Arm64PartialFastState`, and proves full `Agrees`, `KeepsFrozen`, and non-`SVC`
     preservation against `Arm64.execInstPure`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. SP Alignment, Addressing-Mode Resolution, & Register/Width Helpers -/

/-- Check architectural 16-byte `SP` alignment when `r = .sp` (`Arm64.checkRegSPAligned`). -/
@[expose, inline] def fastCheckRegSPAligned (fs : Arm64FastState) : Arm64.Reg → Bool
  | .sp => (fs.sp &&& 0b1111#64) == 0#64
  | _ => true

/-- Check architectural 16-byte `SP` alignment for an `AddrMode` (`Arm64.checkAddrSPAligned`). -/
@[expose, inline] def fastCheckAddrSPAligned (fs : Arm64FastState) (addr : Arm64.AddrMode) : Bool :=
  fastCheckRegSPAligned fs addr.baseReg

/-- Optional base-register writeback carrying both shadow 64-bit value and `RegTag`. -/
abbrev PartialWriteback := Option (Arm64.Reg × BitVec 64 × RegTag)

/-- Apply a partial address writeback (`PreIndex` / `PostIndex`) to `ps`. -/
@[expose] def applyPartialWriteback (ps : Arm64PartialFastState) :
    PartialWriteback → Arm64PartialFastState
  | none => ps
  | some (base, val, tag) => ps.setReg64 base val tag

/-- Resolve an AArch64 `AddrMode` for a `len`-byte access on `ps`, returning the resolved memory
    address and any base-register writeback (`PreIndex` / `PostIndex`). Returns `none` if the
    effective address depends on an `.unknown`/`.bytes` operand or lies out of bounds. -/
@[expose] def resolveAddrMode (ps : Arm64PartialFastState) (len : Nat) :
    Arm64.AddrMode → Option (ResolvedAddr × PartialWriteback)
  | .Offset base off =>
    Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
      (ps.resolveAddr (ps.fs.readReg64 base) (ps.getGprTag base) off len)
      none fun ra => some (ra, none)
  | .UnscaledOffset base off =>
    Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
      (ps.resolveAddr (ps.fs.readReg64 base) (ps.getGprTag base) off len)
      none fun ra => some (ra, none)
  | .PreIndex base off =>
    let baseVal := ps.fs.readReg64 base
    let baseTag := ps.getGprTag base
    let newVal := baseVal + off
    let newTag := baseTag.addOff off
    Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
      (ps.resolvePtr newVal newTag len)
      none fun ra => some (ra, some (base, newVal, newTag))
  | .PostIndex base off =>
    let baseVal := ps.fs.readReg64 base
    let baseTag := ps.getGprTag base
    Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
      (ps.resolvePtr baseVal baseTag len)
      none fun ra => some (ra, some (base, baseVal + off, baseTag.addOff off))
  | .RegOffset base index ext amount =>
    let baseVal := ps.fs.readReg64 base
    let baseTag := ps.getGprTag base
    let idxVal := ps.fs.readReg64 index
    let idxTag := ps.getGprTag index
    if idxTag.isConc then
      let disp := Arm64.extendVal .W64 idxVal ext amount
      Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
        (ps.resolveAddr baseVal baseTag disp len)
        none fun ra => some (ra, none)
    else if baseTag.isConc && (ext == .UXTX || ext == .SXTX) && amount == 0 then
      Option.casesOn (motive := fun _ => Option (ResolvedAddr × PartialWriteback))
        (ps.resolveAddr idxVal idxTag baseVal len)
        none fun ra => some (ra, none)
    else none

/-- Shift a `ResolvedAddr` forward by `delta` bytes (used for the second half of pair accesses). -/
@[expose] def shiftResolvedAddr (delta : Nat) : ResolvedAddr → ResolvedAddr
  | .static a => .static (a + BitVec.ofNat 64 delta)
  | .rel id off sa => .rel id (off + BitVec.ofNat 64 delta) (sa + BitVec.ofNat 64 delta)

/-- Width-indexed register update helper (dispatches `.W32` to `setReg32` and `.W64` to
    `setReg64`). -/
@[expose] def setRegByWidth (ps : Arm64PartialFastState) (r : Arm64.Reg) (val : BitVec 64)
    (tag : RegTag) : Arm64.Width → Arm64PartialFastState
  | .W32 => ps.setReg32 r (val.truncate 32) tag
  | .W64 => ps.setReg64 r val tag

/-- Update GPR `r` at architectural width `w`, rejecting any non-concrete write targeting `SP`
    so `SP` always remains concrete. -/
@[expose, inline] def setRegChecked (ps : Arm64PartialFastState) (w : Arm64.Width) (r : Arm64.Reg)
    (val : BitVec 64) (tag : RegTag) : Option Arm64PartialFastState :=
  if r == .sp && !tag.isConc then none
  else some (setRegByWidth ps r val tag w)

/-- Map a `MemWidth` operand of `LDNP`/`STNP` to the corresponding pair register width. -/
@[expose] def ldnpWidth : Arm64.MemWidth → Arm64.Width
  | .X64 => .W64
  | _ => .W32

/-- Map a `RegWidth` to its corresponding `MemWidth` (`.W32 ↦ .W32`, `.W64 ↦ .X64`). -/
@[expose] def widthToMemWidth : Arm64.Width → Arm64.MemWidth
  | .W32 => .W32
  | .W64 => .X64

/-! ## 2. Partial Sized & SIMD Memory Load/Store Primitives -/

/-- Checked partial GPR memory load for width `sz` and signedness `signed`.
    Unsigned loads preserve full byte-granular / `.relPtr` tags from `readMemPartial{1,2,4,8}`.
    Signed sub-64-bit loads produce `.conc` when all loaded bytes are `.conc`, and `.unknown`
    otherwise. -/
@[expose] def readMemSizedPartial (ps : Arm64PartialFastState) (ra : ResolvedAddr) (signed : Bool) :
    Arm64.MemWidth → Option (BitVec 64 × RegTag)
  | .B8 =>
    Option.casesOn (motive := fun _ => Option (BitVec 64 × RegTag))
      (ps.readMemPartial1 ra) none fun p =>
        if signed then
          some (p.1.signExtend 64, if p.2.isConc then .conc else .unknown)
        else
          some (p.1.zeroExtend 64, p.2)
  | .H16 =>
    Option.casesOn (motive := fun _ => Option (BitVec 64 × RegTag))
      (ps.readMemPartial2 ra) none fun p =>
        if signed then
          some (p.1.signExtend 64, if p.2.isConc then .conc else .unknown)
        else
          some (p.1.zeroExtend 64, p.2)
  | .W32 =>
    Option.casesOn (motive := fun _ => Option (BitVec 64 × RegTag))
      (ps.readMemPartial4 ra) none fun p =>
        if signed then
          some (p.1.signExtend 64, if p.2.isConc then .conc else .unknown)
        else
          some (p.1.zeroExtend 64, p.2)
  | .X64 =>
    ps.readMemPartial8 ra

/-- Checked partial GPR memory store for width `sz`, propagating byte-granular provenance from
    `tag` into `writeMemPartial{1,2,4,8}`. -/
@[expose] def writeMemSizedPartial (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 64) (tag : RegTag) : Arm64.MemWidth → Option Arm64PartialFastState
  | .B8 => ps.writeMemPartial1 ra (val.truncate 8) (tag.byteTag 0)
  | .H16 => ps.writeMemPartial2 ra (val.truncate 16) tag
  | .W32 => ps.writeMemPartial4 ra (val.truncate 32) tag
  | .X64 => ps.writeMemPartial8 ra val tag

/-- Checked partial SIMD/FP memory load for size `sz`, zero-extending sub-128-bit loads to 128
    bits with concrete high bytes via `VRegTag.ofLo64`. -/
@[expose] def readMemSimdPartial (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Arm64.SimdMemSize → Option (BitVec 128 × VRegTag)
  | .B8 =>
    Option.casesOn (motive := fun _ => Option (BitVec 128 × VRegTag))
      (ps.readMemPartial1 ra) none fun p =>
        some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .H16 =>
    Option.casesOn (motive := fun _ => Option (BitVec 128 × VRegTag))
      (ps.readMemPartial2 ra) none fun p =>
        some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .S32 =>
    Option.casesOn (motive := fun _ => Option (BitVec 128 × VRegTag))
      (ps.readMemPartial4 ra) none fun p =>
        some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .D64 =>
    Option.casesOn (motive := fun _ => Option (BitVec 128 × VRegTag))
      (ps.readMemPartial8 ra) none fun p =>
        some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .Q128 =>
    ps.readMemPartial16 ra

/-- Checked partial SIMD/FP memory store for size `sz`, propagating byte-granular `VRegTag`
    provenance into `writeMemPartial{1,2,4,8,16}`. -/
@[expose] def writeMemSimdPartial (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 128) (vt : VRegTag) : Arm64.SimdMemSize → Option Arm64PartialFastState
  | .B8 => ps.writeMemPartial1 ra (val.truncate 8) (vt.lo8.get 0)
  | .H16 => ps.writeMemPartial2 ra (val.truncate 16) vt.toLoRegTag
  | .S32 => ps.writeMemPartial4 ra (val.truncate 32) vt.toLoRegTag
  | .D64 => ps.writeMemPartial8 ra (val.truncate 64) vt.toLoRegTag
  | .Q128 => ps.writeMemPartial16 ra val vt

/-! ## 3. Tier 1 Hot Memory Evaluators (`evalHotMemPartial`) -/

/-- Partial evaluator for single-register GPR loads (`LDR`, `LDUR`, `LDRB`, `LDRSB`, `LDRH`,
    `LDRSH`, `LDRSW`). -/
@[expose] def evalLdrPartial (ps : Arm64PartialFastState) (w : Arm64.Width) (sz : Arm64.MemWidth)
    (signed : Bool) (rt : Arm64.Reg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps sz.bytes addr) none fun p =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (readMemSizedPartial ps p.1 signed sz) none fun q =>
            let ps1 := applyPartialWriteback ps p.2
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegChecked ps1 w rt q.1 q.2) none fun ps2 =>
                some ps2.advancePc

/-- Partial evaluator for PC-relative GPR literal loads (`LDR (literal)`, `LDRSW (literal)`). -/
@[expose] def evalLdrLitPartial (ps : Arm64PartialFastState) (w : Arm64.Width) (signed : Bool)
    (rt : Arm64.Reg) (offset : BitVec 64) : Option Arm64PartialFastState :=
  let sz : Arm64.MemWidth := if signed then .W32 else widthToMemWidth w
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes) none fun ra =>
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (readMemSizedPartial ps ra signed sz) none fun q =>
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (setRegChecked ps w rt q.1 q.2) none fun ps1 =>
              some ps1.advancePc

/-- Partial evaluator for single-register GPR stores (`STR`, `STUR`, `STRB`, `STRH`). -/
@[expose] def evalStrPartial (ps : Arm64PartialFastState) (sz : Arm64.MemWidth) (rt : Arm64.Reg)
    (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps sz.bytes addr) none fun p =>
        let val := ps.fs.readReg64 rt
        let tag := ps.getGprTag rt
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (writeMemSizedPartial ps p.1 val tag sz) none fun ps1 =>
            let ps2 := applyPartialWriteback ps1 p.2
            some ps2.advancePc

/-- Partial evaluator for GPR pair loads (`LDP`, `LDPSW`, and `LDNP`). -/
@[expose] def evalLdpPartial (ps : Arm64PartialFastState) (w : Arm64.Width) (signed : Bool)
    (rt1 rt2 : Arm64.Reg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let sz : Arm64.MemWidth := if signed then .W32 else widthToMemWidth w
    let outW : Arm64.Width := if signed then .W64 else w
    let elemBytes := sz.bytes
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps (elemBytes + elemBytes) addr) none fun p =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (readMemSizedPartial ps p.1 signed sz) none fun q1 =>
            let ra2 := shiftResolvedAddr elemBytes p.1
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (readMemSizedPartial ps ra2 signed sz) none fun q2 =>
                let ps1 := applyPartialWriteback ps p.2
                Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                  (setRegChecked ps1 outW rt1 q1.1 q1.2) none fun ps2 =>
                    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                      (setRegChecked ps2 outW rt2 q2.1 q2.2) none fun ps3 =>
                        some ps3.advancePc

/-- Partial evaluator for GPR pair stores (`STP` and `STNP`). -/
@[expose] def evalStpPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (rt1 rt2 : Arm64.Reg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let sz : Arm64.MemWidth := widthToMemWidth w
    let elemBytes := sz.bytes
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps (elemBytes + elemBytes) addr) none fun p =>
        let v1 := ps.fs.readReg64 rt1
        let t1 := ps.getGprTag rt1
        let v2 := ps.fs.readReg64 rt2
        let t2 := ps.getGprTag rt2
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (writeMemSizedPartial ps p.1 v1 t1 sz) none fun ps1 =>
            let ra2 := shiftResolvedAddr elemBytes p.1
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (writeMemSizedPartial ps1 ra2 v2 t2 sz) none fun ps2 =>
                let ps3 := applyPartialWriteback ps2 p.2
                some ps3.advancePc

/-- Partial evaluator for single-register SIMD/FP loads (`LDR`/`LDUR` on `B`/`H`/`S`/`D`/`Q`). -/
@[expose] def evalLdrSimdPartial (ps : Arm64PartialFastState) (sz : Arm64.SimdMemSize)
    (vt : Arm64.VReg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps sz.bytes addr) none fun p =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (readMemSimdPartial ps p.1 sz) none fun q =>
            let ps1 := applyPartialWriteback ps p.2
            some (ps1.setVReg vt q.1 q.2).advancePc

/-- Partial evaluator for PC-relative SIMD/FP literal loads (`LDR St/Dt/Qt, label`). -/
@[expose] def evalLdrSimdLitPartial (ps : Arm64PartialFastState) (sz : Arm64.SimdMemSize)
    (vt : Arm64.VReg) (offset : BitVec 64) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes) none fun ra =>
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (readMemSimdPartial ps ra sz) none fun q =>
          some (ps.setVReg vt q.1 q.2).advancePc

/-- Partial evaluator for single-register SIMD/FP stores (`STR`/`STUR` on `B`/`H`/`S`/`D`/`Q`). -/
@[expose] def evalStrSimdPartial (ps : Arm64PartialFastState) (sz : Arm64.SimdMemSize)
    (vt : Arm64.VReg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps sz.bytes addr) none fun p =>
        let val := ps.fs.readVReg vt
        let vtag := ps.getVRegTag vt
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (writeMemSimdPartial ps p.1 val vtag sz) none fun ps1 =>
            let ps2 := applyPartialWriteback ps1 p.2
            some ps2.advancePc

/-- Partial evaluator for SIMD/FP pair loads (`LDP` and `LDNP` on `B`/`H`/`S`/`D`/`Q`). -/
@[expose] def evalLdpSimdPartial (ps : Arm64PartialFastState) (sz : Arm64.SimdMemSize)
    (vt1 vt2 : Arm64.VReg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let elemBytes := sz.bytes
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps (elemBytes + elemBytes) addr) none fun p =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (readMemSimdPartial ps p.1 sz) none fun q1 =>
            let ra2 := shiftResolvedAddr elemBytes p.1
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (readMemSimdPartial ps ra2 sz) none fun q2 =>
                let ps1 := applyPartialWriteback ps p.2
                let ps2 := ps1.setVReg vt1 q1.1 q1.2
                let ps3 := ps2.setVReg vt2 q2.1 q2.2
                some ps3.advancePc

/-- Partial evaluator for SIMD/FP pair stores (`STP` and `STNP` on `B`/`H`/`S`/`D`/`Q`). -/
@[expose] def evalStpSimdPartial (ps : Arm64PartialFastState) (sz : Arm64.SimdMemSize)
    (vt1 vt2 : Arm64.VReg) (addr : Arm64.AddrMode) : Option Arm64PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let elemBytes := sz.bytes
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (resolveAddrMode ps (elemBytes + elemBytes) addr) none fun p =>
        let v1 := ps.fs.readVReg vt1
        let t1 := ps.getVRegTag vt1
        let v2 := ps.fs.readVReg vt2
        let t2 := ps.getVRegTag vt2
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (writeMemSimdPartial ps p.1 v1 t1 sz) none fun ps1 =>
            let ra2 := shiftResolvedAddr elemBytes p.1
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (writeMemSimdPartial ps1 ra2 v2 t2 sz) none fun ps2 =>
                let ps3 := applyPartialWriteback ps2 p.2
                some ps3.advancePc

/-- Tier 1 hot memory instruction partial evaluator covering GPR & SIMD loads/stores, pair
    loads/stores, non-temporal pairs, literal loads, and prefetch hints. Returns `none` for
    instructions outside this tier or when an address/index/write cannot be resolved cleanly. -/
@[expose] def evalHotMemPartial (ps : Arm64PartialFastState) :
    (inst : Arm64.Instr) → Option Arm64PartialFastState
  | .ldr w sz signed rt addr => evalLdrPartial ps w sz signed rt addr
  | .ldrLit w signed rt offset => evalLdrLitPartial ps w signed rt offset
  | .str sz rt addr => evalStrPartial ps sz rt addr
  | .ldp w signed rt1 rt2 addr => evalLdpPartial ps w signed rt1 rt2 addr
  | .stp w rt1 rt2 addr => evalStpPartial ps w rt1 rt2 addr
  | .ldnp sz rn rt rt2 offset =>
    evalLdpPartial ps (ldnpWidth sz) false rt rt2 (.Offset rn offset)
  | .stnp sz rn rt rt2 offset =>
    evalStpPartial ps (ldnpWidth sz) rt rt2 (.Offset rn offset)
  | .prfm _ _ => some ps.advancePc
  | .prfmLit _ _ => some ps.advancePc
  | .ldrSimd sz vt addr => evalLdrSimdPartial ps sz vt addr
  | .ldrSimdLit sz vt offset => evalLdrSimdLitPartial ps sz vt offset
  | .strSimd sz vt addr => evalStrSimdPartial ps sz vt addr
  | .ldpSimd sz vt1 vt2 addr => evalLdpSimdPartial ps sz vt1 vt2 addr
  | .stpSimd sz vt1 vt2 addr => evalStpSimdPartial ps sz vt1 vt2 addr
  | .ldnpSimd sz vt1 vt2 rn offset =>
    evalLdpSimdPartial ps sz vt1 vt2 (.Offset rn offset)
  | .stnpSimd sz vt1 vt2 rn offset =>
    evalStpSimdPartial ps sz vt1 vt2 (.Offset rn offset)
  | _ => none

/-! ## 4. Soundness Proofs -/

/-! ### Bit-Vector, Permission, & Tag Helper Lemmas -/

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [RegTag.isConc] at h ⊢

private theorem regTag_idsLt_addOff {n : Nat} {t : RegTag} (h : t.idsLt n) (delta : BitVec 64) :
    (t.addOff delta).idsLt n := by
  cases t with
  | conc | unknown | bytes _ => trivial
  | relPtr id off | negRelPtr id off => exact h

private theorem vregTag_idsLt_ofLo64 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    (VRegTag.ofLo64 t).idsLt n := by
  unfold VRegTag.ofLo64
  refine Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s
    (Arm64PartialFastState.RegTag.idsLt_toByteTag8 h) ?_
  intro j _
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => trivial

private theorem vregTag_idsLt_toLoRegTag {n : Nat} {vt : VRegTag} (h : vt.idsLt n) :
    vt.toLoRegTag.idsLt n :=
  Arm64PartialFastState.RegTag.idsLt_ofByteTag8 h.1

private theorem bv_eq_of_zeroExtend64 {n : Nat} (hle : n ≤ 64) {x y : BitVec n}
    (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at hnat
  have hx : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle)
  have hy : y.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) hle)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hnat
  exact hnat

private theorem append_zero64_zeroExtend64 {n : Nat} (hle : n ≤ 64) (x : BitVec n) :
    (0#64 ++ x.zeroExtend 64) = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.zeroExtend, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases hi : i < 64
  · simp [hi, show i < 128 by omega]
  · simp only [hi, ↓reduceIte]
    have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hbit : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [hbit]

private theorem append_zero64_eq_zeroExtend128 (x : BitVec 64) :
    (0#64 ++ x) = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.zeroExtend, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases hi : i < 64
  · simp [hi, show i < 128 by omega]
  · simp only [hi, ↓reduceIte]
    have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hbit : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [hbit]

private theorem extractLsb'_0_8_eq_truncate (x : BitVec 64) :
    x.extractLsb' 0 8 = x.truncate 8 :=
  (BitVec.setWidth_eq_extractLsb' (by omega)).symm

private theorem extractLsb'_0_64_eq_truncate (x : BitVec 128) :
    x.extractLsb' 0 64 = x.truncate 64 :=
  (BitVec.setWidth_eq_extractLsb' (by omega)).symm

private theorem truncate64_truncate8 (x : BitVec 128) :
    (x.truncate 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.truncate]

private theorem truncate64_truncate16 (x : BitVec 128) :
    (x.truncate 64).truncate 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.truncate]

private theorem truncate64_truncate32 (x : BitVec 128) :
    (x.truncate 64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.truncate]

private theorem mem_write8_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).perm a = m.perm a := by
  unfold AsmCore.Mem.perm AsmCore.Mem.write8
  dsimp only
  by_cases ha : a = a0
  · subst ha
    simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some cb => rcases cb with ⟨_ | ⟨p, vm⟩, b⟩ <;> rfl
  · simp only [ha, ↓reduceIte]

private theorem mem_write16_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 16) :
    (m.write16 a0 v).perm a = m.perm a := by
  simp only [AsmCore.Mem.write16, mem_write8_perm]

private theorem mem_write32_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 32) :
    (m.write32 a0 v).perm a = m.perm a := by
  simp only [AsmCore.Mem.write32, mem_write8_perm]

private theorem mem_write64_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 64) :
    (m.write64 a0 v).perm a = m.perm a := by
  simp only [AsmCore.Mem.write64, mem_write8_perm]

private theorem mem_write128_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 128) :
    (m.write128 a0 v).perm a = m.perm a := by
  simp only [AsmCore.Mem.write128, mem_write64_perm]

private theorem mem_writeSized_perm (m : AsmCore.Memory) (sz : Arm64.MemWidth)
    (a0 a : BitVec 64) (v : BitVec 64) :
    (m.writeSized sz a0 v).perm a = m.perm a := by
  cases sz with
  | B8 => exact mem_write8_perm m a0 a _
  | H16 => exact mem_write16_perm m a0 a _
  | W32 => exact mem_write32_perm m a0 a _
  | X64 => exact mem_write64_perm m a0 a _

private theorem mem_writeSimdSized_perm (m : AsmCore.Memory) (sz : Arm64.SimdMemSize)
    (a0 a : BitVec 64) (v : BitVec 128) :
    (m.writeSimdSized sz a0 v).perm a = m.perm a := by
  cases sz with
  | B8 => exact mem_write8_perm m a0 a _
  | H16 => exact mem_write16_perm m a0 a _
  | S32 => exact mem_write32_perm m a0 a _
  | D64 => exact mem_write64_perm m a0 a _
  | Q128 => exact mem_write128_perm m a0 a _

private theorem allPerm_congr {m1 m2 : AsmCore.Memory} (hperm : ∀ a, m1.perm a = m2.perm a)
    (p : Option AsmCore.Perm → Bool) (a : BitVec 64) :
    ∀ n, m1.allPerm p a n = m2.allPerm p a n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.allPerm, hperm a, allPerm_congr hperm p (a + 1#64) n]

private theorem canWrite_of_perm_eq {m1 m2 : AsmCore.Memory} (hperm : ∀ a, m1.perm a = m2.perm a)
    {a : BitVec 64} {n : Nat} : m1.canWrite a n = m2.canWrite a n :=
  allPerm_congr hperm _ a n

/-! ### SP Alignment, Writeback, & Address-Resolution Soundness -/

private theorem fastCheckRegSPAligned_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (r : Arm64.Reg) :
    fastCheckRegSPAligned ps.fs r = Arm64.checkRegSPAligned s r := by
  cases r with
  | sp => simp only [fastCheckRegSPAligned, Arm64.checkRegSPAligned, Arm64.CpuState.spAligned, hag.sp]
  | gpr _ | xzr => rfl

private theorem fastCheckAddrSPAligned_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (addr : Arm64.AddrMode) :
    fastCheckAddrSPAligned ps.fs addr = Arm64.checkAddrSPAligned s addr :=
  fastCheckRegSPAligned_eq hag addr.baseReg

/-- Semantic agreement predicate relating a `PartialWriteback` to the architectural writeback
    produced by `Arm64.evalAddrMode`. -/
private def WritebackAgrees (ρ : Nat → BitVec 64) (nextId : Nat) :
    PartialWriteback → Option (Arm64.Reg × BitVec 64) → Prop
  | none, none => True
  | some (r1, v1, t1), some (r2, v2) =>
    r1 = r2 ∧ t1.agrees ρ v1 v2 ∧ t1.idsLt nextId ∧ (r1 = .sp → t1 = .conc)
  | _, _ => False

/-- Non-dependent architectural writeback helper matching `Arm64.execLdr`/`execStr`/`execLdp`/etc. -/
private def applyArchWriteback (s : Arm64.State) : Option (Arm64.Reg × BitVec 64) → Arm64.State
  | some (base, newBase) => s.writeReg64 base newBase
  | none => s

private theorem applyPartialWriteback_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s) {wb : PartialWriteback} {awb : Option (Arm64.Reg × BitVec 64)}
    (hwb : WritebackAgrees ρ ps.nextMmapId wb awb) :
    (applyPartialWriteback ps wb).Agrees ρ (applyArchWriteback s awb) ∧
    (applyPartialWriteback ps wb).nextMmapId = ps.nextMmapId := by
  cases wb with
  | none =>
    cases awb with
    | none => exact ⟨hag, rfl⟩
    | some _ => exact False.elim hwb
  | some p =>
    rcases p with ⟨r1, v1, t1⟩
    cases awb with
    | none => exact False.elim hwb
    | some q =>
      rcases q with ⟨r2, v2⟩
      rcases hwb with ⟨rfl, htag, hids, hsp⟩
      refine ⟨ps.setReg64_agrees hag r1 htag hids hsp, ?_⟩
      cases r1 with
      | sp | xzr => rfl
      | gpr idx =>
        simp only [applyPartialWriteback, Arm64PartialFastState.setReg64]
        cases h31 : (idx == 31#5) <;> simp [RegTag.force_eq, forceR32_eq]

private theorem applyPartialWriteback_guarded (ps : Arm64PartialFastState) (wb : PartialWriteback) :
    (applyPartialWriteback ps wb).guardedStatic = ps.guardedStatic ∧
    (applyPartialWriteback ps wb).fs.mem = ps.fs.mem := by
  cases wb with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
    rcases p with ⟨r, v, t⟩
    simp [applyPartialWriteback]

private theorem setRegChecked_guarded {ps ps' : Arm64PartialFastState}
    {w : Arm64.Width} {r : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    (hset : setRegChecked ps w r val tag = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧ ps'.fs.mem = ps.fs.mem := by
  unfold setRegChecked at hset
  split at hset
  · cases hset
  · injection hset with h; subst h
    cases w <;> simp [setRegByWidth]

private theorem setRegChecked_agrees {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (r : Arm64.Reg)
    {val aval : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId)
    (hset : setRegChecked ps w r val tag = some ps') :
    ps'.Agrees ρ (s.writeReg w r aval) ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold setRegChecked at hset
  by_cases hbad : (r == .sp && !tag.isConc) = true
  · simp only [hbad, ↓reduceIte] at hset; cases hset
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at hset
    injection hset with hps'
    subst hps'
    have hsp : r = .sp → tag = .conc := by
      intro hr
      subst hr
      have hrr : (Arm64.Reg.sp == Arm64.Reg.sp) = true := rfl
      rw [hrr, Bool.true_and] at hbad
      have hnc : (!tag.isConc) = false := Bool.eq_false_iff.mpr hbad
      have hc : tag.isConc = true := by
        cases htc : tag.isConc <;> simp [htc] at hnc ⊢
      exact regTag_eq_conc_of_isConc hc
    cases w with
    | W32 =>
      refine ⟨ps.setReg32_agrees hag r htag hids hsp, ?_⟩
      cases r with
      | sp | xzr => rfl
      | gpr idx =>
        simp only [setRegByWidth, Arm64PartialFastState.setReg32, Arm64PartialFastState.setReg64]
        cases h31 : (idx == 31#5) <;> simp [RegTag.force_eq, forceR32_eq]
    | W64 =>
      refine ⟨ps.setReg64_agrees hag r htag hids hsp, ?_⟩
      cases r with
      | sp | xzr => rfl
      | gpr idx =>
        simp only [setRegByWidth, Arm64PartialFastState.setReg64]
        cases h31 : (idx == 31#5) <;> simp [RegTag.force_eq, forceR32_eq]

private theorem resolveAddrMode_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {len : Nat} {addr : Arm64.AddrMode}
    {ra : ResolvedAddr} {wb : PartialWriteback}
    (hres : resolveAddrMode ps len addr = some (ra, wb)) :
    ra.realEa ρ = (Arm64.evalAddrMode s addr).1 ∧
    ps.ResolvedAddrValid len ra ∧
    WritebackAgrees ρ ps.nextMmapId wb (Arm64.evalAddrMode s addr).2 := by
  cases addr with
  | Offset base off =>
    simp only [resolveAddrMode] at hres
    cases h : ps.resolveAddr (ps.fs.readReg64 base) (ps.getGprTag base) off len with
    | none => rw [h] at hres; cases hres
    | some ra0 =>
      rw [h] at hres; dsimp only at hres
      injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
      obtain ⟨_, hre, hval⟩ := ps.resolveAddr_sound h (hag.readReg64_agrees base)
      exact ⟨hre, hval, trivial⟩
  | UnscaledOffset base off =>
    simp only [resolveAddrMode] at hres
    cases h : ps.resolveAddr (ps.fs.readReg64 base) (ps.getGprTag base) off len with
    | none => rw [h] at hres; cases hres
    | some ra0 =>
      rw [h] at hres; dsimp only at hres
      injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
      obtain ⟨_, hre, hval⟩ := ps.resolveAddr_sound h (hag.readReg64_agrees base)
      exact ⟨hre, hval, trivial⟩
  | PreIndex base off =>
    simp only [resolveAddrMode] at hres
    cases h : ps.resolvePtr (ps.fs.readReg64 base + off) ((ps.getGprTag base).addOff off) len with
    | none => rw [h] at hres; cases hres
    | some ra0 =>
      rw [h] at hres; dsimp only at hres
      injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
      have hagNew : ((ps.getGprTag base).addOff off).agrees ρ
          (ps.fs.readReg64 base + off) (s.readReg64 base + off) :=
        RegTag.agrees_addOff (hag.readReg64_agrees base)
      obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound h hagNew
      refine ⟨hre, hval, rfl, hagNew, regTag_idsLt_addOff (hag.readReg64_idsLt base) off, ?_⟩
      intro hsp; subst hsp; rfl
  | PostIndex base off =>
    simp only [resolveAddrMode] at hres
    cases h : ps.resolvePtr (ps.fs.readReg64 base) (ps.getGprTag base) len with
    | none => rw [h] at hres; cases hres
    | some ra0 =>
      rw [h] at hres; dsimp only at hres
      injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
      have hagBase := hag.readReg64_agrees base
      obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound h hagBase
      refine ⟨hre, hval, rfl, RegTag.agrees_addOff hagBase,
        regTag_idsLt_addOff (hag.readReg64_idsLt base) off, ?_⟩
      intro hsp; subst hsp; rfl
  | RegOffset base index ext amount =>
    simp only [resolveAddrMode] at hres
    by_cases hidx : (ps.getGprTag index).isConc = true
    · simp only [hidx, ↓reduceIte] at hres
      have hidxConc : ps.getGprTag index = .conc := regTag_eq_conc_of_isConc hidx
      have hidxEq : s.readReg64 index = ps.fs.readReg64 index := hag.readReg64_eq_of_conc hidxConc
      cases h : ps.resolveAddr (ps.fs.readReg64 base) (ps.getGprTag base)
          (Arm64.extendVal .W64 (ps.fs.readReg64 index) ext amount) len with
      | none => rw [h] at hres; cases hres
      | some ra0 =>
        rw [h] at hres; dsimp only at hres
        injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
        obtain ⟨_, hre, hval⟩ := ps.resolveAddr_sound h (hag.readReg64_agrees base)
        refine ⟨?_, hval, trivial⟩
        simp only [Arm64.evalAddrMode, hidxEq]
        exact hre
    · simp only [Bool.eq_false_iff.mpr hidx, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hswap : ((ps.getGprTag base).isConc && (ext == .UXTX || ext == .SXTX) &&
          (amount == 0)) = true
      · simp only [hswap, ↓reduceIte] at hres
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hswap
        obtain ⟨⟨hbaseC, hext⟩, hamt⟩ := hswap
        have hbaseEq : s.readReg64 base = ps.fs.readReg64 base :=
          hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hbaseC)
        cases h : ps.resolveAddr (ps.fs.readReg64 index) (ps.getGprTag index)
            (ps.fs.readReg64 base) len with
        | none => rw [h] at hres; cases hres
        | some ra0 =>
          rw [h] at hres; dsimp only at hres
          injection hres with hp; injection hp with hra hwb; subst hra; subst hwb
          obtain ⟨_, hre, hval⟩ := ps.resolveAddr_sound h (hag.readReg64_agrees index)
          refine ⟨?_, hval, trivial⟩
          simp only [Arm64.evalAddrMode, hbaseEq]
          have hextVal : Arm64.extendVal .W64 (s.readReg64 index) ext amount = s.readReg64 index := by
            subst hamt
            cases ext <;> first | exact absurd hext (by decide) | simp [Arm64.extendVal]
          rw [hextVal, BitVec.add_comm]
          exact hre
      · simp only [Bool.eq_false_iff.mpr hswap, Bool.false_eq_true, ↓reduceIte] at hres
        cases hres

private theorem resolvedAddrValid_left {ps : Arm64PartialFastState} {n1 n2 : Nat}
    {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid (n1 + n2) ra) :
    ps.ResolvedAddrValid n1 ra := by
  cases ra with
  | static a =>
    obtain ⟨h1, h2⟩ := hval
    exact ⟨h1, by omega⟩
  | rel id off sa =>
    rcases hval with ⟨hsa, r, hlu, hact, hlen⟩
    exact ⟨hsa, r, hlu, hact, by omega⟩

private theorem resolvedAddrValid_shift {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {n1 n2 : Nat} (hn2 : 0 < n2)
    {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid (n1 + n2) ra) :
    ps.ResolvedAddrValid n2 (shiftResolvedAddr n1 ra) ∧
    (shiftResolvedAddr n1 ra).realEa ρ = ra.realEa ρ + BitVec.ofNat 64 n1 := by
  cases ra with
  | static a =>
    obtain ⟨h1, h2⟩ := hval
    have hlt64 : a.toNat + n1 < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at h2; omega
    have htoNat : (a + BitVec.ofNat 64 n1).toNat = a.toNat + n1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hn1 : n1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hlt64]
    exact ⟨⟨by rw [htoNat]; omega, by rw [htoNat]; omega⟩, rfl⟩
  | rel id off sa =>
    rcases hval with ⟨hsa, r, hlu, hact, hlen⟩
    obtain ⟨hrmem, _⟩ := lookupMmapRegion_mem hlu
    have hrwf := hag.mmapsWf.1 r hrmem
    have hmax : r.len ≤ MAX_MMAP_LEN := hrwf.2.2.2
    have hlt64 : off.toNat + n1 < 2 ^ 64 := by unfold MAX_MMAP_LEN at hmax; omega
    have htoNat : (off + BitVec.ofNat 64 n1).toNat = off.toNat + n1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hn1 : n1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hlt64]
    refine ⟨⟨?_, r, hlu, hact, by rw [htoNat]; omega⟩, ?_⟩
    · simp only [hsa, BitVec.add_assoc]
    · simp only [shiftResolvedAddr, ResolvedAddr.realEa, BitVec.add_assoc]

/-! ### Sized & SIMD Load/Store Primitive Soundness -/

private theorem readMemSizedPartial_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {signed : Bool}
    {sz : Arm64.MemWidth} (hval : ps.ResolvedAddrValid sz.bytes ra)
    {v : BitVec 64} {t : RegTag}
    (hr : readMemSizedPartial ps ra signed sz = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) sz.bytes = true ∧
    t.agrees ρ v (s.mem.readSized sz signed (ra.realEa ρ)) ∧
    t.idsLt ps.nextMmapId := by
  cases sz with
  | B8 =>
    simp only [readMemSizedPartial] at hr
    cases h1 : ps.readMemPartial1 ra with
    | none => rw [h1] at hr; cases hr
    | some p =>
      rcases p with ⟨b, bt⟩
      rw [h1] at hr; dsimp only at hr
      obtain ⟨hcr, hbt, hids⟩ := ps.readMemPartial1_sound hag hval h1
      cases signed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        exact ⟨hcr, hbt, hids⟩
      | true =>
        simp only [↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        refine ⟨hcr, ?_, ?_⟩
        · by_cases hc : bt.isConc = true
          · simp only [hc, ↓reduceIte]
            have hbc := regTag_eq_conc_of_isConc hc
            rw [hbc] at hbt
            have hbeq : s.mem.read8 (ra.realEa ρ) = b :=
              bv_eq_of_zeroExtend64 (by omega) hbt
            simp [RegTag.agrees, AsmCore.Mem.readSized, hbeq]
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, RegTag.agrees]
        · by_cases hc : bt.isConc = true <;> simp [hc, RegTag.idsLt]
  | H16 =>
    simp only [readMemSizedPartial] at hr
    cases h2 : ps.readMemPartial2 ra with
    | none => rw [h2] at hr; cases hr
    | some p =>
      rcases p with ⟨h16, ht2⟩
      rw [h2] at hr; dsimp only at hr
      obtain ⟨hcr, hbt, hids⟩ := ps.readMemPartial2_sound hag hval h2
      cases signed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        exact ⟨hcr, hbt, hids⟩
      | true =>
        simp only [↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        refine ⟨hcr, ?_, ?_⟩
        · by_cases hc : ht2.isConc = true
          · simp only [hc, ↓reduceIte]
            have hbc := regTag_eq_conc_of_isConc hc
            rw [hbc] at hbt
            have hheq : s.mem.read16 (ra.realEa ρ) = h16 :=
              bv_eq_of_zeroExtend64 (by omega) hbt
            simp [RegTag.agrees, AsmCore.Mem.readSized, hheq]
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, RegTag.agrees]
        · by_cases hc : ht2.isConc = true <;> simp [hc, RegTag.idsLt]
  | W32 =>
    simp only [readMemSizedPartial] at hr
    cases h4 : ps.readMemPartial4 ra with
    | none => rw [h4] at hr; cases hr
    | some p =>
      rcases p with ⟨w32, ht4⟩
      rw [h4] at hr; dsimp only at hr
      obtain ⟨hcr, hbt, hids⟩ := ps.readMemPartial4_sound hag hval h4
      cases signed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        exact ⟨hcr, hbt, hids⟩
      | true =>
        simp only [↓reduceIte] at hr
        injection hr with hp; injection hp with hv ht; subst hv; subst ht
        refine ⟨hcr, ?_, ?_⟩
        · by_cases hc : ht4.isConc = true
          · simp only [hc, ↓reduceIte]
            have hbc := regTag_eq_conc_of_isConc hc
            rw [hbc] at hbt
            have hweq : s.mem.read32 (ra.realEa ρ) = w32 :=
              bv_eq_of_zeroExtend64 (by omega) hbt
            simp [RegTag.agrees, AsmCore.Mem.readSized, hweq]
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, RegTag.agrees]
        · by_cases hc : ht4.isConc = true <;> simp [hc, RegTag.idsLt]
  | X64 =>
    exact ps.readMemPartial8_sound hag hval hr

private theorem writeMemPartial1_meta {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 8} {tag : ByteTag} (hw : ps.writeMemPartial1 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial1 at hw; dsimp only at hw
  split at hw
  · injection hw with h; subst h; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial2_meta {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 16} {tag : RegTag} (hw : ps.writeMemPartial2 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial2 at hw; dsimp only at hw
  split at hw
  · injection hw with h; subst h; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial4_meta {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 32} {tag : RegTag} (hw : ps.writeMemPartial4 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial4 at hw; dsimp only at hw
  split at hw
  · injection hw with h; subst h; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial8_meta {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 64} {tag : RegTag} (hw : ps.writeMemPartial8 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial8 at hw; dsimp only at hw
  split at hw
  · injection hw with h; subst h; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial16_meta {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 128} {vt : VRegTag} (hw : ps.writeMemPartial16 ra val vt = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial16 at hw; dsimp only at hw
  split at hw
  · injection hw with h; subst h; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemSizedPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {ra : ResolvedAddr} {sz : Arm64.MemWidth} (hval : ps.ResolvedAddrValid sz.bytes ra)
    {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : writeMemSizedPartial ps ra sv tag sz = some ps') :
    s.mem.canWrite (ra.realEa ρ) sz.bytes = true ∧
    s.mem.KeepsFrozen (s.mem.writeSized sz (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.writeSized sz (ra.realEa ρ) av)) ∧
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.writeSized sz (ra.realEa ρ) av)) := by
  cases sz with
  | B8 =>
    have hbs := RegTag.agrees_toByteTag8 htag
    have hb0 : (tag.byteTag 0).agrees ρ (sv.truncate 8) (av.truncate 8) := by
      have h0 := hbs 0 (by omega)
      simpa [RegTag.byteTag, extractLsb'_0_8_eq_truncate] using h0
    have hids0 := Arm64PartialFastState.RegTag.idsLt_byteTag hids (j := 0) (by omega)
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial1_sound hag hval hb0 hids0 hw
    obtain ⟨hm, hn⟩ := writeMemPartial1_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial1_guarded hag hval (aval := av.truncate 8) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | H16 =>
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial2_sound hag hval htag hids hw
    obtain ⟨hm, hn⟩ := writeMemPartial2_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial2_guarded hag hval (aval := av.truncate 16) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | W32 =>
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial4_sound hag hval htag hids hw
    obtain ⟨hm, hn⟩ := writeMemPartial4_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial4_guarded hag hval (aval := av.truncate 32) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | X64 =>
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial8_sound hag hval htag hids hw
    obtain ⟨hm, hn⟩ := writeMemPartial8_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial8_guarded hag hval (av := av) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩

private theorem readMemSimdPartial_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {sz : Arm64.SimdMemSize}
    (hval : ps.ResolvedAddrValid sz.bytes ra)
    {v : BitVec 128} {vt : VRegTag}
    (hr : readMemSimdPartial ps ra sz = some (v, vt)) :
    s.mem.canRead (ra.realEa ρ) sz.bytes = true ∧
    vt.agrees ρ v (s.mem.readSimdSized sz (ra.realEa ρ)) ∧
    vt.idsLt ps.nextMmapId := by
  cases sz with
  | B8 =>
    simp only [readMemSimdPartial] at hr
    cases h1 : ps.readMemPartial1 ra with
    | none => rw [h1] at hr; cases hr
    | some p =>
      rcases p with ⟨b, t⟩
      rw [h1] at hr; dsimp only at hr
      injection hr with hp; injection hp with hv hvt; subst hv; subst hvt
      obtain ⟨hcr, htag, hids⟩ := ps.readMemPartial1_sound hag hval h1
      have hlo := VRegTag.agrees_ofLo64 htag
      rw [append_zero64_zeroExtend64 (by omega), append_zero64_zeroExtend64 (by omega)] at hlo
      exact ⟨hcr, hlo, vregTag_idsLt_ofLo64 hids⟩
  | H16 =>
    simp only [readMemSimdPartial] at hr
    cases h2 : ps.readMemPartial2 ra with
    | none => rw [h2] at hr; cases hr
    | some p =>
      rcases p with ⟨h16, t⟩
      rw [h2] at hr; dsimp only at hr
      injection hr with hp; injection hp with hv hvt; subst hv; subst hvt
      obtain ⟨hcr, htag, hids⟩ := ps.readMemPartial2_sound hag hval h2
      have hlo := VRegTag.agrees_ofLo64 htag
      rw [append_zero64_zeroExtend64 (by omega), append_zero64_zeroExtend64 (by omega)] at hlo
      exact ⟨hcr, hlo, vregTag_idsLt_ofLo64 hids⟩
  | S32 =>
    simp only [readMemSimdPartial] at hr
    cases h4 : ps.readMemPartial4 ra with
    | none => rw [h4] at hr; cases hr
    | some p =>
      rcases p with ⟨w32, t⟩
      rw [h4] at hr; dsimp only at hr
      injection hr with hp; injection hp with hv hvt; subst hv; subst hvt
      obtain ⟨hcr, htag, hids⟩ := ps.readMemPartial4_sound hag hval h4
      have hlo := VRegTag.agrees_ofLo64 htag
      rw [append_zero64_zeroExtend64 (by omega), append_zero64_zeroExtend64 (by omega)] at hlo
      exact ⟨hcr, hlo, vregTag_idsLt_ofLo64 hids⟩
  | D64 =>
    simp only [readMemSimdPartial] at hr
    cases h8 : ps.readMemPartial8 ra with
    | none => rw [h8] at hr; cases hr
    | some p =>
      rcases p with ⟨d64, t⟩
      rw [h8] at hr; dsimp only at hr
      injection hr with hp; injection hp with hv hvt; subst hv; subst hvt
      obtain ⟨hcr, htag, hids⟩ := ps.readMemPartial8_sound hag hval h8
      have hlo := VRegTag.agrees_ofLo64 htag
      rw [append_zero64_eq_zeroExtend128, append_zero64_eq_zeroExtend128] at hlo
      exact ⟨hcr, hlo, vregTag_idsLt_ofLo64 hids⟩
  | Q128 =>
    exact ps.readMemPartial16_sound hag hval hr

private theorem writeMemSimdPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {ra : ResolvedAddr} {sz : Arm64.SimdMemSize} (hval : ps.ResolvedAddrValid sz.bytes ra)
    {sv av : BitVec 128} {vt : VRegTag}
    (hvt : vt.agrees ρ sv av) (hids : vt.idsLt ps.nextMmapId)
    (hw : writeMemSimdPartial ps ra sv vt sz = some ps') :
    s.mem.canWrite (ra.realEa ρ) sz.bytes = true ∧
    s.mem.KeepsFrozen (s.mem.writeSimdSized sz (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.writeSimdSized sz (ra.realEa ρ) av)) ∧
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.writeSimdSized sz (ra.realEa ρ) av)) := by
  have hloTag : vt.toLoRegTag.agrees ρ (sv.truncate 64) (av.truncate 64) := by
    simpa [extractLsb'_0_64_eq_truncate] using VRegTag.agrees_toLoRegTag hvt
  have hloIds : vt.toLoRegTag.idsLt ps.nextMmapId := vregTag_idsLt_toLoRegTag hids
  cases sz with
  | B8 =>
    have hlo8 : vt.lo8.agrees ρ (sv.truncate 64) (av.truncate 64) := by
      simpa [extractLsb'_0_64_eq_truncate] using ((VRegTag.agrees_iff_halves ρ sv av vt).mp hvt).1
    have hb0 : (vt.lo8.get 0).agrees ρ (sv.truncate 8) (av.truncate 8) := by
      have h0 := hlo8 0 (by omega)
      simpa [extractLsb'_0_8_eq_truncate, truncate64_truncate8] using h0
    have hids0 : (vt.lo8.get 0).idsLt ps.nextMmapId := hids.1 0 (by omega)
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial1_sound hag hval hb0 hids0 hw
    obtain ⟨hm, hn⟩ := writeMemPartial1_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial1_guarded hag hval (aval := av.truncate 8) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | H16 =>
    simp only [writeMemSimdPartial] at hw
    have hw' : ps.writeMemPartial2 ra ((sv.truncate 64).truncate 16) vt.toLoRegTag = some ps' := by
      simpa [truncate64_truncate16] using hw
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial2_sound hag hval hloTag hloIds hw'
    obtain ⟨hm, hn⟩ := writeMemPartial2_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial2_guarded hag hval (aval := av.truncate 16) hw
    rw [truncate64_truncate16] at hkf hag'
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | S32 =>
    simp only [writeMemSimdPartial] at hw
    have hw' : ps.writeMemPartial4 ra ((sv.truncate 64).truncate 32) vt.toLoRegTag = some ps' := by
      simpa [truncate64_truncate32] using hw
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial4_sound hag hval hloTag hloIds hw'
    obtain ⟨hm, hn⟩ := writeMemPartial4_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial4_guarded hag hval (aval := av.truncate 32) hw
    rw [truncate64_truncate32] at hkf hag'
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | D64 =>
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial8_sound hag hval hloTag hloIds hw
    obtain ⟨hm, hn⟩ := writeMemPartial8_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial8_guarded hag hval (av := av.truncate 64) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩
  | Q128 =>
    obtain ⟨hcw, hkf, hag'⟩ := ps.writeMemPartial16_sound hag hval hvt hids hw
    obtain ⟨hm, hn⟩ := writeMemPartial16_meta hw
    obtain ⟨hgs, hperm, hgp⟩ := ps.writeMemPartial16_guarded hag hval (av := av) hw
    exact ⟨hcw, hkf, hag', hm, hn, hgs, hperm, hgp⟩

private theorem resolvedAddrValid_of_mmaps_eq {ps1 ps2 : Arm64PartialFastState}
    (hm : ps2.mmaps = ps1.mmaps) {len : Nat} {ra : ResolvedAddr}
    (hval : ps1.ResolvedAddrValid len ra) :
    ps2.ResolvedAddrValid len ra := by
  cases ra with
  | static a => exact hval
  | rel id off sa =>
    rcases hval with ⟨hsa, r, hlu, hact, hlen⟩
    exact ⟨hsa, r, by rw [hm]; exact hlu, hact, hlen⟩

/-! ### Per-Instruction Soundness Theorems -/

private theorem evalLdrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {sz : Arm64.MemWidth} {signed : Bool} {rt : Arm64.Reg} {addr : Arm64.AddrMode}
    (hstep : evalLdrPartial ps w sz signed rt addr = some ps') :
    ps'.Agrees ρ (Arm64.execLdr w sz signed rt addr s) ∧
    s.mem.KeepsFrozen (Arm64.execLdr w sz signed rt addr s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execLdr w sz signed rt addr s).mem) := by
  unfold evalLdrPartial at hstep
  unfold Arm64.execLdr
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    cases hres : resolveAddrMode ps sz.bytes addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      cases hr : readMemSizedPartial ps ra signed sz with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rcases q with ⟨v, t⟩
        rw [hr] at hstep; dsimp only at hstep
        obtain ⟨hcr, htag, hids⟩ := readMemSizedPartial_sound hag hval hr
        cases hset : setRegChecked (applyPartialWriteback ps wb) w rt v t with
        | none => rw [hset] at hstep; cases hstep
        | some ps2 =>
          rw [hset] at hstep; dsimp only at hstep
          injection hstep with hps'; subst hps'
          obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps wb
          obtain ⟨hset_gs, hset_mem⟩ := setRegChecked_guarded hset
          have hgs : ps2.advancePc.guardedStatic = ps.guardedStatic := by
            simp [hset_gs, hwb_gs]
          have hfm : ps2.advancePc.fs.mem = ps.fs.mem := by
            simp [hset_mem, hwb_mem]
          rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
          rw [hev] at hre hwb; dsimp only at hre hwb ⊢
          rw [hre] at hcr htag
          obtain ⟨hag1, hid1⟩ := applyPartialWriteback_agrees hag hwb
          obtain ⟨hag2, _⟩ := setRegChecked_agrees hag1 w rt htag (hid1 ▸ hids) hset
          simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases realWb with
          | none =>
            exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl s.mem, hgs,
              fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                GuardedPreserved.refl _ _⟩⟩
          | some p =>
            exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl s.mem, hgs,
              fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                GuardedPreserved.refl _ _⟩⟩

private theorem evalLdrLitPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {signed : Bool} {rt : Arm64.Reg} {offset : BitVec 64}
    (hstep : evalLdrLitPartial ps w signed rt offset = some ps') :
    ps'.Agrees ρ (Arm64.execLdrLit w (if signed then .W32 else (w : Arm64.MemWidth)) signed rt offset s) ∧
    s.mem.KeepsFrozen
      (Arm64.execLdrLit w (if signed then .W32 else (w : Arm64.MemWidth)) signed rt offset s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem
        (Arm64.execLdrLit w (if signed then .W32 else (w : Arm64.MemWidth)) signed rt offset s).mem) := by
  unfold evalLdrLitPartial at hstep
  unfold Arm64.execLdrLit
  have hsz : (if signed then Arm64.MemWidth.W32 else widthToMemWidth w) =
      (if signed then Arm64.MemWidth.W32 else (w : Arm64.MemWidth)) := by
    cases signed <;> cases w <;> rfl
  dsimp only at hstep
  rw [hsz] at hstep
  generalize (if signed then Arm64.MemWidth.W32 else (w : Arm64.MemWidth)) = sz at hstep ⊢
  cases hres : ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes with
  | none => rw [hres] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    have hpc : RegTag.conc.agrees ρ (ps.fs.pc + offset) (s.pc + offset) := by
      simp [RegTag.agrees, hag.pc]
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres hpc
    cases hr : readMemSizedPartial ps ra signed sz with
    | none => rw [hr] at hstep; cases hstep
    | some q =>
      rcases q with ⟨v, t⟩
      rw [hr] at hstep; dsimp only at hstep
      obtain ⟨hcr, htag, hids⟩ := readMemSizedPartial_sound hag hval hr
      cases hset : setRegChecked ps w rt v t with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; dsimp only at hstep
        injection hstep with hps'; subst hps'
        obtain ⟨hset_gs, hset_mem⟩ := setRegChecked_guarded hset
        have hgs : ps1.advancePc.guardedStatic = ps.guardedStatic := by simp [hset_gs]
        have hfm : ps1.advancePc.fs.mem = ps.fs.mem := by simp [hset_mem]
        rw [hre] at hcr htag
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hag1, _⟩ := setRegChecked_agrees hag w rt htag hids hset
        refine ⟨Arm64PartialFastState.advancePc_agrees hag1, ?_, hgs, fun hgm =>
          ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm, ?_⟩⟩
        · simp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64]
          exact keepsFrozen_refl s.mem
        · simp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64]
          exact GuardedPreserved.refl _ _

private theorem evalStrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.MemWidth} {rt : Arm64.Reg} {addr : Arm64.AddrMode}
    (hstep : evalStrPartial ps sz rt addr = some ps') :
    ps'.Agrees ρ (Arm64.execStr sz rt addr s) ∧
    s.mem.KeepsFrozen (Arm64.execStr sz rt addr s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execStr sz rt addr s).mem) := by
  unfold evalStrPartial at hstep
  unfold Arm64.execStr
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    cases hres : resolveAddrMode ps sz.bytes addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      cases hw : writeMemSizedPartial ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz with
      | none => rw [hw] at hstep; cases hstep
      | some ps1 =>
        rw [hw] at hstep; dsimp only at hstep
        injection hstep with hps'; subst hps'
        rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
        rw [hev] at hre hwb; dsimp only at hre hwb ⊢
        obtain ⟨hcw, hkf, hag1, _, hid1, hgs1, hperm1, hgp1⟩ :=
          writeMemSizedPartial_sound hag hval (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw
        obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps1 wb
        have hgs : (applyPartialWriteback ps1 wb).advancePc.guardedStatic = ps.guardedStatic := by
          simp [hwb_gs, hgs1]
        have hperm : ∀ a, (applyPartialWriteback ps1 wb).advancePc.fs.mem.perm a = ps.fs.mem.perm a := by
          intro a; simp [hwb_mem, hperm1]
        rw [hre] at hcw hkf hag1 hgp1
        obtain ⟨hag2, _⟩ := applyPartialWriteback_agrees hag1 (hid1.symm ▸ hwb)
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases realWb with
        | none =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf, hgs, fun hgm =>
            ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
             hgp1 hgm⟩⟩
        | some p =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf, hgs, fun hgm =>
            ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
             hgp1 hgm⟩⟩

private theorem evalLdpPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {signed : Bool} {rt1 rt2 : Arm64.Reg} {addr : Arm64.AddrMode}
    (hstep : evalLdpPartial ps w signed rt1 rt2 addr = some ps') :
    ps'.Agrees ρ (Arm64.execLdp w signed rt1 rt2 addr s) ∧
    s.mem.KeepsFrozen (Arm64.execLdp w signed rt1 rt2 addr s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execLdp w signed rt1 rt2 addr s).mem) := by
  unfold evalLdpPartial at hstep
  unfold Arm64.execLdp
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    let sz : Arm64.MemWidth := if signed then .W32 else widthToMemWidth w
    let outW : Arm64.Width := if signed then .W64 else w
    have hszPos : 0 < sz.bytes := by cases signed <;> cases w <;> decide
    cases hres : resolveAddrMode ps (sz.bytes + sz.bytes) addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      have hval1 : ps.ResolvedAddrValid sz.bytes ra := resolvedAddrValid_left hval
      obtain ⟨hval2, hre2⟩ := resolvedAddrValid_shift hag hszPos hval
      cases hr1 : readMemSizedPartial ps ra signed sz with
      | none => rw [hr1] at hstep; cases hstep
      | some q1 =>
        rcases q1 with ⟨v1, t1⟩
        rw [hr1] at hstep; dsimp only at hstep
        cases hr2 : readMemSizedPartial ps (shiftResolvedAddr sz.bytes ra) signed sz with
        | none => rw [hr2] at hstep; cases hstep
        | some q2 =>
          rcases q2 with ⟨v2, t2⟩
          rw [hr2] at hstep; dsimp only at hstep
          obtain ⟨hcr1, htag1, hids1⟩ := readMemSizedPartial_sound hag hval1 hr1
          obtain ⟨hcr2, htag2, hids2⟩ := readMemSizedPartial_sound hag hval2 hr2
          cases hset1 : setRegChecked (applyPartialWriteback ps wb) outW rt1 v1 t1 with
          | none => rw [hset1] at hstep; cases hstep
          | some ps2 =>
            rw [hset1] at hstep; dsimp only at hstep
            cases hset2 : setRegChecked ps2 outW rt2 v2 t2 with
            | none => rw [hset2] at hstep; cases hstep
            | some ps3 =>
              rw [hset2] at hstep; dsimp only at hstep
              injection hstep with hps'; subst hps'
              obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps wb
              obtain ⟨hs1_gs, hs1_mem⟩ := setRegChecked_guarded hset1
              obtain ⟨hs2_gs, hs2_mem⟩ := setRegChecked_guarded hset2
              have hgs : ps3.advancePc.guardedStatic = ps.guardedStatic := by
                simp [hs2_gs, hs1_gs, hwb_gs]
              have hfm : ps3.advancePc.fs.mem = ps.fs.mem := by
                simp [hs2_mem, hs1_mem, hwb_mem]
              rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
              rw [hev] at hre hwb; dsimp only at hre hwb ⊢
              rw [hre2, hre] at hcr2 htag2
              rw [hre] at hcr1 htag1
              obtain ⟨hag1, hid1⟩ := applyPartialWriteback_agrees hag hwb
              obtain ⟨hag2, hid2⟩ := setRegChecked_agrees hag1 outW rt1 htag1 (hid1 ▸ hids1) hset1
              obtain ⟨hag3, _⟩ :=
                setRegChecked_agrees hag2 outW rt2 htag2 (hid2 ▸ hid1 ▸ hids2) hset2
              cases signed <;> cases w <;> (
                simp only [sz, outW, widthToMemWidth, AsmCore.MemWidth.bytes,
                  Bool.false_eq_true, ↓reduceIte] at hcr1 hcr2 hag3 ⊢
                try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hcr2 hag3
                try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hcr2 hag3
                simp only [hcr1, hcr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases realWb with
                | none =>
                  exact ⟨Arm64PartialFastState.advancePc_agrees hag3, keepsFrozen_refl s.mem, hgs,
                    fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                      GuardedPreserved.refl _ _⟩⟩
                | some p =>
                  exact ⟨Arm64PartialFastState.advancePc_agrees hag3, keepsFrozen_refl s.mem, hgs,
                    fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                      GuardedPreserved.refl _ _⟩⟩)

private theorem evalStpPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {rt1 rt2 : Arm64.Reg} {addr : Arm64.AddrMode}
    (hstep : evalStpPartial ps w rt1 rt2 addr = some ps') :
    ps'.Agrees ρ (Arm64.execStp w rt1 rt2 addr s) ∧
    s.mem.KeepsFrozen (Arm64.execStp w rt1 rt2 addr s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execStp w rt1 rt2 addr s).mem) := by
  unfold evalStpPartial at hstep
  unfold Arm64.execStp
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    let sz : Arm64.MemWidth := widthToMemWidth w
    have hszPos : 0 < sz.bytes := by cases w <;> decide
    cases hres : resolveAddrMode ps (sz.bytes + sz.bytes) addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      have hval1 : ps.ResolvedAddrValid sz.bytes ra := resolvedAddrValid_left hval
      obtain ⟨hval2, hre2⟩ := resolvedAddrValid_shift hag hszPos hval
      cases hw1 : writeMemSizedPartial ps ra (ps.fs.readReg64 rt1) (ps.getGprTag rt1) sz with
      | none => rw [hw1] at hstep; cases hstep
      | some ps1 =>
        rw [hw1] at hstep; dsimp only at hstep
        cases hw2 : writeMemSizedPartial ps1 (shiftResolvedAddr sz.bytes ra)
            (ps.fs.readReg64 rt2) (ps.getGprTag rt2) sz with
        | none => rw [hw2] at hstep; cases hstep
        | some ps2 =>
          rw [hw2] at hstep; dsimp only at hstep
          injection hstep with hps'; subst hps'
          rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
          rw [hev] at hre hwb; dsimp only at hre hwb ⊢
          obtain ⟨hcw1, hkf1, hag1, hm1, hid1, hgs1, hperm1, hgp1⟩ :=
            writeMemSizedPartial_sound hag hval1
              (hag.readReg64_agrees rt1) (hag.readReg64_idsLt rt1) hw1
          have hval2' : ps1.ResolvedAddrValid sz.bytes (shiftResolvedAddr sz.bytes ra) :=
            resolvedAddrValid_of_mmaps_eq hm1 hval2
          obtain ⟨hcw2', hkf2, hag2, _, hid2, hgs2, hperm2, hgp2⟩ :=
            writeMemSizedPartial_sound hag1 hval2'
              (hag.readReg64_agrees rt2) (hid1.symm ▸ hag.readReg64_idsLt rt2) hw2
          obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps2 wb
          have hgs : (applyPartialWriteback ps2 wb).advancePc.guardedStatic = ps.guardedStatic := by
            simp [hwb_gs, hgs2, hgs1]
          have hperm : ∀ a, (applyPartialWriteback ps2 wb).advancePc.fs.mem.perm a = ps.fs.mem.perm a := by
            intro a; simp [hwb_mem, hperm2, hperm1]
          have hgp : GuardedStaticMapped ps →
              GuardedPreserved ps.guardedStatic s.mem
                ((s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt1)).writeSized sz
                  ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readReg64 rt2)) := by
            intro hgm
            have hgm1 : GuardedStaticMapped ps1 :=
              guardedStaticMapped_of_same_perm hgs1 (fun a _ hm => by rw [hperm1 a]; exact hm) hgm
            have h2 := hgp2 hgm1
            rw [hgs1] at h2
            exact (hgp1 hgm).trans h2
          have hcw2 : s.mem.canWrite ((shiftResolvedAddr sz.bytes ra).realEa ρ) sz.bytes = true := by
            have hperm' : ∀ a, (s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt1)).perm a =
                s.mem.perm a := fun a => mem_writeSized_perm s.mem sz _ a _
            rw [← canWrite_of_perm_eq hperm']
            exact hcw2'
          have hkf : s.mem.KeepsFrozen
              ((s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt1)).writeSized sz
                ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readReg64 rt2)) :=
            keepsFrozen_trans hkf1 hkf2
          have hag2' : ps2.Agrees ρ
              (s.setMem ((s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt1)).writeSized sz
                ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readReg64 rt2))) := hag2
          rw [hre2, hre] at hcw2 hkf hag2' hgp
          rw [hre] at hcw1
          obtain ⟨hag3, _⟩ := applyPartialWriteback_agrees hag2' (hid2.symm ▸ hid1.symm ▸ hwb)
          cases w <;> (
            dsimp only [sz, widthToMemWidth, AsmCore.MemWidth.bytes] at hcw1 hcw2 hkf hag3 hgp ⊢
            try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hcw2 hkf hag3 hgp
            try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hcw2 hkf hag3 hgp
            simp only [hcw1, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases realWb with
            | none =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, hkf, hgs, fun hgm =>
                ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
                 hgp hgm⟩⟩
            | some p =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, hkf, hgs, fun hgm =>
                ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
                 hgp hgm⟩⟩)

private theorem evalLdrSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.SimdMemSize} {vt : Arm64.VReg} {addr : Arm64.AddrMode}
    (hstep : evalLdrSimdPartial ps sz vt addr = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.ldrSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure (.ldrSimd sz vt addr) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure (.ldrSimd sz vt addr) s).mem) := by
  unfold evalLdrSimdPartial at hstep
  dsimp only [Arm64.execInstPure]
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    cases hres : resolveAddrMode ps sz.bytes addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      cases hr : readMemSimdPartial ps ra sz with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rcases q with ⟨v, vtag⟩
        rw [hr] at hstep; dsimp only at hstep
        injection hstep with hps'; subst hps'
        obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps wb
        have hgs : ((applyPartialWriteback ps wb).setVReg vt v vtag).advancePc.guardedStatic =
            ps.guardedStatic := by simp [hwb_gs]
        have hfm : ((applyPartialWriteback ps wb).setVReg vt v vtag).advancePc.fs.mem =
            ps.fs.mem := by simp [hwb_mem]
        rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
        rw [hev] at hre hwb; dsimp only at hre hwb ⊢
        obtain ⟨hcr, hvt, hids⟩ := readMemSimdPartial_sound hag hval hr
        rw [hre] at hcr hvt
        obtain ⟨hag1, hid1⟩ := applyPartialWriteback_agrees hag hwb
        have hag2 := Arm64PartialFastState.setVReg_agrees hag1 vt hvt (hid1 ▸ hids)
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases realWb with
        | none =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl s.mem, hgs,
            fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
              GuardedPreserved.refl _ _⟩⟩
        | some p =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl s.mem, hgs,
            fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
              GuardedPreserved.refl _ _⟩⟩

private theorem evalLdrSimdLitPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.SimdMemSize} {vt : Arm64.VReg} {offset : BitVec 64}
    (hstep : evalLdrSimdLitPartial ps sz vt offset = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.ldrSimdLit sz vt offset) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure (.ldrSimdLit sz vt offset) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure (.ldrSimdLit sz vt offset) s).mem) := by
  unfold evalLdrSimdLitPartial at hstep
  dsimp only [Arm64.execInstPure]
  cases hres : ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes with
  | none => rw [hres] at hstep; cases hstep
  | some ra =>
    rw [hres] at hstep; dsimp only at hstep
    have hpc : RegTag.conc.agrees ρ (ps.fs.pc + offset) (s.pc + offset) := by
      simp [RegTag.agrees, hag.pc]
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres hpc
    cases hr : readMemSimdPartial ps ra sz with
    | none => rw [hr] at hstep; cases hstep
    | some q =>
      rcases q with ⟨v, vtag⟩
      rw [hr] at hstep; dsimp only at hstep
      injection hstep with hps'; subst hps'
      have hgs : (ps.setVReg vt v vtag).advancePc.guardedStatic = ps.guardedStatic := by simp
      have hfm : (ps.setVReg vt v vtag).advancePc.fs.mem = ps.fs.mem := by simp
      obtain ⟨hcr, hvt, hids⟩ := readMemSimdPartial_sound hag hval hr
      rw [hre] at hcr hvt
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hag1 := Arm64PartialFastState.setVReg_agrees hag vt hvt hids
      refine ⟨Arm64PartialFastState.advancePc_agrees hag1, ?_, hgs, fun hgm =>
        ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm, ?_⟩⟩
      · simp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeVReg128]
        exact keepsFrozen_refl s.mem
      · simp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeVReg128]
        exact GuardedPreserved.refl _ _

private theorem evalStrSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.SimdMemSize} {vt : Arm64.VReg} {addr : Arm64.AddrMode}
    (hstep : evalStrSimdPartial ps sz vt addr = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.strSimd sz vt addr) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure (.strSimd sz vt addr) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure (.strSimd sz vt addr) s).mem) := by
  unfold evalStrSimdPartial at hstep
  dsimp only [Arm64.execInstPure]
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    cases hres : resolveAddrMode ps sz.bytes addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      cases hw : writeMemSimdPartial ps ra (ps.fs.readVReg vt) (ps.getVRegTag vt) sz with
      | none => rw [hw] at hstep; cases hstep
      | some ps1 =>
        rw [hw] at hstep; dsimp only at hstep
        injection hstep with hps'; subst hps'
        rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
        rw [hev] at hre hwb; dsimp only at hre hwb ⊢
        obtain ⟨hcw, hkf, hag1, _, hid1, hgs1, hperm1, hgp1⟩ :=
          writeMemSimdPartial_sound hag hval
            (hag.readVReg_agrees vt) (hag.vregTagsIdsLt vt) hw
        obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps1 wb
        have hgs : (applyPartialWriteback ps1 wb).advancePc.guardedStatic = ps.guardedStatic := by
          simp [hwb_gs, hgs1]
        have hperm : ∀ a, (applyPartialWriteback ps1 wb).advancePc.fs.mem.perm a = ps.fs.mem.perm a := by
          intro a; simp [hwb_mem, hperm1]
        rw [hre] at hcw hkf hag1 hgp1
        obtain ⟨hag2, _⟩ := applyPartialWriteback_agrees hag1 (hid1.symm ▸ hwb)
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases realWb with
        | none =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf, hgs, fun hgm =>
            ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
             hgp1 hgm⟩⟩
        | some p =>
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf, hgs, fun hgm =>
            ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
             hgp1 hgm⟩⟩

private theorem evalLdpSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.SimdMemSize} {vt1 vt2 : Arm64.VReg} {addr : Arm64.AddrMode}
    (hstep : evalLdpSimdPartial ps sz vt1 vt2 addr = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.ldpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure (.ldpSimd sz vt1 vt2 addr) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure (.ldpSimd sz vt1 vt2 addr) s).mem) := by
  unfold evalLdpSimdPartial at hstep
  dsimp only [Arm64.execInstPure]
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have hszPos : 0 < sz.bytes := by cases sz <;> decide
    cases hres : resolveAddrMode ps (sz.bytes + sz.bytes) addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      have hval1 : ps.ResolvedAddrValid sz.bytes ra := resolvedAddrValid_left hval
      obtain ⟨hval2, hre2⟩ := resolvedAddrValid_shift hag hszPos hval
      cases hr1 : readMemSimdPartial ps ra sz with
      | none => rw [hr1] at hstep; cases hstep
      | some q1 =>
        rcases q1 with ⟨v1, t1⟩
        rw [hr1] at hstep; dsimp only at hstep
        cases hr2 : readMemSimdPartial ps (shiftResolvedAddr sz.bytes ra) sz with
        | none => rw [hr2] at hstep; cases hstep
        | some q2 =>
          rcases q2 with ⟨v2, t2⟩
          rw [hr2] at hstep; dsimp only at hstep
          injection hstep with hps'; subst hps'
          obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps wb
          have hgs : (((applyPartialWriteback ps wb).setVReg vt1 v1 t1).setVReg vt2 v2 t2).advancePc.guardedStatic =
              ps.guardedStatic := by simp [hwb_gs]
          have hfm : (((applyPartialWriteback ps wb).setVReg vt1 v1 t1).setVReg vt2 v2 t2).advancePc.fs.mem =
              ps.fs.mem := by simp [hwb_mem]
          rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
          rw [hev] at hre hwb; dsimp only at hre hwb ⊢
          obtain ⟨hcr1, hvt1, hids1⟩ := readMemSimdPartial_sound hag hval1 hr1
          obtain ⟨hcr2, hvt2, hids2⟩ := readMemSimdPartial_sound hag hval2 hr2
          rw [hre2, hre] at hcr2 hvt2
          rw [hre] at hcr1 hvt1
          obtain ⟨hag1, hid1⟩ := applyPartialWriteback_agrees hag hwb
          have hag2 := Arm64PartialFastState.setVReg_agrees hag1 vt1 hvt1 (hid1 ▸ hids1)
          have hid2 : ((applyPartialWriteback ps wb).setVReg vt1 v1 t1).nextMmapId =
              ps.nextMmapId := by
            simp only [Arm64PartialFastState.setVReg, VRegTag.force_eq, forceR32_eq]
            exact hid1
          have hag3 := Arm64PartialFastState.setVReg_agrees hag2 vt2 hvt2 (hid2 ▸ hids2)
          cases sz <;> (
            simp only [Arm64.SimdMemSize.bytes] at hcr1 hcr2 hag3 ⊢
            try rw [show BitVec.ofNat 64 1 = 1#64 from rfl] at hcr2 hag3
            try rw [show BitVec.ofNat 64 2 = 2#64 from rfl] at hcr2 hag3
            try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hcr2 hag3
            try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hcr2 hag3
            try rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at hcr2 hag3
            simp only [hcr1, hcr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases realWb with
            | none =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, keepsFrozen_refl s.mem, hgs,
                fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                  GuardedPreserved.refl _ _⟩⟩
            | some p =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, keepsFrozen_refl s.mem, hgs,
                fun hgm => ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
                  GuardedPreserved.refl _ _⟩⟩)

private theorem evalStpSimdPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sz : Arm64.SimdMemSize} {vt1 vt2 : Arm64.VReg} {addr : Arm64.AddrMode}
    (hstep : evalStpSimdPartial ps sz vt1 vt2 addr = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.stpSimd sz vt1 vt2 addr) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure (.stpSimd sz vt1 vt2 addr) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure (.stpSimd sz vt1 vt2 addr) s).mem) := by
  unfold evalStpSimdPartial at hstep
  dsimp only [Arm64.execInstPure]
  rw [fastCheckAddrSPAligned_eq hag addr] at hstep
  by_cases hsp : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [hsp, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have hszPos : 0 < sz.bytes := by cases sz <;> decide
    cases hres : resolveAddrMode ps (sz.bytes + sz.bytes) addr with
    | none => rw [hres] at hstep; cases hstep
    | some p =>
      rcases p with ⟨ra, wb⟩
      rw [hres] at hstep; dsimp only at hstep
      obtain ⟨hre, hval, hwb⟩ := resolveAddrMode_sound hag hres
      have hval1 : ps.ResolvedAddrValid sz.bytes ra := resolvedAddrValid_left hval
      obtain ⟨hval2, hre2⟩ := resolvedAddrValid_shift hag hszPos hval
      cases hw1 : writeMemSimdPartial ps ra (ps.fs.readVReg vt1) (ps.getVRegTag vt1) sz with
      | none => rw [hw1] at hstep; cases hstep
      | some ps1 =>
        rw [hw1] at hstep; dsimp only at hstep
        cases hw2 : writeMemSimdPartial ps1 (shiftResolvedAddr sz.bytes ra)
            (ps.fs.readVReg vt2) (ps.getVRegTag vt2) sz with
        | none => rw [hw2] at hstep; cases hstep
        | some ps2 =>
          rw [hw2] at hstep; dsimp only at hstep
          injection hstep with hps'; subst hps'
          rcases hev : Arm64.evalAddrMode s addr with ⟨realEa, realWb⟩
          rw [hev] at hre hwb; dsimp only at hre hwb ⊢
          obtain ⟨hcw1, hkf1, hag1, hm1, hid1, hgs1, hperm1, hgp1⟩ :=
            writeMemSimdPartial_sound hag hval1
              (hag.readVReg_agrees vt1) (hag.vregTagsIdsLt vt1) hw1
          have hval2' : ps1.ResolvedAddrValid sz.bytes (shiftResolvedAddr sz.bytes ra) :=
            resolvedAddrValid_of_mmaps_eq hm1 hval2
          obtain ⟨hcw2', hkf2, hag2, _, hid2, hgs2, hperm2, hgp2⟩ :=
            writeMemSimdPartial_sound hag1 hval2'
              (hag.readVReg_agrees vt2) (hid1.symm ▸ hag.vregTagsIdsLt vt2) hw2
          obtain ⟨hwb_gs, hwb_mem⟩ := applyPartialWriteback_guarded ps2 wb
          have hgs : (applyPartialWriteback ps2 wb).advancePc.guardedStatic = ps.guardedStatic := by
            simp [hwb_gs, hgs2, hgs1]
          have hperm : ∀ a, (applyPartialWriteback ps2 wb).advancePc.fs.mem.perm a = ps.fs.mem.perm a := by
            intro a; simp [hwb_mem, hperm2, hperm1]
          have hgp : GuardedStaticMapped ps →
              GuardedPreserved ps.guardedStatic s.mem
                ((s.mem.writeSimdSized sz (ra.realEa ρ) (s.readVReg128 vt1)).writeSimdSized sz
                  ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readVReg128 vt2)) := by
            intro hgm
            have hgm1 : GuardedStaticMapped ps1 :=
              guardedStaticMapped_of_same_perm hgs1 (fun a _ hm => by rw [hperm1 a]; exact hm) hgm
            have h2 := hgp2 hgm1
            rw [hgs1] at h2
            exact (hgp1 hgm).trans h2
          have hcw2 : s.mem.canWrite ((shiftResolvedAddr sz.bytes ra).realEa ρ) sz.bytes = true := by
            have hperm' : ∀ a, (s.mem.writeSimdSized sz (ra.realEa ρ) (s.readVReg128 vt1)).perm a =
                s.mem.perm a := fun a => mem_writeSimdSized_perm s.mem sz _ a _
            rw [← canWrite_of_perm_eq hperm']
            exact hcw2'
          have hkf : s.mem.KeepsFrozen
              ((s.mem.writeSimdSized sz (ra.realEa ρ) (s.readVReg128 vt1)).writeSimdSized sz
                ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readVReg128 vt2)) :=
            keepsFrozen_trans hkf1 hkf2
          have hag2' : ps2.Agrees ρ
              (s.setMem ((s.mem.writeSimdSized sz (ra.realEa ρ) (s.readVReg128 vt1)).writeSimdSized sz
                ((shiftResolvedAddr sz.bytes ra).realEa ρ) (s.readVReg128 vt2))) := hag2
          rw [hre2, hre] at hcw2 hkf hag2' hgp
          rw [hre] at hcw1
          obtain ⟨hag3, _⟩ := applyPartialWriteback_agrees hag2' (hid2.symm ▸ hid1.symm ▸ hwb)
          cases sz <;> (
            simp only [Arm64.SimdMemSize.bytes] at hcw1 hcw2 hkf hag3 hgp ⊢
            try rw [show BitVec.ofNat 64 1 = 1#64 from rfl] at hcw2 hkf hag3 hgp
            try rw [show BitVec.ofNat 64 2 = 2#64 from rfl] at hcw2 hkf hag3 hgp
            try rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hcw2 hkf hag3 hgp
            try rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hcw2 hkf hag3 hgp
            try rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at hcw2 hkf hag3 hgp
            simp only [hcw1, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases realWb with
            | none =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, hkf, hgs, fun hgm =>
                ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
                 hgp hgm⟩⟩
            | some p =>
              exact ⟨Arm64PartialFastState.advancePc_agrees hag3, hkf, hgs, fun hgm =>
                ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
                 hgp hgm⟩⟩)

private theorem execInstPure_ldnpSimd_eq (sz : Arm64.SimdMemSize) (vt1 vt2 : Arm64.VReg)
    (rn : Arm64.Reg) (offset : BitVec 64) (s : Arm64.State) :
    Arm64.execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s =
      Arm64.execInstPure (.ldpSimd sz vt1 vt2 (.Offset rn offset)) s := by
  cases sz <;> rfl

private theorem execInstPure_stnpSimd_eq (sz : Arm64.SimdMemSize) (vt1 vt2 : Arm64.VReg)
    (rn : Arm64.Reg) (offset : BitVec 64) (s : Arm64.State) :
    Arm64.execInstPure (.stnpSimd sz vt1 vt2 rn offset) s =
      Arm64.execInstPure (.stpSimd sz vt1 vt2 (.Offset rn offset)) s := by
  cases sz <;> rfl

/-! ### Master Soundness Theorem -/

/-- Guarded master soundness theorem for `evalHotMemPartial`: preserves `Agrees`, `KeepsFrozen`,
    non-`SVC`, `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem evalHotMemPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalHotMemPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  cases inst with
  | ldr w sz signed rt addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdrPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldrLit w signed rt offset =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdrLitPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | str sz rt addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalStrPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldp w signed rt1 rt2 addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdpPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | stp w rt1 rt2 addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalStpPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldnp sz rn rt rt2 offset =>
    have hldnp : Arm64.execInstPure (.ldnp sz rn rt rt2 offset) s =
        Arm64.execLdp (ldnpWidth sz) false rt rt2 (.Offset rn offset) s := by
      cases sz <;> rfl
    rw [hldnp]
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdpPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | stnp sz rn rt rt2 offset =>
    have hstnp : Arm64.execInstPure (.stnp sz rn rt rt2 offset) s =
        Arm64.execStp (ldnpWidth sz) rt rt2 (.Offset rn offset) s := by
      cases sz <;> rfl
    rw [hstnp]
    obtain ⟨h1, h2, hgs, hg⟩ := evalStpPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | prfm _ _ =>
    simp only [evalHotMemPartial] at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees hag, keepsFrozen_refl s.mem,
      (by intro h; cases h), rfl, fun hgm =>
      ⟨guardedStaticMapped_of_same_perm rfl (fun _ _ hm => by simpa using hm) hgm,
        GuardedPreserved.refl _ _⟩⟩
  | prfmLit _ _ =>
    simp only [evalHotMemPartial] at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees hag, keepsFrozen_refl s.mem,
      (by intro h; cases h), rfl, fun hgm =>
      ⟨guardedStaticMapped_of_same_perm rfl (fun _ _ hm => by simpa using hm) hgm,
        GuardedPreserved.refl _ _⟩⟩
  | ldrSimd sz vt addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdrSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldrSimdLit sz vt offset =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdrSimdLitPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | strSimd sz vt addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalStrSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldpSimd sz vt1 vt2 addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdpSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | stpSimd sz vt1 vt2 addr =>
    obtain ⟨h1, h2, hgs, hg⟩ := evalStpSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | ldnpSimd sz vt1 vt2 rn offset =>
    rw [execInstPure_ldnpSimd_eq]
    obtain ⟨h1, h2, hgs, hg⟩ := evalLdpSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | stnpSimd sz vt1 vt2 rn offset =>
    rw [execInstPure_stnpSimd_eq]
    obtain ⟨h1, h2, hgs, hg⟩ := evalStpSimdPartial_sound hag hstep
    exact ⟨h1, h2, (by intro h; cases h), hgs, hg⟩
  | _ => cases hstep

/-- Master soundness theorem for `evalHotMemPartial`: every successful partial memory step
    preserves `Agrees`, preserves all frozen memory (`KeepsFrozen`), and guarantees `inst` is not
    `SVC #0`. -/
theorem evalHotMemPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalHotMemPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalHotMemPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

end ProofLib.Arm64.FastExec
