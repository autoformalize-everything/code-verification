/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64RulesMem

import ProofLib.Core.V4.WP.Algebra
import ProofLib.BV.MemEval
import ProofLib.Effects.Hoare

/-!
# ProofLib V4 AArch64 AdvSIMD Structure Memory Lowering Rules (`Arm64RulesSimdStruct`)

- **Layer / Role**: `ProofLib` AArch64 V4 backend (`Role::Proof`, `0 TCB`).
- **Purpose & Key Exports**: Zero-hook, dual-mode (`LeakModel.erased` and `LeakModel.traced`)
  decidable `L0 → L1` lowering checkers and `Arm64InsnSimOkOpt` soundness proofs for AdvSIMD
  structure memory instructions over GPR base pointers (with optional immediate or register
  post-index writeback):
  - `checkSimdLd1rInsn` (`Instr.simdLd1r`): scalar `Op.load` + `.ditSafe` `simdReplicate`
    `Op.isaRaw` (`0x130..0x137`).
  - `checkSimdLdSt1SingleInsn` / `checkSt1SinglePostInsn` (`Instr.simdLdSt1Single`,
    `Instr.st1SinglePost`): single-lane load (`Op.load` + `simdLaneInsert` `0xa00..0xa3f`)
    and single-lane store (`simdLaneExtract` `0xa40..0xa7f` + `Op.store`).
  - `checkSimdLdSt1MultiInsn` (`Instr.simdLdSt1Multi`): 1..4 contiguous `D64`/`Q128` vector
    loads/stores (`Op.load`/`Op.store` plus `0x103`/`0x107` bitcasts for `D64`).
  - `checkSimdLdStMultiGenInsn` (`Instr.simdLdStMulti`): 2..4 interleaved `D64`/`Q128` vector
    loads/stores (`LD2`–`LD4` / `ST2`–`ST4`) using `simdDeinterleave` (`0xb00..0xb7f`) and
    `simdInterleave` (`0xb80..0xbff`).
  - `checkArm64SimdStructInsn` / `checkArm64SimdStructInsn_soundOpt`: unified dispatcher.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open AsmCore
open _root_.Arm64
open scoped AtomSep

-- ============================================================================
-- Section 1: Public Decidable Lowering Checkers
-- ============================================================================

public section

/-- Map a scalar V4 integer width `W` to the corresponding `MemW`. -/
@[expose] def simdStructMemW : W → MemW
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64

/-- Byte width of a scalar V4 integer width `W`. -/
@[expose] def simdStructWBytes : W → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8

/-- Decode AdvSIMD `LD1`/`ST1` single-structure lane parameters `(w, laneIdx)` matching
    `Arm64.validSimdLdSt1Single`, `simdLdSt1SingleWidth`, and `simdLdSt1SingleLaneIdx`. -/
@[expose] def simdLdSt1SingleParams? (q : Bool) (opcode : BitVec 3) (sBit : Bool)
    (size : BitVec 2) : Option (W × BitVec 4) :=
  let qNat := if q then 1 else 0
  let sNat := if sBit then 1 else 0
  if opcode == 0#3 then
    some (.w8, BitVec.ofNat 4 ((qNat <<< 3) ||| (sNat <<< 2) ||| size.toNat))
  else if opcode == 2#3 && size.extractLsb' 0 1 == 0#1 then
    some (.w16, BitVec.ofNat 4 ((qNat <<< 2) ||| (sNat <<< 1) ||| (size.extractLsb' 1 1).toNat))
  else if opcode == 4#3 && size == 0#2 then
    some (.w32, BitVec.ofNat 4 ((qNat <<< 1) ||| sNat))
  else if opcode == 4#3 && size == 1#2 && !sBit then
    some (.w64, BitVec.ofNat 4 qNat)
  else
    none

/-- Check and record a vector register write `vt ← vVar`. -/
@[expose] def simdStructVRegWrite (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (vt : VReg) (lm : LocMap Arm64Loc) (vVar : VarId) : Option (LocMap Arm64Loc) :=
  let loc := Arm64Loc.ofVReg vt
  if canClobberLoc cc st loc then some (lm.set loc vVar) else none

/-- Check and record a GPR base writeback `rnLoc ← vVar` (`rnLoc = .x _`). -/
@[expose] def simdStructGprWrite (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (rnLoc : Arm64Loc) (lm : LocMap Arm64Loc) (vVar : VarId) : Option (LocMap Arm64Loc) :=
  if canClobberLoc cc st rnLoc then some (lm.set rnLoc vVar) else none

/-- Expected post-index address update op suffix and resulting `Arm64StepState`. -/
@[expose] def checkSimdStructPostIdx (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (rnLoc : Arm64Loc) (eaVar : VarId) (postIdx : Bool) (rm : BitVec 5)
    (totalBytes : Nat) (pushed : Nat) (lm : LocMap Arm64Loc)
    (restOps : List Op) : Option Arm64StepState :=
  if !postIdx then
    if restOps.isEmpty then some { st with locMap := lm } else none
  else if rm == 31#5 then
    let expected :=
      [ Op.pure (.const .w64 (BitVec.ofNat 64 totalBytes)) []
      , Op.pure (.bin .add .w64) [eaVar + pushed + 1, 0]
      ]
    if arm64OpsEq restOps expected then
      match simdStructGprWrite cc st rnLoc (lm.shift 2) 0 with
      | some lm' => some { st with locMap := lm' }
      | none => none
    else none
  else if hRm : rm.toNat < 31 then
    match st.locMap.lookup (.x ⟨rm.toNat, hRm⟩) with
    | none => none
    | some rmVar =>
      let expected := [Op.pure (.bin .add .w64) [eaVar + pushed, rmVar + pushed]]
      if arm64OpsEq restOps expected then
        match simdStructGprWrite cc st rnLoc (lm.shift 1) 0 with
        | some lm' => some { st with locMap := lm' }
        | none => none
      else none
  else none

/-- Expected ops for a single `LD1R {Vt.T}, [Rn]` (optionally post-indexed). -/
@[expose] def checkSimdLd1rInsn (cc : CallConv Arm64Loc) (q : Bool) (size : BitVec 2)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg) (st : Arm64StepState)
    (ops : List Op) : Option Arm64StepState :=
  match rn with
  | .gpr rnIdx =>
    if hRn : rnIdx.toNat < 31 then
      let rnLoc : Arm64Loc := .x ⟨rnIdx.toNat, hRn⟩
      match st.locMap.lookup rnLoc with
      | none => none
      | some eaVar =>
        let w := simdSizeToW size
        let mw := simdStructMemW w
        let repId := (SimdRawKey.simdReplicate q size).toRawId
        let pref := [Op.load mw eaVar, Op.isaRaw repId [0]]
        match ops with
        | op0 :: op1 :: rest =>
          if arm64OpsEq [op0, op1] pref then
            match simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
            | none => none
            | some lm1 =>
              checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm (simdStructWBytes w) 2 lm1 rest
          else none
        | _ => none
    else none
  | _ => none

/-- Expected ops for `LD1`/`ST1` single-structure lane load/store (`Instr.simdLdSt1Single`). -/
@[expose] def checkSimdLdSt1SingleInsn (cc : CallConv Arm64Loc) (isLoad q postIdx : Bool)
    (rm : BitVec 5) (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match rn, simdLdSt1SingleParams? q opcode sBit size with
  | .gpr rnIdx, some (w, idx) =>
    if hRn : rnIdx.toNat < 31 then
      let rnLoc : Arm64Loc := .x ⟨rnIdx.toNat, hRn⟩
      match st.locMap.lookup rnLoc, st.locMap.lookup (Arm64Loc.ofVReg vt) with
      | some eaVar, some vtVar =>
        let mw := simdStructMemW w
        let bytes := simdStructWBytes w
        if isLoad then
          let insId := (SimdRawKey.simdLaneInsert w idx).toRawId
          let pref := [Op.load mw eaVar, Op.isaRaw insId [vtVar + 1, 0]]
          match ops with
          | op0 :: op1 :: rest =>
            if arm64OpsEq [op0, op1] pref then
              match simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
              | none => none
              | some lm1 =>
                checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm bytes 2 lm1 rest
            else none
          | _ => none
        else
          let extId := (SimdRawKey.simdLaneExtract w idx).toRawId
          let pref := [Op.isaRaw extId [vtVar], Op.store mw (eaVar + 1) 0]
          match ops with
          | op0 :: op1 :: rest =>
            if arm64OpsEq [op0, op1] pref then
              checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm bytes 1 (st.locMap.shift 1) rest
            else none
          | _ => none
      | _, _ => none
    else none
  | _, _ => none

/-- Expected ops for `ST1 {Vt.T}[idx], [Rn], #imm|Xm` (`Instr.st1SinglePost`). -/
@[expose] def checkSt1SinglePostInsn (cc : CallConv Arm64Loc) (q : Bool) (rm : BitVec 5)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  checkSimdLdSt1SingleInsn cc false q true rm opcode sBit size rn vt st ops

/-- Emit address ops for chunk `i` at offset `i * step`: `0` ops when `byteOff = 0`, else
    `Const(w64, byteOff) + Add(eaVar + curPush + 1, 0)`. -/
@[expose] def simdStructChunkAddrOps (eaVar : VarId) (curPush byteOff : Nat) :
    List Op × Nat × VarId :=
  if byteOff == 0 then
    ([], 0, eaVar + curPush)
  else
    ([ Op.pure (.const .w64 (BitVec.ofNat 64 byteOff)) []
     , Op.pure (.bin .add .w64) [eaVar + curPush + 1, 0]
     ], 2, 0)

/-- Ops to load one `D64`/`Q128` chunk at `addrVar` into a `v128` value on top of `env`. -/
@[expose] def simdStructLoadChunkOps (q : Bool) (addrVar : VarId) : List Op × Nat :=
  if q then
    ([Op.load .w128 addrVar], 1)
  else
    ([Op.load .w64 addrVar, Op.isaRaw 0x103 [0]], 2)

/-- Ops to store one `D64`/`Q128` `v128` value `vVar` to `addrVar`. -/
@[expose] def simdStructStoreChunkOps (q : Bool) (addrVar vVar : VarId) : List Op × Nat :=
  if q then
    ([Op.store .w128 addrVar vVar], 0)
  else
    ([Op.isaRaw 0x107 [vVar], Op.store .w64 (addrVar + 1) 0], 1)

/-- Build the canonical ops, total pushed value count, and post-load `chunkVars` for loading
    `n ∈ {1, 2, 3, 4}` contiguous `D64`/`Q128` chunks starting at `eaVar`. -/
@[expose] def simdStructLoadNChunksOps (q : Bool) (eaVar : VarId) (n : Nat) :
    List Op × Nat × List VarId :=
  let step : Nat := if q then 16 else 8
  let (ld0, lp0) := simdStructLoadChunkOps q eaVar
  if n == 1 then
    (ld0, lp0, [0])
  else
    let (a1, ap1, av1) := simdStructChunkAddrOps eaVar lp0 step
    let (ld1, lp1) := simdStructLoadChunkOps q av1
    let d1 := ap1 + lp1
    let p1 := lp0 + d1
    if n == 2 then
      (ld0 ++ a1 ++ ld1, p1, [d1, 0])
    else
      let (a2, ap2, av2) := simdStructChunkAddrOps eaVar p1 (2 * step)
      let (ld2, lp2) := simdStructLoadChunkOps q av2
      let d2 := ap2 + lp2
      let p2 := p1 + d2
      if n == 3 then
        (ld0 ++ a1 ++ ld1 ++ a2 ++ ld2, p2, [d1 + d2, d2, 0])
      else
        let (a3, ap3, av3) := simdStructChunkAddrOps eaVar p2 (3 * step)
        let (ld3, lp3) := simdStructLoadChunkOps q av3
        let d3 := ap3 + lp3
        let p3 := p2 + d3
        (ld0 ++ a1 ++ ld1 ++ a2 ++ ld2 ++ a3 ++ ld3, p3, [d1 + d2 + d3, d2 + d3, d3, 0])

/-- Build the canonical ops and total pushed value count for storing `1..4` `v128` values whose
    de Bruijn indices at depth `basePush` are `vVars` to `ea + i * step`. -/
@[expose] def simdStructStoreNChunksOps (q : Bool) (eaVar : VarId) (basePush : Nat)
    (vVars : List VarId) : List Op × Nat :=
  let step : Nat := if q then 16 else 8
  match vVars with
  | [v0] =>
    let (st0, sp0) := simdStructStoreChunkOps q (eaVar + basePush) v0
    (st0, basePush + sp0)
  | [v0, v1] =>
    let (st0, sp0) := simdStructStoreChunkOps q (eaVar + basePush) v0
    let p0 := basePush + sp0
    let (a1, ap1, av1) := simdStructChunkAddrOps eaVar p0 step
    let (st1, sp1) := simdStructStoreChunkOps q av1 (v1 + sp0 + ap1)
    (st0 ++ a1 ++ st1, p0 + ap1 + sp1)
  | [v0, v1, v2] =>
    let (st0, sp0) := simdStructStoreChunkOps q (eaVar + basePush) v0
    let p0 := basePush + sp0
    let (a1, ap1, av1) := simdStructChunkAddrOps eaVar p0 step
    let (st1, sp1) := simdStructStoreChunkOps q av1 (v1 + sp0 + ap1)
    let p1 := p0 + ap1 + sp1
    let (a2, ap2, av2) := simdStructChunkAddrOps eaVar p1 (2 * step)
    let (st2, sp2) := simdStructStoreChunkOps q av2 (v2 + sp0 + ap1 + sp1 + ap2)
    (st0 ++ a1 ++ st1 ++ a2 ++ st2, p1 + ap2 + sp2)
  | [v0, v1, v2, v3] =>
    let (st0, sp0) := simdStructStoreChunkOps q (eaVar + basePush) v0
    let p0 := basePush + sp0
    let (a1, ap1, av1) := simdStructChunkAddrOps eaVar p0 step
    let (st1, sp1) := simdStructStoreChunkOps q av1 (v1 + sp0 + ap1)
    let p1 := p0 + ap1 + sp1
    let (a2, ap2, av2) := simdStructChunkAddrOps eaVar p1 (2 * step)
    let (st2, sp2) := simdStructStoreChunkOps q av2 (v2 + sp0 + ap1 + sp1 + ap2)
    let p2 := p1 + ap2 + sp2
    let (a3, ap3, av3) := simdStructChunkAddrOps eaVar p2 (3 * step)
    let (st3, sp3) := simdStructStoreChunkOps q av3 (v3 + sp0 + ap1 + sp1 + ap2 + sp2 + ap3)
    (st0 ++ a1 ++ st1 ++ a2 ++ st2 ++ a3 ++ st3, p2 + ap3 + sp3)
  | _ => ([], basePush)

/-- Split `ops` by an exact prefix `pref` using `arm64OpsEq`, returning the trailing ops. -/
@[expose] def stripSimdStructOpsPrefix (ops pref : List Op) : Option (List Op) :=
  if ops.length < pref.length then none
  else if arm64OpsEq (ops.take pref.length) pref then some (ops.drop pref.length)
  else none

/-- Write a consecutive range of vector registers `vt, vt+1, ...` from `vars`. -/
@[expose] def simdStructWriteVRegs (cc : CallConv Arm64Loc) (st : Arm64StepState) :
    VReg → LocMap Arm64Loc → List VarId → Option (LocMap Arm64Loc)
  | _, lm, [] => some lm
  | vt, lm, v :: vs =>
    match simdStructVRegWrite cc st vt lm v with
    | none => none
    | some lm1 => simdStructWriteVRegs cc st (vt + 1#5) lm1 vs

/-- Look up a consecutive range of `n` vector registers `vt..vt+n-1` in `locMap`. -/
@[expose] def simdStructLookupVRegs (lm : LocMap Arm64Loc) : VReg → Nat → Option (List VarId)
  | _, 0 => some []
  | vt, k + 1 =>
    match lm.lookup (Arm64Loc.ofVReg vt), simdStructLookupVRegs lm (vt + 1#5) k with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Expected ops for `LD1`/`ST1` multiple-structure loads/stores (`nregs ∈ 1..4`, `D64`/`Q128`). -/
@[expose] def checkSimdLdSt1MultiInsn (cc : CallConv Arm64Loc) (isLoad q : Bool)
    (nregs : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg) (st : Arm64StepState)
    (ops : List Op) : Option Arm64StepState :=
  match rn with
  | .gpr rnIdx =>
    if hRn : rnIdx.toNat < 31 then
      if nregs == 1 || nregs == 2 || nregs == 3 || nregs == 4 then
        let rnLoc : Arm64Loc := .x ⟨rnIdx.toNat, hRn⟩
        let step : Nat := if q then 16 else 8
        match st.locMap.lookup rnLoc with
        | none => none
        | some eaVar =>
          if isLoad then
            let (pref, pushed, chunkVars) := simdStructLoadNChunksOps q eaVar nregs
            match stripSimdStructOpsPrefix ops pref with
            | none => none
            | some rest =>
              match simdStructWriteVRegs cc st vt (st.locMap.shift pushed) chunkVars with
              | none => none
              | some lm1 =>
                checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm (nregs * step) pushed lm1 rest
          else
            match simdStructLookupVRegs st.locMap vt nregs with
            | none => none
            | some vVars =>
              let (pref, pushed) := simdStructStoreNChunksOps q eaVar 0 vVars
              match stripSimdStructOpsPrefix ops pref with
              | none => none
              | some rest =>
                checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm (nregs * step) pushed
                  (st.locMap.shift pushed) rest
      else none
    else none
  | _ => none

/-- Build the `selem` `simdDeinterleave` ops following `simdStructLoadNChunksOps` for `LD2`–`LD4`. -/
@[expose] def simdDeinterleaveOps (q : Bool) (size : BitVec 2) (selem : Nat)
    (chunkVars : List VarId) : List Op :=
  let s2 : BitVec 2 := BitVec.ofNat 2 (selem - 2)
  if selem == 2 then
    [ Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 0#2).toRawId chunkVars
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 1#2).toRawId (chunkVars.map (· + 1))
    ]
  else if selem == 3 then
    [ Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 0#2).toRawId chunkVars
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 1#2).toRawId (chunkVars.map (· + 1))
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 2#2).toRawId (chunkVars.map (· + 2))
    ]
  else
    [ Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 0#2).toRawId chunkVars
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 1#2).toRawId (chunkVars.map (· + 1))
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 2#2).toRawId (chunkVars.map (· + 2))
    , Op.isaRaw (SimdRawKey.simdDeinterleave q size s2 3#2).toRawId (chunkVars.map (· + 3))
    ]

/-- Build the `selem` `simdInterleave` ops preceding `simdStructStoreNChunksOps` for `ST2`–`ST4`. -/
@[expose] def simdInterleaveOps (q : Bool) (size : BitVec 2) (selem : Nat)
    (vVars : List VarId) : List Op × List VarId :=
  let s2 : BitVec 2 := BitVec.ofNat 2 (selem - 2)
  if selem == 2 then
    ([ Op.isaRaw (SimdRawKey.simdInterleave q size s2 0#2).toRawId vVars
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 1#2).toRawId (vVars.map (· + 1))
     ], [1, 0])
  else if selem == 3 then
    ([ Op.isaRaw (SimdRawKey.simdInterleave q size s2 0#2).toRawId vVars
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 1#2).toRawId (vVars.map (· + 1))
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 2#2).toRawId (vVars.map (· + 2))
     ], [2, 1, 0])
  else
    ([ Op.isaRaw (SimdRawKey.simdInterleave q size s2 0#2).toRawId vVars
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 1#2).toRawId (vVars.map (· + 1))
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 2#2).toRawId (vVars.map (· + 2))
     , Op.isaRaw (SimdRawKey.simdInterleave q size s2 3#2).toRawId (vVars.map (· + 3))
     ], [3, 2, 1, 0])

/-- Expected ops for general `LD2`–`LD4` / `ST2`–`ST4` (`Instr.simdLdStMulti`). -/
@[expose] def checkSimdLdStMultiGenInsn (cc : CallConv Arm64Loc) (isLoad q : Bool)
    (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match rn with
  | .gpr rnIdx =>
    if hRn : rnIdx.toNat < 31 then
      if !(size == 3#2 && !q) && (selem == 2 || selem == 3 || selem == 4) then
        let rnLoc : Arm64Loc := .x ⟨rnIdx.toNat, hRn⟩
        let step : Nat := if q then 16 else 8
        match st.locMap.lookup rnLoc with
        | none => none
        | some eaVar =>
          if isLoad then
            let (ldPref, ldPush, chunkVars) := simdStructLoadNChunksOps q eaVar selem
            let deintOps := simdDeinterleaveOps q size selem chunkVars
            let pref := ldPref ++ deintOps
            let pushed := ldPush + selem
            let regVars :=
              if selem == 2 then [1, 0] else if selem == 3 then [2, 1, 0] else [3, 2, 1, 0]
            match stripSimdStructOpsPrefix ops pref with
            | none => none
            | some rest =>
              match simdStructWriteVRegs cc st vt (st.locMap.shift pushed) regVars with
              | none => none
              | some lm1 =>
                checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm (selem * step) pushed lm1 rest
          else
            match simdStructLookupVRegs st.locMap vt selem with
            | none => none
            | some vVars =>
              let (intOps, chunkVars) := simdInterleaveOps q size selem vVars
              let (stOps, pushed) := simdStructStoreNChunksOps q eaVar selem chunkVars
              let pref := intOps ++ stOps
              match stripSimdStructOpsPrefix ops pref with
              | none => none
              | some rest =>
                checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm (selem * step) pushed
                  (st.locMap.shift pushed) rest
      else none
    else none
  | _ => none

/-- Unified AdvSIMD structure memory lowering checker (`LD1R`, `LD1`/`ST1` single-lane,
    `LD1`/`ST1` multi-register, and `LD2`–`LD4`/`ST2`–`ST4` interleaved). -/
@[expose] def checkArm64SimdStructInsn (_lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .simdLd1r q size rn postIdx rm vt =>
    checkSimdLd1rInsn cc q size rn postIdx rm vt st ops
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st ops
  | .st1SinglePost q rm opcode sBit size rn vt =>
    checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st ops
  | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st ops
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st ops
  | _ => none

end -- public section

-- ============================================================================
-- Section 2: Private WP, Raw Island, Register-Update, & Multi-Chunk Helpers
-- ============================================================================

private def modeCredits (lm : LeakModel) (n : Nat) : AtomSep.SepProp :=
  match lm with
  | .erased => AtomSep.emp
  | .traced => AtomSep.memCredits n

private theorem modeCredits_add (lm : LeakModel) (m n : Nat) :
    (modeCredits lm m ∗ modeCredits lm n) ⊢ modeCredits lm (m + n) := by
  cases lm
  · simp only [modeCredits]; sep_perm
  · simp only [modeCredits, AtomSep.memCredits_add]; exact AtomSep.Entails.refl _

private theorem emitLeak_memRead_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memRead ea w) ⊢ modeCredits lm w.bytes := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; exact AtomSep.Entails.refl _
  · simp only [arm64V4Arch_emitLeak_traced_memRead, modeCredits]; exact AtomSep.sepConj_elim_left _ _

private theorem emitLeak_memWrite_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memWrite ea w) ⊢ modeCredits lm w.bytes := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; exact AtomSep.Entails.refl _
  · simp only [arm64V4Arch_emitLeak_traced_memWrite, modeCredits]; exact AtomSep.sepConj_elim_left _ _

private theorem sepEffFrag_emitLeak_memRead (lm : LeakModel) (a : BitVec 64) (w : MemW) :
    AtomSep.SepEffFrag (arm64V4Arch.emitLeak lm (.memRead a w)) := by
  cases lm
  · change AtomSep.SepEffFrag AtomSep.emp; infer_instance
  · change AtomSep.SepEffFrag (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true)
    infer_instance

private theorem sepEffFrag_emitLeak_memWrite (lm : LeakModel) (a : BitVec 64) (w : MemW) :
    AtomSep.SepEffFrag (arm64V4Arch.emitLeak lm (.memWrite a w)) := by
  cases lm
  · change AtomSep.SepEffFrag AtomSep.emp; infer_instance
  · change AtomSep.SepEffFrag (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true)
    infer_instance

private theorem stripSimdStructOpsPrefix_eq {ops pref rest : List Op}
    (h : stripSimdStructOpsPrefix ops pref = some rest) :
    ops = pref ++ rest := by
  unfold stripSimdStructOpsPrefix at h
  split at h
  · cases h
  · split at h
    · rename_i hEq
      simp only [Option.some.injEq] at h
      subst h
      rw [arm64OpsEq_iff] at hEq
      have hTd := (List.take_append_drop pref.length ops).symm
      rwa [hEq] at hTd
    · cases h

private theorem wpOps_append_arm64 {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (ops1 ops2 : List Op) (env : List Val) (cont : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (ops1 ++ ops2) env cont =
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops1 env
        (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit ops2 env' cont) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, wpOps]
    congr 1; funext env'; exact ih env'

private theorem wpOps_pure_cons {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pop : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {cont : List Val → AtomSep.SepProp}
    (hNonDiv : pop.isDiv = false) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (.pure pop args :: rest) env cont =
      wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env args) :: env)
        cont := by
  cases pop with
  | bin bop w =>
    simp only [CorePureOp.isDiv] at hNonDiv
    simp only [wpOps, wpOp, hNonDiv, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem wpOp_isaRaw_ditSafe_list_elim (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (r : RawId) (eff : RawEffect) (retTy : Ty) (args : List VarId)
    (env : List Val) (outVal : Val) (k : List Val → AtomSep.SepProp)
    (hTab : arm64RawTable r = some (eff, .ditSafe, [retTy]))
    (hRel : arm64RawRel cfg r (envGetList env args) [outVal]) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r args) env k ⊢
      k (outVal :: env) := by
  have hwp : wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r args) env k =
      ∀ₛ outs : List Val,
        ⌜arm64RawRel cfg r (envGetList env args) outs ∧ outs.length = 1⌝ -∗
          k (outs.reverse ++ env) := by
    cases lm <;> simp only [wpOp, arm64V4Arch, arm64IslandSpec_table, arm64IslandSpec_rawRel,
      hTab, List.length_singleton] <;> exact AtomSep.emp_sepConj _
  rw [hwp]
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ [outVal]) ?_
  have hPure :
      (⌜arm64RawRel cfg r (envGetList env args) [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
        k ([outVal].reverse ++ env)) ⊢
      (⌜arm64RawRel cfg r (envGetList env args) [outVal] ∧ ([outVal] : List Val).length = 1⌝ ∗
        (⌜arm64RawRel cfg r (envGetList env args) [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
          k ([outVal].reverse ++ env))) :=
    AtomSep.pure_sepConj_intro_left ⟨hRel, rfl⟩ (AtomSep.Entails.refl _)
  exact AtomSep.Entails.trans hPure (AtomSep.sepImp_mp_symm _ _)

private theorem envGet_append_add (vs env : List Val) (v : VarId) :
    envGet (vs ++ env) (v + vs.length) = envGet env v := by
  simp only [envGet, List.getD]
  have hge : vs.length ≤ v + vs.length := Nat.le_add_left vs.length v
  rw [List.getElem?_append_right hge, Nat.add_sub_cancel]

private theorem envGet_append_lt {vs env : List Val} {i : Nat} (hi : i < vs.length) :
    envGet (vs ++ env) i = vs[i]'hi := by
  simp only [envGet, List.getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
    Option.getD_some]

private theorem wpAtEffAt_frame_mono {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P1 P2 R : AtomSep.SepProp}
    (hPost : (P1 ∗ R) ⊢ P2) :
    ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P1 ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P2 :=
  (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _)
    ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame R (AtomSep.Entails.refl _)) hPost

private theorem wpAtEffAt_frame_mono_bupd {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P1 P2 R : AtomSep.SepProp}
    (hPost : (P1 ∗ R) ⊢ |==> P2) :
    ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P1 ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P2 :=
  (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq_bupd (AtomSep.Entails.refl _)
    ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame R (AtomSep.Entails.refl _)) hPost

private theorem wpAtEffAt_bupd_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q : AtomSep.SepProp}
    (h : P ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (|==> P) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (AtomSep.bupd_mono h) ?_
  simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq]
  exact (AtomSep.Effects.instElimBupdWpAtEff onExit pc _).1

private theorem arm64_wpAtEffAt_of_reachesEffAt_local {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q R Q' : AtomSep.SepProp}
    (hstep : AtomSep.ReachesEff onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpost : (Q ∗ R) ⊢ Q') :
    (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q' := by
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Entails.trans
    (AtomSep.Effects.wpAtEff_of_reachesEff (AtomSep.ReachesEff.frame R hstep))
    (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
  refine AtomSep.Entails.trans (by sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_left fun hpc => ?_
  exact AtomSep.pure_sepConj_intro_left hpc hpost

private theorem wpOp_load_arm64 (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.load w addrVar) env k =
      (arm64V4Arch.emitLeak lm (.memRead ea w) ∗
        ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
            ⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
            (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env)))
         ∨ₛ
         (AtomSep.ptsToUninit ea w.bytes ∗
            ∀ₛ bs : List (BitVec 8),
              ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
                k (Val.decodeLE w bs :: env)))) := by
  simp only [wpOp, hEa, Val.as64]; rfl

private theorem wpAtEffAt_wpOp_load_elim {useTpidr : Bool}
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q : AtomSep.SepProp}
    (w : MemW) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea)
    (hInit :
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ wpOp arm64V4Arch lm envCtx cfg ab onExit (.load w addrVar) env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [wpOp_load_arm64 lm envCtx cfg ab onExit w addrVar ea env k hEa]
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (arm64V4Arch.emitLeak lm (.memRead ea w) ∗ _)) ⊢
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗ _)) ?_
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
      (AtomSep.ptsToUninit ea w.bytes ∗
        ∀ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
            k (Val.decodeLE w bs :: env))) ⊢
    (AtomSep.ptsToUninit ea w.bytes ∗
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∀ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
            k (Val.decodeLE w bs :: env)))) ?_
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit ea w.bytes fun bs hLen => ?_
  have hSpec :
      (∀ₛ bs' : List (BitVec 8),
        ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
          k (Val.decodeLE w bs' :: env)) ⊢
      (AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env)) := by
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
    refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
    exact AtomSep.sepImp_mp _ _
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo ea .full bs ∗
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∀ₛ bs' : List (BitVec 8),
          ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
            k (Val.decodeLE w bs' :: env))) ⊢
    ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
      (AtomSep.ptsTo ea .full bs ∗
        ∀ₛ bs' : List (BitVec 8),
          ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
            k (Val.decodeLE w bs' :: env)))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
  refine AtomSep.pure_sepConj_intro_left hLen ?_
  exact AtomSep.sepConj_mono_right _ hSpec

private theorem wpOp_store_arm64 (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (ea : BitVec 64) (v : Val) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea)
    (hVal : envGet env valVar = v) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.store w addrVar valVar) env k =
      (arm64V4Arch.emitLeak lm (.memWrite ea w) ∗
        |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗
          (AtomSep.ptsTo ea .full (Val.encodeLE w v) -∗ k env))) := by
  simp only [wpOp, hEa, hVal, Val.as64]; rfl

private theorem wpWritable_to_uninit (a : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic a n ⊢ |==> AtomSep.ptsToUninit a n := by
  change (AtomSep.ptsToUninit a n ∨ₛ
    ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ AtomSep.ptsTo a .full oldBs) ⊢ _
  refine AtomSep.sepOr_elim (AtomSep.bupd_intro _) ?_
  refine AtomSep.sepExists_elim fun oldBs => AtomSep.pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]; exact AtomSep.ptsTo_uninit_of_full a oldBs

private theorem wpWritable_pair_to_combined (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (wpWritable arm64V4Arch.logic a n ∗
      wpWritable arm64V4Arch.logic (a + BitVec.ofNat 64 n) m) ⊢
      |==> wpWritable arm64V4Arch.logic a (n + m) := by
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (wpWritable_to_uninit a n)
      (wpWritable_to_uninit (a + BitVec.ofNat 64 n) m)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) ?_
  rw [← AtomSep.ptsToUninit_add h]
  exact AtomSep.bupd_mono (AtomSep.sepOr_intro_left _ _)

private theorem sepConj_sepExists_elim {α : Sort _} {P Q : AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} (h : ∀ x, (P ∗ Φ x) ⊢ Q) :
    (P ∗ (∃ₛ x, Φ x)) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_right]; exact AtomSep.sepExists_elim h

private theorem sepConj_pure_sepConj_elim {P R Q : AtomSep.SepProp} {φ : Prop}
    (h : φ → (P ∗ R) ⊢ Q) : (P ∗ (⌜φ⌝ ∗ R)) ⊢ Q := by
  refine AtomSep.Entails.trans (by sep_perm : P ∗ (⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (P ∗ R)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem wand_mono_r {P Q1 Q2 : AtomSep.SepProp} (h : Q1 ⊢ Q2) :
    (P -∗ Q1) ⊢ (P -∗ Q2) :=
  AtomSep.sepImp_mono (AtomSep.Entails.refl P) h

/-- Extract a disjoint initialized or uninitialized load `ea2` (with effect `R2`) out of a
    `ptsTo ea1 dq1 bs1` continuation wand inside `wpAtEffAt`. -/
private theorem wpAtEffAt_extract_load_chunk {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea1 ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)} {n : Nat}
    {P R2 Q : AtomSep.SepProp} [AtomSep.SepEffFrag R2]
    {K : List (BitVec 8) → AtomSep.SepProp}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : n ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < n)
    (hCont : ∀ (dq2 : AtomSep.Dfrac) (bs2 : List (BitVec 8)), bs2.length = n →
      ((P ∗ R2) ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗ AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        (R2 ∗
          ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
              (AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))
           ∨ₛ
           (AtomSep.ptsToUninit ea2 n ∗
              ∀ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ AtomSep.ptsTo_wand_sepOr) ?_
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _
        (AtomSep.ptsTo_disjoint_wand_extract_exists hlen1_le hlen2_le hdisj)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (P ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ R2 ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
          (AtomSep.ptsTo ea1 dq1 bs1 -∗ AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2)) ⊢
      (((P ∗ R2) ∗ AtomSep.ptsTo ea1 dq1 bs1) ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
          (AtomSep.ptsTo ea1 dq1 bs1 -∗ AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))) ?_
    refine sepConj_sepExists_elim fun dq2 => sepConj_sepExists_elim fun bs2 =>
      sepConj_pure_sepConj_elim fun hlen2 => ?_
    exact AtomSep.Entails.trans (by sep_perm) (hCont dq2 bs2 hlen2)
  · refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _
        (AtomSep.ptsTo_disjoint_wand_extract_uninit hlen1_le hlen2_le hdisj)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (P ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ R2 ∗ AtomSep.ptsToUninit ea2 n ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          ∀ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)) ⊢
      (AtomSep.ptsToUninit ea2 n ∗
        ((P ∗ R2) ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗
          (AtomSep.ptsTo ea1 dq1 bs1 -∗
            ∀ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))) ?_
    unfold L0Machine.wpAtEffAt
    rw [arm64L0MachineOpt_wpAtEff_eq]
    refine AtomSep.Effects.WpAtEff.materialize_uninit ea2 n fun bs2 hlen2 => ?_
    refine AtomSep.Entails.trans ?_ (hCont .full bs2 hlen2)
    refine AtomSep.Entails.trans (by sep_perm :
      (AtomSep.ptsTo ea2 .full bs2 ∗
        ((P ∗ R2) ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗
          (AtomSep.ptsTo ea1 dq1 bs1 -∗
            ∀ₛ bs2' : List (BitVec 8),
              ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2'))) ⊢
      ((P ∗ R2) ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ AtomSep.ptsTo ea2 .full bs2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          ∀ₛ bs2' : List (BitVec 8),
            ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2'))) ?_
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (wand_mono_r ?_)))
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs2) ?_
    refine AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_right hlen2 (AtomSep.Entails.refl _)) ?_
    exact AtomSep.sepImp_mp _ _

/-- Extract a disjoint `wpWritable ea2 len2` (plus `R2`) across an outer `|==>` out of a store
    wand inside `wpAtEffAt`. -/
private theorem wpAtEffAt_extract_store_chunk {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {P R2 Q K : AtomSep.SepProp} [AtomSep.SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hCont :
      ((P ∗ R2) ∗ wpWritable arm64V4Arch.logic ea1 len1 ∗ wpWritable arm64V4Arch.logic ea2 len2 ∗
        (AtomSep.ptsTo ea1 .full newBs1 -∗ |==> K)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (wpWritable arm64V4Arch.logic ea1 len1 ∗
      (AtomSep.ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ wpWritable arm64V4Arch.logic ea2 len2 ∗ K)))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  unfold L0Machine.wpAtEffAt at hCont ⊢
  rw [arm64L0MachineOpt_wpAtEff_eq] at hCont ⊢
  have hEx := AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer
    (onExit := onExit) (pc := pc) (ea1 := ea1) (ea2 := ea2) (len1 := len1) (len2 := len2)
    (newBs1 := newBs1) (R2 := R2) (Q := K) (post := fun pc' => ⌜pc' = nextPc⌝ ∗ Q)
    hlen1 hlen1_le hlen2_le hdisj
  refine AtomSep.Entails.trans ?_ hEx
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (AtomSep.ptsToWritable ea1 len1 ∗
      (AtomSep.ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ AtomSep.ptsToWritable ea2 len2 ∗ K)))) ⊢
    (AtomSep.ptsToWritable ea1 len1 ∗
      (AtomSep.ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ AtomSep.ptsToWritable ea2 len2 ∗ K)) ∗ P)) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  change (P ∗ (wpWritable arm64V4Arch.logic ea1 len1 ∗ R2 ∗ wpWritable arm64V4Arch.logic ea2 len2 ∗
    (AtomSep.ptsTo ea1 .full newBs1 -∗ |==> K))) ⊢ _
  exact AtomSep.Entails.trans (by sep_perm) hCont

/-- Disjointness of two non-overlapping adjacent byte slices `[ea + o1, ea + o1 + l1)` and
    `[ea + o2, ea + o2 + l2)` when `o1 + l1 ≤ o2` and `o2 + l2 ≤ 64`. -/
private theorem disjoint_slice_off (ea : BitVec 64) {o1 l1 o2 l2 : Nat}
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ 64) :
    ∀ a : BitVec 64, (a - (ea + BitVec.ofNat 64 o1)).toNat < l1 →
      ¬ (a - (ea + BitVec.ofNat 64 o2)).toNat < l2 := by
  intro a ha1 ha2
  have hSub : a - (ea + BitVec.ofNat 64 o2) =
      (a - (ea + BitVec.ofNat 64 o1)) - BitVec.ofNat 64 (o2 - o1) := by
    have hEq : BitVec.ofNat 64 o2 = BitVec.ofNat 64 o1 + BitVec.ofNat 64 (o2 - o1) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
    rw [hEq]; bv_omega
  rw [hSub] at ha2
  have hDiff : (o2 - o1) < 2 ^ 64 := by omega
  have hMod : (BitVec.ofNat 64 (o2 - o1)).toNat = o2 - o1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDiff]
  have hSubToNat : ((a - (ea + BitVec.ofNat 64 o1)) - BitVec.ofNat 64 (o2 - o1)).toNat =
      2 ^ 64 + (a - (ea + BitVec.ofNat 64 o1)).toNat - (o2 - o1) := by
    rw [BitVec.toNat_sub, hMod]
    omega
  rw [hSubToNat] at ha2
  omega

/-- Unified zero-hook dual-mode `.erased`/`.traced` step rule for any `FEAT_DIT`-covered
    1-, 2-, 3-, or 4-chunk contiguous load (`LD1R`, `LD1`, `LD2`–`LD4`). Unused trailing chunks
    are passed as `[]` with `ptsTo ... .full [] = emp`. -/
private theorem arm64_step_mem_read_quad_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : _root_.Arm64.Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq0 dq1 dq2 dq3 : AtomSep.Dfrac}
    {bs0 bs1 bs2 bs3 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hSp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (hAddr : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, (bs0 ++ bs1 ++ bs2 ++ bs3).length))
    (hFin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s)
      (bs0 ++ bs1 ++ bs2 ++ bs3) = some (nextPc, rb'))
    (hDit : _root_.Arm64.isDitCovered insn = true)
    (hEffBase : ∀ s0 : _root_.Arm64.State, s0.status = .Running → s0.pc = pc →
      AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
      s0.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
      _root_.Arm64.instEffectsBase s0 (_root_.Arm64.execInstPure insn s0) insn =
        [.memRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length]) :
    let total := (bs0 ++ bs1 ++ bs2 ++ bs3).length
    let pts := AtomSep.ptsTo ea dq0 bs0 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      modeCredits lm total ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ pts) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea total]) ∗ pts) := by
  intro total pts
  have hNotSvc : insn ≠ .system false 0#16 := by
    intro h; subst h; simp [AtomSep.evalMemReadAddr?] at hAddr
  have hEvalCore := AtomSep.evalMemRead_sound hSp hAddr rfl hFin
  have hDitPres : ∀ s0 : _root_.Arm64.State,
      s0.pc = pc → AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
      s0.mem.canRead ea total = true →
      (∀ (i : Nat) (hi : i < total),
        s0.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
      (_root_.Arm64.execInstPure insn s0).dit = s0.dit := by
    intro s0 hpc0 hrb0 hcan0 hr80
    rw [AtomSep.evalMemRead_evalInst_eq hpc0 hrb0 hSp hAddr rfl hFin hcan0 hr80]; rfl
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, modeCredits,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts]
    rcases hDecP with ⟨hAl, hDec, _⟩
    let Pdelta : List (AsmCore.Effect RegWidth) → Prop := fun d =>
      d = [.pc pc, .memRead ea total] ∨
      ∃ vs, d = [.pc pc, .memRead ea total, .nonDit vs]
    have hEffStep : AtomSep.EffStep Pdelta (fun _ => True) id
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits total)
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent total) :=
      AtomSep.EffStep.mem_spend
        (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> rfl)
        (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> simp [AsmCore.memAccessBytes])
    have hStep := AtomSep.ReachesEff.step_mem_read_quad_eff (onExit := onExit)
      (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
      (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
      (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
      (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3)
      hAl hDec hEffStep (fun s0 hrun hpc0 hrb0 _ hcan0 hrbts0 hr80 => by
        obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
          hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0 hrbts0 hr80
        have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
        have hPdelta : Pdelta (.pc pc :: _root_.Arm64.instEffects s0
            (_root_.Arm64.execInstPure insn s0) insn) := by
          simp only [_root_.Arm64.instEffects, hBase]
          split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact Or.inr ⟨_, rfl⟩
        exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
          hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0 hr80⟩) hNotSvc
    ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint total
    have hPost :
        (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent total) ∗
            AtomSep.regsOwn rb' ∗ pts) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗ pts) := by
      simp only [AtomSep.emp_sepConj]
      refine AtomSep.Entails.trans (by sep_perm :
        _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ pts) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent total))
        (AtomSep.sepConj_elim_left _ _)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
        (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, modeCredits, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDitOwn, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts]
    rcases hDecP with ⟨hAl, hDec, _⟩
    let effDelta : List (AsmCore.Effect RegWidth) := [.pc pc, .memRead ea total]
    have hEffStep : AtomSep.EffStep (fun d => d = effDelta) (fun d => d = true) id
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits total)
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent total) :=
      AtomSep.EffStep.ct_spend
        (fun d hd => by subst hd; rfl)
        (fun d hd => by subst hd; rfl)
        (fun d hd => by subst hd; simp [effDelta, AsmCore.memAccessBytes])
    have hStep := AtomSep.ReachesEff.step_mem_read_quad_eff (onExit := onExit)
      (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
      (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
      (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
      (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3)
      hAl hDec hEffStep (fun s0 hrun hpc0 hrb0 hdit0 hcan0 hrbts0 hr80 => by
        obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
          hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0 hrbts0 hr80
        have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
        have hdit0' : s0.dit = true := hdit0
        have hPdelta : .pc pc :: _root_.Arm64.instEffects s0
            (_root_.Arm64.execInstPure insn s0) insn = effDelta := by
          dsimp only [_root_.Arm64.instEffects]
          rw [hBase, hdit0', hDit]; rfl
        exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
          hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0 hr80⟩) hNotSvc
    have hTrPost : AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta) :=
      AtomSep.Effects.ctTrace?_append_some hTr (rfl : AsmCore.ctTrace? effDelta = some effDelta)
    have hPost :
        (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent total) ∗
            AtomSep.regsOwn rb' ∗ pts) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
          (AtomSep.ctTraceOwn (tr ++ effDelta) ∗
            ⌜AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta)⌝) ∗ pts) := by
      refine AtomSep.Entails.trans (by sep_perm :
        _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ effDelta) ∗ pts) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent total))
        (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
            (AtomSep.pure_sepConj_intro_right hTrPost (AtomSep.Entails.refl _)))))
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
        (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
    ipm frame!

/-- Unified zero-hook dual-mode `.erased`/`.traced` step rule for any `FEAT_DIT`-covered
    contiguous store (`ST1`, `ST2`–`ST4`, single-lane `ST1`) over `wpWritable`. -/
private theorem arm64_step_mem_write_gen_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : _root_.Arm64.Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr : List (AsmCore.Effect RegWidth)}
    (hSp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (hWrite : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (hDit : _root_.Arm64.isDitCovered insn = true)
    (hEffBase : ∀ s0 : _root_.Arm64.State, s0.status = .Running → s0.pc = pc →
      AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
      s0.mem.canWrite ea newBs.length = true →
      _root_.Arm64.instEffectsBase s0 (_root_.Arm64.execInstPure insn s0) insn =
        [.memWrite ea newBs.length]) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      modeCredits lm newBs.length ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea newBs.length]) ∗
          AtomSep.ptsTo ea .full newBs) := by
  have hNotSvc : insn ≠ .system false 0#16 := by
    intro h; subst h; simp [AtomSep.evalMemWrite?] at hWrite
  have hEvalCore := AtomSep.evalMemWrite_sound hSp hWrite
  have hDitPres : ∀ s0 : _root_.Arm64.State,
      s0.pc = pc → AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
      s0.mem.canWrite ea newBs.length = true →
      (_root_.Arm64.execInstPure insn s0).dit = s0.dit := by
    intro s0 hpc0 hrb0 hcan0
    rw [AtomSep.evalMemWrite_evalInst_eq hpc0 hrb0 hSp hWrite hcan0]; rfl
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, modeCredits, wpWritable,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAl, hDec, _⟩
      let Pdelta : List (AsmCore.Effect RegWidth) → Prop := fun d =>
        d = [.pc pc, .memWrite ea newBs.length] ∨
        ∃ vs, d = [.pc pc, .memWrite ea newBs.length, .nonDit vs]
      have hEffStep : AtomSep.EffStep Pdelta (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits newBs.length)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length) :=
        AtomSep.EffStep.mem_spend
          (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> rfl)
          (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> simp [AsmCore.memAccessBytes])
      have hStep := AtomSep.ReachesEff.step_mem_write_uninit_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb') (newBs := newBs)
        hAl hDec hEffStep (fun s0 hrun hpc0 hrb0 _ hcan0 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0
          have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
          have hPdelta : Pdelta (.pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn) := by
            simp only [_root_.Arm64.instEffects, hBase]
            split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · exact Or.inr ⟨_, rfl⟩
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0⟩) hNotSvc
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length) ∗
              AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea .full newBs) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗ AtomSep.ptsTo ea .full newBs) := by
        simp only [AtomSep.emp_sepConj]
        refine AtomSep.Entails.trans (by sep_perm :
          _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                AtomSep.ptsTo ea .full newBs) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length))
          (AtomSep.sepConj_elim_left _ _)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
          (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
      ipm frame!
    · rcases hDecP with ⟨hAl, hDec, _⟩
      let Pdelta : List (AsmCore.Effect RegWidth) → Prop := fun d =>
        d = [.pc pc, .memWrite ea newBs.length] ∨
        ∃ vs, d = [.pc pc, .memWrite ea newBs.length, .nonDit vs]
      have hEffStep : AtomSep.EffStep Pdelta (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits newBs.length)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length) :=
        AtomSep.EffStep.mem_spend
          (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> rfl)
          (fun d hd => by rcases hd with rfl | ⟨_, rfl⟩ <;> simp [AsmCore.memAccessBytes])
      have hStep := AtomSep.ReachesEff.step_mem_write_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb') (oldBs := oldBs) (newBs := newBs)
        hAl hDec hOldLen hEffStep (fun s0 hrun hpc0 hrb0 _ hcan0 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0
          have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
          have hPdelta : Pdelta (.pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn) := by
            simp only [_root_.Arm64.instEffects, hBase]
            split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · exact Or.inr ⟨_, rfl⟩
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0⟩) hNotSvc
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length) ∗
              AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea .full newBs) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗ AtomSep.ptsTo ea .full newBs) := by
        simp only [AtomSep.emp_sepConj]
        refine AtomSep.Entails.trans (by sep_perm :
          _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                AtomSep.ptsTo ea .full newBs) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent newBs.length))
          (AtomSep.sepConj_elim_left _ _)
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
          (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
      ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, modeCredits, arm64LeakInv, wpWritable,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDitOwn, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAl, hDec, _⟩
      let effDelta : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea newBs.length]
      have hEffStep : AtomSep.EffStep (fun d => d = effDelta) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits newBs.length)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; simp [effDelta, AsmCore.memAccessBytes])
      have hStep := AtomSep.ReachesEff.step_mem_write_uninit_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb') (newBs := newBs)
        hAl hDec hEffStep (fun s0 hrun hpc0 hrb0 hdit0 hcan0 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0
          have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
          have hdit0' : s0.dit = true := hdit0
          have hPdelta : .pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn = effDelta := by
            dsimp only [_root_.Arm64.instEffects]
            rw [hBase, hdit0', hDit]; rfl
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0⟩) hNotSvc
      have hTrPost : AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta) :=
        AtomSep.Effects.ctTrace?_append_some hTr (rfl : AsmCore.ctTrace? effDelta = some effDelta)
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length) ∗
              AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea .full newBs) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              ⌜AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta)⌝) ∗
            AtomSep.ptsTo ea .full newBs) := by
        refine AtomSep.Entails.trans (by sep_perm :
          _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                AtomSep.ctTraceOwn (tr ++ effDelta) ∗ AtomSep.ptsTo ea .full newBs) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length))
          (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
            (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
              (AtomSep.pure_sepConj_intro_right hTrPost (AtomSep.Entails.refl _)))))
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
          (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
      ipm frame!
    · rcases hDecP with ⟨hAl, hDec, _⟩
      let effDelta : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea newBs.length]
      have hEffStep : AtomSep.EffStep (fun d => d = effDelta) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits newBs.length)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; simp [effDelta, AsmCore.memAccessBytes])
      have hStep := AtomSep.ReachesEff.step_mem_write_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb') (oldBs := oldBs) (newBs := newBs)
        hAl hDec hOldLen hEffStep (fun s0 hrun hpc0 hrb0 hdit0 hcan0 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0
          have hBase := hEffBase s0 hrun hpc0 hrb0 hcan0
          have hdit0' : s0.dit = true := hdit0
          have hPdelta : .pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn = effDelta := by
            dsimp only [_root_.Arm64.instEffects]
            rw [hBase, hdit0', hDit]; rfl
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0⟩) hNotSvc
      have hTrPost : AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta) :=
        AtomSep.Effects.ctTrace?_append_some hTr (rfl : AsmCore.ctTrace? effDelta = some effDelta)
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length) ∗
              AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea .full newBs) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              ⌜AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta)⌝) ∗
            AtomSep.ptsTo ea .full newBs) := by
        refine AtomSep.Entails.trans (by sep_perm :
          _ ⊢ ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                AtomSep.ctTraceOwn (tr ++ effDelta) ∗ AtomSep.ptsTo ea .full newBs) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent newBs.length))
          (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
            (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
              (AtomSep.pure_sepConj_intro_right hTrPost (AtomSep.Entails.refl _)))))
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr)
          (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep hPost
      ipm frame!

-- ============================================================================
-- Section 3: Register-State & Environment Preservation Helpers
-- ============================================================================

private theorem readMachineRegs_writeVReg128_same (rb : AtomSep.MachineRegs) (vt : VReg)
    (v : BitVec 128) :
    Arm64Loc.readMachineRegs (rb.writeVReg128 vt v) (Arm64Loc.ofVReg vt) = .v128 v := by
  have hOf : BitVec.ofNat 5 vt.toNat = vt := by simp
  simp [Arm64Loc.readMachineRegs, Arm64Loc.ofVReg, AtomSep.MachineRegs.writeVReg128,
    AtomSep.MachineRegs.readVReg128, hOf]

private theorem readMachineRegs_writeVReg128_other (rb : AtomSep.MachineRegs) (vt : VReg)
    (v : BitVec 128) (l : Arm64Loc) (hNe : l ≠ Arm64Loc.ofVReg vt) :
    Arm64Loc.readMachineRegs (rb.writeVReg128 vt v) l = Arm64Loc.readMachineRegs rb l := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeVReg128,
    Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases l with
  | x _ | sp | flagN | flagZ | flagC | flagV => rfl
  | v n =>
    have hNeBv : ({ toFin := n } : BitVec 5) ≠ vt := by
      intro hE; apply hNe
      simp only [Arm64Loc.ofVReg, Arm64Loc.v.injEq, Fin.ext_iff]
      exact congrArg BitVec.toNat hE
    simp [Arm64Loc.readLoc, CpuState.writeVReg128, VRegFile.read, VRegFile.write]
    intro hE; exact absurd hE hNeBv

private theorem readMachineRegs_writeGpr_same (rb : AtomSep.MachineRegs) (rnIdx : BitVec 5)
    (hRn : rnIdx.toNat < 31) (v : BitVec 64) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr rnIdx) v) (.x ⟨rnIdx.toNat, hRn⟩) = .int .w64 v := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  have hBv : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by ext i hi; simp
  have hNe31 : rnIdx ≠ 31#5 := fun h => by subst h; simp at hRn
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeReg64, Arm64Loc.readMachineRegs_ofState]
  simp [Arm64Loc.readLoc, CpuState.writeReg64, RegFile.read, RegFile.write, hBv, hNe31]

private theorem readMachineRegs_writeGpr_other (rb : AtomSep.MachineRegs) (rnIdx : BitVec 5)
    (hRn : rnIdx.toNat < 31) (v : BitVec 64) (l : Arm64Loc)
    (hNe : l ≠ .x ⟨rnIdx.toNat, hRn⟩) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr rnIdx) v) l = Arm64Loc.readMachineRegs rb l := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeReg64,
    Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases l with
  | sp | v _ | flagN | flagZ | flagC | flagV => rfl
  | x n =>
    have hNeBv : BitVec.ofNat 5 n.val ≠ rnIdx := by
      intro hE
      have hNat := congrArg BitVec.toNat hE
      simp [Nat.mod_eq_of_lt (by omega : n.val < 32)] at hNat
      apply hNe
      simp only [Arm64Loc.x.injEq, Fin.ext_iff]
      exact hNat
    simp only [Arm64Loc.readLoc, CpuState.writeReg64, RegFile.read, RegFile.write]
    split
    · rfl
    · simp [hNeBv]

private theorem arm64ApplyRegs_sp_eq (rb : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb s).sp = rb.sp := rfl

private theorem arm64ApplyRegs_ofState_sp (s : _root_.Arm64.State) :
    (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s).sp = s.sp := rfl

private theorem arm64ApplyRegs_ofState_readLoc (s : _root_.Arm64.State) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) l = Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]

private theorem envMatches_set_regs {lm : LocMap Arm64Loc} {env : List Val}
    {rb rb' : AtomSep.MachineRegs} {s : _root_.Arm64.State}
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lm env (arm64ApplyRegs rb s))
    (loc : Arm64Loc) (val : Val) (vVar : VarId)
    (hSame : Arm64Loc.readMachineRegs rb' loc = val)
    (hOther : ∀ l, l ≠ loc → Arm64Loc.readMachineRegs rb' l = Arm64Loc.readMachineRegs rb l)
    (hEnv : envGet env vVar = val) :
    LocMap.EnvMatches Arm64Loc.readLoc (lm.set loc vVar) env (arm64ApplyRegs rb' s) := by
  intro l v hLk
  by_cases hEq : l = loc
  · subst hEq
    rw [LocMap.lookup_set_self] at hLk
    injection hLk with hV; subst hV
    rw [arm64ApplyRegs_readLoc, hSame, hEnv]
  · rw [LocMap.lookup_set_ne lm vVar hEq] at hLk
    rw [arm64ApplyRegs_readLoc, hOther l hEq, ← arm64ApplyRegs_readLoc]
    exact hMatch l v hLk

private theorem preservedMap_interp_congr {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hEq : ∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
      Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 := by
  induction pm with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨l, st⟩
    cases st with
    | inReg =>
      have hl : Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l :=
        hEq l (by simp [PreservedMap.hasInReg])
      have hTl : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s2 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s1 :=
        ih fun l' hl' => hEq l' (by
          simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true] at hl' ⊢
          exact Or.inr hl')
      simp only [PreservedMap.interp, PreservedMap.entryRes]
      change (⌜Arm64Loc.readLoc s2 l = fs.savedPreserved l⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s2) =
        (⌜Arm64Loc.readLoc s1 l = fs.savedPreserved l⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s1)
      rw [hl, hTl]
    | spilled off w =>
      have hTl : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s2 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s1 :=
        ih fun l' hl' => hEq l' (by
          simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true] at hl' ⊢
          exact Or.inr hl')
      simp only [PreservedMap.interp, PreservedMap.entryRes, hTl]

private theorem retAddrRes_congr_gen {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {rs : SavedLocState} {s1 s2 : _root_.Arm64.State}
    (hEq : cc.callerReturnSlot = false → rs = .inReg →
      Arm64Loc.readLoc s2 Arm64Loc.x30 = Arm64Loc.readLoc s1 Arm64Loc.x30) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s2 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s1 := by
  cases hcs : cc.callerReturnSlot
  · cases rs with
    | inReg =>
      have hX30 := hEq hcs rfl
      simp only [retAddrRes, hcs]
      change ⌜Arm64Loc.readLoc s2 Arm64Loc.x30 = .int .w64 fs.retAddr⌝ =
        ⌜Arm64Loc.readLoc s1 Arm64Loc.x30 = .int .w64 fs.retAddr⌝
      rw [hX30]
    | spilled off w => simp [retAddrRes, hcs]
  · simp [retAddrRes, hcs]

private theorem canClobberLoc_destruct {cc : CallConv Arm64Loc} {st : Arm64StepState}
    {loc : Arm64Loc} (h : canClobberLoc cc st loc = true) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false ∧
      (cc.callerReturnSlot = false → st.retState = .inReg → Arm64Loc.x30 ≠ loc) := by
  simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hcs hrs hEq => ?_⟩
  have hR := h.2
  subst hEq
  simp [retAddrDisjoint, hcs, hrs] at hR

private theorem simdStructVRegWrite_regs {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {st : Arm64StepState} {fs : FrameState Arm64Loc} {vt : VReg}
    {lmCur lm' : LocMap Arm64Loc} {valVar : VarId} {env : List Val}
    {rb : AtomSep.MachineRegs} {s : _root_.Arm64.State} {v : BitVec 128}
    (hChk : simdStructVRegWrite cc st vt lmCur valVar = some lm')
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lmCur env (arm64ApplyRegs rb s))
    (hVal : envGet env valVar = .v128 v) :
    let s1 := arm64ApplyRegs rb s
    let s2 := arm64ApplyRegs (rb.writeVReg128 vt v) s
    LocMap.EnvMatches Arm64Loc.readLoc lm' env s2 ∧
      s2.sp = s1.sp ∧
      s2.tpidrEl0 = s1.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s2 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s1 ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s2 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s1 := by
  simp only [simdStructVRegWrite] at hChk
  split at hChk
  · rename_i hClob
    simp only [Option.some.injEq] at hChk; subst hChk
    obtain ⟨hNotIn, hNotRet⟩ := canClobberLoc_destruct hClob
    refine ⟨envMatches_set_regs hMatch (Arm64Loc.ofVReg vt) (.v128 v) valVar
        (readMachineRegs_writeVReg128_same rb vt v)
        (readMachineRegs_writeVReg128_other rb vt v) hVal,
      by simp [arm64ApplyRegs_sp_eq, AtomSep.MachineRegs.writeVReg128],
      by simp [arm64ApplyRegs_tpidr],
      preservedMap_interp_congr fun l hIn => by
        have hNe : l ≠ Arm64Loc.ofVReg vt := fun h => by subst h; simp [hNotIn] at hIn
        rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
        exact readMachineRegs_writeVReg128_other rb vt v l hNe,
      retAddrRes_congr_gen fun hcs hRet => by
        have hNe : Arm64Loc.x30 ≠ Arm64Loc.ofVReg vt := hNotRet hcs hRet
        rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
        exact readMachineRegs_writeVReg128_other rb vt v Arm64Loc.x30 hNe⟩
  · cases hChk

private theorem simdStructGprWrite_regs {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {st : Arm64StepState} {fs : FrameState Arm64Loc} {rnIdx : BitVec 5} (hRn : rnIdx.toNat < 31)
    {lmCur lm' : LocMap Arm64Loc} {valVar : VarId} {env : List Val}
    {rb : AtomSep.MachineRegs} {s : _root_.Arm64.State} {v : BitVec 64}
    (hChk : simdStructGprWrite cc st (.x ⟨rnIdx.toNat, hRn⟩) lmCur valVar = some lm')
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lmCur env (arm64ApplyRegs rb s))
    (hVal : envGet env valVar = .int .w64 v) :
    let s1 := arm64ApplyRegs rb s
    let s2 := arm64ApplyRegs (rb.writeReg64 (.gpr rnIdx) v) s
    LocMap.EnvMatches Arm64Loc.readLoc lm' env s2 ∧
      s2.sp = s1.sp ∧
      s2.tpidrEl0 = s1.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s2 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s1 ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s2 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s1 := by
  simp only [simdStructGprWrite] at hChk
  split at hChk
  · rename_i hClob
    simp only [Option.some.injEq] at hChk; subst hChk
    obtain ⟨hNotIn, hNotRet⟩ := canClobberLoc_destruct hClob
    have hSpWrite : (rb.writeReg64 (.gpr rnIdx) v).sp = rb.sp := by
      have hLoc := readMachineRegs_writeGpr_other rb rnIdx hRn v .sp (by simp)
      simpa [Arm64Loc.readMachineRegs] using hLoc
    refine ⟨envMatches_set_regs hMatch (.x ⟨rnIdx.toNat, hRn⟩) (.int .w64 v) valVar
        (readMachineRegs_writeGpr_same rb rnIdx hRn v)
        (readMachineRegs_writeGpr_other rb rnIdx hRn v) hVal,
      by simp [arm64ApplyRegs_sp_eq, hSpWrite],
      by simp [arm64ApplyRegs_tpidr],
      preservedMap_interp_congr fun l hIn => by
        have hNe : l ≠ .x ⟨rnIdx.toNat, hRn⟩ := fun h => by subst h; simp [hNotIn] at hIn
        rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
        exact readMachineRegs_writeGpr_other rb rnIdx hRn v l hNe,
      retAddrRes_congr_gen fun hcs hRet => by
        have hNe : Arm64Loc.x30 ≠ .x ⟨rnIdx.toNat, hRn⟩ := hNotRet hcs hRet
        rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
        exact readMachineRegs_writeGpr_other rb rnIdx hRn v Arm64Loc.x30 hNe⟩
  · cases hChk

private theorem simdStructWriteVRegs_regs {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {st : Arm64StepState} {fs : FrameState Arm64Loc}
    {env : List Val} {s : _root_.Arm64.State} :
    ∀ (vt : VReg) (lmCur lm' : LocMap Arm64Loc) (vars : List VarId) (vals : List (BitVec 128))
      (rb : AtomSep.MachineRegs) (hLen : vars.length = vals.length),
      simdStructWriteVRegs cc st vt lmCur vars = some lm' →
      LocMap.EnvMatches Arm64Loc.readLoc lmCur env (arm64ApplyRegs rb s) →
      (∀ (i : Nat) (hi : i < vars.length),
        envGet env (vars[i]'hi) = .v128 (vals[i]'(hLen ▸ hi))) →
      let rb' := (vals.zipIdx).foldl (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) rb
      let s1 := arm64ApplyRegs rb s
      let s2 := arm64ApplyRegs rb' s
      LocMap.EnvMatches Arm64Loc.readLoc lm' env s2 ∧
        s2.sp = s1.sp ∧
        s2.tpidrEl0 = s1.tpidrEl0 ∧
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s2 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s1 ∧
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s2 =
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s1 := by
  intro vt lmCur lm' vars vals rb hLen hChk hMatch hVals
  induction vars generalizing vt lmCur vals rb with
  | nil =>
    cases vals with
    | nil =>
      simp only [simdStructWriteVRegs, Option.some.injEq] at hChk; subst hChk
      exact ⟨hMatch, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp at hLen
  | cons v0 vs ih =>
    cases vals with
    | nil => simp at hLen
    | cons val0 vals' =>
      simp only [simdStructWriteVRegs] at hChk
      cases hW0 : simdStructVRegWrite cc st vt lmCur v0 with
      | none => simp [hW0] at hChk
      | some lm1 =>
        simp only [hW0] at hChk
        have hv0 : envGet env v0 = .v128 val0 := hVals 0 (by simp)
        obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
          simdStructVRegWrite_regs (useTpidr := useTpidr) (fs := fs) hW0 hMatch hv0
        obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
          ih (vt + 1#5) lm1 vals' (rb.writeVReg128 vt val0) (by simpa using hLen) hChk hM1
            (fun i hi => by
              have h := hVals (i + 1) (by simp; omega)
              simpa using h)
        have hFold :
            ((val0 :: vals').zipIdx).foldl
              (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) rb =
            (vals'.zipIdx).foldl
              (fun r (v, i) => r.writeVReg128 ((vt + 1#5) + BitVec.ofNat 5 i) v)
              (rb.writeVReg128 vt val0) := by
          have hZ0 : vt + BitVec.ofNat 5 0 = vt := by simp
          simp only [List.zipIdx_cons, List.foldl_cons, hZ0]
          have hShift : ∀ (xs : List (BitVec 128)) (k : Nat) (acc : AtomSep.MachineRegs),
              (xs.zipIdx (k + 1)).foldl
                (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) acc =
              (xs.zipIdx k).foldl
                (fun r (v, i) => r.writeVReg128 ((vt + 1#5) + BitVec.ofNat 5 i) v) acc := by
            intro xs; induction xs with
            | nil => intro _ _; rfl
            | cons x xs ihx =>
              intro k acc
              simp only [List.zipIdx_cons, List.foldl_cons]
              have hIdx : vt + BitVec.ofNat 5 (k + 1) = (vt + 1#5) + BitVec.ofNat 5 k := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hIdx]; exact ihx (k + 1) _
          exact hShift vals' 0 _
        rw [hFold]
        exact ⟨hM2, hSp2.trans hSp1, hTls2.trans hTls1, hPm2.trans hPm1, hRet2.trans hRet1⟩

private theorem simdStructLookupVRegs_sound {lm : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State} (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lm env s) :
    ∀ (vt : VReg) (n : Nat) (vVars : List VarId),
      simdStructLookupVRegs lm vt n = some vVars →
      ∃ hLen : vVars.length = n,
        ∀ (i : Nat) (hi : i < n),
          envGet env (vVars[i]'(hLen.symm ▸ hi)) = .v128 (s.readVReg128 (vt + BitVec.ofNat 5 i)) := by
  intro vt n vVars hLk
  induction n generalizing vt vVars with
  | zero =>
    simp only [simdStructLookupVRegs, Option.some.injEq] at hLk; subst hLk
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    simp only [simdStructLookupVRegs] at hLk
    cases h0 : lm.lookup (Arm64Loc.ofVReg vt) with
    | none => simp [h0] at hLk
    | some v0 =>
      cases hRest : simdStructLookupVRegs lm (vt + 1#5) k with
      | none => simp [h0, hRest] at hLk
      | some vs =>
        simp only [h0, hRest, Option.some.injEq] at hLk; subst hLk
        obtain ⟨hLen, hElem⟩ := ih (vt + 1#5) vs hRest
        refine ⟨by simp [hLen], fun i hi => ?_⟩
        cases i with
        | zero =>
          have hv0 := hMatch _ _ h0
          have hZ0 : vt + BitVec.ofNat 5 0 = vt := by simp
          rw [hZ0]
          simpa [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128] using hv0.symm
        | succ j =>
          have hj : j < k := by omega
          have hIdx : vt + BitVec.ofNat 5 (j + 1) = (vt + 1#5) + BitVec.ofNat 5 j := by
            rw [BitVec.ofNat_add]; bv_omega
          rw [hIdx]
          simpa using hElem j hj

/-- Finalize the post-index suffix ops (`checkSimdStructPostIdx`) on any post-memory state `rb1`. -/
private theorem checkSimdStructPostIdx_wp {useTpidr : Bool} (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st st' : Arm64StepState) (rnIdx : BitVec 5) (hRn : rnIdx.toNat < 31)
    (eaVar : VarId) (postIdx : Bool) (rm : BitVec 5) (totalBytes : Nat) (pushed : Nat)
    (lm1 : LocMap Arm64Loc) (restOps : List Op) (env pPre : List Val)
    (s : _root_.Arm64.State) (rb1 : AtomSep.MachineRegs) (k : List Val → AtomSep.SepProp)
    (hPreLen : pPre.length = pushed)
    (hMatch0 : LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s)
    (hLkRn : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) = some eaVar)
    (hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc lm1 (pPre ++ env) (arm64ApplyRegs rb1 s))
    (hSp1 : (arm64ApplyRegs rb1 s).sp = s.sp)
    (hTls1 : (arm64ApplyRegs rb1 s).tpidrEl0 = s.tpidrEl0)
    (hPm1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap (arm64ApplyRegs rb1 s) =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s)
    (hRet1 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState (arm64ApplyRegs rb1 s) =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s)
    (hFsSp : fs.spOffset = st.spOffset)
    (hSpEq : s.sp = fs.currentSp)
    (hTlsEq : s.tpidrEl0 = arm64V4Arch.tlsBase cfg)
    (hPost : checkSimdStructPostIdx cc st (.x ⟨rnIdx.toNat, hRn⟩) eaVar postIdx rm totalBytes
      pushed lm1 restOps = some st') :
    let ea := s.readReg64 (.gpr rnIdx)
    let inc := if rm == 31#5 then BitVec.ofNat 64 totalBytes else s.readReg64 (Reg.fromZRBits rm)
    let rb2 := if postIdx then rb1.writeReg64 (.gpr rnIdx) (ea + inc) else rb1
    let s2 := arm64ApplyRegs rb2 s
    let fs1 : FrameState Arm64Loc := { fs with spOffset := st'.spOffset }
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit restOps (pPre ++ env) k) ⊢
      ∃ₛ env' : List Val,
        ⌜LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s2 ∧
          s2.sp = fs1.currentSp ∧
          s2.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st'.savedMap s2 ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st'.retState s2 ∗
        k env' := by
  intro ea inc rb2 s2 fs1
  have hEa0 : envGet env eaVar = .int .w64 ea := by
    have h := hMatch0 _ _ hLkRn
    have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
    have hNe31 : rnIdx ≠ 31#5 := fun hEq => by subst hEq; simp at hRn
    have hR : Arm64Loc.readLoc s (.x ⟨rnIdx.toNat, hRn⟩) = .int .w64 ea := by
      simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea]
    exact h.symm.trans hR
  unfold checkSimdStructPostIdx at hPost
  cases postIdx with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hPost
    split at hPost
    · rename_i hEmpty
      have hNil : restOps = [] := by cases restOps with | nil => rfl | cons _ _ => simp at hEmpty
      simp only [Option.some.injEq] at hPost; subst hPost; subst hNil
      have hFsEq : fs1 = fs := by cases fs; simp only [fs1] at hFsSp ⊢; rw [hFsSp]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (pPre ++ env))
      refine AtomSep.pure_sepConj_intro_left
        ⟨hMatch1, by rw [hFsEq]; exact hSp1.trans hSpEq, hTls1.trans hTlsEq⟩ ?_
      simp only [hFsEq, wpOps, s2, rb2, Bool.false_eq_true, ↓reduceIte, hPm1, hRet1]
      exact AtomSep.Entails.refl _
    · cases hPost
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPost
    by_cases hRm31 : (rm == 31#5) = true
    · simp only [hRm31, ↓reduceIte] at hPost
      split at hPost
      · rename_i hOpsEq
        rw [arm64OpsEq_iff] at hOpsEq; subst hOpsEq
        cases hGw : simdStructGprWrite cc st (.x ⟨rnIdx.toNat, hRn⟩) (lm1.shift 2) 0 with
        | none => simp [hGw] at hPost
        | some lm2 =>
          simp only [hGw, Option.some.injEq] at hPost; subst hPost
          have hFsEq : fs1 = fs := by cases fs; simp only [fs1] at hFsSp ⊢; rw [hFsSp]
          have hEaPre : envGet (pPre ++ env) (eaVar + pushed) = .int .w64 ea := by
            rw [← hPreLen, envGet_append_add, hEa0]
          let cVal : Val := .int .w64 (BitVec.ofNat 64 totalBytes)
          let sumVal : Val := .int .w64 (ea + BitVec.ofNat 64 totalBytes)
          let env' : List Val := sumVal :: cVal :: (pPre ++ env)
          have hWp : wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
              [Op.pure (.const .w64 (BitVec.ofNat 64 totalBytes)) [],
               Op.pure (.bin .add .w64) [eaVar + pushed + 1, 0]] (pPre ++ env) k = k env' := by
            rw [wpOps_pure_cons (pop := .const .w64 (BitVec.ofNat 64 totalBytes)) rfl]
            rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
            simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, evalBinOp, W.bits,
              envGet, List.getD]
            change k (Val.int .w64 ((envGet (cVal :: (pPre ++ env)) (eaVar + pushed + 1)).asInt .w64 +
              (envGet (cVal :: (pPre ++ env)) 0).asInt .w64) :: cVal :: (pPre ++ env)) = k env'
            have h1 : envGet (cVal :: (pPre ++ env)) (eaVar + pushed + 1) = .int .w64 ea := hEaPre
            rw [h1]; rfl
          rw [hWp]
          have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (lm1.shift 2) env'
              (arm64ApplyRegs rb1 s) := by
            have hE : env' = [sumVal, cVal] ++ (pPre ++ env) := rfl
            rw [hE]
            exact LocMap.envMatches_shift (vs := [sumVal, cVal]) hMatch1
          obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
            simdStructGprWrite_regs (useTpidr := useTpidr) (fs := fs) hRn hGw hMatchSh rfl
          have hInc : inc = BitVec.ofNat 64 totalBytes := by simp [inc, hRm31]
          have hRb2 : rb2 = rb1.writeReg64 (.gpr rnIdx) (ea + BitVec.ofNat 64 totalBytes) := by
            simp [rb2, hInc]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
          refine AtomSep.pure_sepConj_intro_left
            ⟨by simpa [s2, hRb2] using hM2,
             by rw [hFsEq]; simpa [s2, hRb2] using hSp2.trans (hSp1.trans hSpEq),
             by simpa [s2, hRb2] using hTls2.trans (hTls1.trans hTlsEq)⟩ ?_
          simp only [hFsEq, s2, hRb2, hPm2, hPm1, hRet2, hRet1]
          exact AtomSep.Entails.refl _
      · cases hPost
    · have hRmLt : rm.toNat < 31 := by
        have hlt := rm.isLt
        have hne : rm ≠ 31#5 := by simpa [beq_iff_eq] using hRm31
        have hneNat : rm.toNat ≠ 31 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      simp only [hRm31, Bool.false_eq_true, ↓reduceIte, hRmLt, ↓reduceDIte] at hPost
      cases hLkRm : st.locMap.lookup (.x ⟨rm.toNat, hRmLt⟩) with
      | none => simp [hLkRm] at hPost
      | some rmVar =>
        simp only [hLkRm] at hPost
        split at hPost
        · rename_i hOpsEq
          rw [arm64OpsEq_iff] at hOpsEq; subst hOpsEq
          cases hGw : simdStructGprWrite cc st (.x ⟨rnIdx.toNat, hRn⟩) (lm1.shift 1) 0 with
          | none => simp [hGw] at hPost
          | some lm2 =>
            simp only [hGw, Option.some.injEq] at hPost; subst hPost
            have hFsEq : fs1 = fs := by cases fs; simp only [fs1] at hFsSp ⊢; rw [hFsSp]
            have hEaPre : envGet (pPre ++ env) (eaVar + pushed) = .int .w64 ea := by
              rw [← hPreLen, envGet_append_add, hEa0]
            have hRm0 : envGet env rmVar = .int .w64 (s.readReg64 (.gpr rm)) := by
              have h := hMatch0 _ _ hLkRm
              have hOf : BitVec.ofNat 5 rm.toNat = rm := by simp
              have hNe31 : rm ≠ 31#5 := fun hEq => by subst hEq; simp at hRmLt
              have hR : Arm64Loc.readLoc s (.x ⟨rm.toNat, hRmLt⟩) = .int .w64 (s.readReg64 (.gpr rm)) := by
                simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31]
              exact h.symm.trans hR
            have hRmPre : envGet (pPre ++ env) (rmVar + pushed) = .int .w64 (s.readReg64 (.gpr rm)) := by
              rw [← hPreLen, envGet_append_add, hRm0]
            have hFromZr : Reg.fromZRBits rm = .gpr rm := by
              simp [Reg.fromZRBits, hRm31]
            have hInc : inc = s.readReg64 (.gpr rm) := by
              simp [inc, hRm31, hFromZr]
            let sumVal : Val := .int .w64 (ea + s.readReg64 (.gpr rm))
            let env' : List Val := sumVal :: (pPre ++ env)
            have hWp : wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                [Op.pure (.bin .add .w64) [eaVar + pushed, rmVar + pushed]] (pPre ++ env) k = k env' := by
              rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
              simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, hEaPre, hRmPre,
                evalBinOp, W.bits, env', sumVal]
              rfl
            rw [hWp]
            have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (lm1.shift 1) env'
                (arm64ApplyRegs rb1 s) := by
              have hE : env' = [sumVal] ++ (pPre ++ env) := rfl
              rw [hE]
              exact LocMap.envMatches_shift (vs := [sumVal]) hMatch1
            obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
              simdStructGprWrite_regs (useTpidr := useTpidr) (fs := fs) hRn hGw hMatchSh rfl
            have hRb2 : rb2 = rb1.writeReg64 (.gpr rnIdx) (ea + s.readReg64 (.gpr rm)) := by
              simp [rb2, hInc]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
            refine AtomSep.pure_sepConj_intro_left
              ⟨by simpa [s2, hRb2] using hM2,
               by rw [hFsEq]; simpa [s2, hRb2] using hSp2.trans (hSp1.trans hSpEq),
               by simpa [s2, hRb2] using hTls2.trans (hTls1.trans hTlsEq)⟩ ?_
            simp only [hFsEq, s2, hRb2, hPm2, hPm1, hRet2, hRet1]
            exact AtomSep.Entails.refl _
        · cases hPost

-- ============================================================================
-- Section 4: RawId Table/Relation Bridges for SIMD Structure Helpers
-- ============================================================================

private theorem simdStructMemW_bytes (w : W) : (simdStructMemW w).bytes = simdStructWBytes w := by
  cases w <;> rfl

private theorem simdSizeToW_bytes (size : BitVec 2) :
    simdStructWBytes (simdSizeToW size) = (MemWidth.ofBits size).bytes := by
  have hc : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by revert size; decide
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

private def wToMemWidth : W → MemWidth
  | .w8 => .B8
  | .w16 => .H16
  | .w32 => .W32
  | .w64 => .X64

private theorem decodeLE_simdStructMemW (w : W) (bs : List (BitVec 8)) :
    ∃ v : BitVec w.bits,
      Val.decodeLE (simdStructMemW w) bs = .int w v ∧
      v.zeroExtend 128 =
        (AtomSep.decodeMemSizedPure (wToMemWidth w) false bs 0).zeroExtend 128 := by
  cases w
  · refine ⟨bs.getD 0 0#8, rfl, ?_⟩
    simp only [AtomSep.decodeMemSizedPure, wToMemWidth]
    ext i hi; simp
  · refine ⟨AsmCore.word16OfBytesLE bs 0, rfl, ?_⟩
    simp only [AtomSep.decodeMemSizedPure, wToMemWidth]
    ext i hi; simp
  · refine ⟨AsmCore.word32OfBytesLE bs 0, rfl, ?_⟩
    simp only [AtomSep.decodeMemSizedPure, wToMemWidth]
    ext i hi; simp
  · exact ⟨AsmCore.word64OfBytesLE bs 0, rfl, by simp only [AtomSep.decodeMemSizedPure, wToMemWidth]⟩

private theorem encodeLE_simdStructMemW (w : W) (v : BitVec w.bits) :
    Val.encodeLE (simdStructMemW w) (.int w v) =
      AtomSep.encodeMemSizedPure (wToMemWidth w) (v.zeroExtend 64) := by
  cases w
  · simp only [simdStructMemW, Val.encodeLE, AtomSep.encodeMemSizedPure, wToMemWidth]
    have h1 : (v.zeroExtend 64).truncate 8 = v := by ext i hi; simp
    rw [h1]; rfl
  · simp only [simdStructMemW, Val.encodeLE, AtomSep.encodeMemSizedPure, wToMemWidth]
    have h1 : (v.zeroExtend 64).truncate 16 = v := by ext i hi; simp
    rw [h1]; rfl
  · simp only [simdStructMemW, Val.encodeLE, AtomSep.encodeMemSizedPure, wToMemWidth]
    have h1 : (v.zeroExtend 64).truncate 32 = v := by ext i hi; simp
    rw [h1]; rfl
  · simp only [simdStructMemW, Val.encodeLE, AtomSep.encodeMemSizedPure, wToMemWidth]
    have h1 : v.zeroExtend 64 = v := by ext i hi; simp
    rw [h1]

private theorem arm64RawTable_simdReplicate (q : Bool) (size : BitVec 2) :
    arm64RawTable (SimdRawKey.simdReplicate q size).toRawId = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]

private theorem arm64RawRel_simdReplicate (cfg : Arm64CallCfg) (q : Bool) (size : BitVec 2)
    (v : BitVec (simdSizeToW size).bits) :
    arm64RawRel cfg (SimdRawKey.simdReplicate q size).toRawId
      [.int (simdSizeToW size) v] [.v128 (simdReplicateVal q size (v.zeroExtend 128))] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdReplicate q size v

private theorem arm64RawTable_simdLaneInsert (w : W) (idx : BitVec 4) :
    arm64RawTable (SimdRawKey.simdLaneInsert w idx).toRawId = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]

private theorem arm64RawRel_simdLaneInsert (cfg : Arm64CallCfg) (w : W) (idx : BitVec 4)
    (vt : BitVec 128) (v : BitVec w.bits) :
    arm64RawRel cfg (SimdRawKey.simdLaneInsert w idx).toRawId
      [.v128 vt, .int w v] [.v128 (setSimdLane vt w.bits idx.toNat (v.zeroExtend 128))] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdLaneInsert w idx vt v

private theorem arm64RawTable_simdLaneExtract (w : W) (idx : BitVec 4) :
    arm64RawTable (SimdRawKey.simdLaneExtract w idx).toRawId = some (.pureDet, .ditSafe, [.int w]) := by
  rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]

private theorem arm64RawRel_simdLaneExtract (cfg : Arm64CallCfg) (w : W) (idx : BitVec 4)
    (vt : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdLaneExtract w idx).toRawId
      [.v128 vt] [.int w ((getSimdLane vt w.bits idx.toNat).truncate w.bits)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdLaneExtract w idx vt

private theorem arm64RawTable_v128FromU64 :
    arm64RawTable 0x103 = some (.pureDet, .ditSafe, [.v128]) := rfl

private theorem arm64RawRel_v128FromU64 (cfg : Arm64CallCfg) (v : BitVec 64) :
    arm64RawRel cfg 0x103 [.int .w64 v] [.v128 (v.zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
  exact arm64RawSimdRel_scalarToV128 .w64 v

private theorem arm64RawTable_v128ToU64 :
    arm64RawTable 0x107 = some (.pureDet, .ditSafe, [.int .w64]) := rfl

private theorem arm64RawRel_v128ToU64 (cfg : Arm64CallCfg) (v : BitVec 128) :
    arm64RawRel cfg 0x107 [.v128 v] [.int .w64 (v.truncate 64)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
  exact arm64RawSimdRel_v128ToScalar .w64 v

private theorem arm64RawTable_simdDeinterleave (q : Bool) (size selemSub2 regIdx : BitVec 2)
    (hv : simdMultiStructValid q size selemSub2 regIdx = true) :
    arm64RawTable (SimdRawKey.simdDeinterleave q size selemSub2 regIdx).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]

private theorem arm64RawTable_simdInterleave (q : Bool) (size selemSub2 chunkIdx : BitVec 2)
    (hv : simdMultiStructValid q size selemSub2 chunkIdx = true) :
    arm64RawTable (SimdRawKey.simdInterleave q size selemSub2 chunkIdx).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]

private theorem simdLdSt1SingleParams?_sound {q : Bool} {opcode : BitVec 3} {sBit : Bool}
    {size : BitVec 2} {w : W} {idx : BitVec 4}
    (h : simdLdSt1SingleParams? q opcode sBit size = some (w, idx)) :
    validSimdLdSt1Single opcode sBit size = true ∧
      AtomSep.simdLdSt1SingleWidth opcode size = wToMemWidth w ∧
      simdLdSt1SingleLaneIdx q opcode sBit size = idx.toNat ∧
      simdStructWBytes w = (AtomSep.simdLdSt1SingleWidth opcode size).bytes ∧
      w.bits = (AtomSep.simdLdSt1SingleWidth opcode size).bytes * 8 := by
  cases q <;> cases sBit <;> cases w <;> (revert h opcode size idx; decide)

private theorem simdLdSt1SingleParams?_cases {q : Bool} {opcode : BitVec 3} {sBit : Bool}
    {size : BitVec 2} {w : W} {idx : BitVec 4}
    (h : simdLdSt1SingleParams? q opcode sBit size = some (w, idx)) :
    (opcode = 0#3 ∧ w = .w8) ∨
    (opcode = 2#3 ∧ (size = 0#2 ∨ size = 2#2) ∧ w = .w16) ∨
    (opcode = 4#3 ∧ size = 0#2 ∧ w = .w32) ∨
    (opcode = 4#3 ∧ size = 1#2 ∧ sBit = false ∧ w = .w64) := by
  cases q <;> cases sBit <;> cases w <;> (revert h opcode size idx; decide)

private theorem simdInterleaveChunkVals_eq_simdInterleaveChunk (q : Bool) (size : BitVec 2)
    (selem : Nat) (hSelem : selem = 2 ∨ selem = 3 ∨ selem = 4) (vt : BitVec 5)
    (rd : BitVec 5 → BitVec 128) (k : Nat) (hk : k < selem) :
    simdInterleaveChunkVals q size selem
      (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)) k =
    simdInterleaveChunk q size selem vt rd (vt + BitVec.ofNat 5 k) := by
  unfold simdInterleaveChunkVals simdInterleaveChunk
  dsimp only
  have hSub0 : (BitVec.ofNat 5 k - 0#5).toNat = k := by
    rw [BitVec.sub_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSub : ((vt + BitVec.ofNat 5 k) - vt).toNat = k := by
    have h1 : (vt + BitVec.ofNat 5 k) - vt = BitVec.ofNat 5 k := by bv_omega
    rw [h1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hSub0, hSub]
  congr 1; funext acc j
  have hMod : (k * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem < 4 := by
    have hPos : 0 < selem := by omega
    have := Nat.mod_lt (k * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) hPos
    omega
  have hReg : (let r := 0#5 + BitVec.ofNat 5 ((k * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem)
      if r == 0#5 then rd vt else if r == 1#5 then rd (vt + 1#5) else if r == 2#5 then rd (vt + 2#5) else rd (vt + 3#5)) =
      rd (vt + BitVec.ofNat 5 ((k * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem)) := by
    generalize hS : (k * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % selem = sIdx at hMod ⊢
    have hCases : sIdx = 0 ∨ sIdx = 1 ∨ sIdx = 2 ∨ sIdx = 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;> simp
  dsimp only at hReg ⊢
  rw [hReg]

-- ============================================================================
-- Section 5: Deterministic Multi-Chunk Load & Store WP Reduction Helpers
-- ============================================================================

private def chunkAddrVals (ea : BitVec 64) (byteOff : Nat) : List Val :=
  if byteOff == 0 then []
  else [.int .w64 (ea + BitVec.ofNat 64 byteOff), .int .w64 (BitVec.ofNat 64 byteOff)]

private def loadChunkVals (q : Bool) (bs : List (BitVec 8)) : List Val :=
  if q then [.v128 (AtomSep.decodeSimdSizedPure .Q128 bs 0)]
  else
    let w64 := AsmCore.word64OfBytesLE bs 0
    [.v128 (w64.zeroExtend 128), .int .w64 w64]

private def storeChunkVals (q : Bool) (v : BitVec 128) : List Val :=
  if q then [] else [.int .w64 (v.truncate 64)]

private theorem chunkAddrVals_length (ea : BitVec 64) (eaVar : VarId) (curPush byteOff : Nat) :
    (chunkAddrVals ea byteOff).length = (simdStructChunkAddrOps eaVar curPush byteOff).2.1 := by
  unfold chunkAddrVals simdStructChunkAddrOps; split <;> rfl

private theorem chunkAddrVals_length_eq (ea : BitVec 64) (byteOff : Nat) :
    (chunkAddrVals ea byteOff).length = if byteOff == 0 then 0 else 2 := by
  unfold chunkAddrVals; split <;> rfl

private theorem simdStructChunkAddrOps_push (eaVar : VarId) (curPush byteOff : Nat) :
    (simdStructChunkAddrOps eaVar curPush byteOff).2.1 = if byteOff == 0 then 0 else 2 := by
  unfold simdStructChunkAddrOps; split <;> rfl

private theorem loadChunkVals_length (q : Bool) (addrVar : VarId) (bs : List (BitVec 8)) :
    (loadChunkVals q bs).length = (simdStructLoadChunkOps q addrVar).2 := by
  cases q <;> rfl

private theorem loadChunkVals_length_eq (q : Bool) (bs : List (BitVec 8)) :
    (loadChunkVals q bs).length = if q then 1 else 2 := by
  cases q <;> rfl

private theorem simdStructLoadChunkOps_push (q : Bool) (addrVar : VarId) :
    (simdStructLoadChunkOps q addrVar).2 = if q then 1 else 2 := by
  cases q <;> rfl

private theorem loadChunkVals_head (q : Bool) (bs : List (BitVec 8)) (env : List Val) :
    envGet (loadChunkVals q bs ++ env) 0 =
      .v128 (AtomSep.decodeSimdSizedPure (SimdMemSize.ofQ q) bs 0) := by
  cases q <;> rfl

private theorem storeChunkVals_length (q : Bool) (addrVar vVar : VarId) (v : BitVec 128) :
    (storeChunkVals q v).length = (simdStructStoreChunkOps q addrVar vVar).2 := by
  cases q <;> rfl

private theorem storeChunkVals_length_eq (q : Bool) (v : BitVec 128) :
    (storeChunkVals q v).length = if q then 0 else 1 := by
  cases q <;> rfl

private theorem simdStructStoreChunkOps_push (q : Bool) (addrVar vVar : VarId) :
    (simdStructStoreChunkOps q addrVar vVar).2 = if q then 0 else 1 := by
  cases q <;> rfl

private theorem wpOps_chunkAddr_det (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (eaVar : VarId) (curPush byteOff : Nat) (ea : BitVec 64)
    (env : List Val) (k : List Val → AtomSep.SepProp)
    (hEa : envGet env (eaVar + curPush) = .int .w64 ea) :
    let r := simdStructChunkAddrOps eaVar curPush byteOff
    envGet (chunkAddrVals ea byteOff ++ env) r.2.2 = .int .w64 (ea + BitVec.ofNat 64 byteOff) ∧
    wpOps arm64V4Arch lm envCtx cfg ab onExit r.1 env k = k (chunkAddrVals ea byteOff ++ env) := by
  by_cases h0 : byteOff = 0
  · subst h0
    refine ⟨?_, rfl⟩
    simpa [simdStructChunkAddrOps, chunkAddrVals, hEa]
  · have hBeq : (byteOff == 0) = false := beq_false_of_ne h0
    refine ⟨by simp [simdStructChunkAddrOps, chunkAddrVals, hBeq, envGet], ?_⟩
    simp only [simdStructChunkAddrOps, chunkAddrVals, hBeq, Bool.false_eq_true, ↓reduceIte]
    rw [wpOps_pure_cons (pop := .const .w64 (BitVec.ofNat 64 byteOff)) rfl]
    rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
    simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, evalBinOp, W.bits,
      List.cons_append, List.nil_append]
    let cVal : Val := .int .w64 (BitVec.ofNat 64 byteOff)
    have h1 : envGet (cVal :: env) (eaVar + curPush + 1) = .int .w64 ea := hEa
    change k (Val.int .w64 ((envGet (cVal :: env) (eaVar + curPush + 1)).asInt .w64 +
      (envGet (cVal :: env) 0).asInt .w64) :: cVal :: env) = _
    rw [h1]; rfl

private theorem wpOps_loadChunk_det {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (q : Bool) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp)
    (hEa : envGet env addrVar = .int .w64 ea) :
    let mw : MemW := if q then .w128 else .w64
    let sz := SimdMemSize.ofQ q
    wpOps arm64V4Arch lm envCtx cfg ab onExit (simdStructLoadChunkOps q addrVar).1 env k ⊢
      (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
        ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
            ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
            (AtomSep.ptsTo ea dq bs -∗ k (loadChunkVals q bs ++ env)))
         ∨ₛ
         (AtomSep.ptsToUninit ea sz.bytes ∗
            ∀ₛ bs : List (BitVec 8),
              ⌜bs.length = sz.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
                k (loadChunkVals q bs ++ env)))) := by
  intro mw sz
  cases q with
  | true =>
    simp only [simdStructLoadChunkOps, ↓reduceIte, wpOps, mw, sz, SimdMemSize.ofQ, loadChunkVals]
    rw [wpOp_load_arm64 lm envCtx cfg ab onExit .w128 addrVar ea env k hEa]
    exact AtomSep.Entails.refl _
  | false =>
    simp only [simdStructLoadChunkOps, Bool.false_eq_true, ↓reduceIte, wpOps, mw, sz,
      SimdMemSize.ofQ, loadChunkVals]
    rw [wpOp_load_arm64 lm envCtx cfg ab onExit .w64 addrVar ea env _ hEa]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepOr_elim ?_ ?_)
    · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
      refine AtomSep.sepExists_elim fun dq => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
      refine AtomSep.sepExists_elim fun bs => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
      refine AtomSep.pure_sepConj_elim_left fun hLen => AtomSep.pure_sepConj_intro_left hLen ?_
      refine AtomSep.sepConj_mono_right _ (wand_mono_r ?_)
      let w64Val := AsmCore.word64OfBytesLE bs 0
      have hDec : Val.decodeLE .w64 bs = .int .w64 w64Val := rfl
      rw [hDec]
      exact wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit 0x103 .pureDet .v128 [0]
        (.int .w64 w64Val :: env) (.v128 (w64Val.zeroExtend 128)) k arm64RawTable_v128FromU64
        (by simpa [envGetList] using arm64RawRel_v128FromU64 cfg w64Val)
    · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepForall_intro fun bs => ?_)
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) (wand_mono_r ?_)
      let w64Val := AsmCore.word64OfBytesLE bs 0
      have hDec : Val.decodeLE .w64 bs = .int .w64 w64Val := rfl
      rw [hDec]
      exact wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit 0x103 .pureDet .v128 [0]
        (.int .w64 w64Val :: env) (.v128 (w64Val.zeroExtend 128)) k arm64RawTable_v128FromU64
        (by simpa [envGetList] using arm64RawRel_v128FromU64 cfg w64Val)

private theorem wpOps_storeChunk_det (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (q : Bool) (addrVar vVar : VarId) (ea : BitVec 64) (v : BitVec 128) (env : List Val)
    (k : List Val → AtomSep.SepProp)
    (hEa : envGet env addrVar = .int .w64 ea)
    (hV : envGet env vVar = .v128 v) :
    let mw : MemW := if q then .w128 else .w64
    let sz := SimdMemSize.ofQ q
    let bs := AtomSep.encodeSimdSizedPure sz v
    wpOps arm64V4Arch lm envCtx cfg ab onExit (simdStructStoreChunkOps q addrVar vVar).1 env k ⊢
      (arm64V4Arch.emitLeak lm (.memWrite ea mw) ∗
        |==> (wpWritable arm64V4Arch.logic ea sz.bytes ∗
          (AtomSep.ptsTo ea .full bs -∗ k (storeChunkVals q v ++ env)))) := by
  intro mw sz bs
  cases q with
  | true =>
    simp only [simdStructStoreChunkOps, ↓reduceIte, wpOps, mw, sz, SimdMemSize.ofQ, bs,
      storeChunkVals, List.nil_append]
    rw [wpOp_store_arm64 lm envCtx cfg ab onExit .w128 addrVar vVar ea (.v128 v) env k hEa hV]
    exact AtomSep.Entails.refl _
  | false =>
    simp only [simdStructStoreChunkOps, Bool.false_eq_true, ↓reduceIte, wpOps, mw, sz,
      SimdMemSize.ofQ, bs, storeChunkVals, List.cons_append, List.nil_append]
    refine AtomSep.Entails.trans
      (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit 0x107 .pureDet (.int .w64) [vVar]
        env (.int .w64 (v.truncate 64)) _ arm64RawTable_v128ToU64
        (by
          simp only [envGetList, List.map, hV]
          exact arm64RawRel_v128ToU64 cfg v)) ?_
    rw [wpOp_store_arm64 lm envCtx cfg ab onExit .w64 (addrVar + 1) 0 ea
      (.int .w64 (v.truncate 64)) (.int .w64 (v.truncate 64) :: env) k hEa rfl]
    exact AtomSep.Entails.refl _

/-- Byte-slice decoding lemmas for `decodeSimdSizedPure` over 1..4 concatenated chunks. -/
private theorem decodeSimdSizedPure_concat (q : Bool) (bs0 bs1 bs2 bs3 : List (BitVec 8))
    (hb0 : bs0.length = (SimdMemSize.ofQ q).bytes) :
    let sz := SimdMemSize.ofQ q
    AtomSep.decodeSimdSizedPure sz bs0 0 =
      AtomSep.decodeSimdSizedPure sz (bs0 ++ bs1 ++ bs2 ++ bs3) (0 * sz.bytes) ∧
    (bs1.length = sz.bytes →
      AtomSep.decodeSimdSizedPure sz bs1 0 =
      AtomSep.decodeSimdSizedPure sz (bs0 ++ bs1 ++ bs2 ++ bs3) (1 * sz.bytes)) ∧
    (bs1.length = sz.bytes → bs2.length = sz.bytes →
      AtomSep.decodeSimdSizedPure sz bs2 0 =
      AtomSep.decodeSimdSizedPure sz (bs0 ++ bs1 ++ bs2 ++ bs3) (2 * sz.bytes)) ∧
    (bs1.length = sz.bytes → bs2.length = sz.bytes → bs3.length = sz.bytes →
      AtomSep.decodeSimdSizedPure sz bs3 0 =
      AtomSep.decodeSimdSizedPure sz (bs0 ++ bs1 ++ bs2 ++ bs3) (3 * sz.bytes)) := by
  have hGetD : ∀ (l1 l2 : List (BitVec 8)) (k : Nat),
      (l1 ++ l2).getD (l1.length + k) 0#8 = l2.getD k 0#8 := by
    intro l1 l2 k
    simp only [List.getD, List.getElem?_append_right (Nat.le_add_right l1.length k),
      Nat.add_sub_cancel_left]
  have hGetDPre : ∀ (l1 l2 : List (BitVec 8)) (k : Nat), k < l1.length →
      (l1 ++ l2).getD k 0#8 = l1.getD k 0#8 := by
    intro l1 l2 k hk
    simp only [List.getD, List.getElem?_append_left hk]
  have hW64 : ∀ (l1 l2 : List (BitVec 8)), l1.length ≥ 8 →
      AsmCore.word64OfBytesLE (l1 ++ l2) 0 = AsmCore.word64OfBytesLE l1 0 := by
    intro l1 l2 hl
    simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
    repeat (first | rw [hGetDPre l1 l2 _ (by omega)])
  have hW64Off : ∀ (l1 l2 l3 : List (BitVec 8)), l2.length ≥ 8 →
      AsmCore.word64OfBytesLE (l1 ++ l2 ++ l3) l1.length = AsmCore.word64OfBytesLE l2 0 := by
    intro l1 l2 l3 hl
    rw [List.append_assoc]
    simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, 
      Nat.add_assoc]
    have hR : ∀ j, j < 8 → (l1 ++ (l2 ++ l3)).getD (l1.length + j) 0#8 = l2.getD j 0#8 := by
      intro j hj; rw [hGetD, hGetDPre l2 l3 j (by omega)]
    have hR0 : (l1 ++ (l2 ++ l3)).getD l1.length 0#8 = l2.getD 0 0#8 := by
      simpa using hR 0 (by omega)
    rw [hR0, hR 1 (by omega), hR 2 (by omega), hR 3 (by omega),
      hR 4 (by omega), hR 5 (by omega), hR 6 (by omega), hR 7 (by omega)]
  have hW128 : ∀ (l1 l2 : List (BitVec 8)), l1.length ≥ 16 →
      AsmCore.word128OfBytesLE (l1 ++ l2) 0 = AsmCore.word128OfBytesLE l1 0 := by
    intro l1 l2 hl
    simp only [AsmCore.word128OfBytesLE]
    have h1 : AsmCore.word64OfBytesLE (l1 ++ l2) 0 = AsmCore.word64OfBytesLE l1 0 :=
      hW64 l1 l2 (by omega)
    have h2 : AsmCore.word64OfBytesLE (l1 ++ l2) 8 = AsmCore.word64OfBytesLE l1 8 := by
      simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
      repeat (first | rw [hGetDPre l1 l2 _ (by omega)])
    rw [h1, h2]
  have hW128Off : ∀ (l1 l2 l3 : List (BitVec 8)), l2.length ≥ 16 →
      AsmCore.word128OfBytesLE (l1 ++ l2 ++ l3) l1.length = AsmCore.word128OfBytesLE l2 0 := by
    intro l1 l2 l3 hl
    simp only [AsmCore.word128OfBytesLE]
    have h1 : AsmCore.word64OfBytesLE (l1 ++ l2 ++ l3) l1.length = AsmCore.word64OfBytesLE l2 0 :=
      hW64Off l1 l2 l3 (by omega)
    have h2 : AsmCore.word64OfBytesLE (l1 ++ l2 ++ l3) (l1.length + 8) = AsmCore.word64OfBytesLE l2 8 := by
      rw [List.append_assoc]
      simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, 
        Nat.add_assoc]
      have hR : ∀ j, j < 8 → (l1 ++ (l2 ++ l3)).getD (l1.length + (8 + j)) 0#8 = l2.getD (8 + j) 0#8 := by
        intro j hj; rw [hGetD, hGetDPre l2 l3 (8 + j) (by omega)]
      have hR0 : (l1 ++ (l2 ++ l3)).getD (l1.length + 8) 0#8 = l2.getD 8 0#8 := by
        simpa using hR 0 (by omega)
      rw [hR0, hR 1 (by omega), hR 2 (by omega), hR 3 (by omega),
        hR 4 (by omega), hR 5 (by omega), hR 6 (by omega), hR 7 (by omega)]
    rw [h1, h2]
  have hBytesD : (SimdMemSize.ofQ false).bytes = 8 := rfl
  have hBytesQ : (SimdMemSize.ofQ true).bytes = 16 := rfl
  refine ⟨?_, fun hb1 => ?_, fun hb1 hb2 => ?_, fun hb1 hb2 hb3 => ?_⟩
  · cases q
    · rw [hBytesD] at hb0
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure, Nat.zero_mul]
      rw [List.append_assoc, List.append_assoc]
      exact (congrArg (BitVec.zeroExtend 128) (hW64 bs0 _ (by omega))).symm
    · rw [hBytesQ] at hb0
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure, Nat.zero_mul]
      rw [List.append_assoc, List.append_assoc]
      exact (hW128 bs0 _ (by omega)).symm
  · cases q
    · rw [hBytesD] at hb0 hb1
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure, Nat.one_mul]
      have h := hW64Off bs0 bs1 (bs2 ++ bs3) (by omega)
      rw [hb0] at h
      simp only [List.append_assoc] at h ⊢
      exact congrArg (BitVec.zeroExtend 128) h.symm
    · rw [hBytesQ] at hb0 hb1
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure, Nat.one_mul]
      have h := hW128Off bs0 bs1 (bs2 ++ bs3) (by omega)
      rw [hb0] at h
      simp only [List.append_assoc] at h ⊢
      exact h.symm
  · cases q
    · rw [hBytesD] at hb0 hb1 hb2
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure]
      have hL : (bs0 ++ bs1).length = 2 * 8 := by simp [hb0, hb1]
      have h := hW64Off (bs0 ++ bs1) bs2 bs3 (by omega)
      rw [hL] at h
      simp only [List.append_assoc] at h ⊢
      exact congrArg (BitVec.zeroExtend 128) h.symm
    · rw [hBytesQ] at hb0 hb1 hb2
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure]
      have hL : (bs0 ++ bs1).length = 2 * 16 := by simp [hb0, hb1]
      have h := hW128Off (bs0 ++ bs1) bs2 bs3 (by omega)
      rw [hL] at h
      simp only [List.append_assoc] at h ⊢
      exact h.symm
  · cases q
    · rw [hBytesD] at hb0 hb1 hb2 hb3
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure]
      have hL : (bs0 ++ bs1 ++ bs2).length = 3 * 8 := by simp [hb0, hb1, hb2]
      have h := hW64Off (bs0 ++ bs1 ++ bs2) bs3 [] (by omega)
      rw [hL, List.append_nil] at h
      exact congrArg (BitVec.zeroExtend 128) h.symm
    · rw [hBytesQ] at hb0 hb1 hb2 hb3
      simp only [SimdMemSize.ofQ, AtomSep.decodeSimdSizedPure]
      have hL : (bs0 ++ bs1 ++ bs2).length = 3 * 16 := by simp [hb0, hb1, hb2]
      have h := hW128Off (bs0 ++ bs1 ++ bs2) bs3 [] (by omega)
      rw [hL, List.append_nil] at h
      exact h.symm

private abbrev wpLoadBodyN (ea : BitVec 64) (n : Nat) (K : List (BitVec 8) → AtomSep.SepProp) :
    AtomSep.SepProp :=
  (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
    ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ K bs))
  ∨ₛ
  (AtomSep.ptsToUninit ea n ∗
    ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs)

private theorem wpLoadBodyN_mono {ea : BitVec 64} {n : Nat}
    {K1 K2 : List (BitVec 8) → AtomSep.SepProp}
    (hK : ∀ bs, bs.length = n → K1 bs ⊢ K2 bs) :
    wpLoadBodyN ea n K1 ⊢ wpLoadBodyN ea n K2 := by
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.sepExists_elim fun dq => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.sepExists_elim fun bs => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    refine AtomSep.pure_sepConj_elim_left fun hLen => AtomSep.pure_sepConj_intro_left hLen ?_
    exact AtomSep.sepConj_mono_right _ (wand_mono_r (hK bs hLen))
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepForall_intro fun bs => ?_)
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) (AtomSep.sepImp_intro ?_)
    rw [AtomSep.sepConj_comm]
    refine AtomSep.pure_sepConj_elim_left fun hLen => ?_
    refine AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
    exact AtomSep.Entails.trans (AtomSep.sepImp_mp _ _) (wand_mono_r (hK bs hLen))

private theorem ptsTo_lift_uninit_or {ea1 eaU : BitVec 64} {dq1 : AtomSep.Dfrac}
    {bs1 : List (BitVec 8)} {nU : Nat} {R1 Ru P_init Q_un : AtomSep.SepProp}
    [AtomSep.SepEffFrag R1] [AtomSep.SepEffFrag Ru]
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlenU_le : nU ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - eaU).toNat < nU) :
    (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        R1 ∗ (P_init ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)))) ⊢
    ((AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ R1 ∗ P_init))
     ∨ₛ
     ((R1 ∗ Ru) ∗ AtomSep.ptsToUninit eaU nU ∗
       (AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ Q_un)))) := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.Entails.trans AtomSep.ptsTo_wand_sepOr ?_
  refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (wand_mono_r (by sep_perm :
      (R1 ∗ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)) ⊢
      ((R1 ∗ Ru) ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)))) ?_
  refine AtomSep.Entails.trans
    (AtomSep.ptsTo_disjoint_wand_extract_uninit hlen1_le hlenU_le hdisj) ?_
  sep_perm

private theorem ptsTo_push_back {P1 R1 B Q_un Q_init : AtomSep.SepProp}
    (hInner : (B ∗ Q_un) ⊢ Q_init) :
    ((R1 ∗ B) ∗ (P1 ∗ (P1 -∗ Q_un))) ⊢ (P1 ∗ (P1 -∗ R1 ∗ Q_init)) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((R1 ∗ B) ∗ (P1 ∗ (P1 -∗ Q_un))) ⊢ (P1 ∗ (R1 ∗ B ∗ (P1 -∗ Q_un)))) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine AtomSep.Entails.trans (by sep_perm :
    ((R1 ∗ B ∗ (P1 -∗ Q_un)) ∗ P1) ⊢ (R1 ∗ (B ∗ ((P1 -∗ Q_un) ∗ P1)))) ?_
  exact AtomSep.sepConj_mono_right _
    (AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)) hInner)

private theorem exists_pure_lift_uninit_or {eaU : BitVec 64} {n nU : Nat}
    {Ru : AtomSep.SepProp}
    {P_init Q_un : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp} :
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗
      (P_init dq bs ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un dq bs))) ⊢
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ P_init dq bs)
     ∨ₛ
     (Ru ∗ AtomSep.ptsToUninit eaU nU ∗
       ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_un dq bs)) := by
  refine AtomSep.sepExists_elim fun dq => AtomSep.sepExists_elim fun bs =>
    AtomSep.pure_sepConj_elim_left fun hLen => ?_
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    exact AtomSep.pure_sepConj_intro_left hLen (AtomSep.Entails.refl _)
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    exact AtomSep.pure_sepConj_intro_left hLen (AtomSep.Entails.refl _)

private theorem exists_pure_push_back {n : Nat} {B : AtomSep.SepProp}
    {Q_un Q_init : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hInner : ∀ dq bs, bs.length = n → (B ∗ Q_un dq bs) ⊢ Q_init dq bs) :
    (B ∗ ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_un dq bs) ⊢
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_init dq bs) := by
  refine sepConj_sepExists_elim fun dq => sepConj_sepExists_elim fun bs =>
    sepConj_pure_sepConj_elim fun hLen => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
  exact AtomSep.pure_sepConj_intro_left hLen (hInner dq bs hLen)

private theorem load_uninit_to_init {eaU : BitVec 64} {nU : Nat}
    {bsU : List (BitVec 8)} {K : List (BitVec 8) → AtomSep.SepProp}
    (hLen : bsU.length = nU) :
    ((AtomSep.emp ∗ AtomSep.ptsTo eaU .full bsU) ∗
      ∀ₛ bs : List (BitVec 8), ⌜bs.length = nU⌝ -∗ AtomSep.ptsTo eaU .full bs -∗ K bs) ⊢
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = nU⌝ ∗ AtomSep.ptsTo eaU dq bs ∗ (AtomSep.ptsTo eaU dq bs -∗ K bs)) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((AtomSep.emp ∗ AtomSep.ptsTo eaU .full bsU) ∗ _) ⊢ (AtomSep.ptsTo eaU .full bsU ∗ _)) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bsU)
  refine AtomSep.pure_sepConj_intro_left hLen ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bsU) ?_
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) (AtomSep.sepImp_mp _ _)

private theorem wpAtEffAt_uninit_or_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc eaU : BitVec 64} {nU : Nat}
    {P Ru P_init Q_un Q : AtomSep.SepProp}
    (hFold : ∀ bsU : List (BitVec 8), bsU.length = nU →
      (Ru ∗ AtomSep.ptsTo eaU .full bsU ∗ Q_un) ⊢ P_init)
    (hInit : (P ∗ P_init) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (P_init ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)) ⊢ (AtomSep.ptsToUninit eaU nU ∗ (P ∗ Ru ∗ Q_un))) ?_
  unfold L0Machine.wpAtEffAt; rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit eaU nU fun bsU hLenU => ?_
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo eaU .full bsU ∗ (P ∗ Ru ∗ Q_un)) ⊢ (P ∗ (Ru ∗ AtomSep.ptsTo eaU .full bsU ∗ Q_un))) ?_
  exact AtomSep.sepConj_mono_right _ (hFold bsU hLenU)

private theorem ptsTo_disjoint_extract_step
    {ea1 ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)} {step : Nat}
    {R2 : AtomSep.SepProp} [AtomSep.SepEffFrag R2]
    {Q : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hlen1 : bs1.length = step) (hstep : step ≤ 16)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < step → ¬ (a - ea2).toNat < step) :
    (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗ Q dq2 bs2)) ⊢
    (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
      ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ Q dq2 bs2))) := by
  have hEx := AtomSep.ptsTo_disjoint_wand_extract_exists
    (ea1 := ea1) (ea2 := ea2) (dq1 := dq1) (bs1 := bs1)
    (len2 := step) (R2 := R2) (Q := Q)
    (by omega) (by omega) (by simpa [hlen1] using hdisj)
  refine AtomSep.Entails.trans hEx ?_
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ ?_)
  refine sepConj_sepExists_elim fun dq2 => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq2)
  refine sepConj_sepExists_elim fun bs2 => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
  sep_perm

/-- Extract chunks 1 and 2 from a nested 3-chunk `wpLoadBodyN` wand inside `wpAtEffAt`. -/
private theorem wpAtEffAt_triple_load_extract {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {step : Nat} {dq0 : AtomSep.Dfrac} {bs0 : List (BitVec 8)}
    {P R1 R2 Q : AtomSep.SepProp} [AtomSep.SepEffFrag R1] [AtomSep.SepEffFrag R2]
    {K : List (BitVec 8) → List (BitVec 8) → AtomSep.SepProp}
    (hStep : step ≤ 16) (hLen0 : bs0.length = step)
    (hCont : ∀ (dq1 dq2 : AtomSep.Dfrac) (bs1 bs2 : List (BitVec 8)),
      bs1.length = step → bs2.length = step →
      let pts := AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2
      ((P ∗ (R1 ∗ R2)) ∗ pts ∗ (pts -∗ K bs1 bs2)) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
          R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 => K bs1 bs2))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  have hleS : step ≤ 2 ^ 64 := by omega
  have hle0 : bs0.length ≤ 2 ^ 64 := by omega
  have hD01 : ∀ a : BitVec 64, (a - ea).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 step)).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := step) (l2 := step) (by omega) (by omega)
  have hD02 : ∀ a : BitVec 64, (a - ea).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (2 * step))).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := 2 * step) (l2 := step) (by omega) (by omega)
  have hD12 : ∀ a : BitVec 64, (a - (ea + BitVec.ofNat 64 step)).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (2 * step))).toNat < step :=
    disjoint_slice_off ea (o1 := step) (l1 := step) (o2 := 2 * step) (l2 := step) (by omega) (by omega)
  -- Step 1: materialize uninit on chunk 1
  have hLift1 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
            R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 => K bs1 bs2)) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 => K bs1 bs2)))
       ∨ₛ
       ((R1 ∗ AtomSep.emp) ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 step) step ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∀ₛ bs1 : List (BitVec 8), ⌜bs1.length = step⌝ -∗
               AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1 -∗
               R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 => K bs1 bs2)))) := by
    refine AtomSep.Entails.trans ?_
      (ptsTo_lift_uninit_or (Ru := AtomSep.emp) hle0 hleS (hLen0.symm ▸ hD01))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift1) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs1 hLen1 => ?_) ?_
  · refine AtomSep.Entails.trans (by sep_perm :
      ((R1 ∗ AtomSep.emp) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1 ∗ _) ⊢
      ((R1 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1)) ∗ _)) ?_
    exact ptsTo_push_back (load_uninit_to_init hLen1)
  -- Step 2: materialize uninit on chunk 2
  have hLift2 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 => K bs1 bs2))) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))))
       ∨ₛ
       ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (2 * step)) step ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
               ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
               (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
                 ∀ₛ bs2 : List (BitVec 8), ⌜bs2.length = step⌝ -∗
                   AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2 -∗ K bs1 bs2))))) := by
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle0 hleS (hLen0.symm ▸ hD02))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    refine AtomSep.Entails.trans ?_
      (ptsTo_lift_uninit_or (Ru := AtomSep.emp) (by omega) hleS (hLen1.symm ▸ hD12))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift2) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs2 hLen2 => ?_) ?_
  · refine AtomSep.Entails.trans (by sep_perm :
      ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2 ∗ _) ⊢
      ((R1 ∗ (R2 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2))) ∗ _)) ?_
    exact ptsTo_push_back (exists_pure_push_back fun dq1 bs1 _ =>
      ptsTo_push_back (load_uninit_to_init hLen2))
  -- Step 3: extract ptsTo1 and ptsTo2 from ptsTo0
  have hInner1 :
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))) ⊢
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))) := by
    refine wand_mono_r (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    exact AtomSep.ptsTo_disjoint_wand_extract_exists (by omega) hleS (hLen1.symm ▸ hD12)
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hInner1)) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_extract_step hLen0 hStep hD01)) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
      ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2)))) ⊢
    ((P ∗ R1) ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
      ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))))) ?_
  refine sepConj_sepExists_elim fun dq1 => sepConj_sepExists_elim fun bs1 =>
    sepConj_pure_sepConj_elim fun hLen1 => ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_extract_step hLen0 hStep hD02))) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((P ∗ R1) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
      R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))) ⊢
    (((P ∗ (R1 ∗ R2)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
      ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2)))) ?_
  refine sepConj_sepExists_elim fun dq2 => sepConj_sepExists_elim fun bs2 =>
    sepConj_pure_sepConj_elim fun hLen2 => ?_
  refine AtomSep.Entails.trans ?_ (hCont dq1 dq2 bs1 bs2 hLen1 hLen2)
  refine AtomSep.Entails.trans (by sep_perm :
    (((P ∗ (R1 ∗ R2)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
      AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2)) ⊢
    ((P ∗ (R1 ∗ R2)) ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2) ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2))) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  refine AtomSep.Entails.trans (by sep_perm :
    ((AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2) ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2)) ⊢
    ((((AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗ K bs1 bs2) ∗
      AtomSep.ptsTo ea dq0 bs0) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2)) ?_
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
        (AtomSep.sepImp_mp _ _)))
    (AtomSep.sepImp_mp _ _)

/-- Extract chunks 1, 2, 3 from a nested 4-chunk `wpLoadBodyN` wand inside `wpAtEffAt`. -/
private theorem wpAtEffAt_quad_load_extract {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {step : Nat} {dq0 : AtomSep.Dfrac} {bs0 : List (BitVec 8)}
    {P R1 R2 R3 Q : AtomSep.SepProp}
    [AtomSep.SepEffFrag R1] [AtomSep.SepEffFrag R2] [AtomSep.SepEffFrag R3]
    {K : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → AtomSep.SepProp}
    (hStep : step ≤ 16) (hLen0 : bs0.length = step)
    (hCont : ∀ (dq1 dq2 dq3 : AtomSep.Dfrac) (bs1 bs2 bs3 : List (BitVec 8)),
      bs1.length = step → bs2.length = step → bs3.length = step →
      let pts := AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3
      ((P ∗ (R1 ∗ R2 ∗ R3)) ∗ pts ∗ (pts -∗ K bs1 bs2 bs3)) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
          R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
            R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  have hleS : step ≤ 2 ^ 64 := by omega
  have hle0 : bs0.length ≤ 2 ^ 64 := by omega
  have hD01 : ∀ a : BitVec 64, (a - ea).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 step)).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := step) (l2 := step) (by omega) (by omega)
  have hD02 : ∀ a : BitVec 64, (a - ea).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (2 * step))).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := 2 * step) (l2 := step) (by omega) (by omega)
  have hD03 : ∀ a : BitVec 64, (a - ea).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (3 * step))).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := 3 * step) (l2 := step) (by omega) (by omega)
  have hD12 : ∀ a : BitVec 64, (a - (ea + BitVec.ofNat 64 step)).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (2 * step))).toNat < step :=
    disjoint_slice_off ea (o1 := step) (l1 := step) (o2 := 2 * step) (l2 := step) (by omega) (by omega)
  have hD13 : ∀ a : BitVec 64, (a - (ea + BitVec.ofNat 64 step)).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (3 * step))).toNat < step :=
    disjoint_slice_off ea (o1 := step) (l1 := step) (o2 := 3 * step) (l2 := step) (by omega) (by omega)
  have hD23 : ∀ a : BitVec 64, (a - (ea + BitVec.ofNat 64 (2 * step))).toNat < step →
      ¬ (a - (ea + BitVec.ofNat 64 (3 * step))).toNat < step :=
    disjoint_slice_off ea (o1 := 2 * step) (l1 := step) (o2 := 3 * step) (l2 := step) (by omega) (by omega)
  -- Step 1: materialize uninit on chunk 1
  have hLift1 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
            R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
              R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3)) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
                R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3)))
       ∨ₛ
       ((R1 ∗ AtomSep.emp) ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 step) step ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∀ₛ bs1 : List (BitVec 8), ⌜bs1.length = step⌝ -∗
               AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1 -∗
               R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
                 R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3)))) := by
    refine AtomSep.Entails.trans ?_
      (ptsTo_lift_uninit_or (Ru := AtomSep.emp) hle0 hleS (hLen0.symm ▸ hD01))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift1) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs1 hLen1 => ?_) ?_
  · refine AtomSep.Entails.trans (by sep_perm :
      ((R1 ∗ AtomSep.emp) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1 ∗ _) ⊢
      ((R1 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) .full bs1)) ∗ _)) ?_
    exact ptsTo_push_back (load_uninit_to_init hLen1)
  -- Step 2: materialize uninit on chunk 2
  have hLift2 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
                R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3))) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                  R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3))))
       ∨ₛ
       ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (2 * step)) step ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
               ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
               (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
                 ∀ₛ bs2 : List (BitVec 8), ⌜bs2.length = step⌝ -∗
                   AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2 -∗
                   R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3))))) := by
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle0 hleS (hLen0.symm ▸ hD02))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    refine AtomSep.Entails.trans ?_
      (ptsTo_lift_uninit_or (Ru := AtomSep.emp) (by omega) hleS (hLen1.symm ▸ hD12))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift2) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs2 hLen2 => ?_) ?_
  · refine AtomSep.Entails.trans (by sep_perm :
      ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2 ∗ _) ⊢
      ((R1 ∗ (R2 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) .full bs2))) ∗ _)) ?_
    exact ptsTo_push_back (exists_pure_push_back fun dq1 bs1 _ =>
      ptsTo_push_back (load_uninit_to_init hLen2))
  -- Step 3: materialize uninit on chunk 3
  have hLift3 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                  R3 ∗ wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 => K bs1 bs2 bs3)))) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                  R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                    ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
                    (AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)))))
       ∨ₛ
       ((R1 ∗ (R2 ∗ (R3 ∗ AtomSep.emp))) ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (3 * step)) step ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
               ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
               (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
                 ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                   ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
                   (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                     ∀ₛ bs3 : List (BitVec 8), ⌜bs3.length = step⌝ -∗
                       AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) .full bs3 -∗ K bs1 bs2 bs3)))))) := by
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle0 hleS (hLen0.symm ▸ hD03))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or (by omega) hleS (hLen1.symm ▸ hD13))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 =>
      AtomSep.pure_sepConj_elim_left fun hLen2 => AtomSep.pure_sepConj_intro_left hLen2 ?_
    refine AtomSep.Entails.trans ?_
      (ptsTo_lift_uninit_or (Ru := AtomSep.emp) (by omega) hleS (hLen2.symm ▸ hD23))
    refine AtomSep.sepConj_mono_right _ (wand_mono_r (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift3) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs3 hLen3 => ?_) ?_
  · refine AtomSep.Entails.trans (by sep_perm :
      ((R1 ∗ (R2 ∗ (R3 ∗ AtomSep.emp))) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) .full bs3 ∗ _) ⊢
      ((R1 ∗ (R2 ∗ (R3 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) .full bs3)))) ∗ _)) ?_
    exact ptsTo_push_back (exists_pure_push_back fun dq1 bs1 _ =>
      ptsTo_push_back (exists_pure_push_back fun dq2 bs2 _ =>
        ptsTo_push_back (load_uninit_to_init hLen3)))
  -- Step 4: pull ptsTo1, ptsTo2, ptsTo3 out of ptsTo0 (inside-out!)
  have hInner1 :
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                  ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
                  (AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)))) ⊢
      (AtomSep.ptsTo ea dq0 bs0 -∗
        R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)))) := by
    refine wand_mono_r (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    have hSub23 :
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
          R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
              R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))) ⊢
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
          R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
            (R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))) := by
      refine wand_mono_r (AtomSep.sepConj_mono_right _ ?_)
      refine AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 =>
        AtomSep.pure_sepConj_elim_left fun hLen2 => AtomSep.pure_sepConj_intro_left hLen2 ?_
      exact AtomSep.ptsTo_disjoint_wand_extract_exists (by omega) hleS (hLen2.symm ▸ hD23)
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hSub23) ?_
    refine AtomSep.Entails.trans (ptsTo_disjoint_extract_step hLen1 hStep hD12) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)))) ⊢
      (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))))) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _
      (AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 =>
        AtomSep.pure_sepConj_elim_left fun hLen2 => AtomSep.pure_sepConj_intro_left hLen2
          (AtomSep.sepConj_mono_right _
            (AtomSep.ptsTo_disjoint_wand_extract_exists (by omega) hleS (hLen1.symm ▸ hD13))))) ?_
    -- Pull `ptsTo1` out from under `R2` and `∃ dq2 bs2` cleanly!
    refine sepConj_sepExists_elim fun dq2 => sepConj_sepExists_elim fun bs2 =>
      sepConj_pure_sepConj_elim fun hLen2 => ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (R2 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗ R3 ∗
        (∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
          ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))) ⊢
      (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗ R2 ∗
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
          R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
            ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)))) ?_
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq2)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
    exact AtomSep.pure_sepConj_intro_left hLen2 (AtomSep.Entails.refl _)
  -- Outer pass: pull ptsTo1, ptsTo2, ptsTo3 out from under ptsTo0
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hInner1)) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_extract_step hLen0 hStep hD01)) ?_
  rw [← AtomSep.sepConj_assoc]
  refine sepConj_sepExists_elim fun dq1 => sepConj_sepExists_elim fun bs1 =>
    sepConj_pure_sepConj_elim fun hLen1 => ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_extract_step hLen0 hStep hD02))) ?_
  let E2 := ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
      ⌜bs2.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
      AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗ R3 ∗
        ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
          ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))
  refine AtomSep.Entails.trans (by sep_perm :
    ((P ∗ R1) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗ R2 ∗ E2) ⊢
    (((P ∗ R1 ∗ R2) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗ E2)) ?_
  refine sepConj_sepExists_elim fun dq2 => sepConj_sepExists_elim fun bs2 =>
    sepConj_pure_sepConj_elim fun hLen2 => ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_extract_step hLen0 hStep hD03))) ?_
  let E3 := ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
      ⌜bs3.length = step⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
      AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)
  refine AtomSep.Entails.trans (by sep_perm :
    (((P ∗ R1 ∗ R2) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗ R3 ∗ E3) ⊢
    (((P ∗ (R1 ∗ R2 ∗ R3)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2) ∗ E3)) ?_
  refine sepConj_sepExists_elim fun dq3 => sepConj_sepExists_elim fun bs3 =>
    sepConj_pure_sepConj_elim fun hLen3 => ?_
  refine AtomSep.Entails.trans ?_ (hCont dq1 dq2 dq3 bs1 bs2 bs3 hLen1 hLen2 hLen3)
  refine AtomSep.Entails.trans (by sep_perm :
    (((P ∗ (R1 ∗ R2 ∗ R3)) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 ∗
      AtomSep.ptsTo ea dq0 bs0 ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3)) ⊢
    ((P ∗ (R1 ∗ R2 ∗ R3)) ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3) ∗
      (AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3))) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  refine AtomSep.Entails.trans (by sep_perm :
    ((AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3) ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3)) ⊢
    (((((AtomSep.ptsTo ea dq0 bs0 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 -∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3 -∗ K bs1 bs2 bs3) ∗
      AtomSep.ptsTo ea dq0 bs0) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2) ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3)) ?_
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans
        (AtomSep.sepConj_mono_left _
          (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
            (AtomSep.sepImp_mp _ _)))
        (AtomSep.sepImp_mp _ _)))
    (AtomSep.sepImp_mp _ _)

/-- Extract `n ∈ {1, 2, 3, 4}` contiguous `D64`/`Q128` load chunks from
    `wpOps (simdStructLoadNChunksOps q eaVar n).1`, exposing `dq0..dq3`, `bs0..bs3` (with
    unused trailing chunks `[]`), combined `modeCredits lm (n * step)`, and the continuation
    in a post-load environment `pLd ++ env` whose `chunkVars` hold the decoded `v128` chunks. -/
private theorem wpAtEffAt_loadNChunks_elim {useTpidr : Bool} (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {P Q : AtomSep.SepProp}
    (q : Bool) (eaVar : VarId) (n : Nat) (env : List Val)
    (k : List Val → AtomSep.SepProp)
    (hN : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4)
    (hEa : envGet env eaVar = .int .w64 ea)
    (hCont : ∀ (dq0 dq1 dq2 dq3 : AtomSep.Dfrac) (bs0 bs1 bs2 bs3 : List (BitVec 8))
        (pLd : List Val),
      let sz := SimdMemSize.ofQ q
      let r := simdStructLoadNChunksOps q eaVar n
      bs0.length = sz.bytes →
      bs1.length = (if n ≥ 2 then sz.bytes else 0) →
      bs2.length = (if n ≥ 3 then sz.bytes else 0) →
      bs3.length = (if n ≥ 4 then sz.bytes else 0) →
      pLd.length = r.2.1 →
      (∀ (i : Nat) (hi : i < r.2.2.length),
        envGet (pLd ++ env) (r.2.2[i]'hi) =
          .v128 (AtomSep.decodeSimdSizedPure sz (bs0 ++ bs1 ++ bs2 ++ bs3) (i * sz.bytes))) →
      let pts := AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3
      ((P ∗ modeCredits lm (bs0 ++ bs1 ++ bs2 ++ bs3).length) ∗ pts ∗ (pts -∗ k (pLd ++ env))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ wpOps arm64V4Arch lm envCtx cfg ab onExit (simdStructLoadNChunksOps q eaVar n).1 env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  let sz := SimdMemSize.ofQ q
  let step : Nat := if q then 16 else 8
  let mw : MemW := if q then .w128 else .w64
  have hStepEq : sz.bytes = step := by cases q <;> rfl
  have hMwBytes : mw.bytes = step := by cases q <;> rfl
  have hChunk0 : ∀ (K0 : List Val → AtomSep.SepProp),
      (∀ (dq0 : AtomSep.Dfrac) (bs0 : List (BitVec 8)), bs0.length = sz.bytes →
        ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗ K0 (loadChunkVals q bs0 ++ env))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) →
      (P ∗ wpOps arm64V4Arch lm envCtx cfg ab onExit (simdStructLoadChunkOps q eaVar).1 env K0) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
    intro K0 hK0
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (wpOps_loadChunk_det q eaVar ea env K0 hEa)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (P ∗ (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗ _)) ⊢
        ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗ _)) ?_
    rw [AtomSep.sepOr_sepConj_right]
    refine AtomSep.sepOr_elim ?_ ?_
    · refine sepConj_sepExists_elim fun dq0 => sepConj_sepExists_elim fun bs0 =>
        sepConj_pure_sepConj_elim fun hlen0 => hK0 dq0 bs0 hlen0
    · refine AtomSep.Entails.trans (by sep_perm :
        ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          (AtomSep.ptsToUninit ea sz.bytes ∗ _)) ⊢
        (AtomSep.ptsToUninit ea sz.bytes ∗
          ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗ _))) ?_
      unfold L0Machine.wpAtEffAt; rw [arm64L0MachineOpt_wpAtEff_eq]
      refine AtomSep.Effects.WpAtEff.materialize_uninit ea sz.bytes fun bs0 hlen0 => ?_
      refine AtomSep.Entails.trans ?_ (hK0 .full bs0 hlen0)
      refine AtomSep.Entails.trans (by sep_perm :
        (AtomSep.ptsTo ea .full bs0 ∗
          ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
            ∀ₛ bs : List (BitVec 8), ⌜bs.length = sz.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
              K0 (loadChunkVals q bs ++ env))) ⊢
        ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          AtomSep.ptsTo ea .full bs0 ∗
          (∀ₛ bs : List (BitVec 8), ⌜bs.length = sz.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
            K0 (loadChunkVals q bs ++ env)))) ?_
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs0) ?_
      refine AtomSep.Entails.trans
        (AtomSep.pure_sepConj_intro_right hlen0 (AtomSep.Entails.refl _)) (AtomSep.sepImp_mp _ _)
  have hStepChunk : ∀ (eaPrev : BitVec 64) (dqPrev : AtomSep.Dfrac) (bsPrev : List (BitVec 8))
      (off curPush : Nat) (pPrev : List Val) (Pcur : AtomSep.SepProp)
      (Knext : List Val → AtomSep.SepProp),
      bsPrev.length ≤ 2 ^ 64 →
      (∀ a : BitVec 64, (a - eaPrev).toNat < bsPrev.length →
        ¬ (a - (ea + BitVec.ofNat 64 off)).toNat < sz.bytes) →
      pPrev.length = curPush →
      (∀ (dqI : AtomSep.Dfrac) (bsI : List (BitVec 8)), bsI.length = sz.bytes →
        ((Pcur ∗ arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 off) mw)) ∗
          AtomSep.ptsTo eaPrev dqPrev bsPrev ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 off) dqI bsI ∗
          (AtomSep.ptsTo eaPrev dqPrev bsPrev -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 off) dqI bsI -∗
            Knext (loadChunkVals q bsI ++ chunkAddrVals ea off ++ pPrev ++ env))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) →
      (Pcur ∗ (AtomSep.ptsTo eaPrev dqPrev bsPrev ∗
        (AtomSep.ptsTo eaPrev dqPrev bsPrev -∗
          wpOps arm64V4Arch lm envCtx cfg ab onExit
            ((simdStructChunkAddrOps eaVar curPush off).1 ++
             (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar curPush off).2.2).1)
            (pPrev ++ env) Knext))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
    intro eaPrev dqPrev bsPrev off curPush pPrev Pcur Knext hPrevLe hDisj hpLen hNext
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 off) mw
    have hEaP : envGet (pPrev ++ env) (eaVar + curPush) = .int .w64 ea := by
      rw [← hpLen, envGet_append_add, hEa]
    obtain ⟨hEaA, hWpA⟩ :=
      wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar curPush off ea (pPrev ++ env) _ hEaP
    have hInner :
        wpOps arm64V4Arch lm envCtx cfg ab onExit
          ((simdStructChunkAddrOps eaVar curPush off).1 ++
           (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar curPush off).2.2).1)
          (pPrev ++ env) Knext ⊢
        (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 off) mw) ∗
          ((∃ₛ dqI : AtomSep.Dfrac, ∃ₛ bsI : List (BitVec 8),
              ⌜bsI.length = sz.bytes⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 off) dqI bsI ∗
              (AtomSep.ptsTo (ea + BitVec.ofNat 64 off) dqI bsI -∗
                Knext (loadChunkVals q bsI ++ chunkAddrVals ea off ++ pPrev ++ env)))
           ∨ₛ
           (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 off) sz.bytes ∗
              ∀ₛ bsI : List (BitVec 8),
                ⌜bsI.length = sz.bytes⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 off) .full bsI -∗
                  Knext (loadChunkVals q bsI ++ chunkAddrVals ea off ++ pPrev ++ env)))) := by
      rw [wpOps_append_arm64, hWpA]
      simpa only [List.append_assoc] using
        wpOps_loadChunk_det q (simdStructChunkAddrOps eaVar curPush off).2.2
          (ea + BitVec.ofNat 64 off) (chunkAddrVals ea off ++ pPrev ++ env) Knext
          (by simpa only [List.append_assoc] using hEaA)
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (wand_mono_r hInner))) ?_
    exact wpAtEffAt_extract_load_chunk hPrevLe (by cases q <;> decide) hDisj hNext
  rcases hN with rfl | rfl | rfl | rfl
  · -- n = 1
    simp only [simdStructLoadNChunksOps, beq_self_eq_true, ↓reduceIte]
    refine hChunk0 k fun dq0 bs0 hlen0 => ?_
    have hCred : arm64V4Arch.emitLeak lm (.memRead ea mw) ⊢
        modeCredits lm (bs0 ++ [] ++ [] ++ []).length := by
      simp only [List.append_nil, hlen0, hStepEq, ← hMwBytes]
      exact emitLeak_memRead_to_credits lm ea mw
    have hDec := (decodeSimdSizedPure_concat q bs0 [] [] [] hlen0).1
    have hGoal := hCont dq0 .full .full .full bs0 [] [] [] (loadChunkVals q bs0)
      hlen0 rfl rfl rfl (loadChunkVals_length q eaVar bs0)
      (fun i hi => by
        simp only [simdStructLoadNChunksOps, beq_self_eq_true, ↓reduceIte, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [simdStructLoadNChunksOps, beq_self_eq_true, ↓reduceIte,
          List.getElem_cons_zero, loadChunkVals_head, hDec])
    simp only [AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hGoal
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ hCred)) hGoal
  · -- n = 2
    simp only [simdStructLoadNChunksOps, show (2 == 1) = false from rfl,
      show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [wpOps_append_arm64]
    refine hChunk0 _ fun dq0 bs0 hlen0 => ?_
    have hDisj01 : ∀ a : BitVec 64, (a - ea).toNat < bs0.length →
        ¬ (a - (ea + BitVec.ofNat 64 step)).toNat < sz.bytes := by
      simpa [hlen0, hStepEq] using disjoint_slice_off ea (o1 := 0) (l1 := step) (o2 := step)
        (l2 := step) (by omega) (by cases q <;> decide)
    refine hStepChunk ea dq0 bs0 step (simdStructLoadChunkOps q eaVar).2 (loadChunkVals q bs0)
      (P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) k
      (by rw [hlen0]; cases q <;> decide) hDisj01 (loadChunkVals_length q eaVar bs0)
      fun dq1 bs1 hlen1 => ?_
    let pLd := loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0
    have hPLen : pLd.length = (simdStructLoadNChunksOps q eaVar 2).2.1 := by
      simp [pLd, simdStructLoadNChunksOps, loadChunkVals_length_eq, chunkAddrVals_length_eq,
        simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
    have hDec := decodeSimdSizedPure_concat q bs0 bs1 [] [] hlen0
    have hGoal := hCont dq0 dq1 .full .full bs0 bs1 [] [] pLd hlen0 hlen1 rfl rfl hPLen
      (fun i hi => by
        simp only [simdStructLoadNChunksOps, show (2 == 1) = false from rfl,
          show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil] at hi
        have hiCases : i = 0 ∨ i = 1 := by omega
        rcases hiCases with rfl | rfl
        · simp only [simdStructLoadNChunksOps, show (2 == 1) = false from rfl,
            show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
          have hShift : (loadChunkVals q bs1 ++ chunkAddrVals ea step).length =
              (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
              (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2 := by
            simp [loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = (loadChunkVals q bs1 ++ chunkAddrVals ea step) ++ (loadChunkVals q bs0 ++ env) := by
            simp [pLd, List.append_assoc]
          rw [hEqE, ← hShift, show (loadChunkVals q bs1 ++ chunkAddrVals ea step).length =
            0 + (loadChunkVals q bs1 ++ chunkAddrVals ea step).length from (Nat.zero_add _).symm,
            envGet_append_add, loadChunkVals_head, hDec.1]
        · simp only [simdStructLoadNChunksOps, show (2 == 1) = false from rfl,
            show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          have hEqE : pLd ++ env = loadChunkVals q bs1 ++ (chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env) := by
            simp [pLd, List.append_assoc]
          rw [hEqE, loadChunkVals_head, hDec.2.1 hlen1])
    simp only [List.append_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hGoal
    have hCred : (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
        arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw)) ⊢
        modeCredits lm (bs0 ++ bs1).length := by
      have hLenE : (bs0 ++ bs1).length = mw.bytes + mw.bytes := by
        rw [List.length_append, hlen0, hlen1, hStepEq, hMwBytes]
      rw [hLenE]
      exact AtomSep.Entails.trans
        (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm ea mw)
          (emitLeak_memRead_to_credits lm (ea + BitVec.ofNat 64 step) mw))
        (modeCredits_add lm mw.bytes mw.bytes)
    have hPtsEq : ea + BitVec.ofNat 64 bs0.length = ea + BitVec.ofNat 64 step := by
      rw [hlen0, hStepEq]
    rw [hPtsEq] at hGoal
    have hWand2 :
        (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
          k (loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) ⊢
        ((AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) -∗
          k (pLd ++ env)) := by
      refine AtomSep.sepImp_intro ?_
      refine AtomSep.Entails.trans (by sep_perm :
        ((AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            k (loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) ∗
          (AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1)) ⊢
        (((AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
            k (pLd ++ env)) ∗ AtomSep.ptsTo ea dq0 bs0) ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1)) ?_
      exact AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
        (AtomSep.sepImp_mp _ _)
    refine AtomSep.Entails.trans ?_ hGoal
    refine AtomSep.Entails.trans (by sep_perm :
      (((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw)) ∗
        AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
          k (loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env))) ⊢
      ((P ∗ (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
          arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw))) ∗
        (AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1) ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 -∗
          k (loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)))) ?_
    exact AtomSep.sepConj_mono
      (AtomSep.sepConj_mono_right _ hCred)
      (AtomSep.sepConj_mono_right _ hWand2)
  · -- n = 3
    simp only [simdStructLoadNChunksOps, show (3 == 1) = false from rfl,
      show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [wpOps_append_arm64]
    refine hChunk0 _ fun dq0 bs0 hlen0 => ?_
    let lp0 := (simdStructLoadChunkOps q eaVar).2
    let a1 := simdStructChunkAddrOps eaVar lp0 step
    let ld1 := simdStructLoadChunkOps q a1.2.2
    let d1 := a1.2.1 + ld1.2
    let p1Push := lp0 + d1
    let a2 := simdStructChunkAddrOps eaVar p1Push (2 * step)
    let ld2 := simdStructLoadChunkOps q a2.2.2
    let d2 := a2.2.1 + ld2.2
    let env0 := loadChunkVals q bs0 ++ env
    have hEa0 : envGet env0 (eaVar + lp0) = .int .w64 ea := by
      dsimp only [env0, lp0]
      rw [← loadChunkVals_length q eaVar bs0, envGet_append_add, hEa]
    obtain ⟨hEaA1, hWpA1⟩ := wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar lp0 step ea env0 _ hEa0
    have hCollapse :
        wpOps arm64V4Arch lm envCtx cfg ab onExit (a1.1 ++ (ld1.1 ++ (a2.1 ++ ld2.1))) env0 k ⊢
        (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
          wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw) ∗
            wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
              k (loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
                 loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) := by
      rw [wpOps_append_arm64, hWpA1, wpOps_append_arm64]
      refine AtomSep.Entails.trans
        (wpOps_loadChunk_det q a1.2.2 (ea + BitVec.ofNat 64 step) (chunkAddrVals ea step ++ env0) _ hEaA1) ?_
      rw [hStepEq]
      refine AtomSep.sepConj_mono_right _ (wpLoadBodyN_mono fun bs1 _ => ?_)
      let p1 := loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0
      have hp1Len : p1.length = p1Push := by
        simp [p1, p1Push, d1, lp0, a1, ld1, loadChunkVals_length_eq, chunkAddrVals_length_eq,
          simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
      have hEa1 : envGet (p1 ++ env) (eaVar + p1Push) = .int .w64 ea := by
        rw [← hp1Len, envGet_append_add, hEa]
      obtain ⟨hEaA2, hWpA2⟩ := wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar p1Push (2 * step) ea (p1 ++ env) _ hEa1
      have hEnvEq : loadChunkVals q bs1 ++ (chunkAddrVals ea step ++ env0) = p1 ++ env := by
        simp [p1, env0, List.append_assoc]
      rw [hEnvEq, wpOps_append_arm64, hWpA2]
      refine AtomSep.Entails.trans
        (wpOps_loadChunk_det q a2.2.2 (ea + BitVec.ofNat 64 (2 * step))
          (chunkAddrVals ea (2 * step) ++ (p1 ++ env)) k hEaA2) ?_
      rw [hStepEq]
      simp only [p1, List.append_assoc]
      exact AtomSep.Entails.refl _
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 step) mw
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 (2 * step)) mw
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (wand_mono_r hCollapse))) ?_
    refine wpAtEffAt_triple_load_extract (by cases q <;> decide) (hStepEq ▸ hlen0)
      fun dq1 dq2 bs1 bs2 hlen1 hlen2 => ?_
    let pLd := loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
      loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0
    have hPLen : pLd.length = (simdStructLoadNChunksOps q eaVar 3).2.1 := by
      simp [pLd, simdStructLoadNChunksOps, loadChunkVals_length_eq, chunkAddrVals_length_eq,
        simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
      omega
    have hDec := decodeSimdSizedPure_concat q bs0 bs1 bs2 [] hlen0
    have hGoal := hCont dq0 dq1 dq2 .full bs0 bs1 bs2 [] pLd hlen0 (hStepEq.symm ▸ hlen1)
      (hStepEq.symm ▸ hlen2) rfl hPLen
      (fun i hi => by
        simp only [simdStructLoadNChunksOps, show (3 == 1) = false from rfl,
          show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hi
        have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hCases with rfl | rfl | rfl
        · simp only [simdStructLoadNChunksOps, show (3 == 1) = false from rfl,
            show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
          let pref := loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
            loadChunkVals q bs1 ++ chunkAddrVals ea step
          have hPrefEq :
              (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2 +
                ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.2).2) = 0 + pref.length := by
            simp [pref, loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = pref ++ (loadChunkVals q bs0 ++ env) := by
            simp [pLd, pref, List.append_assoc]
          rw [hPrefEq, hEqE, envGet_append_add, loadChunkVals_head, hDec.1]
        · simp only [simdStructLoadNChunksOps, show (3 == 1) = false from rfl,
            show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          let pref := loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step)
          have hPrefEq :
              (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                  ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                   (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                (2 * step)).2.1 +
               (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                  ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                   (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                (2 * step)).2.2).2 = 0 + pref.length := by
            simp [pref, loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = pref ++ (loadChunkVals q bs1 ++ (chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) := by
            simp [pLd, pref, List.append_assoc]
          rw [hPrefEq, hEqE, envGet_append_add, loadChunkVals_head, hDec.2.1 (hStepEq.symm ▸ hlen1)]
        · simp only [simdStructLoadNChunksOps, show (3 == 1) = false from rfl,
            show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          have hEqE : pLd ++ env = loadChunkVals q bs2 ++
              (chunkAddrVals ea (2 * step) ++ loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env) := by
            simp [pLd, List.append_assoc]
          rw [hEqE, loadChunkVals_head, hDec.2.2.1 (hStepEq.symm ▸ hlen1) (hStepEq.symm ▸ hlen2)])
    simp only [List.append_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hGoal
    have hCred : ((arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
        (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
         arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw)))) ⊢
        modeCredits lm (bs0 ++ bs1 ++ bs2).length := by
      have hLenE : (bs0 ++ bs1 ++ bs2).length = mw.bytes + (mw.bytes + mw.bytes) := by
        rw [List.length_append, List.length_append, hlen0, hlen1, hlen2, hStepEq, hMwBytes]; omega
      rw [hLenE]
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm ea mw)
          (AtomSep.Entails.trans
            (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm _ mw)
              (emitLeak_memRead_to_credits lm _ mw))
            (modeCredits_add lm mw.bytes mw.bytes))) ?_
      exact modeCredits_add lm mw.bytes (mw.bytes + mw.bytes)
    have hOff1 : ea + BitVec.ofNat 64 bs0.length = ea + BitVec.ofNat 64 step := by rw [hlen0, hStepEq]
    have hOff2 : ea + BitVec.ofNat 64 (bs0.length + bs1.length) = ea + BitVec.ofNat 64 (2 * step) := by
      rw [hlen0, hlen1, hStepEq, show step + step = 2 * step by omega]
    rw [hOff1, hOff2] at hGoal
    refine AtomSep.Entails.trans ?_ hGoal
    let pts3 := AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2
    refine AtomSep.Entails.trans (by sep_perm :
      (((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw))) ∗
        pts3 ∗ (pts3 -∗ k (pLd ++ env))) ⊢
      ((P ∗ (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
          (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw)))) ∗
        pts3 ∗ (pts3 -∗ k (pLd ++ env)))) ?_
    exact AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ hCred)
  · -- n = 4
    simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
      show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [wpOps_append_arm64]
    refine hChunk0 _ fun dq0 bs0 hlen0 => ?_
    let lp0 := (simdStructLoadChunkOps q eaVar).2
    let a1 := simdStructChunkAddrOps eaVar lp0 step
    let ld1 := simdStructLoadChunkOps q a1.2.2
    let d1 := a1.2.1 + ld1.2
    let p1Push := lp0 + d1
    let a2 := simdStructChunkAddrOps eaVar p1Push (2 * step)
    let ld2 := simdStructLoadChunkOps q a2.2.2
    let d2 := a2.2.1 + ld2.2
    let p2Push := p1Push + d2
    let a3 := simdStructChunkAddrOps eaVar p2Push (3 * step)
    let ld3 := simdStructLoadChunkOps q a3.2.2
    let env0 := loadChunkVals q bs0 ++ env
    have hEa0 : envGet env0 (eaVar + lp0) = .int .w64 ea := by
      dsimp only [env0, lp0]
      rw [← loadChunkVals_length q eaVar bs0, envGet_append_add, hEa]
    obtain ⟨hEaA1, hWpA1⟩ := wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar lp0 step ea env0 _ hEa0
    have hCollapse :
        wpOps arm64V4Arch lm envCtx cfg ab onExit (a1.1 ++ (ld1.1 ++ (a2.1 ++ (ld2.1 ++ (a3.1 ++ ld3.1))))) env0 k ⊢
        (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
          wpLoadBodyN (ea + BitVec.ofNat 64 step) step fun bs1 =>
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw) ∗
            wpLoadBodyN (ea + BitVec.ofNat 64 (2 * step)) step fun bs2 =>
              arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (3 * step)) mw) ∗
              wpLoadBodyN (ea + BitVec.ofNat 64 (3 * step)) step fun bs3 =>
                k (loadChunkVals q bs3 ++ chunkAddrVals ea (3 * step) ++
                   loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
                   loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) := by
      rw [wpOps_append_arm64, hWpA1, wpOps_append_arm64]
      refine AtomSep.Entails.trans
        (wpOps_loadChunk_det q a1.2.2 (ea + BitVec.ofNat 64 step) (chunkAddrVals ea step ++ env0) _ hEaA1) ?_
      rw [hStepEq]
      refine AtomSep.sepConj_mono_right _ (wpLoadBodyN_mono fun bs1 _ => ?_)
      let p1 := loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0
      have hp1Len : p1.length = p1Push := by
        simp [p1, p1Push, d1, lp0, a1, ld1, loadChunkVals_length_eq, chunkAddrVals_length_eq,
          simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
      have hEa1 : envGet (p1 ++ env) (eaVar + p1Push) = .int .w64 ea := by
        rw [← hp1Len, envGet_append_add, hEa]
      obtain ⟨hEaA2, hWpA2⟩ := wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar p1Push (2 * step) ea (p1 ++ env) _ hEa1
      have hEnvEq1 : loadChunkVals q bs1 ++ (chunkAddrVals ea step ++ env0) = p1 ++ env := by
        simp [p1, env0, List.append_assoc]
      rw [hEnvEq1, wpOps_append_arm64, hWpA2, wpOps_append_arm64]
      refine AtomSep.Entails.trans
        (wpOps_loadChunk_det q a2.2.2 (ea + BitVec.ofNat 64 (2 * step))
          (chunkAddrVals ea (2 * step) ++ (p1 ++ env)) _ hEaA2) ?_
      rw [hStepEq]
      refine AtomSep.sepConj_mono_right _ (wpLoadBodyN_mono fun bs2 _ => ?_)
      let p2 := loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++ p1
      have hp2Len : p2.length = p2Push := by
        simp [p2, p2Push, d2, hp1Len, a2, ld2, loadChunkVals_length_eq, chunkAddrVals_length_eq,
          simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
        omega
      have hEa2 : envGet (p2 ++ env) (eaVar + p2Push) = .int .w64 ea := by
        rw [← hp2Len, envGet_append_add, hEa]
      obtain ⟨hEaA3, hWpA3⟩ := wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar p2Push (3 * step) ea (p2 ++ env) _ hEa2
      have hEnvEq2 : loadChunkVals q bs2 ++ (chunkAddrVals ea (2 * step) ++ (p1 ++ env)) = p2 ++ env := by
        simp [p2, List.append_assoc]
      rw [hEnvEq2, wpOps_append_arm64, hWpA3]
      refine AtomSep.Entails.trans
        (wpOps_loadChunk_det q a3.2.2 (ea + BitVec.ofNat 64 (3 * step))
          (chunkAddrVals ea (3 * step) ++ (p2 ++ env)) k hEaA3) ?_
      rw [hStepEq]
      simp only [p2, p1, List.append_assoc]
      exact AtomSep.Entails.refl _
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 step) mw
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 (2 * step)) mw
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 (3 * step)) mw
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (wand_mono_r hCollapse))) ?_
    refine wpAtEffAt_quad_load_extract (by cases q <;> decide) (hStepEq ▸ hlen0)
      fun dq1 dq2 dq3 bs1 bs2 bs3 hlen1 hlen2 hlen3 => ?_
    let pLd := loadChunkVals q bs3 ++ chunkAddrVals ea (3 * step) ++
      loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
      loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0
    have hPLen : pLd.length = (simdStructLoadNChunksOps q eaVar 4).2.1 := by
      simp [pLd, simdStructLoadNChunksOps, loadChunkVals_length_eq, chunkAddrVals_length_eq,
        simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
      omega
    have hDec := decodeSimdSizedPure_concat q bs0 bs1 bs2 bs3 hlen0
    have hGoal := hCont dq0 dq1 dq2 dq3 bs0 bs1 bs2 bs3 pLd hlen0 (hStepEq.symm ▸ hlen1)
      (hStepEq.symm ▸ hlen2) (hStepEq.symm ▸ hlen3) hPLen
      (fun i hi => by
        simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
          show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hi
        have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hCases with rfl | rfl | rfl | rfl
        · simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
            show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
          let pref := loadChunkVals q bs3 ++ chunkAddrVals ea (3 * step) ++
            loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
            loadChunkVals q bs1 ++ chunkAddrVals ea step
          have hPrefEq :
              ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2 +
                ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.2).2) +
                ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.2).2)) = 0 + pref.length := by
            simp [pref, loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = pref ++ (loadChunkVals q bs0 ++ env) := by
            simp [pLd, pref, List.append_assoc]
          rw [hPrefEq, hEqE, envGet_append_add, loadChunkVals_head, hDec.1]
        · simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
            show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          let pref := loadChunkVals q bs3 ++ chunkAddrVals ea (3 * step) ++
            loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step)
          have hPrefEq :
              ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                  (2 * step)).2.2).2) +
                ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.2).2) = 0 + pref.length := by
            simp [pref, loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = pref ++ (loadChunkVals q bs1 ++ (chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) := by
            simp [pLd, pref, List.append_assoc]
          rw [hPrefEq, hEqE, envGet_append_add, loadChunkVals_head, hDec.2.1 (hStepEq.symm ▸ hlen1)]
        · simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
            show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          let pref := loadChunkVals q bs3 ++ chunkAddrVals ea (3 * step)
          have hPrefEq :
              (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.1 +
                 (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                    ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2) +
                    ((simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.1 +
                     (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar ((simdStructLoadChunkOps q eaVar).2 +
                        ((simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.1 +
                         (simdStructLoadChunkOps q (simdStructChunkAddrOps eaVar (simdStructLoadChunkOps q eaVar).2 step).2.2).2))
                      (2 * step)).2.2).2))
                  (3 * step)).2.2).2 = 0 + pref.length := by
            simp [pref, loadChunkVals_length_eq, chunkAddrVals_length_eq,
              simdStructLoadChunkOps_push, simdStructChunkAddrOps_push, step]
            cases q <;> decide
          have hEqE : pLd ++ env = pref ++ (loadChunkVals q bs2 ++ (chunkAddrVals ea (2 * step) ++
              loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env)) := by
            simp [pLd, pref, List.append_assoc]
          rw [hPrefEq, hEqE, envGet_append_add, loadChunkVals_head,
            hDec.2.2.1 (hStepEq.symm ▸ hlen1) (hStepEq.symm ▸ hlen2)]
        · simp only [simdStructLoadNChunksOps, show (4 == 1) = false from rfl,
            show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          have hEqE : pLd ++ env = loadChunkVals q bs3 ++ (chunkAddrVals ea (3 * step) ++
              loadChunkVals q bs2 ++ chunkAddrVals ea (2 * step) ++
              loadChunkVals q bs1 ++ chunkAddrVals ea step ++ loadChunkVals q bs0 ++ env) := by
            simp [pLd, List.append_assoc]
          rw [hEqE, loadChunkVals_head,
            hDec.2.2.2 (hStepEq.symm ▸ hlen1) (hStepEq.symm ▸ hlen2) (hStepEq.symm ▸ hlen3)])
    have hCred : (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
        (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
         arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw) ∗
         arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (3 * step)) mw))) ⊢
        modeCredits lm (bs0 ++ bs1 ++ bs2 ++ bs3).length := by
      have hLenE : (bs0 ++ bs1 ++ bs2 ++ bs3).length = mw.bytes + (mw.bytes + (mw.bytes + mw.bytes)) := by
        rw [List.length_append, List.length_append, List.length_append,
          hlen0, hlen1, hlen2, hlen3, hStepEq, hMwBytes]; omega
      rw [hLenE]
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm ea mw)
          (AtomSep.Entails.trans
            (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm _ mw)
              (AtomSep.Entails.trans
                (AtomSep.sepConj_mono (emitLeak_memRead_to_credits lm _ mw)
                  (emitLeak_memRead_to_credits lm _ mw))
                (modeCredits_add lm mw.bytes mw.bytes)))
            (modeCredits_add lm mw.bytes (mw.bytes + mw.bytes)))) ?_
      exact modeCredits_add lm mw.bytes (mw.bytes + (mw.bytes + mw.bytes))
    have hOff1 : ea + BitVec.ofNat 64 bs0.length = ea + BitVec.ofNat 64 step := by rw [hlen0, hStepEq]
    have hOff2 : ea + BitVec.ofNat 64 (bs0.length + bs1.length) = ea + BitVec.ofNat 64 (2 * step) := by
      rw [hlen0, hlen1, hStepEq, show step + step = 2 * step by omega]
    have hOff3 : ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length) =
        ea + BitVec.ofNat 64 (3 * step) := by
      rw [hlen0, hlen1, hlen2, hStepEq, show step + step + step = 3 * step by omega]
    rw [hOff1, hOff2, hOff3] at hGoal
    refine AtomSep.Entails.trans ?_ hGoal
    let pts4 := AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 step) dq1 bs1 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (2 * step)) dq2 bs2 ∗
      AtomSep.ptsTo (ea + BitVec.ofNat 64 (3 * step)) dq3 bs3
    refine AtomSep.Entails.trans (by sep_perm :
      (((P ∗ arm64V4Arch.emitLeak lm (.memRead ea mw)) ∗
          (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (3 * step)) mw))) ∗
        pts4 ∗ (pts4 -∗ k (pLd ++ env))) ⊢
      ((P ∗ (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
          (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 step) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (2 * step)) mw) ∗
           arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (3 * step)) mw)))) ∗
        pts4 ∗ (pts4 -∗ k (pLd ++ env)))) ?_
    exact AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ hCred)

/-- Append one disjoint writable store chunk `(ea + len1, step)` onto an accumulated
    `wpWritable ea len1` and `ptsTo ea .full bs1 -∗ |==> ...` continuation wand inside `wpAtEffAt`. -/
private theorem wpAtEffAt_store_append_chunk {useTpidr : Bool} (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {len1 step : Nat} {bs1 bs2 : List (BitVec 8)}
    {P Q K : AtomSep.SepProp} {mw : MemW}
    (hLen1 : bs1.length = len1) (hLen2 : bs2.length = step)
    (hBound : len1 + step ≤ 64) (hMw : mw.bytes = step)
    (hCont :
      ((P ∗ modeCredits lm (len1 + step)) ∗
        wpWritable arm64V4Arch.logic ea (len1 + step) ∗
        (AtomSep.ptsTo ea .full (bs1 ++ bs2) -∗ |==> K)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    ((P ∗ modeCredits lm len1) ∗
      wpWritable arm64V4Arch.logic ea len1 ∗
      (AtomSep.ptsTo ea .full bs1 -∗
        |==> (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 len1) step ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K))))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  haveI := sepEffFrag_emitLeak_memWrite lm (ea + BitVec.ofNat 64 len1) mw
  have hDisj : ∀ a : BitVec 64, (a - ea).toNat < len1 →
      ¬ (a - (ea + BitVec.ofNat 64 len1)).toNat < step := by
    simpa using disjoint_slice_off ea (o1 := 0) (l1 := len1) (o2 := len1) (l2 := step)
      (by omega) hBound
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (wand_mono_r (AtomSep.Entails.trans
        (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _))
        (by rw [AtomSep.bupd_trans]; exact AtomSep.Entails.refl _))))) ?_
  refine wpAtEffAt_extract_store_chunk hLen1 (by omega) (by omega) hDisj ?_
  have hCred : (modeCredits lm len1 ∗
      arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw)) ⊢
      modeCredits lm (len1 + step) := by
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (hMw ▸ emitLeak_memWrite_to_credits lm _ mw))
      (modeCredits_add lm len1 step)
  have hComb : (wpWritable arm64V4Arch.logic ea len1 ∗
      wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 len1) step) ⊢
      |==> wpWritable arm64V4Arch.logic ea (len1 + step) :=
    wpWritable_pair_to_combined ea len1 step (by omega)
  have hWandMerge :
      (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K)) ⊢
      (AtomSep.ptsTo ea .full (bs1 ++ bs2) -∗ |==> K) := by
    refine AtomSep.sepImp_intro ?_
    rw [AtomSep.ptsTo_append (by omega : bs1.length + bs2.length ≤ 2 ^ 64), hLen1]
    refine AtomSep.Entails.trans (by sep_perm :
      ((AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K)) ∗
        (AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2)) ⊢
      (((AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K)) ∗
        AtomSep.ptsTo ea .full bs1) ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    exact AtomSep.bupd_mono (AtomSep.sepImp_mp _ _)
  refine AtomSep.Entails.trans (by sep_perm :
    (((P ∗ modeCredits lm len1) ∗
        arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw)) ∗
      wpWritable arm64V4Arch.logic ea len1 ∗
      wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 len1) step ∗
      (AtomSep.ptsTo ea .full bs1 -∗
        |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K))) ⊢
    ((wpWritable arm64V4Arch.logic ea len1 ∗
        wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 len1) step) ∗
      ((P ∗ (modeCredits lm len1 ∗
          arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw))) ∗
        (AtomSep.ptsTo ea .full bs1 -∗
          |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K))))) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hComb (AtomSep.Entails.refl _)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (wpAtEffAt_bupd_elim ?_)
  refine AtomSep.Entails.trans (by sep_perm :
    (wpWritable arm64V4Arch.logic ea (len1 + step) ∗
      ((P ∗ (modeCredits lm len1 ∗
          arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw))) ∗
        (AtomSep.ptsTo ea .full bs1 -∗
          |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K)))) ⊢
    ((P ∗ (modeCredits lm len1 ∗
        arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 len1) mw))) ∗
      wpWritable arm64V4Arch.logic ea (len1 + step) ∗
      (AtomSep.ptsTo ea .full bs1 -∗
        |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 len1) .full bs2 -∗ K)))) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.sepConj_mono_right _ hCred)
      (AtomSep.sepConj_mono_right _ hWandMerge)) hCont

/-- Extract `n ∈ {1, 2, 3, 4}` contiguous `D64`/`Q128` store chunks from
    `wpOps (simdStructStoreNChunksOps q eaVar basePush vVars).1` into a single combined
    `wpWritable ea (n * step)` and `modeCredits lm (n * step)`. -/
private theorem wpAtEffAt_storeNChunks_elim {useTpidr : Bool} (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {P Q : AtomSep.SepProp}
    (q : Bool) (eaVar : VarId) (basePush : Nat) (vVars : List VarId) (vals : List (BitVec 128))
    (env : List Val) (k : List Val → AtomSep.SepProp)
    (hN : vVars.length = 1 ∨ vVars.length = 2 ∨ vVars.length = 3 ∨ vVars.length = 4)
    (hVLen : vals.length = vVars.length)
    (hEa : envGet env (eaVar + basePush) = .int .w64 ea)
    (hVals : ∀ (i : Nat) (hi : i < vVars.length),
      envGet env (vVars[i]'hi) = .v128 (vals[i]'(by omega)))
    (hCont : ∀ (pSt : List Val),
      let sz := SimdMemSize.ofQ q
      let allBs := vals.flatMap (AtomSep.encodeSimdSizedPure sz)
      let r := simdStructStoreNChunksOps q eaVar basePush vVars
      pSt.length = r.2 - basePush →
      ((P ∗ modeCredits lm allBs.length) ∗ wpWritable arm64V4Arch.logic ea allBs.length ∗
        (AtomSep.ptsTo ea .full allBs -∗ |==> k (pSt ++ env))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ wpOps arm64V4Arch lm envCtx cfg ab onExit
        (simdStructStoreNChunksOps q eaVar basePush vVars).1 env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  let sz := SimdMemSize.ofQ q
  let step : Nat := if q then 16 else 8
  let mw : MemW := if q then .w128 else .w64
  have hStepEq : sz.bytes = step := by cases q <;> rfl
  have hMwBytes : mw.bytes = step := by cases q <;> rfl
  have hEncLen : ∀ v : BitVec 128, (AtomSep.encodeSimdSizedPure sz v).length = step := by
    intro v; cases q <;> rfl
  have hWrapChunk0 : ∀ (v0 : VarId) (val0 : BitVec 128) (K0 : List Val → AtomSep.SepProp),
      envGet env v0 = .v128 val0 →
      (((P ∗ modeCredits lm step) ∗
        wpWritable arm64V4Arch.logic ea step ∗
        (AtomSep.ptsTo ea .full (AtomSep.encodeSimdSizedPure sz val0) -∗
          K0 (storeChunkVals q val0 ++ env))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) →
      (P ∗ wpOps arm64V4Arch lm envCtx cfg ab onExit
          (simdStructStoreChunkOps q (eaVar + basePush) v0).1 env K0) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
    intro v0 val0 K0 hv0 hNext
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (wpOps_storeChunk_det lm envCtx cfg ab onExit q
        (eaVar + basePush) v0 ea val0 env K0 hEa hv0)) ?_
    rw [← AtomSep.sepConj_assoc]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _
        (AtomSep.sepConj_mono_right _ (hMwBytes ▸ emitLeak_memWrite_to_credits lm ea mw))) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
    rw [hStepEq]
    exact hNext
  have hInnerStore : ∀ (off curPush : Nat) (pPrev : List Val) (vVar : VarId) (vVal : BitVec 128)
      (Knext : List Val → AtomSep.SepProp),
      pPrev.length = curPush - basePush →
      basePush ≤ curPush →
      envGet (pPrev ++ env) (eaVar + curPush) = .int .w64 ea →
      envGet (chunkAddrVals ea off ++ pPrev ++ env) (vVar + (curPush - basePush) +
        (simdStructChunkAddrOps eaVar curPush off).2.1) = .v128 vVal →
      wpOps arm64V4Arch lm envCtx cfg ab onExit
        ((simdStructChunkAddrOps eaVar curPush off).1 ++
         (simdStructStoreChunkOps q (simdStructChunkAddrOps eaVar curPush off).2.2
            (vVar + (curPush - basePush) + (simdStructChunkAddrOps eaVar curPush off).2.1)).1)
        (pPrev ++ env) Knext ⊢
      (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 off) mw) ∗
        |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 off) step ∗
          (AtomSep.ptsTo (ea + BitVec.ofNat 64 off) .full (AtomSep.encodeSimdSizedPure sz vVal) -∗
            Knext (storeChunkVals q vVal ++ chunkAddrVals ea off ++ pPrev ++ env)))) := by
    intro off curPush pPrev vVar vVal Knext _ _ hEaP hVP
    obtain ⟨hEaA, hWpA⟩ :=
      wpOps_chunkAddr_det lm envCtx cfg ab onExit eaVar curPush off ea (pPrev ++ env) _ hEaP
    rw [wpOps_append_arm64, hWpA]
    have hSt := wpOps_storeChunk_det lm envCtx cfg ab onExit q
      (simdStructChunkAddrOps eaVar curPush off).2.2
      (vVar + (curPush - basePush) + (simdStructChunkAddrOps eaVar curPush off).2.1)
      (ea + BitVec.ofNat 64 off) vVal (chunkAddrVals ea off ++ (pPrev ++ env)) Knext hEaA
      (by simpa only [List.append_assoc] using hVP)
    dsimp only at hSt
    have hStepEq' : (SimdMemSize.ofQ q).bytes = step := hStepEq
    rw [hStepEq'] at hSt
    simpa only [List.append_assoc] using hSt
  -- Case split on `vVars.length = 1 | 2 | 3 | 4`
  rcases hN with h1 | h2 | h3 | h4
  · rcases vVars with _ | ⟨v0, _ | _⟩
    · simp at h1
    · rcases vals with _ | ⟨val0, _ | _⟩
      · simp at hVLen
      · simp only [simdStructStoreNChunksOps]
        have hv0 : envGet env v0 = .v128 val0 := hVals 0 (by simp)
        refine hWrapChunk0 v0 val0 k hv0 ?_
        have hGoal := hCont (storeChunkVals q val0) (by
          simp [simdStructStoreNChunksOps, storeChunkVals_length_eq, simdStructStoreChunkOps_push])
        have hBs : ([val0].flatMap (AtomSep.encodeSimdSizedPure sz)) =
            AtomSep.encodeSimdSizedPure sz val0 := by simp
        rw [hBs, hEncLen] at hGoal
        refine AtomSep.Entails.trans ?_ hGoal
        refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (wand_mono_r (AtomSep.bupd_intro _)))
      · simp at hVLen
    · simp at h1
  · rcases vVars with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h2
    · simp at h2
    · rcases vals with _ | ⟨val0, _ | ⟨val1, _ | _⟩⟩
      · simp at hVLen
      · simp at hVLen
      · simp only [simdStructStoreNChunksOps, List.append_assoc]
        have hv0 : envGet env v0 = .v128 val0 := hVals 0 (by simp)
        have hv1 : envGet env v1 = .v128 val1 := hVals 1 (by simp)
        rw [wpOps_append_arm64]
        refine hWrapChunk0 v0 val0 _ hv0 ?_
        let sp0 := (simdStructStoreChunkOps q (eaVar + basePush) v0).2
        let p0 := storeChunkVals q val0
        have hp0Len : p0.length = sp0 := storeChunkVals_length q _ _ _
        let a1 := simdStructChunkAddrOps eaVar (basePush + sp0) step
        have hEa0 : envGet (p0 ++ env) (eaVar + (basePush + sp0)) = .int .w64 ea := by
          rw [← hp0Len, ← Nat.add_assoc, envGet_append_add, hEa]
        have hV1 : envGet (chunkAddrVals ea step ++ p0 ++ env) (v1 + sp0 + a1.2.1) = .v128 val1 := by
          rw [List.append_assoc, show v1 + sp0 + a1.2.1 = (v1 + p0.length) + (chunkAddrVals ea step).length by
            rw [chunkAddrVals_length ea eaVar (basePush + sp0) step, hp0Len],
            envGet_append_add, envGet_append_add, hv1]
        have hIn1 := hInnerStore step (basePush + sp0) p0 v1 val1 k
          (by rw [hp0Len]; omega) (by omega) hEa0 (by simpa [Nat.add_sub_cancel_left] using hV1)
        simp only [Nat.add_sub_cancel_left] at hIn1
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.Entails.trans hIn1 (AtomSep.bupd_intro _))))) ?_
        refine wpAtEffAt_store_append_chunk lm (hEncLen val0) (hEncLen val1)
          (by cases q <;> decide) hMwBytes ?_
        let pSt := storeChunkVals q val1 ++ chunkAddrVals ea step ++ p0
        have hGoal := hCont pSt (by
          simp [pSt, p0, simdStructStoreNChunksOps, storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega)
        have hBs : ([val0, val1].flatMap (AtomSep.encodeSimdSizedPure sz)) =
            AtomSep.encodeSimdSizedPure sz val0 ++ AtomSep.encodeSimdSizedPure sz val1 := by simp
        rw [hBs, List.length_append, hEncLen, hEncLen] at hGoal
        simpa only [pSt, List.append_assoc] using hGoal
      · simp at hVLen
    · simp at h2
  · rcases vVars with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · rcases vals with _ | ⟨val0, _ | ⟨val1, _ | ⟨val2, _ | _⟩⟩⟩
      · simp at hVLen
      · simp at hVLen
      · simp at hVLen
      · simp only [simdStructStoreNChunksOps, List.append_assoc]
        have hv0 : envGet env v0 = .v128 val0 := hVals 0 (by simp)
        have hv1 : envGet env v1 = .v128 val1 := hVals 1 (by simp)
        have hv2 : envGet env v2 = .v128 val2 := hVals 2 (by simp)
        rw [wpOps_append_arm64]
        refine hWrapChunk0 v0 val0 _ hv0 ?_
        let sp0 := (simdStructStoreChunkOps q (eaVar + basePush) v0).2
        let p0 := storeChunkVals q val0
        have hp0Len : p0.length = sp0 := storeChunkVals_length q _ _ _
        let a1 := simdStructChunkAddrOps eaVar (basePush + sp0) step
        let st1 := simdStructStoreChunkOps q a1.2.2 (v1 + sp0 + a1.2.1)
        let p1Push := basePush + sp0 + a1.2.1 + st1.2
        let a2 := simdStructChunkAddrOps eaVar p1Push (2 * step)
        have hEa0 : envGet (p0 ++ env) (eaVar + (basePush + sp0)) = .int .w64 ea := by
          rw [← hp0Len, ← Nat.add_assoc, envGet_append_add, hEa]
        have hV1 : envGet (chunkAddrVals ea step ++ p0 ++ env) (v1 + sp0 + a1.2.1) = .v128 val1 := by
          rw [List.append_assoc, show v1 + sp0 + a1.2.1 = (v1 + p0.length) + (chunkAddrVals ea step).length by
            rw [chunkAddrVals_length ea eaVar (basePush + sp0) step, hp0Len],
            envGet_append_add, envGet_append_add, hv1]
        have hAssoc1 : (a1.1 ++ (st1.1 ++ (a2.1 ++ (simdStructStoreChunkOps q a2.2.2
            (v2 + sp0 + a1.2.1 + st1.2 + a2.2.1)).1))) =
            (a1.1 ++ st1.1) ++ (a2.1 ++ (simdStructStoreChunkOps q a2.2.2
            (v2 + sp0 + a1.2.1 + st1.2 + a2.2.1)).1) := by simp [List.append_assoc]
        rw [hAssoc1, wpOps_append_arm64]
        have hIn1 := hInnerStore step (basePush + sp0) p0 v1 val1
          (fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit
            (a2.1 ++ (simdStructStoreChunkOps q a2.2.2 (v2 + sp0 + a1.2.1 + st1.2 + a2.2.1)).1) e k)
          (by rw [hp0Len]; omega) (by omega) hEa0 (by simpa [Nat.add_sub_cancel_left] using hV1)
        simp only [Nat.add_sub_cancel_left] at hIn1
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.Entails.trans hIn1 (AtomSep.bupd_intro _))))) ?_
        refine wpAtEffAt_store_append_chunk lm (hEncLen val0) (hEncLen val1)
          (by cases q <;> decide) hMwBytes ?_
        let p1 := storeChunkVals q val1 ++ chunkAddrVals ea step ++ p0
        have hp1Len : p1.length = sp0 + a1.2.1 + st1.2 := by
          simp [p1, p0, sp0, st1, a1, storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega
        have hEa1 : envGet (p1 ++ env) (eaVar + p1Push) = .int .w64 ea := by
          rw [show eaVar + p1Push = (eaVar + basePush) + p1.length by
            rw [hp1Len]; dsimp only [p1Push]; simp only [Nat.add_assoc],
            envGet_append_add, hEa]
        have hV2 : envGet (chunkAddrVals ea (2 * step) ++ p1 ++ env)
            (v2 + (p1Push - basePush) + a2.2.1) = .v128 val2 := by
          have hSub : p1Push - basePush = p1.length := by
            rw [hp1Len]; dsimp only [p1Push]
            rw [show basePush + sp0 + a1.2.1 + st1.2 = basePush + (sp0 + a1.2.1 + st1.2) by
              simp only [Nat.add_assoc], Nat.add_sub_cancel_left]
          rw [List.append_assoc, hSub, ← chunkAddrVals_length ea eaVar p1Push (2 * step),
            envGet_append_add, envGet_append_add, hv2]
        have hSub2 : p1Push - basePush = sp0 + a1.2.1 + st1.2 := by
          dsimp only [p1Push]
          rw [show basePush + sp0 + a1.2.1 + st1.2 = basePush + (sp0 + a1.2.1 + st1.2) by
            simp only [Nat.add_assoc], Nat.add_sub_cancel_left]
        have hIn2 := hInnerStore (2 * step) p1Push p1 v2 val2 k
          (by rw [hp1Len, hSub2])
          (by dsimp only [p1Push]; rw [show basePush + sp0 + a1.2.1 + st1.2 = basePush + (sp0 + a1.2.1 + st1.2) by
                simp only [Nat.add_assoc]]; exact Nat.le_add_right _ _)
          hEa1 hV2
        have hEa2s : ea + BitVec.ofNat 64 (2 * step) = ea + BitVec.ofNat 64 (step + step) := by
          rw [show 2 * step = step + step by omega]
        have hIn2' : wpOps arm64V4Arch lm envCtx cfg ab onExit
            (a2.1 ++ (simdStructStoreChunkOps q a2.2.2 (v2 + sp0 + a1.2.1 + st1.2 + a2.2.1)).1)
            (p1 ++ env) k ⊢
            (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (step + step)) mw) ∗
              |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (step + step)) step ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (step + step)) .full
                  (AtomSep.encodeSimdSizedPure sz val2) -∗
                  k (storeChunkVals q val2 ++ chunkAddrVals ea (2 * step) ++ p1 ++ env)))) := by
          have hA : v2 + (p1Push - basePush) + a2.2.1 = v2 + sp0 + a1.2.1 + st1.2 + a2.2.1 := by
            rw [hSub2]; simp only [Nat.add_assoc]
          dsimp only [a2] at hA ⊢
          rw [hA, hEa2s] at hIn2
          exact hIn2
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.bupd_mono (by simpa only [p1, List.append_assoc] using hIn2'))))) ?_
        refine wpAtEffAt_store_append_chunk lm (by rw [List.length_append, hEncLen, hEncLen])
          (hEncLen val2) (by cases q <;> decide) hMwBytes ?_
        let pSt := storeChunkVals q val2 ++ chunkAddrVals ea (2 * step) ++ p1
        have hGoal := hCont pSt (by
          simp [pSt, p1, p0, simdStructStoreNChunksOps,
            storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega)
        have hBs : ([val0, val1, val2].flatMap (AtomSep.encodeSimdSizedPure sz)) =
            (AtomSep.encodeSimdSizedPure sz val0 ++ AtomSep.encodeSimdSizedPure sz val1) ++
              AtomSep.encodeSimdSizedPure sz val2 := by simp [List.append_assoc]
        rw [hBs, List.length_append, List.length_append, hEncLen, hEncLen, hEncLen] at hGoal
        simpa only [pSt, p1, List.append_assoc] using hGoal
      · simp at hVLen
    · simp at h3
  · rcases vVars with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
    · simp at h4
    · simp at h4
    · simp at h4
    · simp at h4
    · rcases vals with _ | ⟨val0, _ | ⟨val1, _ | ⟨val2, _ | ⟨val3, _ | _⟩⟩⟩⟩
      · simp at hVLen
      · simp at hVLen
      · simp at hVLen
      · simp at hVLen
      · simp only [simdStructStoreNChunksOps, List.append_assoc]
        have hv0 : envGet env v0 = .v128 val0 := hVals 0 (by simp)
        have hv1 : envGet env v1 = .v128 val1 := hVals 1 (by simp)
        have hv2 : envGet env v2 = .v128 val2 := hVals 2 (by simp)
        have hv3 : envGet env v3 = .v128 val3 := hVals 3 (by simp)
        rw [wpOps_append_arm64]
        refine hWrapChunk0 v0 val0 _ hv0 ?_
        let sp0 := (simdStructStoreChunkOps q (eaVar + basePush) v0).2
        let p0 := storeChunkVals q val0
        have hp0Len : p0.length = sp0 := storeChunkVals_length q _ _ _
        let a1 := simdStructChunkAddrOps eaVar (basePush + sp0) step
        let st1 := simdStructStoreChunkOps q a1.2.2 (v1 + sp0 + a1.2.1)
        let p1Push := basePush + sp0 + a1.2.1 + st1.2
        let a2 := simdStructChunkAddrOps eaVar p1Push (2 * step)
        let st2 := simdStructStoreChunkOps q a2.2.2 (v2 + sp0 + a1.2.1 + st1.2 + a2.2.1)
        let p2Push := p1Push + a2.2.1 + st2.2
        let a3 := simdStructChunkAddrOps eaVar p2Push (3 * step)
        let st3 := simdStructStoreChunkOps q a3.2.2
          (v3 + sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 + a3.2.1)
        have hEa0 : envGet (p0 ++ env) (eaVar + (basePush + sp0)) = .int .w64 ea := by
          rw [← hp0Len, ← Nat.add_assoc, envGet_append_add, hEa]
        have hV1 : envGet (chunkAddrVals ea step ++ p0 ++ env) (v1 + sp0 + a1.2.1) = .v128 val1 := by
          rw [List.append_assoc, show v1 + sp0 + a1.2.1 = (v1 + p0.length) + (chunkAddrVals ea step).length by
            rw [chunkAddrVals_length ea eaVar (basePush + sp0) step, hp0Len],
            envGet_append_add, envGet_append_add, hv1]
        have hAssoc1 : (a1.1 ++ (st1.1 ++ (a2.1 ++ (st2.1 ++ (a3.1 ++ st3.1))))) =
            (a1.1 ++ st1.1) ++ ((a2.1 ++ st2.1) ++ (a3.1 ++ st3.1)) := by simp [List.append_assoc]
        change (_ ∗ _ ∗ (_ -∗ wpOps arm64V4Arch lm envCtx cfg ab onExit
            (a1.1 ++ (st1.1 ++ (a2.1 ++ (st2.1 ++ (a3.1 ++ st3.1))))) _ k)) ⊢ _
        rw [hAssoc1, wpOps_append_arm64]
        have hIn1 := hInnerStore step (basePush + sp0) p0 v1 val1
          (fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit
            ((a2.1 ++ st2.1) ++ (a3.1 ++ st3.1)) e k)
          (by rw [hp0Len]; omega) (by omega) hEa0 (by simpa [Nat.add_sub_cancel_left] using hV1)
        simp only [Nat.add_sub_cancel_left] at hIn1
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.Entails.trans hIn1 (AtomSep.bupd_intro _))))) ?_
        refine wpAtEffAt_store_append_chunk lm (hEncLen val0) (hEncLen val1)
          (by cases q <;> decide) hMwBytes ?_
        let p1 := storeChunkVals q val1 ++ chunkAddrVals ea step ++ p0
        have hp1Len : p1.length = sp0 + a1.2.1 + st1.2 := by
          simp [p1, p0, sp0, st1, a1, storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega
        have hEa1 : envGet (p1 ++ env) (eaVar + p1Push) = .int .w64 ea := by
          rw [show eaVar + p1Push = (eaVar + basePush) + p1.length by
            rw [hp1Len]; dsimp only [p1Push]; simp only [Nat.add_assoc],
            envGet_append_add, hEa]
        have hSub2 : p1Push - basePush = sp0 + a1.2.1 + st1.2 := by
          dsimp only [p1Push]
          rw [show basePush + sp0 + a1.2.1 + st1.2 = basePush + (sp0 + a1.2.1 + st1.2) by
            simp only [Nat.add_assoc], Nat.add_sub_cancel_left]
        have hV2 : envGet (chunkAddrVals ea (2 * step) ++ p1 ++ env)
            (v2 + (p1Push - basePush) + a2.2.1) = .v128 val2 := by
          rw [List.append_assoc, hSub2, ← hp1Len, ← chunkAddrVals_length ea eaVar p1Push (2 * step),
            envGet_append_add, envGet_append_add, hv2]
        have hIn2 := hInnerStore (2 * step) p1Push p1 v2 val2
          (fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit (a3.1 ++ st3.1) e k)
          (by rw [hp1Len, hSub2])
          (by dsimp only [p1Push]; rw [show basePush + sp0 + a1.2.1 + st1.2 = basePush + (sp0 + a1.2.1 + st1.2) by
                simp only [Nat.add_assoc]]; exact Nat.le_add_right _ _)
          hEa1 hV2
        have hEa2s : ea + BitVec.ofNat 64 (2 * step) = ea + BitVec.ofNat 64 (step + step) := by
          rw [show 2 * step = step + step by omega]
        have hIn2' : wpOps arm64V4Arch lm envCtx cfg ab onExit
            ((a2.1 ++ st2.1) ++ (a3.1 ++ st3.1)) (p1 ++ env) k ⊢
            (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (step + step)) mw) ∗
              |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (step + step)) step ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (step + step)) .full
                  (AtomSep.encodeSimdSizedPure sz val2) -∗
                  wpOps arm64V4Arch lm envCtx cfg ab onExit (a3.1 ++ st3.1)
                    (storeChunkVals q val2 ++ chunkAddrVals ea (2 * step) ++ p1 ++ env) k))) := by
          rw [wpOps_append_arm64]
          have hA : v2 + (p1Push - basePush) + a2.2.1 = v2 + sp0 + a1.2.1 + st1.2 + a2.2.1 := by
            rw [hSub2]; simp only [Nat.add_assoc]
          dsimp only [st2, a2] at hA ⊢
          rw [hA, hEa2s] at hIn2
          exact hIn2
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.bupd_mono (by simpa only [p1, List.append_assoc] using hIn2'))))) ?_
        refine wpAtEffAt_store_append_chunk lm (by rw [List.length_append, hEncLen, hEncLen])
          (hEncLen val2) (by cases q <;> decide) hMwBytes ?_
        let p2 := storeChunkVals q val2 ++ chunkAddrVals ea (2 * step) ++ p1
        have hp2Len : p2.length = sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 := by
          simp [p2, p1, p0, sp0, st2, st1, a2, a1, storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega
        have hSub3 : p2Push - basePush = sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 := by
          dsimp only [p2Push, p1Push]
          rw [show basePush + sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 =
                basePush + (sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2) by
            simp only [Nat.add_assoc], Nat.add_sub_cancel_left]
        have hEa2 : envGet (p2 ++ env) (eaVar + p2Push) = .int .w64 ea := by
          rw [show eaVar + p2Push = (eaVar + basePush) + p2.length by
            rw [hp2Len]; dsimp only [p2Push, p1Push]; simp only [Nat.add_assoc],
            envGet_append_add, hEa]
        have hV3 : envGet (chunkAddrVals ea (3 * step) ++ p2 ++ env)
            (v3 + (p2Push - basePush) + a3.2.1) = .v128 val3 := by
          rw [List.append_assoc, hSub3, ← hp2Len, ← chunkAddrVals_length ea eaVar p2Push (3 * step),
            envGet_append_add, envGet_append_add, hv3]
        have hIn3 := hInnerStore (3 * step) p2Push p2 v3 val3 k
          (by rw [hp2Len, hSub3])
          (by dsimp only [p2Push, p1Push]
              rw [show basePush + sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 =
                    basePush + (sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2) by
                simp only [Nat.add_assoc]]
              exact Nat.le_add_right _ _)
          hEa2 hV3
        have hEa3s : ea + BitVec.ofNat 64 (3 * step) = ea + BitVec.ofNat 64 (step + step + step) := by
          rw [show 3 * step = step + step + step by omega]
        have hIn3' : wpOps arm64V4Arch lm envCtx cfg ab onExit (a3.1 ++ st3.1) (p2 ++ env) k ⊢
            (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (step + step + step)) mw) ∗
              |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (step + step + step)) step ∗
                (AtomSep.ptsTo (ea + BitVec.ofNat 64 (step + step + step)) .full
                  (AtomSep.encodeSimdSizedPure sz val3) -∗
                  k (storeChunkVals q val3 ++ chunkAddrVals ea (3 * step) ++ p2 ++ env)))) := by
          have hA : v3 + (p2Push - basePush) + a3.2.1 =
              v3 + sp0 + a1.2.1 + st1.2 + a2.2.1 + st2.2 + a3.2.1 := by
            rw [hSub3]; simp only [Nat.add_assoc]
          dsimp only [st3, a3] at hA ⊢
          rw [hA, hEa3s] at hIn3
          exact hIn3
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (wand_mono_r (AtomSep.bupd_mono (by simpa only [p2, p1, List.append_assoc] using hIn3'))))) ?_
        refine wpAtEffAt_store_append_chunk lm
          (by rw [List.length_append, List.length_append, hEncLen, hEncLen, hEncLen])
          (hEncLen val3) (by cases q <;> decide) hMwBytes ?_
        let pSt := storeChunkVals q val3 ++ chunkAddrVals ea (3 * step) ++ p2
        have hGoal := hCont pSt (by
          simp [pSt, p2, p1, p0, 
            simdStructStoreNChunksOps, storeChunkVals_length_eq, chunkAddrVals_length_eq,
            simdStructStoreChunkOps_push, simdStructChunkAddrOps_push, step]
          omega)
        have hBs : ([val0, val1, val2, val3].flatMap (AtomSep.encodeSimdSizedPure sz)) =
            ((AtomSep.encodeSimdSizedPure sz val0 ++ AtomSep.encodeSimdSizedPure sz val1) ++
              AtomSep.encodeSimdSizedPure sz val2) ++ AtomSep.encodeSimdSizedPure sz val3 := by
          simp [List.append_assoc]
        rw [hBs, List.length_append, List.length_append, List.length_append,
          hEncLen, hEncLen, hEncLen, hEncLen] at hGoal
        simpa only [pSt, p2, p1, List.append_assoc] using hGoal
      · simp at hVLen
    · simp at h4

private theorem arm64ApplyRegs_ofState_self (s : _root_.Arm64.State) :
    arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s = s :=
  AtomSep.MachineRegs.applyToState_ofState s

private theorem arm64_insnSim_start {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc nextPc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hBody :
      LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp →
      s.tpidrEl0 = arm64V4Arch.tlsBase cfg →
      (((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env'))) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  have hUnpack : (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ⊢
      (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
          s.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
        AtomSep.pers ctx) := by
    unfold l1Ctx L1StepRel
    have hEqM : @LocMap.EnvMatches _ _ (arm64L0MachineOpt useTpidr).locDecEq
        (arm64L0MachineOpt useTpidr).readLoc st.locMap env s =
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s := by
      change @LocMap.EnvMatches _ _ arm64LocDecEq Arm64Loc.readLoc st.locMap env s = _
      congr 1
    rw [hEqM]
    change ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
            s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
            s.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ⊢ _
    sep_perm
  refine AtomSep.Entails.trans (by sep_perm :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    ((l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k)) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hUnpack (AtomSep.Entails.refl _)) ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
  have hComm : ∀ (A B C : AtomSep.SepProp), ((A ∗ B) ∗ C) ⊢ ((A ∗ C) ∗ B) := fun _ _ _ => by sep_perm
  refine AtomSep.Entails.trans (hComm _ _ _) ?_
  exact AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) (hBody hMatch hSpEq hTlsEq)

private theorem arm64_stepRel_pack {useTpidr : Bool} (lm : LeakModel) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st' : Arm64StepState)
    (s2 : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth))
    (k : List Val → AtomSep.SepProp) :
    let fs1 : FrameState Arm64Loc := { fs with spOffset := st'.spOffset }
    (arm64StateOwnOpt useTpidr s2 ∗
      (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      ∃ₛ env' : List Val,
        ⌜LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s2 ∧
          s2.sp = fs1.currentSp ∧
          s2.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st'.savedMap s2 ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st'.retState s2 ∗
        k env') ⊢
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
          st'.locMap st'.savedMap st'.retState env' tr'' s' ∗
        k env') := by
  intro fs1
  refine AtomSep.Entails.trans (by sep_perm :
    _ ⊢ (arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') ∗
        ∃ₛ env' : List Val,
          ⌜LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s2 ∧
            s2.sp = fs1.currentSp ∧
            s2.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st'.savedMap s2 ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st'.retState s2 ∗
          k env') ?_
  refine sepConj_sepExists_elim fun env' => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s2)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
  unfold L1StepRel
  have hEqM : @LocMap.EnvMatches _ _ (arm64L0MachineOpt useTpidr).locDecEq
      (arm64L0MachineOpt useTpidr).readLoc st'.locMap env' s2 =
      LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s2 := by
    change @LocMap.EnvMatches _ _ arm64LocDecEq Arm64Loc.readLoc st'.locMap env' s2 = _
    congr 1
  rw [hEqM]
  change _ ⊢ ((⌜LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s2 ∧
      s2.sp = fs1.currentSp ∧
      s2.tpidrEl0 = arm64V4Arch.tlsBase cfg⌝ ∗
    arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st'.savedMap s2 ∗
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st'.retState s2) ∗ k env')
  sep_perm

private theorem post_step_elim_pts {S L Pts PM RA Wp Out : AtomSep.SepProp}
    (hPost : (PM ∗ RA ∗ Wp) ⊢ Out) :
    ((S ∗ L ∗ Pts) ∗ (PM ∗ RA ∗ (Pts -∗ Wp))) ⊢ (S ∗ L ∗ Out) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((S ∗ L ∗ Pts) ∗ (PM ∗ RA ∗ (Pts -∗ Wp))) ⊢
    (S ∗ L ∗ (PM ∗ RA ∗ ((Pts -∗ Wp) ∗ Pts)))) ?_
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)))
      hPost))

private theorem post_step_elim_pts2 {S L Pts M D PM RA Wp Out : AtomSep.SepProp}
    (hPost : (PM ∗ RA ∗ Wp) ⊢ Out) :
    ((S ∗ L ∗ Pts) ∗ (M ∗ D ∗ PM ∗ RA ∗ (Pts -∗ Wp))) ⊢ (S ∗ L ∗ Out) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((S ∗ L ∗ Pts) ∗ (M ∗ D ∗ PM ∗ RA ∗ (Pts -∗ Wp))) ⊢
    ((S ∗ L ∗ (PM ∗ RA ∗ ((Pts -∗ Wp) ∗ Pts))) ∗ (M ∗ D))) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)))
      hPost))

private theorem post_step_elim_pts2_bupd {S L Pts M D PM RA Wp Out : AtomSep.SepProp}
    (hPost : (PM ∗ RA ∗ Wp) ⊢ Out) :
    ((S ∗ L ∗ Pts) ∗ (M ∗ D ∗ PM ∗ RA ∗ (Pts -∗ |==> Wp))) ⊢ |==> (S ∗ L ∗ Out) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((S ∗ L ∗ Pts) ∗ (M ∗ D ∗ PM ∗ RA ∗ (Pts -∗ |==> Wp))) ⊢
    (((S ∗ L ∗ PM ∗ RA) ∗ ((Pts -∗ |==> Wp) ∗ Pts)) ∗ (M ∗ D))) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
  refine AtomSep.Entails.trans (by sep_perm : ((S ∗ L ∗ PM ∗ RA) ∗ Wp) ⊢ (S ∗ L ∗ (PM ∗ RA ∗ Wp))) ?_
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hPost)

private theorem readReg64_ofState (s : _root_.Arm64.State) (r : Reg) :
    (AtomSep.MachineRegs.ofState s).readReg64 r = s.readReg64 r :=
  AtomSep.MachineRegs.readReg64_ofState s r

private theorem readVReg128_ofState (s : _root_.Arm64.State) (v : VReg) :
    (AtomSep.MachineRegs.ofState s).readVReg128 v = s.readVReg128 v :=
  AtomSep.MachineRegs.readVReg128_ofState s v

private theorem truncate_getSimdLane (v : BitVec 128) (w : W) (idx : Nat) :
    (getSimdLane v w.bits idx).truncate w.bits = (v >>> (idx * w.bits)).truncate w.bits := by
  cases w
  · have hM : ∀ (j : Nat) (hj : j < 8), (255#8 : BitVec 8)[j] = true := by decide
    ext i hi; simp [getSimdLane, W.bits, hM i hi]
  · have hM : ∀ (j : Nat) (hj : j < 16), (65535#16 : BitVec 16)[j] = true := by decide
    ext i hi; simp [getSimdLane, W.bits, hM i hi]
  · have hM : ∀ (j : Nat) (hj : j < 32), (4294967295#32 : BitVec 32)[j] = true := by decide
    ext i hi; simp [getSimdLane, W.bits, hM i hi]
  · have hM : ∀ (j : Nat) (hj : j < 64), (18446744073709551615#64 : BitVec 64)[j] = true := by decide
    ext i hi; simp [getSimdLane, W.bits, hM i hi]

private theorem trunc_zext_trunc (v : BitVec 128) (k : Nat) (hk : k ≤ 64) :
    ((v.truncate k).zeroExtend 64).truncate k = (v.truncate 64).truncate k := by
  ext i hi; simp [hi, show i < 64 by omega]

-- ============================================================================
-- Section 6: Soundness Proofs for All AdvSIMD Structure Instructions
-- ============================================================================

public section

/-- Zero-hook dual-mode `L0 → L1` soundness for `LD1R {Vt.T}, [Rn]` (`checkSimdLd1rInsn`). -/
theorem checkSimdLd1rInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (q : Bool) (size : BitVec 2) (rn : Reg)
    (postIdx : Bool) (rm vt : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSimdLd1rInsn cc q size rn postIdx rm vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLd1r q size rn postIdx rm vt) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkSimdLd1rInsn] at hChk
  cases rn with
  | sp | xzr => simp at hChk
  | gpr rnIdx =>
    dsimp only at hChk
    split at hChk
    · rename_i hRn
      cases hLk : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) with
      | none => simp [hLk] at hChk
      | some eaVar =>
        simp only [hLk] at hChk
        match ops with
        | [] | [_] => simp at hChk
        | op0 :: op1 :: rest =>
          dsimp only at hChk
          split at hChk
          · rename_i hOpsEq
            rw [arm64OpsEq_iff] at hOpsEq
            have ⟨h0, h1⟩ : op0 = Op.load (simdStructMemW (simdSizeToW size)) eaVar ∧
                op1 = Op.isaRaw (SimdRawKey.simdReplicate q size).toRawId [0] := by
              simpa using hOpsEq
            subst h0; subst h1
            cases hVw : simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
            | none => simp [hVw] at hChk
            | some lm1 =>
              simp only [hVw] at hChk
              refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
              let ea := s.readReg64 (.gpr rnIdx)
              have hEa : envGet env eaVar = .int .w64 ea := by
                have h := (hMatch _ _ hLk).symm
                have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
              change (_ ∗ wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                (.load (simdStructMemW (simdSizeToW size)) eaVar) env _) ⊢ _
              refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab
                (simdStructMemW (simdSizeToW size)) eaVar ea env _ hEa ?_
              refine sepConj_sepExists_elim fun dq => sepConj_sepExists_elim fun bs =>
                sepConj_pure_sepConj_elim fun hBsLen => ?_
              have hBsLenM : bs.length = (MemWidth.ofBits size).bytes := by
                rw [hBsLen, simdStructMemW_bytes, simdSizeToW_bytes]
              obtain ⟨vSc, hDecSc, hExtSc⟩ := decodeLE_simdStructMemW (simdSizeToW size) bs
              rw [hDecSc]
              let vRep : BitVec 128 := simdReplicateVal q size (vSc.zeroExtend 128)
              have hRepElim :
                  (AtomSep.ptsTo ea dq bs -∗
                    wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                      (.isaRaw (SimdRawKey.simdReplicate q size).toRawId [0])
                      (.int (simdSizeToW size) vSc :: env)
                      (fun e => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest e k)) ⊢
                  (AtomSep.ptsTo ea dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest
                      (.v128 vRep :: .int (simdSizeToW size) vSc :: env) k) := by
                refine wand_mono_r ?_
                exact wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg fs.ab onExit
                  (SimdRawKey.simdReplicate q size).toRawId .pureDet .v128 [0]
                  (.int (simdSizeToW size) vSc :: env) (.v128 vRep) _
                  (arm64RawTable_simdReplicate q size)
                  (by simpa [envGetList] using arm64RawRel_simdReplicate cfg q size vSc)
              let inc := if rm == 31#5 then BitVec.ofNat 64 (MemWidth.ofBits size).bytes
                else s.readReg64 (Reg.fromZRBits rm)
              let rb1 := (AtomSep.MachineRegs.ofState s).writeVReg128 vt vRep
              let rb2 := if postIdx then rb1.writeReg64 (.gpr rnIdx) (ea + inc) else rb1
              have hRepEq : vRep = mapSimdLanes q ((MemWidth.ofBits size).bytes * 8) 0#128
                  (fun _ => (AtomSep.decodeMemSizedPure (MemWidth.ofBits size) false bs 0).zeroExtend 128) := by
                dsimp only [vRep, simdReplicateVal]
                have hMw : wToMemWidth (simdSizeToW size) = MemWidth.ofBits size := by
                  have hc : ∀ s0 : BitVec 2, s0 = 0#2 ∨ s0 = 1#2 ∨ s0 = 2#2 ∨ s0 = 3#2 := by decide
                  rcases hc size with rfl | rfl | rfl | rfl <;> rfl
                simp only [hExtSc, hMw]
              have hStep := arm64_step_mem_read_quad_wp_opt useTpidr lm (onExit := onExit)
                (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                (insn := .simdLd1r q size (.gpr rnIdx) postIdx rm vt)
                (s := s) (rb' := rb2) (dq0 := dq) (dq1 := .full) (dq2 := .full) (dq3 := .full)
                (bs0 := bs) (bs1 := []) (bs2 := []) (bs3 := []) (tr := tr)
                rfl
                (by simp [AtomSep.evalMemReadAddr?, hBsLenM, ea])
                (by unfold AtomSep.evalMemReadFinish?; dsimp only
                    rw [List.append_nil, List.append_nil, List.append_nil, readReg64_ofState,
                      readReg64_ofState, ← hRepEq])
                rfl
                (fun s0 _ _ hrb0 hcan0 => by
                  have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                    have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                    simpa [ea] using this
                  simp only [List.append_nil] at hcan0 ⊢
                  rw [hBsLenM] at hcan0 ⊢
                  simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hEa0, hcan0])
              simp only [List.append_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hStep
              have hCred : arm64V4Arch.emitLeak lm (.memRead ea (simdStructMemW (simdSizeToW size))) ⊢
                  modeCredits lm bs.length := by
                rw [hBsLen]; exact emitLeak_memRead_to_credits lm ea _
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hRepElim)) ?_
              refine AtomSep.Entails.trans (by sep_perm)
                (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
              refine wpAtEffAt_frame_mono ?_
              let pPre : List Val := [.v128 vRep, .int (simdSizeToW size) vSc]
              have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (st.locMap.shift 2)
                  (pPre ++ env) (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) := by
                rw [arm64ApplyRegs_ofState_self]
                exact LocMap.envMatches_shift (vs := pPre) hMatch
              obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
                simdStructVRegWrite_regs (useTpidr := useTpidr) (fs := fs0) hVw hMatchSh rfl
              rw [arm64ApplyRegs_ofState_self] at hSp1 hTls1 hPm1 hRet1
              have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                fs0 onExit st st' rnIdx hRn eaVar postIdx rm (simdStructWBytes (simdSizeToW size))
                2 lm1 rest env pPre s rb1 k rfl hMatch hLk hM1 hSp1 hTls1 hPm1 hRet1 rfl hSpEq hTlsEq hChk
              have hPostEq : (if postIdx then rb1.writeReg64 (.gpr rnIdx)
                  (ea + (if rm == 31#5 then BitVec.ofNat 64 (simdStructWBytes (simdSizeToW size))
                    else s.readReg64 (Reg.fromZRBits rm))) else rb1) = rb2 := by
                dsimp only [rb2, inc]; rw [simdSizeToW_bytes]
              dsimp only at hPostSim
              rw [hPostEq] at hPostSim
              exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
          · simp at hChk
    · simp at hChk

/-- Zero-hook dual-mode `L0 → L1` soundness for `LD1`/`ST1` single-structure lane load/store
    (`checkSimdLdSt1SingleInsn`). -/
theorem checkSimdLdSt1SingleInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (isLoad q postIdx : Bool) (rm : BitVec 5)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkSimdLdSt1SingleInsn] at hChk
  cases rn with
  | sp | xzr => simp at hChk
  | gpr rnIdx =>
    cases hP : simdLdSt1SingleParams? q opcode sBit size with
    | none => simp [hP] at hChk
    | some pr =>
      rcases pr with ⟨w, idx⟩
      obtain ⟨hValid, hWidth, hIdx, hBytes, hBits⟩ := simdLdSt1SingleParams?_sound hP
      simp only [hP] at hChk
      split at hChk
      · rename_i hRn
        cases hLkRn : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) with
        | none => simp [hLkRn] at hChk
        | some eaVar =>
          cases hLkVt : st.locMap.lookup (Arm64Loc.ofVReg vt) with
          | none => simp [hLkRn, hLkVt] at hChk
          | some vtVar =>
            simp only [hLkRn, hLkVt] at hChk
            cases isLoad with
            | true =>
              simp only [↓reduceIte] at hChk
              match ops with
              | [] | [_] => simp at hChk
              | op0 :: op1 :: rest =>
                dsimp only at hChk
                split at hChk
                · rename_i hOpsEq
                  rw [arm64OpsEq_iff] at hOpsEq
                  have ⟨h0, h1⟩ : op0 = Op.load (simdStructMemW w) eaVar ∧
                      op1 = Op.isaRaw (SimdRawKey.simdLaneInsert w idx).toRawId [vtVar + 1, 0] := by
                    simpa using hOpsEq
                  subst h0; subst h1
                  cases hVw : simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
                  | none => simp [hVw] at hChk
                  | some lm1 =>
                    simp only [hVw] at hChk
                    refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                      envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                    let ea := s.readReg64 (.gpr rnIdx)
                    let oldVt := s.readVReg128 vt
                    have hEa : envGet env eaVar = .int .w64 ea := by
                      have h := (hMatch _ _ hLkRn).symm
                      have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                      have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                      exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                    have hVt : envGet env vtVar = .v128 oldVt := by
                      exact (hMatch _ _ hLkVt).symm.trans (by
                        simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, oldVt])
                    change (_ ∗ wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                      (.load (simdStructMemW w) eaVar) env _) ⊢ _
                    refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab
                      (simdStructMemW w) eaVar ea env _ hEa ?_
                    refine sepConj_sepExists_elim fun dq => sepConj_sepExists_elim fun bs =>
                      sepConj_pure_sepConj_elim fun hBsLen => ?_
                    have hBsLenM : bs.length = (AtomSep.simdLdSt1SingleWidth opcode size).bytes := by
                      rw [hBsLen, simdStructMemW_bytes, hBytes]
                    obtain ⟨vSc, hDecSc, hExtSc⟩ := decodeLE_simdStructMemW w bs
                    rw [hDecSc]
                    let newVt : BitVec 128 := setSimdLane oldVt w.bits idx.toNat (vSc.zeroExtend 128)
                    have hInsElim :
                        (AtomSep.ptsTo ea dq bs -∗
                          wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                            (.isaRaw (SimdRawKey.simdLaneInsert w idx).toRawId [vtVar + 1, 0])
                            (.int w vSc :: env)
                            (fun e => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest e k)) ⊢
                        (AtomSep.ptsTo ea dq bs -∗
                          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest
                            (.v128 newVt :: .int w vSc :: env) k) := by
                      refine wand_mono_r ?_
                      exact wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg fs.ab onExit
                        (SimdRawKey.simdLaneInsert w idx).toRawId .pureDet .v128 [vtVar + 1, 0]
                        (.int w vSc :: env) (.v128 newVt) _
                        (arm64RawTable_simdLaneInsert w idx)
                        (by
                          have hVtS : envGet (.int w vSc :: env) (vtVar + 1) = .v128 oldVt := hVt
                          simp only [envGetList, List.map, hVtS, envGet]
                          exact arm64RawRel_simdLaneInsert cfg w idx oldVt vSc)
                    let msz := AtomSep.simdLdSt1SingleWidth opcode size
                    let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes
                      else s.readReg64 (Reg.fromZRBits rm)
                    let rb1 := (AtomSep.MachineRegs.ofState s).writeVReg128 vt newVt
                    let rb2 := if postIdx then rb1.writeReg64 (.gpr rnIdx) (ea + inc) else rb1
                    have hNewVtEq : newVt = setSimdLane oldVt (msz.bytes * 8)
                        (simdLdSt1SingleLaneIdx q opcode sBit size)
                        ((AtomSep.decodeMemSizedPure msz false bs 0).zeroExtend 128) := by
                      dsimp only [newVt, msz]; rw [hExtSc, ← hWidth, hIdx, hBits]
                    have hStep := arm64_step_mem_read_quad_wp_opt useTpidr lm (onExit := onExit)
                      (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                      (insn := .simdLdSt1Single true q postIdx rm opcode sBit size (.gpr rnIdx) vt)
                      (s := s) (rb' := rb2) (dq0 := dq) (dq1 := .full) (dq2 := .full) (dq3 := .full)
                      (bs0 := bs) (bs1 := []) (bs2 := []) (bs3 := []) (tr := tr)
                      rfl
                      (by simp [AtomSep.evalMemReadAddr?, hValid, hBsLenM, ea])
                      (by unfold AtomSep.evalMemReadFinish?; dsimp only
                          rw [List.append_nil, List.append_nil, List.append_nil,
                            readReg64_ofState, readReg64_ofState, readVReg128_ofState,
                            hValid, ← hNewVtEq]; rfl)
                      rfl
                      (fun s0 _ _ hrb0 hcan0 => by
                        have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                          have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                          simpa [ea] using this
                        have hSimdW : _root_.Arm64.simdSingleWidth opcode size = msz := rfl
                        simp only [List.append_nil] at hcan0 ⊢
                        rw [hBsLenM] at hcan0 ⊢
                        simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hValid,
                          hSimdW, hEa0, msz, hcan0])
                    simp only [List.append_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hStep
                    have hCred : arm64V4Arch.emitLeak lm (.memRead ea (simdStructMemW w)) ⊢
                        modeCredits lm bs.length := by
                      rw [hBsLen]; exact emitLeak_memRead_to_credits lm ea _
                    refine AtomSep.Entails.trans
                      (AtomSep.sepConj_mono
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hInsElim)) ?_
                    refine AtomSep.Entails.trans (by sep_perm)
                      (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                    refine wpAtEffAt_frame_mono ?_
                    let pPre : List Val := [.v128 newVt, .int w vSc]
                    have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (st.locMap.shift 2)
                        (pPre ++ env) (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) := by
                      rw [arm64ApplyRegs_ofState_self]
                      exact LocMap.envMatches_shift (vs := pPre) hMatch
                    obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
                      simdStructVRegWrite_regs (useTpidr := useTpidr) (fs := fs0) hVw hMatchSh rfl
                    rw [arm64ApplyRegs_ofState_self] at hSp1 hTls1 hPm1 hRet1
                    have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                      fs0 onExit st st' rnIdx hRn eaVar postIdx rm (simdStructWBytes w)
                      2 lm1 rest env pPre s rb1 k rfl hMatch hLkRn hM1 hSp1 hTls1 hPm1 hRet1
                      rfl hSpEq hTlsEq hChk
                    have hPostEq : (if postIdx then rb1.writeReg64 (.gpr rnIdx)
                        (ea + (if rm == 31#5 then BitVec.ofNat 64 (simdStructWBytes w)
                          else s.readReg64 (Reg.fromZRBits rm))) else rb1) = rb2 := by
                      dsimp only [rb2, inc, msz]; rw [hBytes]
                    dsimp only at hPostSim
                    rw [hPostEq] at hPostSim
                    exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                      (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
                · simp at hChk
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hChk
              match ops with
              | [] | [_] => simp at hChk
              | op0 :: op1 :: rest =>
                dsimp only at hChk
                split at hChk
                · rename_i hOpsEq
                  rw [arm64OpsEq_iff] at hOpsEq
                  have ⟨h0, h1⟩ : op0 = Op.isaRaw (SimdRawKey.simdLaneExtract w idx).toRawId [vtVar] ∧
                      op1 = Op.store (simdStructMemW w) (eaVar + 1) 0 := by
                    simpa using hOpsEq
                  subst h0; subst h1
                  refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                    envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                  let ea := s.readReg64 (.gpr rnIdx)
                  let vtVal := s.readVReg128 vt
                  have hEa : envGet env eaVar = .int .w64 ea := by
                    have h := (hMatch _ _ hLkRn).symm
                    have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                    have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                    exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                  have hVt : envGet env vtVar = .v128 vtVal := by
                    exact (hMatch _ _ hLkVt).symm.trans (by
                      simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, vtVal])
                  let laneSc : BitVec w.bits := (getSimdLane vtVal w.bits idx.toNat).truncate w.bits
                  let env1 : List Val := .int w laneSc :: env
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono_right _
                      (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg fs.ab onExit
                        (SimdRawKey.simdLaneExtract w idx).toRawId .pureDet (.int w) [vtVar]
                        env (.int w laneSc) _ (arm64RawTable_simdLaneExtract w idx)
                        (by
                          simp only [envGetList, List.map, hVt]
                          exact arm64RawRel_simdLaneExtract cfg w idx vtVal))) ?_
                  change (_ ∗ wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                      (Op.store (simdStructMemW w) (eaVar + 1) 0) env1 _) ⊢ _
                  rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdStructMemW w)
                    (eaVar + 1) 0 ea (.int w laneSc) env1 _ hEa rfl]
                  let msz := AtomSep.simdLdSt1SingleWidth opcode size
                  let newBs := Val.encodeLE (simdStructMemW w) (.int w laneSc)
                  have hNewBsEq : newBs = AtomSep.encodeMemSizedPure msz
                      ((getSimdLane vtVal (msz.bytes * 8) (simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64) := by
                    dsimp only [newBs, laneSc, msz]
                    rw [encodeLE_simdStructMemW, ← hBits, ← hIdx, hWidth]
                    cases w
                    · simp only [AtomSep.encodeMemSizedPure, wToMemWidth, W.bits,
                        trunc_zext_trunc _ 8 (by omega)]
                    · simp only [AtomSep.encodeMemSizedPure, wToMemWidth, W.bits,
                        trunc_zext_trunc _ 16 (by omega)]
                    · simp only [AtomSep.encodeMemSizedPure, wToMemWidth, W.bits,
                        trunc_zext_trunc _ 32 (by omega)]
                    · simp only [AtomSep.encodeMemSizedPure, wToMemWidth, W.bits]
                      congr 1
                  have hNewBsLen : newBs.length = (simdStructMemW w).bytes := by
                    cases w <;> rfl
                  have hNewBsLenM : newBs.length = msz.bytes := by
                    rw [hNewBsLen, simdStructMemW_bytes, hBytes]
                  let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes
                    else s.readReg64 (Reg.fromZRBits rm)
                  let rb0 := AtomSep.MachineRegs.ofState s
                  let rb2 := if postIdx then rb0.writeReg64 (.gpr rnIdx) (ea + inc) else rb0
                  have hStep := arm64_step_mem_write_gen_wp_opt useTpidr lm (onExit := onExit)
                    (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                    (insn := .simdLdSt1Single false q postIdx rm opcode sBit size (.gpr rnIdx) vt)
                    (s := s) (rb' := rb2) (newBs := newBs) (tr := tr)
                    rfl
                    (by unfold AtomSep.evalMemWrite?; dsimp only
                        rw [readReg64_ofState, readReg64_ofState, readVReg128_ofState, hValid, ← hNewBsEq]; rfl)
                    rfl
                    (fun s0 _ _ hrb0 hcan0 => by
                      have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                        have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                        simpa [ea] using this
                      have hSimdW : _root_.Arm64.simdSingleWidth opcode size = msz := rfl
                      rw [hNewBsLenM] at hcan0 ⊢
                      simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hValid,
                        hSimdW, hEa0, msz, hcan0])
                  have hCred : arm64V4Arch.emitLeak lm (.memWrite ea (simdStructMemW w)) ⊢
                      modeCredits lm newBs.length := by
                    rw [hNewBsLen]; exact emitLeak_memWrite_to_credits lm ea _
                  rw [← AtomSep.sepConj_assoc]
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                      (AtomSep.Entails.refl _)) ?_
                  refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
                  rw [← hNewBsLen]
                  refine AtomSep.Entails.trans (by sep_perm)
                    (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                  refine wpAtEffAt_frame_mono ?_
                  have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (st.locMap.shift 1)
                      ([.int w laneSc] ++ env) (arm64ApplyRegs rb0 s) := by
                    rw [arm64ApplyRegs_ofState_self]
                    exact LocMap.envMatches_shift (vs := [.int w laneSc]) hMatch
                  have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                    fs0 onExit st st' rnIdx hRn eaVar postIdx rm (simdStructWBytes w)
                    1 (st.locMap.shift 1) rest env [.int w laneSc] s rb0 k rfl hMatch hLkRn
                    hMatchSh (by simp [rb0, arm64ApplyRegs_ofState_self])
                    (by simp [rb0, arm64ApplyRegs_ofState_self])
                    (by simp [rb0, arm64ApplyRegs_ofState_self])
                    (by simp [rb0, arm64ApplyRegs_ofState_self]) rfl hSpEq hTlsEq hChk
                  have hPostEq : (if postIdx then rb0.writeReg64 (.gpr rnIdx)
                      (ea + (if rm == 31#5 then BitVec.ofNat 64 (simdStructWBytes w)
                        else s.readReg64 (Reg.fromZRBits rm))) else rb0) = rb2 := by
                    dsimp only [rb2, inc, msz]; rw [hBytes]
                  dsimp only at hPostSim
                  rw [hPostEq] at hPostSim
                  exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                    (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
                · simp at hChk
      · simp at hChk

/-- Zero-hook dual-mode `L0 → L1` soundness for `ST1 {Vt.T}[idx], [Rn], #imm|Xm`
    (`checkSt1SinglePostInsn`). -/
theorem checkSt1SinglePostInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (q : Bool) (rm : BitVec 5)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.st1SinglePost q rm opcode sBit size rn vt) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkSt1SinglePostInsn, checkSimdLdSt1SingleInsn] at hChk
  cases rn with
  | sp | xzr => simp at hChk
  | gpr rnIdx =>
    cases hP : simdLdSt1SingleParams? q opcode sBit size with
    | none => simp [hP] at hChk
    | some pr =>
      rcases pr with ⟨w, idx⟩
      obtain ⟨hValid, hWidth, hIdx, hBytes, hBits⟩ := simdLdSt1SingleParams?_sound hP
      simp only [hP, Bool.false_eq_true, ↓reduceIte] at hChk
      split at hChk
      · rename_i hRn
        cases hLkRn : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) with
        | none => simp [hLkRn] at hChk
        | some eaVar =>
          cases hLkVt : st.locMap.lookup (Arm64Loc.ofVReg vt) with
          | none => simp [hLkRn, hLkVt] at hChk
          | some vtVar =>
            simp only [hLkRn, hLkVt] at hChk
            match ops with
            | [] | [_] => simp at hChk
            | op0 :: op1 :: rest =>
              dsimp only at hChk
              split at hChk
              · rename_i hOpsEq
                rw [arm64OpsEq_iff] at hOpsEq
                have ⟨h0, h1⟩ : op0 = Op.isaRaw (SimdRawKey.simdLaneExtract w idx).toRawId [vtVar] ∧
                    op1 = Op.store (simdStructMemW w) (eaVar + 1) 0 := by
                  simpa using hOpsEq
                subst h0; subst h1
                refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                  envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                let ea := s.readReg64 (.gpr rnIdx)
                let vtVal := s.readVReg128 vt
                have hEa : envGet env eaVar = .int .w64 ea := by
                  have h := (hMatch _ _ hLkRn).symm
                  have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                  have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                  exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                have hVt : envGet env vtVar = .v128 vtVal := by
                  exact (hMatch _ _ hLkVt).symm.trans (by
                    simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, vtVal])
                let laneSc : BitVec w.bits := (getSimdLane vtVal w.bits idx.toNat).truncate w.bits
                let env1 : List Val := .int w laneSc :: env
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono_right _
                    (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg fs.ab onExit
                      (SimdRawKey.simdLaneExtract w idx).toRawId .pureDet (.int w) [vtVar]
                      env (.int w laneSc) _ (arm64RawTable_simdLaneExtract w idx)
                      (by
                        simp only [envGetList, List.map, hVt]
                        exact arm64RawRel_simdLaneExtract cfg w idx vtVal))) ?_
                change (_ ∗ wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                    (Op.store (simdStructMemW w) (eaVar + 1) 0) env1 _) ⊢ _
                rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdStructMemW w)
                  (eaVar + 1) 0 ea (.int w laneSc) env1 _ hEa rfl]
                let msz := AtomSep.simdLdSt1SingleWidth opcode size
                let newBs := Val.encodeLE (simdStructMemW w) (.int w laneSc)
                have hPay : AtomSep.st1SinglePostPayload q opcode sBit size vtVal =
                    (newBs, BitVec.ofNat 64 (simdStructWBytes w)) := by
                  have hNew : newBs = AtomSep.encodeMemSizedPure (wToMemWidth w)
                      (((vtVal >>> (idx.toNat * w.bits)).truncate w.bits).zeroExtend 64) := by
                    dsimp only [newBs, laneSc]
                    rw [encodeLE_simdStructMemW, truncate_getSimdLane]
                  have hCases := simdLdSt1SingleParams?_cases hP
                  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, hsz, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                  · rw [hNew]
                    simp only [AtomSep.st1SinglePostPayload, AtomSep.encodeMemSizedPure, wToMemWidth,
                      simdStructWBytes, W.bits, ← hIdx, simdLdSt1SingleLaneIdx,
                      show (0#3).extractLsb' 1 2 = 0#2 from rfl, beq_self_eq_true, ↓reduceIte]
                    congr 1; congr 1; ext i hi; simp
                  · rcases hsz with rfl | rfl <;> (
                      rw [hNew]
                      simp only [AtomSep.st1SinglePostPayload, AtomSep.encodeMemSizedPure, wToMemWidth,
                        simdStructWBytes, W.bits, ← hIdx, simdLdSt1SingleLaneIdx,
                        show (2#3).extractLsb' 1 2 = 1#2 from rfl,
                        show (1#2 == 0#2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                      congr 1; congr 1; ext i hi; simp)
                  · rw [hNew]
                    simp only [AtomSep.st1SinglePostPayload, AtomSep.encodeMemSizedPure, wToMemWidth,
                      simdStructWBytes, W.bits, ← hIdx, simdLdSt1SingleLaneIdx,
                      show (4#3).extractLsb' 1 2 = 2#2 from rfl,
                      show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
                      show (0#2).extractLsb' 0 1 = 0#1 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    congr 1; congr 1; ext i hi; simp
                  · rw [hNew]
                    simp only [AtomSep.st1SinglePostPayload, AtomSep.encodeMemSizedPure, wToMemWidth,
                      simdStructWBytes, W.bits, ← hIdx, simdLdSt1SingleLaneIdx,
                      show (4#3).extractLsb' 1 2 = 2#2 from rfl,
                      show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
                      show (1#2).extractLsb' 0 1 = 1#1 from rfl, show (1#1 == 0#1) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte]
                    congr 1
                have hNewBsLen : newBs.length = (simdStructMemW w).bytes := by
                  cases w <;> rfl
                have hNewBsLenM : newBs.length = msz.bytes := by
                  rw [hNewBsLen, simdStructMemW_bytes, hBytes]
                let inc := if rm == 31#5 then BitVec.ofNat 64 (simdStructWBytes w)
                  else s.readReg64 (Reg.fromZRBits rm)
                let rb0 := AtomSep.MachineRegs.ofState s
                let rb2 := rb0.writeReg64 (.gpr rnIdx) (ea + inc)
                have hStep := arm64_step_mem_write_gen_wp_opt useTpidr lm (onExit := onExit)
                  (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                  (insn := .st1SinglePost q rm opcode sBit size (.gpr rnIdx) vt)
                  (s := s) (rb' := rb2) (newBs := newBs) (tr := tr)
                  rfl
                  (by unfold AtomSep.evalMemWrite?; dsimp only
                      rw [readReg64_ofState, readReg64_ofState, readVReg128_ofState, hValid]
                      dsimp only [vtVal] at hPay
                      rw [hPay]; rfl)
                  rfl
                  (fun s0 _ _ hrb0 hcan0 => by
                    have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                      have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                      simpa [ea] using this
                    have hSimdW : _root_.Arm64.simdSingleWidth opcode size = msz := rfl
                    rw [hNewBsLenM] at hcan0 ⊢
                    simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hValid,
                      hSimdW, hEa0, msz, hcan0])
                have hCred : arm64V4Arch.emitLeak lm (.memWrite ea (simdStructMemW w)) ⊢
                    modeCredits lm newBs.length := by
                  rw [hNewBsLen]; exact emitLeak_memWrite_to_credits lm ea _
                rw [← AtomSep.sepConj_assoc]
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                    (AtomSep.Entails.refl _)) ?_
                refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
                rw [← hNewBsLen]
                refine AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                refine wpAtEffAt_frame_mono ?_
                have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc (st.locMap.shift 1)
                    ([.int w laneSc] ++ env) (arm64ApplyRegs rb0 s) := by
                  rw [arm64ApplyRegs_ofState_self]
                  exact LocMap.envMatches_shift (vs := [.int w laneSc]) hMatch
                have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                  fs0 onExit st st' rnIdx hRn eaVar true rm (simdStructWBytes w)
                  1 (st.locMap.shift 1) rest env [.int w laneSc] s rb0 k rfl hMatch hLkRn
                  hMatchSh (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self]) rfl hSpEq hTlsEq hChk
                have hPostEq : (if true then rb0.writeReg64 (.gpr rnIdx)
                    (ea + (if rm == 31#5 then BitVec.ofNat 64 (simdStructWBytes w)
                      else s.readReg64 (Reg.fromZRBits rm))) else rb0) = rb2 := by
                  simp only [rb2, inc, ↓reduceIte]
                dsimp only at hPostSim
                rw [hPostEq] at hPostSim
                exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                  (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
              · simp at hChk
      · simp at hChk

end -- public section

private theorem arm64RawRel_simdDeinterleave2 (cfg : Arm64CallCfg) (q : Bool) (size regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 regIdx = true) (c0 c1 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdDeinterleave q size 0#2 regIdx).toRawId
      [.v128 c0, .v128 c1]
      [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdDeinterleave2 q size regIdx hValid c0 c1

private theorem arm64RawRel_simdDeinterleave3 (cfg : Arm64CallCfg) (q : Bool) (size regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 regIdx = true) (c0 c1 c2 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdDeinterleave q size 1#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2]
      [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdDeinterleave3 q size regIdx hValid c0 c1 c2

private theorem arm64RawRel_simdDeinterleave4 (cfg : Arm64CallCfg) (q : Bool) (size regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 regIdx = true) (c0 c1 c2 c3 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdDeinterleave q size 2#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2, .v128 c3]
      [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdDeinterleave4 q size regIdx hValid c0 c1 c2 c3

private theorem arm64RawRel_simdInterleave2 (cfg : Arm64CallCfg) (q : Bool) (size chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 chunkIdx = true) (v0 v1 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdInterleave q size 0#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1]
      [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdInterleave2 q size chunkIdx hValid v0 v1

private theorem arm64RawRel_simdInterleave3 (cfg : Arm64CallCfg) (q : Bool) (size chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 chunkIdx = true) (v0 v1 v2 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdInterleave q size 1#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2]
      [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdInterleave3 q size chunkIdx hValid v0 v1 v2

private theorem arm64RawRel_simdInterleave4 (cfg : Arm64CallCfg) (q : Bool) (size chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 chunkIdx = true) (v0 v1 v2 v3 : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.simdInterleave q size 2#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2, .v128 v3]
      [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _)]
  exact arm64RawSimdRel_simdInterleave4 q size chunkIdx hValid v0 v1 v2 v3

private theorem list_foldl_congr {α β : Type} (l : List β) (f g : α → β → α) (acc : α)
    (h : ∀ x ∈ l, ∀ a, f a x = g a x) : l.foldl f acc = l.foldl g acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) acc]
    exact ih _ (fun y hy => h y (by simp [hy]))

private theorem simdDeinterleaveReg_irrel2 (q : Bool) (size : BitVec 2) (r : Nat)
    (c0 c1 c2 c3 : BitVec 128) (hGuard : !(size == 3#2 && !q) = true) (hr : r < 2) :
    simdDeinterleaveReg q size 2 r c0 c1 0#128 0#128 =
      simdDeinterleaveReg q size 2 r c0 c1 c2 c3 := by
  unfold simdDeinterleaveReg
  refine list_foldl_congr _ _ _ _ fun e he acc => ?_
  dsimp only
  have hlt : e < (if q then 128 else 64) / (8 <<< size.toNat) := List.mem_range.mp he
  have hPos : ∀ (q0 : Bool) (sz0 : BitVec 2), !(sz0 == 3#2 && !q0) = true →
      0 < (if q0 then 128 else 64) / (8 <<< sz0.toNat) := by decide
  have hp := hPos q size hGuard
  have hDiv : (e * 2 + r) / ((if q then 128 else 64) / (8 <<< size.toNat)) < 2 :=
    Nat.div_lt_of_lt_mul (by omega)
  generalize hK : (e * 2 + r) / ((if q then 128 else 64) / (8 <<< size.toNat)) = k at hDiv ⊢
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl <;> rfl

private theorem simdDeinterleaveReg_irrel3 (q : Bool) (size : BitVec 2) (r : Nat)
    (c0 c1 c2 c3 : BitVec 128) (hGuard : !(size == 3#2 && !q) = true) (hr : r < 3) :
    simdDeinterleaveReg q size 3 r c0 c1 c2 0#128 =
      simdDeinterleaveReg q size 3 r c0 c1 c2 c3 := by
  unfold simdDeinterleaveReg
  refine list_foldl_congr _ _ _ _ fun e he acc => ?_
  dsimp only
  have hlt : e < (if q then 128 else 64) / (8 <<< size.toNat) := List.mem_range.mp he
  have hPos : ∀ (q0 : Bool) (sz0 : BitVec 2), !(sz0 == 3#2 && !q0) = true →
      0 < (if q0 then 128 else 64) / (8 <<< sz0.toNat) := by decide
  have hp := hPos q size hGuard
  have hDiv : (e * 3 + r) / ((if q then 128 else 64) / (8 <<< size.toNat)) < 3 :=
    Nat.div_lt_of_lt_mul (by omega)
  generalize hK : (e * 3 + r) / ((if q then 128 else 64) / (8 <<< size.toNat)) = k at hDiv ⊢
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> rfl

private theorem simdInterleaveChunkVals_irrel2 (q : Bool) (size : BitVec 2)
    (v0 v1 v2 v3 w2 w3 : BitVec 128) (k : Nat) :
    simdInterleaveChunkVals q size 2 v0 v1 v2 v3 k =
      simdInterleaveChunkVals q size 2 v0 v1 w2 w3 k := by
  unfold simdInterleaveChunkVals simdInterleaveChunk
  dsimp only
  congr 1; funext acc j
  have hMod : ((BitVec.ofNat 5 k - 0#5).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % 2 < 2 :=
    Nat.mod_lt _ (by omega)
  generalize hS : ((BitVec.ofNat 5 k - 0#5).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % 2 = sIdx at hMod ⊢
  have hc : sIdx = 0 ∨ sIdx = 1 := by omega
  rcases hc with rfl | rfl <;> simp

private theorem simdInterleaveChunkVals_irrel3 (q : Bool) (size : BitVec 2)
    (v0 v1 v2 v3 w3 : BitVec 128) (k : Nat) :
    simdInterleaveChunkVals q size 3 v0 v1 v2 v3 k =
      simdInterleaveChunkVals q size 3 v0 v1 v2 w3 k := by
  unfold simdInterleaveChunkVals simdInterleaveChunk
  dsimp only
  congr 1; funext acc j
  have hMod : ((BitVec.ofNat 5 k - 0#5).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % 3 < 3 :=
    Nat.mod_lt _ (by omega)
  generalize hS : ((BitVec.ofNat 5 k - 0#5).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j) % 3 = sIdx at hMod ⊢
  have hc : sIdx = 0 ∨ sIdx = 1 ∨ sIdx = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp

private theorem wpOps_simdDeinterleaveOps_elim
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (q : Bool) (size : BitVec 2) (selem : Nat) (chunkVars : List VarId)
    (c0 c1 c2 c3 : BitVec 128) (env : List Val) (k : List Val → AtomSep.SepProp)
    (hGuard : !(size == 3#2 && !q) = true)
    (hSelem : selem = 2 ∨ selem = 3 ∨ selem = 4)
    (hLen : chunkVars.length = selem)
    (hC0 : envGet env (chunkVars[0]'(by omega)) = .v128 c0)
    (hC1 : envGet env (chunkVars[1]'(by omega)) = .v128 c1)
    (hC2 : ∀ h2 : 2 < selem, envGet env (chunkVars[2]'(by omega)) = .v128 c2)
    (hC3 : ∀ h3 : 3 < selem, envGet env (chunkVars[3]'(by omega)) = .v128 c3) :
    let d0 := simdDeinterleaveReg q size selem 0 c0 c1 c2 c3
    let d1 := simdDeinterleaveReg q size selem 1 c0 c1 c2 c3
    let d2 := simdDeinterleaveReg q size selem 2 c0 c1 c2 c3
    let d3 := simdDeinterleaveReg q size selem 3 c0 c1 c2 c3
    let pDeint : List Val :=
      if selem = 2 then [.v128 d1, .v128 d0]
      else if selem = 3 then [.v128 d2, .v128 d1, .v128 d0]
      else [.v128 d3, .v128 d2, .v128 d1, .v128 d0]
    wpOps arm64V4Arch lm envCtx cfg ab onExit (simdDeinterleaveOps q size selem chunkVars) env k ⊢
      k (pDeint ++ env) := by
  intro d0 d1 d2 d3 pDeint
  have hValAll : ∀ (q0 : Bool) (sz0 s2 r0 : BitVec 2),
      !(sz0 == 3#2 && !q0) = true → s2.toNat ≤ 2 → r0.toNat < s2.toNat + 2 →
      simdMultiStructValid q0 sz0 s2 r0 = true := by decide
  rcases hSelem with rfl | rfl | rfl
  · rcases chunkVars with _ | ⟨cv0, _ | ⟨cv1, _ | _⟩⟩
    · simp at hLen
    · simp at hLen
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hC0 hC1
      have hv0 := hValAll q size 0#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 0#2 1#2 hGuard (by decide) (by decide)
      have hd0 : simdDeinterleaveReg q size 2 0 c0 c1 0#128 0#128 = d0 :=
        simdDeinterleaveReg_irrel2 q size 0 c0 c1 c2 c3 hGuard (by omega)
      have hd1 : simdDeinterleaveReg q size 2 1 c0 c1 0#128 0#128 = d1 :=
        simdDeinterleaveReg_irrel2 q size 1 c0 c1 c2 c3 hGuard (by omega)
      simp only [simdDeinterleaveOps, beq_self_eq_true, ↓reduceIte, wpOps, pDeint, List.cons_append,
        List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 0#2 0#2).toRawId .pureDet .v128 [cv0, cv1]
          env (.v128 d0) _ (arm64RawTable_simdDeinterleave q size 0#2 0#2 hv0)
          (by simp only [envGetList, List.map, hC0, hC1, ← hd0]; exact arm64RawRel_simdDeinterleave2 cfg q size 0#2 hv0 c0 c1)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 0#2 1#2).toRawId .pureDet .v128 [cv0 + 1, cv1 + 1]
          (.v128 d0 :: env) (.v128 d1) _ (arm64RawTable_simdDeinterleave q size 0#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 d0 :: env) (cv0 + 1) = .v128 c0 := hC0
            have h1 : envGet (.v128 d0 :: env) (cv1 + 1) = .v128 c1 := hC1
            simp only [envGetList, List.map, h0, h1, ← hd1]
            exact arm64RawRel_simdDeinterleave2 cfg q size 1#2 hv1 c0 c1)) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen
  · rcases chunkVars with _ | ⟨cv0, _ | ⟨cv1, _ | ⟨cv2, _ | _⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hC2' := hC2 (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hC0 hC1 hC2'
      have hv0 := hValAll q size 1#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 1#2 1#2 hGuard (by decide) (by decide)
      have hv2 := hValAll q size 1#2 2#2 hGuard (by decide) (by decide)
      have hdEq : ∀ r : Nat, r < 3 → simdDeinterleaveReg q size 3 r c0 c1 c2 0#128 =
          simdDeinterleaveReg q size 3 r c0 c1 c2 c3 :=
        fun r hr => simdDeinterleaveReg_irrel3 q size r c0 c1 c2 c3 hGuard hr
      simp only [simdDeinterleaveOps, show (3 == 2) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, wpOps, pDeint, show ¬(3 = 2) from by decide,
        List.cons_append, List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 1#2 0#2).toRawId .pureDet .v128 [cv0, cv1, cv2]
          env (.v128 d0) _ (arm64RawTable_simdDeinterleave q size 1#2 0#2 hv0)
          (by simp only [envGetList, List.map, hC0, hC1, hC2', d0, ← hdEq 0 (by omega)]
              exact arm64RawRel_simdDeinterleave3 cfg q size 0#2 hv0 c0 c1 c2)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 1#2 1#2).toRawId .pureDet .v128 [cv0 + 1, cv1 + 1, cv2 + 1]
          (.v128 d0 :: env) (.v128 d1) _ (arm64RawTable_simdDeinterleave q size 1#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 d0 :: env) (cv0 + 1) = .v128 c0 := hC0
            have h1 : envGet (.v128 d0 :: env) (cv1 + 1) = .v128 c1 := hC1
            have h2 : envGet (.v128 d0 :: env) (cv2 + 1) = .v128 c2 := hC2'
            simp only [envGetList, List.map, h0, h1, h2, d1, ← hdEq 1 (by omega)]
            exact arm64RawRel_simdDeinterleave3 cfg q size 1#2 hv1 c0 c1 c2)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 1#2 2#2).toRawId .pureDet .v128 [cv0 + 2, cv1 + 2, cv2 + 2]
          (.v128 d1 :: .v128 d0 :: env) (.v128 d2) _ (arm64RawTable_simdDeinterleave q size 1#2 2#2 hv2)
          (by
            have h0 : envGet (.v128 d1 :: .v128 d0 :: env) (cv0 + 2) = .v128 c0 := hC0
            have h1 : envGet (.v128 d1 :: .v128 d0 :: env) (cv1 + 2) = .v128 c1 := hC1
            have h2 : envGet (.v128 d1 :: .v128 d0 :: env) (cv2 + 2) = .v128 c2 := hC2'
            simp only [envGetList, List.map, h0, h1, h2, d2, ← hdEq 2 (by omega)]
            exact arm64RawRel_simdDeinterleave3 cfg q size 2#2 hv2 c0 c1 c2)) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen
  · rcases chunkVars with _ | ⟨cv0, _ | ⟨cv1, _ | ⟨cv2, _ | ⟨cv3, _ | _⟩⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hC2' := hC2 (by omega)
      have hC3' := hC3 (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hC0 hC1 hC2' hC3'
      have hv0 := hValAll q size 2#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 2#2 1#2 hGuard (by decide) (by decide)
      have hv2 := hValAll q size 2#2 2#2 hGuard (by decide) (by decide)
      have hv3 := hValAll q size 2#2 3#2 hGuard (by decide) (by decide)
      simp only [simdDeinterleaveOps, show (4 == 2) = false from rfl,
        show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, wpOps, pDeint,
        show ¬(4 = 2) from by decide, show ¬(4 = 3) from by decide,
        List.cons_append, List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 2#2 0#2).toRawId .pureDet .v128 [cv0, cv1, cv2, cv3]
          env (.v128 d0) _ (arm64RawTable_simdDeinterleave q size 2#2 0#2 hv0)
          (by simp only [envGetList, List.map, hC0, hC1, hC2', hC3', d0]
              exact arm64RawRel_simdDeinterleave4 cfg q size 0#2 hv0 c0 c1 c2 c3)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 2#2 1#2).toRawId .pureDet .v128 [cv0 + 1, cv1 + 1, cv2 + 1, cv3 + 1]
          (.v128 d0 :: env) (.v128 d1) _ (arm64RawTable_simdDeinterleave q size 2#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 d0 :: env) (cv0 + 1) = .v128 c0 := hC0
            have h1 : envGet (.v128 d0 :: env) (cv1 + 1) = .v128 c1 := hC1
            have h2 : envGet (.v128 d0 :: env) (cv2 + 1) = .v128 c2 := hC2'
            have h3 : envGet (.v128 d0 :: env) (cv3 + 1) = .v128 c3 := hC3'
            simp only [envGetList, List.map, h0, h1, h2, h3, d1]
            exact arm64RawRel_simdDeinterleave4 cfg q size 1#2 hv1 c0 c1 c2 c3)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 2#2 2#2).toRawId .pureDet .v128 [cv0 + 2, cv1 + 2, cv2 + 2, cv3 + 2]
          (.v128 d1 :: .v128 d0 :: env) (.v128 d2) _ (arm64RawTable_simdDeinterleave q size 2#2 2#2 hv2)
          (by
            have h0 : envGet (.v128 d1 :: .v128 d0 :: env) (cv0 + 2) = .v128 c0 := hC0
            have h1 : envGet (.v128 d1 :: .v128 d0 :: env) (cv1 + 2) = .v128 c1 := hC1
            have h2 : envGet (.v128 d1 :: .v128 d0 :: env) (cv2 + 2) = .v128 c2 := hC2'
            have h3 : envGet (.v128 d1 :: .v128 d0 :: env) (cv3 + 2) = .v128 c3 := hC3'
            simp only [envGetList, List.map, h0, h1, h2, h3, d2]
            exact arm64RawRel_simdDeinterleave4 cfg q size 2#2 hv2 c0 c1 c2 c3)) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdDeinterleave q size 2#2 3#2).toRawId .pureDet .v128 [cv0 + 3, cv1 + 3, cv2 + 3, cv3 + 3]
          (.v128 d2 :: .v128 d1 :: .v128 d0 :: env) (.v128 d3) _ (arm64RawTable_simdDeinterleave q size 2#2 3#2 hv3)
          (by
            have h0 : envGet (.v128 d2 :: .v128 d1 :: .v128 d0 :: env) (cv0 + 3) = .v128 c0 := hC0
            have h1 : envGet (.v128 d2 :: .v128 d1 :: .v128 d0 :: env) (cv1 + 3) = .v128 c1 := hC1
            have h2 : envGet (.v128 d2 :: .v128 d1 :: .v128 d0 :: env) (cv2 + 3) = .v128 c2 := hC2'
            have h3 : envGet (.v128 d2 :: .v128 d1 :: .v128 d0 :: env) (cv3 + 3) = .v128 c3 := hC3'
            simp only [envGetList, List.map, h0, h1, h2, h3, d3]
            exact arm64RawRel_simdDeinterleave4 cfg q size 3#2 hv3 c0 c1 c2 c3)) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen

private theorem wpOps_simdInterleaveOps_elim
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (q : Bool) (size : BitVec 2) (selem : Nat) (vVars : List VarId)
    (vt : VReg) (rd : VReg → BitVec 128) (env : List Val) (k : List Val → AtomSep.SepProp)
    (hGuard : !(size == 3#2 && !q) = true)
    (hSelem : selem = 2 ∨ selem = 3 ∨ selem = 4)
    (hLen : vVars.length = selem)
    (hVals : ∀ (i : Nat) (hi : i < selem),
      envGet env (vVars[i]'(hLen.symm ▸ hi)) = .v128 (rd (vt + BitVec.ofNat 5 i))) :
    let ch := fun idx => simdInterleaveChunk q size selem vt rd (vt + BitVec.ofNat 5 idx)
    let pInt : List Val :=
      if selem = 2 then [.v128 (ch 1), .v128 (ch 0)]
      else if selem = 3 then [.v128 (ch 2), .v128 (ch 1), .v128 (ch 0)]
      else [.v128 (ch 3), .v128 (ch 2), .v128 (ch 1), .v128 (ch 0)]
    wpOps arm64V4Arch lm envCtx cfg ab onExit (simdInterleaveOps q size selem vVars).1 env k ⊢
      k (pInt ++ env) := by
  intro ch pInt
  have hValAll : ∀ (q0 : Bool) (sz0 s2 r0 : BitVec 2),
      !(sz0 == 3#2 && !q0) = true → s2.toNat ≤ 2 → r0.toNat < s2.toNat + 2 →
      simdMultiStructValid q0 sz0 s2 r0 = true := by decide
  have hZ0 : vt + BitVec.ofNat 5 0 = vt := by simp
  have hZ1 : vt + BitVec.ofNat 5 1 = vt + 1#5 := by simp
  have hZ2 : vt + BitVec.ofNat 5 2 = vt + 2#5 := by simp
  have hZ3 : vt + BitVec.ofNat 5 3 = vt + 3#5 := by simp
  rcases hSelem with rfl | rfl | rfl
  · rcases vVars with _ | ⟨vv0, _ | ⟨vv1, _ | _⟩⟩
    · simp at hLen
    · simp at hLen
    · have hV0 : envGet env vv0 = .v128 (rd vt) := by simpa [hZ0] using hVals 0 (by omega)
      have hV1 : envGet env vv1 = .v128 (rd (vt + 1#5)) := by simpa [hZ1] using hVals 1 (by omega)
      have hv0 := hValAll q size 0#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 0#2 1#2 hGuard (by decide) (by decide)
      have hChEq : ∀ idx : Nat, idx < 2 →
          simdInterleaveChunkVals q size 2 (rd vt) (rd (vt + 1#5)) 0#128 0#128 idx = ch idx := by
        intro idx hidx
        rw [simdInterleaveChunkVals_irrel2 q size _ _ 0#128 0#128 (rd (vt + 2#5)) (rd (vt + 3#5))]
        exact simdInterleaveChunkVals_eq_simdInterleaveChunk q size 2 (Or.inl rfl) vt rd idx hidx
      simp only [simdInterleaveOps, beq_self_eq_true, ↓reduceIte, wpOps, pInt, List.cons_append,
        List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 0#2 0#2).toRawId .pureDet .v128 [vv0, vv1]
          env (.v128 (ch 0)) _ (arm64RawTable_simdInterleave q size 0#2 0#2 hv0)
          (by simp only [envGetList, List.map, hV0, hV1, ← hChEq 0 (by omega)]
              exact arm64RawRel_simdInterleave2 cfg q size 0#2 hv0 (rd vt) (rd (vt + 1#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 0#2 1#2).toRawId .pureDet .v128 [vv0 + 1, vv1 + 1]
          (.v128 (ch 0) :: env) (.v128 (ch 1)) _ (arm64RawTable_simdInterleave q size 0#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 (ch 0) :: env) (vv0 + 1) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 0) :: env) (vv1 + 1) = .v128 (rd (vt + 1#5)) := hV1
            simp only [envGetList, List.map, h0, h1, ← hChEq 1 (by omega)]
            exact arm64RawRel_simdInterleave2 cfg q size 1#2 hv1 (rd vt) (rd (vt + 1#5)))) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen
  · rcases vVars with _ | ⟨vv0, _ | ⟨vv1, _ | ⟨vv2, _ | _⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hV0 : envGet env vv0 = .v128 (rd vt) := by simpa [hZ0] using hVals 0 (by omega)
      have hV1 : envGet env vv1 = .v128 (rd (vt + 1#5)) := by simpa [hZ1] using hVals 1 (by omega)
      have hV2 : envGet env vv2 = .v128 (rd (vt + 2#5)) := by simpa [hZ2] using hVals 2 (by omega)
      have hv0 := hValAll q size 1#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 1#2 1#2 hGuard (by decide) (by decide)
      have hv2 := hValAll q size 1#2 2#2 hGuard (by decide) (by decide)
      have hChEq : ∀ idx : Nat, idx < 3 →
          simdInterleaveChunkVals q size 3 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) 0#128 idx = ch idx := by
        intro idx hidx
        rw [simdInterleaveChunkVals_irrel3 q size _ _ _ 0#128 (rd (vt + 3#5))]
        exact simdInterleaveChunkVals_eq_simdInterleaveChunk q size 3 (Or.inr (Or.inl rfl)) vt rd idx hidx
      simp only [simdInterleaveOps, show (3 == 2) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, wpOps, pInt, show ¬(3 = 2) from by decide,
        List.cons_append, List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 1#2 0#2).toRawId .pureDet .v128 [vv0, vv1, vv2]
          env (.v128 (ch 0)) _ (arm64RawTable_simdInterleave q size 1#2 0#2 hv0)
          (by simp only [envGetList, List.map, hV0, hV1, hV2, ← hChEq 0 (by omega)]
              exact arm64RawRel_simdInterleave3 cfg q size 0#2 hv0 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 1#2 1#2).toRawId .pureDet .v128 [vv0 + 1, vv1 + 1, vv2 + 1]
          (.v128 (ch 0) :: env) (.v128 (ch 1)) _ (arm64RawTable_simdInterleave q size 1#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 (ch 0) :: env) (vv0 + 1) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 0) :: env) (vv1 + 1) = .v128 (rd (vt + 1#5)) := hV1
            have h2 : envGet (.v128 (ch 0) :: env) (vv2 + 1) = .v128 (rd (vt + 2#5)) := hV2
            simp only [envGetList, List.map, h0, h1, h2, ← hChEq 1 (by omega)]
            exact arm64RawRel_simdInterleave3 cfg q size 1#2 hv1 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 1#2 2#2).toRawId .pureDet .v128 [vv0 + 2, vv1 + 2, vv2 + 2]
          (.v128 (ch 1) :: .v128 (ch 0) :: env) (.v128 (ch 2)) _ (arm64RawTable_simdInterleave q size 1#2 2#2 hv2)
          (by
            have h0 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv0 + 2) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv1 + 2) = .v128 (rd (vt + 1#5)) := hV1
            have h2 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv2 + 2) = .v128 (rd (vt + 2#5)) := hV2
            simp only [envGetList, List.map, h0, h1, h2, ← hChEq 2 (by omega)]
            exact arm64RawRel_simdInterleave3 cfg q size 2#2 hv2 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)))) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen
  · rcases vVars with _ | ⟨vv0, _ | ⟨vv1, _ | ⟨vv2, _ | ⟨vv3, _ | _⟩⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hV0 : envGet env vv0 = .v128 (rd vt) := by simpa [hZ0] using hVals 0 (by omega)
      have hV1 : envGet env vv1 = .v128 (rd (vt + 1#5)) := by simpa [hZ1] using hVals 1 (by omega)
      have hV2 : envGet env vv2 = .v128 (rd (vt + 2#5)) := by simpa [hZ2] using hVals 2 (by omega)
      have hV3 : envGet env vv3 = .v128 (rd (vt + 3#5)) := by simpa [hZ3] using hVals 3 (by omega)
      have hv0 := hValAll q size 2#2 0#2 hGuard (by decide) (by decide)
      have hv1 := hValAll q size 2#2 1#2 hGuard (by decide) (by decide)
      have hv2 := hValAll q size 2#2 2#2 hGuard (by decide) (by decide)
      have hv3 := hValAll q size 2#2 3#2 hGuard (by decide) (by decide)
      have hChEq : ∀ idx : Nat, idx < 4 →
          simdInterleaveChunkVals q size 4 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)) idx = ch idx :=
        fun idx hidx => simdInterleaveChunkVals_eq_simdInterleaveChunk q size 4 (Or.inr (Or.inr rfl)) vt rd idx hidx
      simp only [simdInterleaveOps, show (4 == 2) = false from rfl,
        show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, wpOps, pInt,
        show ¬(4 = 2) from by decide, show ¬(4 = 3) from by decide,
        List.cons_append, List.nil_append]
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 2#2 0#2).toRawId .pureDet .v128 [vv0, vv1, vv2, vv3]
          env (.v128 (ch 0)) _ (arm64RawTable_simdInterleave q size 2#2 0#2 hv0)
          (by simp only [envGetList, List.map, hV0, hV1, hV2, hV3, ← hChEq 0 (by omega)]
              exact arm64RawRel_simdInterleave4 cfg q size 0#2 hv0 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 2#2 1#2).toRawId .pureDet .v128 [vv0 + 1, vv1 + 1, vv2 + 1, vv3 + 1]
          (.v128 (ch 0) :: env) (.v128 (ch 1)) _ (arm64RawTable_simdInterleave q size 2#2 1#2 hv1)
          (by
            have h0 : envGet (.v128 (ch 0) :: env) (vv0 + 1) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 0) :: env) (vv1 + 1) = .v128 (rd (vt + 1#5)) := hV1
            have h2 : envGet (.v128 (ch 0) :: env) (vv2 + 1) = .v128 (rd (vt + 2#5)) := hV2
            have h3 : envGet (.v128 (ch 0) :: env) (vv3 + 1) = .v128 (rd (vt + 3#5)) := hV3
            simp only [envGetList, List.map, h0, h1, h2, h3, ← hChEq 1 (by omega)]
            exact arm64RawRel_simdInterleave4 cfg q size 1#2 hv1 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 2#2 2#2).toRawId .pureDet .v128 [vv0 + 2, vv1 + 2, vv2 + 2, vv3 + 2]
          (.v128 (ch 1) :: .v128 (ch 0) :: env) (.v128 (ch 2)) _ (arm64RawTable_simdInterleave q size 2#2 2#2 hv2)
          (by
            have h0 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv0 + 2) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv1 + 2) = .v128 (rd (vt + 1#5)) := hV1
            have h2 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv2 + 2) = .v128 (rd (vt + 2#5)) := hV2
            have h3 : envGet (.v128 (ch 1) :: .v128 (ch 0) :: env) (vv3 + 2) = .v128 (rd (vt + 3#5)) := hV3
            simp only [envGetList, List.map, h0, h1, h2, h3, ← hChEq 2 (by omega)]
            exact arm64RawRel_simdInterleave4 cfg q size 2#2 hv2 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)))) ?_
      refine AtomSep.Entails.trans
        (wpOp_isaRaw_ditSafe_list_elim lm envCtx cfg ab onExit
          (SimdRawKey.simdInterleave q size 2#2 3#2).toRawId .pureDet .v128 [vv0 + 3, vv1 + 3, vv2 + 3, vv3 + 3]
          (.v128 (ch 2) :: .v128 (ch 1) :: .v128 (ch 0) :: env) (.v128 (ch 3)) _ (arm64RawTable_simdInterleave q size 2#2 3#2 hv3)
          (by
            have h0 : envGet (.v128 (ch 2) :: .v128 (ch 1) :: .v128 (ch 0) :: env) (vv0 + 3) = .v128 (rd vt) := hV0
            have h1 : envGet (.v128 (ch 2) :: .v128 (ch 1) :: .v128 (ch 0) :: env) (vv1 + 3) = .v128 (rd (vt + 1#5)) := hV1
            have h2 : envGet (.v128 (ch 2) :: .v128 (ch 1) :: .v128 (ch 0) :: env) (vv2 + 3) = .v128 (rd (vt + 2#5)) := hV2
            have h3 : envGet (.v128 (ch 2) :: .v128 (ch 1) :: .v128 (ch 0) :: env) (vv3 + 3) = .v128 (rd (vt + 3#5)) := hV3
            simp only [envGetList, List.map, h0, h1, h2, h3, ← hChEq 3 (by omega)]
            exact arm64RawRel_simdInterleave4 cfg q size 3#2 hv3 (rd vt) (rd (vt + 1#5)) (rd (vt + 2#5)) (rd (vt + 3#5)))) ?_
      exact AtomSep.Entails.refl _
    · simp at hLen

private theorem simdLoadRegsPure_eq_foldl (sz : SimdMemSize) (allBs : List (BitVec 8))
    (n : Nat) (hN : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) (vt : VReg) (rb : AtomSep.MachineRegs) :
    (((List.range n).map fun i => AtomSep.decodeSimdSizedPure sz allBs (i * sz.bytes)).zipIdx).foldl
      (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) rb =
    AtomSep.simdLoadRegsPure sz allBs n 0 vt rb := by
  have h0 : vt + BitVec.ofNat 5 0 = vt := by simp
  have h1 : vt + BitVec.ofNat 5 1 = vt + 1#5 := by simp
  have h2 : vt + BitVec.ofNat 5 2 = vt + 1#5 + 1#5 := by bv_omega
  have h3 : vt + BitVec.ofNat 5 3 = vt + 1#5 + 1#5 + 1#5 := by bv_omega
  have hm2 : 2 * sz.bytes = sz.bytes + sz.bytes := by omega
  have hm3 : 3 * sz.bytes = sz.bytes + sz.bytes + sz.bytes := by omega
  rcases hN with rfl | rfl | rfl | rfl <;>
    simp [List.range, List.range.loop, AtomSep.simdLoadRegsPure, h0, h2, h3, hm2, hm3]

private theorem simdStoreRegsBytes_eq_flatMap (sz : SimdMemSize) (rd : VReg → BitVec 128)
    (n : Nat) (hN : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) (vt : VReg) :
    ((List.range n).map fun i => rd (vt + BitVec.ofNat 5 i)).flatMap (AtomSep.encodeSimdSizedPure sz) =
    AtomSep.simdStoreRegsBytes sz rd n vt := by
  have h0 : vt + BitVec.ofNat 5 0 = vt := by simp
  have h1 : vt + BitVec.ofNat 5 1 = vt + 1#5 := by simp
  have h2 : vt + BitVec.ofNat 5 2 = vt + 1#5 + 1#5 := by bv_omega
  have h3 : vt + BitVec.ofNat 5 3 = vt + 1#5 + 1#5 + 1#5 := by bv_omega
  rcases hN with rfl | rfl | rfl | rfl <;>
    simp [List.range, List.range.loop, AtomSep.simdStoreRegsBytes, h0, h2, h3]

public section

/-- Zero-hook dual-mode `L0 → L1` soundness for `LD1`/`ST1` multiple-structure loads/stores
    (`checkSimdLdSt1MultiInsn`, `nregs ∈ 1..4`, `D64`/`Q128`, optional post-index). -/
theorem checkSimdLdSt1MultiInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (isLoad q : Bool) (size : BitVec 2)
    (nregs : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg) (st st' : Arm64StepState)
    (ops : List Op)
    (hChk : checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkSimdLdSt1MultiInsn] at hChk
  cases rn with
  | sp | xzr => simp at hChk
  | gpr rnIdx =>
    dsimp only at hChk
    split at hChk
    · rename_i hRn
      split at hChk
      · rename_i hNraw
        have hN : nregs = 1 ∨ nregs = 2 ∨ nregs = 3 ∨ nregs = 4 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hNraw
          rcases hNraw with ((h | h) | h) | h <;> simp [h]
        cases hLkRn : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) with
        | none => simp [hLkRn] at hChk
        | some eaVar =>
          simp only [hLkRn] at hChk
          let sz := SimdMemSize.ofQ q
          let step : Nat := if q then 16 else 8
          have hStepEq : sz.bytes = step := by cases q <;> rfl
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at hChk
            cases hStrip : stripSimdStructOpsPrefix ops (simdStructLoadNChunksOps q eaVar nregs).1 with
            | none => simp [hStrip] at hChk
            | some rest =>
              simp only [hStrip] at hChk
              have hOpsEq := stripSimdStructOpsPrefix_eq hStrip
              cases hWv : simdStructWriteVRegs cc st vt
                  (st.locMap.shift (simdStructLoadNChunksOps q eaVar nregs).2.1)
                  (simdStructLoadNChunksOps q eaVar nregs).2.2 with
              | none => simp [hWv] at hChk
              | some lm1 =>
                simp only [hWv] at hChk
                rw [hOpsEq]
                refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                  envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                let ea := s.readReg64 (.gpr rnIdx)
                have hEa : envGet env eaVar = .int .w64 ea := by
                  have h := (hMatch _ _ hLkRn).symm
                  have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                  have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                  exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                rw [wpOps_append_arm64]
                refine wpAtEffAt_loadNChunks_elim lm envCtx cfg fs.ab q eaVar nregs env _ hN hEa ?_
                intro dq0 dq1 dq2 dq3 bs0 bs1 bs2 bs3 pLd szL rL hb0 hb1 hb2 hb3 hpLdLen hChunkVals
                let allBs := bs0 ++ bs1 ++ bs2 ++ bs3
                have hAllLen : allBs.length = nregs * sz.bytes := by
                  rcases hN with rfl | rfl | rfl | rfl <;>
                    (simp [allBs, hb0, hb1, hb2, hb3, sz, szL]; try omega)
                let vals := (List.range nregs).map fun i => AtomSep.decodeSimdSizedPure sz allBs (i * sz.bytes)
                let rb0 := AtomSep.MachineRegs.ofState s
                let rb1 := AtomSep.simdLoadRegsPure sz allBs nregs 0 vt rb0
                let inc := if rm == 31#5 then BitVec.ofNat 64 (nregs * sz.bytes)
                  else s.readReg64 (Reg.fromZRBits rm)
                let rb2 := if postIdx then rb1.writeReg64 (.gpr rnIdx) (ea + inc) else rb1
                have hStep := arm64_step_mem_read_quad_wp_opt useTpidr lm (onExit := onExit)
                  (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                  (insn := .simdLdSt1Multi true q size nregs (.gpr rnIdx) postIdx rm vt)
                  (s := s) (rb' := rb2) (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
                  (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3) (tr := tr)
                  rfl
                  (by unfold AtomSep.evalMemReadAddr?; dsimp only
                      rw [readReg64_ofState]; simp only [hAllLen, sz, allBs, ea])
                  (by unfold AtomSep.evalMemReadFinish?; dsimp only
                      rw [readReg64_ofState, readReg64_ofState])
                  rfl
                  (fun s0 _ _ hrb0 hcan0 => by
                    have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                      have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                      simpa [ea] using this
                    dsimp only [allBs, sz] at hAllLen
                    rw [hAllLen] at hcan0 ⊢
                    simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hEa0, hcan0])
                refine AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                refine wpAtEffAt_frame_mono ?_
                have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc
                    (st.locMap.shift (simdStructLoadNChunksOps q eaVar nregs).2.1)
                    (pLd ++ env) (arm64ApplyRegs rb0 s) := by
                  rw [arm64ApplyRegs_ofState_self, ← hpLdLen]
                  exact LocMap.envMatches_shift (vs := pLd) hMatch
                have hCvLen : (simdStructLoadNChunksOps q eaVar nregs).2.2.length = vals.length := by
                  simp only [vals, List.length_map, List.length_range]
                  rcases hN with rfl | rfl | rfl | rfl <;> simp [simdStructLoadNChunksOps]
                obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
                  simdStructWriteVRegs_regs (useTpidr := useTpidr) (fs := fs0) vt _ lm1 _ vals rb0
                    hCvLen hWv hMatchSh (fun i hi => by
                      have h := hChunkVals i hi
                      dsimp only [szL, rL] at h
                      have hi' : i < nregs := by
                        have hlt : i < vals.length := hCvLen ▸ hi
                        simpa [vals] using hlt
                      simpa [vals, List.getElem_map, List.getElem_range, sz, allBs] using h)
                have hRb1Eq : ((vals.zipIdx).foldl (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) rb0) = rb1 :=
                  simdLoadRegsPure_eq_foldl sz allBs nregs hN vt rb0
                rw [hRb1Eq] at hM1 hSp1 hTls1 hPm1 hRet1
                rw [arm64ApplyRegs_ofState_self] at hSp1 hTls1 hPm1 hRet1
                have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                  fs0 onExit st st' rnIdx hRn eaVar postIdx rm (nregs * step)
                  (simdStructLoadNChunksOps q eaVar nregs).2.1 lm1 rest env pLd s rb1 k
                  hpLdLen hMatch hLkRn hM1 hSp1 hTls1 hPm1 hRet1 rfl hSpEq hTlsEq hChk
                have hPostEq : (if postIdx then rb1.writeReg64 (.gpr rnIdx)
                    (ea + (if rm == 31#5 then BitVec.ofNat 64 (nregs * step)
                      else s.readReg64 (Reg.fromZRBits rm))) else rb1) = rb2 := by
                  dsimp only [rb2, inc]; rw [hStepEq]
                dsimp only at hPostSim
                rw [hPostEq] at hPostSim
                exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                  (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hChk
            cases hLkV : simdStructLookupVRegs st.locMap vt nregs with
            | none => simp [hLkV] at hChk
            | some vVars =>
              simp only [hLkV] at hChk
              cases hStrip : stripSimdStructOpsPrefix ops (simdStructStoreNChunksOps q eaVar 0 vVars).1 with
              | none => simp [hStrip] at hChk
              | some rest =>
                simp only [hStrip] at hChk
                have hOpsEq := stripSimdStructOpsPrefix_eq hStrip
                rw [hOpsEq]
                refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                  envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                let ea := s.readReg64 (.gpr rnIdx)
                have hEa : envGet env (eaVar + 0) = .int .w64 ea := by
                  have h := (hMatch _ _ hLkRn).symm
                  have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                  have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                  exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                obtain ⟨hVLen, hVGet⟩ := simdStructLookupVRegs_sound hMatch vt nregs vVars hLkV
                let vals := (List.range nregs).map fun i => s.readVReg128 (vt + BitVec.ofNat 5 i)
                have hValsLen : vals.length = vVars.length := by simp [vals, hVLen]
                have hVLenN : vVars.length = 1 ∨ vVars.length = 2 ∨ vVars.length = 3 ∨ vVars.length = 4 := by
                  rw [hVLen]; exact hN
                rw [wpOps_append_arm64]
                refine wpAtEffAt_storeNChunks_elim lm envCtx cfg fs.ab q eaVar 0 vVars vals env _
                  hVLenN hValsLen hEa (fun i hi => by
                    have hi' : i < nregs := hVLen ▸ hi
                    simpa [vals, List.getElem_map, List.getElem_range] using hVGet i hi') ?_
                intro pSt szS allBsS rS hpStLen
                simp only [Nat.sub_zero] at hpStLen
                let allBs := vals.flatMap (AtomSep.encodeSimdSizedPure sz)
                have hAllBsEq : allBs = AtomSep.simdStoreRegsBytes sz (AtomSep.MachineRegs.ofState s).readVReg128 nregs vt := by
                  have hRd : (fun i => s.readVReg128 (vt + BitVec.ofNat 5 i)) =
                      (fun i => (AtomSep.MachineRegs.ofState s).readVReg128 (vt + BitVec.ofNat 5 i)) :=
                    funext fun i => (readVReg128_ofState s _).symm
                  dsimp only [allBs, vals]; rw [hRd]
                  exact simdStoreRegsBytes_eq_flatMap sz (AtomSep.MachineRegs.ofState s).readVReg128 nregs hN vt
                have hAllBsLen : allBs.length = nregs * sz.bytes := by
                  rw [hAllBsEq, AtomSep.length_simdStoreRegsBytes]
                let rb0 := AtomSep.MachineRegs.ofState s
                let inc := if rm == 31#5 then BitVec.ofNat 64 (nregs * sz.bytes)
                  else s.readReg64 (Reg.fromZRBits rm)
                let rb2 := if postIdx then rb0.writeReg64 (.gpr rnIdx) (ea + inc) else rb0
                have hStep := arm64_step_mem_write_gen_wp_opt useTpidr lm (onExit := onExit)
                  (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                  (insn := .simdLdSt1Multi false q size nregs (.gpr rnIdx) postIdx rm vt)
                  (s := s) (rb' := rb2) (newBs := allBs) (tr := tr)
                  rfl
                  (by unfold AtomSep.evalMemWrite?; dsimp only
                      rw [readReg64_ofState, readReg64_ofState, ← hAllBsEq])
                  rfl
                  (fun s0 _ _ hrb0 hcan0 => by
                    have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                      have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                      simpa [ea] using this
                    dsimp only [sz] at hAllBsLen
                    rw [hAllBsLen] at hcan0 ⊢
                    simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hEa0, hcan0])
                refine AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                refine wpAtEffAt_frame_mono_bupd ?_
                have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc
                    (st.locMap.shift (simdStructStoreNChunksOps q eaVar 0 vVars).2)
                    (pSt ++ env) (arm64ApplyRegs rb0 s) := by
                  rw [arm64ApplyRegs_ofState_self, ← hpStLen]
                  exact LocMap.envMatches_shift (vs := pSt) hMatch
                have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                  fs0 onExit st st' rnIdx hRn eaVar postIdx rm (nregs * step)
                  (simdStructStoreNChunksOps q eaVar 0 vVars).2
                  (st.locMap.shift (simdStructStoreNChunksOps q eaVar 0 vVars).2)
                  rest env pSt s rb0 k hpStLen hMatch hLkRn hMatchSh
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self]) rfl hSpEq hTlsEq hChk
                have hPostEq : (if postIdx then rb0.writeReg64 (.gpr rnIdx)
                    (ea + (if rm == 31#5 then BitVec.ofNat 64 (nregs * step)
                      else s.readReg64 (Reg.fromZRBits rm))) else rb0) = rb2 := by
                  dsimp only [rb2, inc]; rw [hStepEq]
                dsimp only at hPostSim
                rw [hPostEq] at hPostSim
                exact AtomSep.Entails.trans (post_step_elim_pts2_bupd hPostSim)
                  (AtomSep.bupd_mono (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k))
      · simp at hChk
    · simp at hChk

/-- Zero-hook dual-mode `L0 → L1` soundness for general interleaved `LD2`–`LD4` / `ST2`–`ST4`
    (`checkSimdLdStMultiGenInsn`, `selem ∈ 2..4`, `D64`/`Q128`, optional post-index). -/
theorem checkSimdLdStMultiGenInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (isLoad q : Bool) (size : BitVec 2)
    (selem : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg) (st st' : Arm64StepState)
    (ops : List Op)
    (hChk : checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkSimdLdStMultiGenInsn] at hChk
  cases rn with
  | sp | xzr => simp at hChk
  | gpr rnIdx =>
    dsimp only at hChk
    split at hChk
    · rename_i hRn
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨hGuard, hSelRaw⟩
        have hSelem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
          rcases hSelRaw with (h | h) | h <;> simp [h]
        have hBadFalse : (size == 3#2 && !q) = false := by
          cases hB : (size == 3#2 && !q) <;> simp [hB] at hGuard ⊢
        have hSelBool : (selem == 2 || selem == 3 || selem == 4) = true := by
          rcases hSelem with rfl | rfl | rfl <;> rfl
        cases hLkRn : st.locMap.lookup (.x ⟨rnIdx.toNat, hRn⟩) with
        | none => simp [hLkRn] at hChk
        | some eaVar =>
          simp only [hLkRn] at hChk
          let sz := SimdMemSize.ofQ q
          let step : Nat := if q then 16 else 8
          have hStepEq : sz.bytes = step := by cases q <;> rfl
          cases isLoad with
          | true =>
            simp only [↓reduceIte] at hChk
            let ldR := simdStructLoadNChunksOps q eaVar selem
            let deintOps := simdDeinterleaveOps q size selem ldR.2.2
            let regVars : List VarId :=
              if selem == 2 then [1, 0] else if selem == 3 then [2, 1, 0] else [3, 2, 1, 0]
            cases hStrip : stripSimdStructOpsPrefix ops (ldR.1 ++ deintOps) with
            | none =>
              dsimp only [ldR, deintOps] at hStrip
              simp [hStrip] at hChk
            | some rest =>
              have hStrip' : stripSimdStructOpsPrefix ops
                  ((simdStructLoadNChunksOps q eaVar selem).1 ++
                    simdDeinterleaveOps q size selem (simdStructLoadNChunksOps q eaVar selem).2.2) =
                  some rest := hStrip
              simp only [hStrip'] at hChk
              have hOpsEq := stripSimdStructOpsPrefix_eq hStrip
              cases hWv : simdStructWriteVRegs cc st vt (st.locMap.shift (ldR.2.1 + selem)) regVars with
              | none =>
                dsimp only [ldR, regVars] at hWv
                simp only [beq_iff_eq] at hWv
                simp [hWv] at hChk
              | some lm1 =>
                have hWv' : simdStructWriteVRegs cc st vt
                    (st.locMap.shift ((simdStructLoadNChunksOps q eaVar selem).2.1 + selem))
                    (if selem == 2 then [1, 0] else if selem == 3 then [2, 1, 0] else [3, 2, 1, 0]) =
                    some lm1 := hWv
                simp only [hWv'] at hChk
                rw [hOpsEq, List.append_assoc]
                refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                  envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                let ea := s.readReg64 (.gpr rnIdx)
                have hEa : envGet env eaVar = .int .w64 ea := by
                  have h := (hMatch _ _ hLkRn).symm
                  have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                  have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                  exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                rw [wpOps_append_arm64]
                refine wpAtEffAt_loadNChunks_elim lm envCtx cfg fs.ab q eaVar selem env _
                  (Or.inr hSelem) hEa ?_
                intro dq0 dq1 dq2 dq3 bs0 bs1 bs2 bs3 pLd szL rL hb0 hb1 hb2 hb3 hpLdLen hChunkVals
                let allBs := bs0 ++ bs1 ++ bs2 ++ bs3
                have hAllLen : allBs.length = selem * sz.bytes := by
                  rcases hSelem with rfl | rfl | rfl <;>
                    (simp [allBs, hb0, hb1, hb2, hb3, sz, szL]; omega)
                let c0 := AtomSep.decodeSimdSizedPure sz allBs 0
                let c1 := AtomSep.decodeSimdSizedPure sz allBs sz.bytes
                let c2 := if selem >= 3 then AtomSep.decodeSimdSizedPure sz allBs (sz.bytes + sz.bytes) else 0#128
                let c3 := if selem >= 4 then AtomSep.decodeSimdSizedPure sz allBs (sz.bytes + sz.bytes + sz.bytes) else 0#128
                let d0 := simdDeinterleaveReg q size selem 0 c0 c1 c2 c3
                let d1 := simdDeinterleaveReg q size selem 1 c0 c1 c2 c3
                let d2 := simdDeinterleaveReg q size selem 2 c0 c1 c2 c3
                let d3 := simdDeinterleaveReg q size selem 3 c0 c1 c2 c3
                let pDeint : List Val :=
                  if selem = 2 then [.v128 d1, .v128 d0]
                  else if selem = 3 then [.v128 d2, .v128 d1, .v128 d0]
                  else [.v128 d3, .v128 d2, .v128 d1, .v128 d0]
                have hCvLen : ldR.2.2.length = selem := by
                  rcases hSelem with rfl | rfl | rfl <;> simp [ldR, simdStructLoadNChunksOps]
                have hRLen : rL.2.2.length = selem := hCvLen
                have hDeintElim :
                    (wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (deintOps ++ rest) (pLd ++ env) k) ⊢
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest (pDeint ++ pLd ++ env) k := by
                  rw [wpOps_append_arm64]
                  have hE := wpOps_simdDeinterleaveOps_elim lm envCtx cfg fs.ab onExit q size selem
                    ldR.2.2 c0 c1 c2 c3 (pLd ++ env)
                    (fun e => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit rest e k)
                    hGuard hSelem hCvLen
                    (by simpa [c0, allBs, szL, rL] using hChunkVals 0 (by rw [hRLen]; omega))
                    (by simpa [c1, allBs, szL, rL] using hChunkVals 1 (by rw [hRLen]; omega))
                    (fun h2 => by
                      have h := hChunkVals 2 (by rw [hRLen]; omega)
                      dsimp only [szL, rL] at h
                      have hm2 : 2 * (SimdMemSize.ofQ q).bytes =
                          (SimdMemSize.ofQ q).bytes + (SimdMemSize.ofQ q).bytes := by omega
                      have hge3 : selem ≥ 3 := by omega
                      simpa [c2, hge3, allBs, hm2, sz, ldR] using h)
                    (fun h3 => by
                      have h := hChunkVals 3 (by rw [hRLen]; omega)
                      dsimp only [szL, rL] at h
                      have hm3 : 3 * (SimdMemSize.ofQ q).bytes =
                          (SimdMemSize.ofQ q).bytes + (SimdMemSize.ofQ q).bytes + (SimdMemSize.ofQ q).bytes := by omega
                      have hge4 : selem ≥ 4 := by omega
                      simpa [c3, hge4, allBs, hm3, sz, ldR] using h)
                  simpa only [List.append_assoc] using hE
                let rb0 := AtomSep.MachineRegs.ofState s
                let rba := (rb0.writeVReg128 vt d0).writeVReg128 (vt + 1#5) d1
                let rbb := if selem >= 3 then rba.writeVReg128 (vt + 2#5) d2 else rba
                let rb1 := if selem >= 4 then rbb.writeVReg128 (vt + 3#5) d3 else rbb
                let inc := if rm == 31#5 then BitVec.ofNat 64 (selem * sz.bytes)
                  else s.readReg64 (Reg.fromZRBits rm)
                let rb2 := if postIdx then rb1.writeReg64 (.gpr rnIdx) (ea + inc) else rb1
                have hStep := arm64_step_mem_read_quad_wp_opt useTpidr lm (onExit := onExit)
                  (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                  (insn := .simdLdStMulti true q size selem (.gpr rnIdx) postIdx rm vt)
                  (s := s) (rb' := rb2) (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
                  (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3) (tr := tr)
                  rfl
                  (by unfold AtomSep.evalMemReadAddr?; dsimp only
                      rw [readReg64_ofState]; simp only [hBadFalse, hSelBool, Bool.not_true,
                        Bool.or_self, Bool.false_eq_true, ↓reduceIte, hAllLen, sz, allBs, ea])
                  (by unfold AtomSep.evalMemReadFinish?; dsimp only
                      rw [readReg64_ofState, readReg64_ofState, hBadFalse, hSelBool]; rfl)
                  rfl
                  (fun s0 _ _ hrb0 hcan0 => by
                    have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                      have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                      simpa [ea] using this
                    dsimp only [allBs, sz] at hAllLen
                    rw [hAllLen] at hcan0 ⊢
                    simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hBadFalse,
                      hSelBool, hEa0, hcan0])
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (wand_mono_r hDeintElim))) ?_
                refine AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                refine wpAtEffAt_frame_mono ?_
                have hPAllLen : (pDeint ++ pLd).length = ldR.2.1 + selem := by
                  dsimp only [ldR, rL] at hpLdLen ⊢
                  simp only [List.length_append, hpLdLen]
                  have hDL : pDeint.length = selem := by
                    rcases hSelem with rfl | rfl | rfl <;> simp [pDeint]
                  omega
                have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc
                    (st.locMap.shift (ldR.2.1 + selem))
                    ((pDeint ++ pLd) ++ env) (arm64ApplyRegs rb0 s) := by
                  rw [arm64ApplyRegs_ofState_self, ← hPAllLen]
                  exact LocMap.envMatches_shift (vs := pDeint ++ pLd) hMatch
                let vals : List (BitVec 128) :=
                  if selem = 2 then [d0, d1]
                  else if selem = 3 then [d0, d1, d2]
                  else [d0, d1, d2, d3]
                have hRvLen : regVars.length = vals.length := by
                  rcases hSelem with rfl | rfl | rfl <;> simp [regVars, vals]
                obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
                  simdStructWriteVRegs_regs (useTpidr := useTpidr) (fs := fs0) vt _ lm1 regVars vals rb0
                    hRvLen hWv hMatchSh (fun i hi => by
                      rcases hSelem with rfl | rfl | rfl
                      · have hi2 : i = 0 ∨ i = 1 := by simp [regVars] at hi; omega
                        rcases hi2 with rfl | rfl <;> simp [regVars, vals, pDeint, envGet]
                      · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [regVars] at hi; omega
                        rcases hi3 with rfl | rfl | rfl <;> simp [regVars, vals, pDeint, envGet]
                      · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [regVars] at hi; omega
                        rcases hi4 with rfl | rfl | rfl | rfl <;> simp [regVars, vals, pDeint, envGet])
                have hRb1Eq : ((vals.zipIdx).foldl (fun r (v, i) => r.writeVReg128 (vt + BitVec.ofNat 5 i) v) rb0) = rb1 := by
                  have h0 : vt + BitVec.ofNat 5 0 = vt := by simp
                  rcases hSelem with rfl | rfl | rfl <;> simp [vals, rb1, rbb, rba, h0]
                rw [hRb1Eq] at hM1 hSp1 hTls1 hPm1 hRet1
                rw [arm64ApplyRegs_ofState_self] at hSp1 hTls1 hPm1 hRet1
                have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                  fs0 onExit st st' rnIdx hRn eaVar postIdx rm (selem * step)
                  (ldR.2.1 + selem) lm1 rest env (pDeint ++ pLd) s rb1 k
                  hPAllLen hMatch hLkRn hM1 hSp1 hTls1 hPm1 hRet1 rfl hSpEq hTlsEq hChk
                have hPostEq : (if postIdx then rb1.writeReg64 (.gpr rnIdx)
                    (ea + (if rm == 31#5 then BitVec.ofNat 64 (selem * step)
                      else s.readReg64 (Reg.fromZRBits rm))) else rb1) = rb2 := by
                  dsimp only [rb2, inc]; rw [hStepEq]
                dsimp only at hPostSim
                rw [hPostEq] at hPostSim
                exact AtomSep.Entails.trans (post_step_elim_pts2 hPostSim)
                  (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hChk
            cases hLkV : simdStructLookupVRegs st.locMap vt selem with
            | none => simp [hLkV] at hChk
            | some vVars =>
              simp only [hLkV] at hChk
              let intR := simdInterleaveOps q size selem vVars
              let stR := simdStructStoreNChunksOps q eaVar selem intR.2
              cases hStrip : stripSimdStructOpsPrefix ops (intR.1 ++ stR.1) with
              | none => simp [intR, stR, hStrip] at hChk
              | some rest =>
                simp only [intR, stR, hStrip] at hChk
                have hOpsEq := stripSimdStructOpsPrefix_eq hStrip
                rw [hOpsEq, List.append_assoc]
                refine arm64_insnSim_start lm ctx cc pc (pc + 4#64) _ st st' _
                  envCtx cfg fs onExit env tr s k fun hMatch hSpEq hTlsEq => ?_
                let ea := s.readReg64 (.gpr rnIdx)
                have hEa0 : envGet env eaVar = .int .w64 ea := by
                  have h := (hMatch _ _ hLkRn).symm
                  have hOf : BitVec.ofNat 5 rnIdx.toNat = rnIdx := by simp
                  have hNe31 : rnIdx ≠ 31#5 := fun hE => by subst hE; simp at hRn
                  exact h.trans (by simp [Arm64Loc.readLoc, CpuState.readReg64, RegFile.read, hOf, hNe31, ea])
                obtain ⟨hVLen, hVGet⟩ := simdStructLookupVRegs_sound hMatch vt selem vVars hLkV
                let ch := fun idx => simdInterleaveChunk q size selem vt s.readVReg128 (vt + BitVec.ofNat 5 idx)
                let pInt : List Val :=
                  if selem = 2 then [.v128 (ch 1), .v128 (ch 0)]
                  else if selem = 3 then [.v128 (ch 2), .v128 (ch 1), .v128 (ch 0)]
                  else [.v128 (ch 3), .v128 (ch 2), .v128 (ch 1), .v128 (ch 0)]
                have hPIntLen : pInt.length = selem := by
                  rcases hSelem with rfl | rfl | rfl <;> simp [pInt]
                rw [wpOps_append_arm64]
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono_right _
                    (wpOps_simdInterleaveOps_elim lm envCtx cfg fs.ab onExit q size selem vVars
                      vt s.readVReg128 env _ hGuard hSelem hVLen hVGet)) ?_
                have hEa1 : envGet (pInt ++ env) (eaVar + selem) = .int .w64 ea := by
                  rw [← hPIntLen, envGet_append_add, hEa0]
                let chunkVals := (List.range selem).map ch
                have hCvLen : intR.2.length = selem := by
                  rcases hSelem with rfl | rfl | rfl <;> simp [intR, simdInterleaveOps]
                have hValsLen : chunkVals.length = intR.2.length := by
                  simp [chunkVals, hCvLen]
                have hCvN : intR.2.length = 1 ∨ intR.2.length = 2 ∨ intR.2.length = 3 ∨ intR.2.length = 4 := by
                  rw [hCvLen]; exact Or.inr hSelem
                rw [wpOps_append_arm64]
                refine wpAtEffAt_storeNChunks_elim lm envCtx cfg fs.ab q eaVar selem intR.2 chunkVals
                  (pInt ++ env) _ hCvN hValsLen hEa1 (fun i hi => by
                    rcases hSelem with rfl | rfl | rfl
                    · have hi2 : i = 0 ∨ i = 1 := by simp [intR, simdInterleaveOps] at hi; omega
                      rcases hi2 with rfl | rfl <;> simp [intR, simdInterleaveOps, chunkVals, pInt, envGet]
                    · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [intR, simdInterleaveOps] at hi; omega
                      rcases hi3 with rfl | rfl | rfl <;> simp [intR, simdInterleaveOps, chunkVals, pInt, envGet]
                    · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [intR, simdInterleaveOps] at hi; omega
                      rcases hi4 with rfl | rfl | rfl | rfl <;> simp [intR, simdInterleaveOps, chunkVals, pInt, envGet]) ?_
                intro pSt szS allBsS rS hpStLen
                have hStPushGe : selem ≤ stR.2 := by
                  rcases hSelem with rfl | rfl | rfl <;>
                    simp [stR, intR, simdInterleaveOps, simdStructStoreNChunksOps] <;> omega
                have hAllPushLen : (pSt ++ pInt).length = stR.2 := by
                  dsimp only [stR, rS] at hStPushGe hpStLen ⊢
                  simp only [List.length_append, hpStLen, hPIntLen]; omega
                let allBs := chunkVals.flatMap (AtomSep.encodeSimdSizedPure sz)
                have hAllBsEq : allBs = AtomSep.simdStoreRegsBytes sz
                    (simdInterleaveChunk q size selem vt (AtomSep.MachineRegs.ofState s).readVReg128) selem vt := by
                  have hRd : s.readVReg128 = (AtomSep.MachineRegs.ofState s).readVReg128 :=
                    funext fun v => (readVReg128_ofState s v).symm
                  dsimp only [allBs, chunkVals, ch]; rw [hRd]
                  exact simdStoreRegsBytes_eq_flatMap sz
                    (simdInterleaveChunk q size selem vt (AtomSep.MachineRegs.ofState s).readVReg128)
                    selem (Or.inr hSelem) vt
                have hAllBsLen : allBs.length = selem * sz.bytes := by
                  rw [hAllBsEq, AtomSep.length_simdStoreRegsBytes]
                let rb0 := AtomSep.MachineRegs.ofState s
                let inc := if rm == 31#5 then BitVec.ofNat 64 (selem * sz.bytes)
                  else s.readReg64 (Reg.fromZRBits rm)
                let rb2 := if postIdx then rb0.writeReg64 (.gpr rnIdx) (ea + inc) else rb0
                have hStep := arm64_step_mem_write_gen_wp_opt useTpidr lm (onExit := onExit)
                  (pc := pc) (nextPc := pc + 4#64) (ea := ea)
                  (insn := .simdLdStMulti false q size selem (.gpr rnIdx) postIdx rm vt)
                  (s := s) (rb' := rb2) (newBs := allBs) (tr := tr)
                  rfl
                  (by unfold AtomSep.evalMemWrite?; dsimp only
                      rw [readReg64_ofState, readReg64_ofState, hBadFalse, hSelBool, ← hAllBsEq]; rfl)
                  rfl
                  (fun s0 _ _ hrb0 hcan0 => by
                    have hEa0 : s0.readReg64 (.gpr rnIdx) = ea := by
                      have := congrArg (fun r => r.readReg64 (.gpr rnIdx)) hrb0
                      simpa [ea] using this
                    dsimp only [sz] at hAllBsLen
                    rw [hAllBsLen] at hcan0 ⊢
                    simp [_root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned, hBadFalse,
                      hSelBool, hEa0, hcan0])
                refine AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_)
                refine wpAtEffAt_frame_mono_bupd ?_
                have hMatchSh : LocMap.EnvMatches Arm64Loc.readLoc
                    (st.locMap.shift stR.2) ((pSt ++ pInt) ++ env) (arm64ApplyRegs rb0 s) := by
                  rw [arm64ApplyRegs_ofState_self, ← hAllPushLen]
                  exact LocMap.envMatches_shift (vs := pSt ++ pInt) hMatch
                have hPostSim := checkSimdStructPostIdx_wp (useTpidr := useTpidr) lm envCtx cfg cc
                  fs0 onExit st st' rnIdx hRn eaVar postIdx rm (selem * step)
                  stR.2 (st.locMap.shift stR.2) rest env (pSt ++ pInt) s rb0 k
                  hAllPushLen hMatch hLkRn hMatchSh
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self])
                  (by simp [rb0, arm64ApplyRegs_ofState_self]) rfl hSpEq hTlsEq hChk
                have hPostEq : (if postIdx then rb0.writeReg64 (.gpr rnIdx)
                    (ea + (if rm == 31#5 then BitVec.ofNat 64 (selem * step)
                      else s.readReg64 (Reg.fromZRBits rm))) else rb0) = rb2 := by
                  dsimp only [rb2, inc]; rw [hStepEq]
                dsimp only at hPostSim
                rw [hPostEq, List.append_assoc] at hPostSim
                exact AtomSep.Entails.trans (post_step_elim_pts2_bupd hPostSim)
                  (AtomSep.bupd_mono (arm64_stepRel_pack lm cfg cc fs st' (arm64ApplyRegs rb2 s) _ k))
      · simp at hChk
    · simp at hChk

/-- Unified zero-hook dual-mode `L0 → L1` soundness for all AdvSIMD structure memory
    instructions (`checkArm64SimdStructInsn`) over `arm64L0MachineOpt useTpidr`. -/
theorem checkArm64SimdStructInsn_soundOpt (useTpidr : Bool) (lm : LeakModel)
    (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64SimdStructInsn lm cc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | simdLd1r q size rn postIdx rm vt =>
    exact checkSimdLd1rInsn_soundOpt useTpidr lm ctx cc pc q size rn postIdx rm vt st st' ops hChk
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact checkSimdLdSt1SingleInsn_soundOpt useTpidr lm ctx cc pc isLoad q postIdx rm opcode sBit
      size rn vt st st' ops hChk
  | st1SinglePost q rm opcode sBit size rn vt =>
    exact checkSt1SinglePostInsn_soundOpt useTpidr lm ctx cc pc q rm opcode sBit size rn vt st st' ops hChk
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact checkSimdLdSt1MultiInsn_soundOpt useTpidr lm ctx cc pc isLoad q size nregs rn postIdx
      rm vt st st' ops hChk
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact checkSimdLdStMultiGenInsn_soundOpt useTpidr lm ctx cc pc isLoad q size selem rn postIdx
      rm vt st st' ops hChk
  | _ => simp [checkArm64SimdStructInsn] at hChk

/-- Specialization of `checkArm64SimdStructInsn_soundOpt` to `arm64L0Machine` (`useTpidr = true`). -/
theorem checkArm64SimdStructInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64SimdStructInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64SimdStructInsn_soundOpt true lm ctx cc pc insn st st' ops hChk

end -- public section

end ProofLib.Arm64.V4
