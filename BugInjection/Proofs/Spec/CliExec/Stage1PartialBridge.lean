/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Object.StaticTypes
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Core.FastExec.PartialOverlay
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.FastExec.Chunked
public import VerifiedLibraries.MuslRust.Proofs.Pure.Auxv
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.StageHookBase
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import

/-!
# Stage-1 `Arm64PartialFastState`-to-`Arm64PartialFastState` Hoare Hook Bridge (`Stage1PartialBridge`)

Connects the verified Stage-1 hook rules (`Stage1HookRules`) and shared single-`sret` /
`PartialExecInv` combinators (reused by `Stage2aPartialBridge` and `Stage2bPartialBridge`) with
upstream `ProofLib.{Core,Arm64}.FastExec.*`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (CalleeSavedPreserved Entails MachineRegs SepProp memPool)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.Core.FastExec (
  ByteTag FastMem InActiveMmap MAX_MMAP_LEN MAX_MMAP_REGIONS MmapPlacementOk MmapRegion
  PartialMemTags RegTag ResolvedAddr SHADOW_MMAP_BASE inAddrRange inAddrRange_iff
  inAddrRange_iff_bounds keepsFrozen_refl keepsFrozen_trans lookupMmapRegion
  lookupMmapRegion_mem lookupMmapRegion_of_mem_pairwise shadowBaseOfId
)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FrozenRange GuardedPreserved GuardedStaticMapped
  MaskedPostRel NoSvcInMem PartialReachableGuarded
  agrees_withGuardedStatic fastRunChunkPartial fastRunExactPartial
  guardedStaticMapped_withGuardedStatic_cons inFrozenRanges maskMem overlapsGuarded
  overlapsGuarded_false_not_inAddrRange stepReaches_bind stepReaches_mono
)
open ProofLib.Arm64.FastExec.Arm64PartialFastState (
  HookMemWrite HookRegWrite ShadowMapsTo
)
open VerifiedLibraries.MuslRust (encodeAuxvPairs lookupAuxvFirst)
open CryptoVerification.SignalSession (CliElfAddrs)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519DiffieHellmanSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx Curve25519Placement)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure publicKeyVerifySigSym)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced ElfFullValidElf MkPartialCkpt initPartialStateForElf
  initPartialStateForElf_sound runPartialChunkLHS runPartialChunkRHS runPartialExactLHS
)
open Symbolic.BugInjection.Proofs.CliExec.StageHookBase (StageHookPost)
open Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  ReadableBytes Stage1HookPost VerifySigLoadedCtx VerifySigPlacement WritableRange
  derivePkWritableDom hook_derive_pk_stepReaches hook_verify_sig_stepReaches
  hook_x25519_dh_stepReaches inRange inRange_eq_false_iff inRange_eq_true_iff
  inRange_iff_noWrap inRange_one_iff sha512HwStorageAddr stackRange stackRange_iff
  verifySigWritableDom x25519DhWritableDom
)

/-! ## 1. Low-Level Shadow Precondition Checkers & Shared Single-`sret` Combinators -/

/-- Resolve register `r`'s tagged pointer for a `len`-byte access on `ps`. -/
@[expose, inline] def resolveRegPtr (ps : Arm64PartialFastState) (r : Reg) (len : Nat) :
    Option ResolvedAddr :=
  ps.resolvePtr (ps.fs.readReg64 r) (ps.getGprTag r) len

/-- $O(\#\text{VMA})$ check that every byte in `[ra.shadowEa, ra.shadowEa + len)` has `Perm.rw`. -/
@[expose, inline] def checkShadowPermRw (fm : FastMem) (ra : ResolvedAddr) (len : Nat) : Bool :=
  fm.fastAllRw ra.shadowEa len

/-- Fallback per-byte check that every byte in `[base, base + n)` is either non-executable or in
    `frozenRanges`. -/
@[expose] def checkNonExecOrFrozenLoop (fm : FastMem) (frozenRanges : List FrozenRange)
    (base : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    (!(fm.perm base).x || inFrozenRanges frozenRanges base) &&
    checkNonExecOrFrozenLoop fm frozenRanges (base + 1#64) n

/-- Fast precondition check for `ReadableBytes s.mem (inFrozenRanges frozenRanges) (ra.realEa ρ) bs`. -/
@[expose] def checkShadowReadableBytes (ps : Arm64PartialFastState)
    (frozenRanges : List FrozenRange) (ra : ResolvedAddr) (bs : List (BitVec 8)) : Bool :=
  let sa := ra.shadowEa
  let len := bs.length
  ps.fs.mem.fastCanRead sa len &&
  (ps.fs.mem.fastAllPerm (fun p => !p.x) sa len ||
    (ra.isStatic && checkNonExecOrFrozenLoop ps.fs.mem frozenRanges sa len)) &&
  ps.memTags.isRangeAllConc sa len &&
  (ps.fs.mem.readBytes sa len == bs)

/-- Sound syntactic interval disjointness check between two resolved addresses. -/
@[expose] def resolvedDisjoint (ra1 : ResolvedAddr) (len1 : Nat)
    (ra2 : ResolvedAddr) (len2 : Nat) : Bool :=
  match ra1, ra2 with
  | .static a1, .static a2 =>
    decide (a1.toNat + len1 ≤ a2.toNat ∨ a2.toNat + len2 ≤ a1.toNat)
  | .rel id1 off1 _, .rel id2 off2 _ =>
    if id1 == id2 then
      decide (off1.toNat + len1 ≤ off2.toNat ∨ off2.toNat + len2 ≤ off1.toNat)
    else true
  | .static _, .rel _ _ _ => true
  | .rel _ _ _, .static _ => true

/-- Shared scalar header check for AAPCS64 single-`sret` hooks returning to `x30`. -/
@[expose, inline] def checkSretHookPreCommon (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (stackNeed outLen : Nat) (expectedOut : List (BitVec 8)) : Bool :=
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (stackNeed ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  (expectedOut.length == outLen)

/-- Shared stack + `sret` RW, disjointness, and guarded-static check for single-`sret` hooks. -/
@[expose, inline] def checkSretOutBase (ps : Arm64PartialFastState) (stackNeed outLen : Nat)
    (sretRa : ResolvedAddr) : Bool :=
  let stackAddr := ps.fs.sp - BitVec.ofNat 64 stackNeed
  let stackRa : ResolvedAddr := .static stackAddr
  checkShadowPermRw ps.fs.mem stackRa stackNeed &&
  checkShadowPermRw ps.fs.mem sretRa outLen &&
  resolvedDisjoint stackRa stackNeed sretRa outLen &&
  !overlapsGuarded ps.guardedStatic stackAddr stackNeed &&
  !ps.resolvedOverlapsGuarded sretRa outLen

/-- Shared readability + disjointness-from-writable check for one RO input slice. -/
@[expose, inline] def checkSretRoIn (ps : Arm64PartialFastState) (frozenRanges : List FrozenRange)
    (stackNeed outLen inLen : Nat) (sretRa inRa : ResolvedAddr) (inBs : List (BitVec 8)) : Bool :=
  let stackRa : ResolvedAddr := .static (ps.fs.sp - BitVec.ofNat 64 stackNeed)
  checkShadowReadableBytes ps frozenRanges inRa inBs &&
  resolvedDisjoint stackRa stackNeed inRa inLen &&
  resolvedDisjoint sretRa outLen inRa inLen

/-- Generic 1-input single-`sret` precondition checker (`x0` → `x8`). -/
@[expose, inline] def checkSretHookPre1 (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (stackNeed in0Len outLen : Nat) (frozenRanges : List FrozenRange)
    (in0Bs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPreCommon ps entryPc stackNeed outLen expectedOut &&
  (in0Bs.length == in0Len) &&
  match resolveRegPtr ps Reg.x0 in0Len, resolveRegPtr ps Reg.x8 outLen with
  | some ra0, some sretRa =>
    checkSretOutBase ps stackNeed outLen sretRa &&
    checkSretRoIn ps frozenRanges stackNeed outLen in0Len sretRa ra0 in0Bs
  | _, _ => false

/-- Generic 2-input single-`sret` precondition checker (`x0`, `x1` → `x8`). -/
@[expose, inline] def checkSretHookPre2 (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (stackNeed in0Len in1Len outLen : Nat) (frozenRanges : List FrozenRange)
    (in0Bs in1Bs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPreCommon ps entryPc stackNeed outLen expectedOut &&
  (in0Bs.length == in0Len) &&
  (in1Bs.length == in1Len) &&
  match resolveRegPtr ps Reg.x0 in0Len, resolveRegPtr ps Reg.x1 in1Len,
        resolveRegPtr ps Reg.x8 outLen with
  | some ra0, some ra1, some sretRa =>
    checkSretOutBase ps stackNeed outLen sretRa &&
    checkSretRoIn ps frozenRanges stackNeed outLen in0Len sretRa ra0 in0Bs &&
    checkSretRoIn ps frozenRanges stackNeed outLen in1Len sretRa ra1 in1Bs
  | _, _, _ => false

/-- Generic 3-input single-`sret` precondition checker (`x0`, `x1`, `x2` → `x8`). -/
@[expose, inline] def checkSretHookPre3 (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (stackNeed in0Len in1Len in2Len outLen : Nat) (frozenRanges : List FrozenRange)
    (in0Bs in1Bs in2Bs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPreCommon ps entryPc stackNeed outLen expectedOut &&
  (in0Bs.length == in0Len) &&
  (in1Bs.length == in1Len) &&
  (in2Bs.length == in2Len) &&
  match resolveRegPtr ps Reg.x0 in0Len, resolveRegPtr ps Reg.x1 in1Len,
        resolveRegPtr ps Reg.x2 in2Len, resolveRegPtr ps Reg.x8 outLen with
  | some ra0, some ra1, some ra2, some sretRa =>
    checkSretOutBase ps stackNeed outLen sretRa &&
    checkSretRoIn ps frozenRanges stackNeed outLen in0Len sretRa ra0 in0Bs &&
    checkSretRoIn ps frozenRanges stackNeed outLen in1Len sretRa ra1 in1Bs &&
    checkSretRoIn ps frozenRanges stackNeed outLen in2Len sretRa ra2 in2Bs
  | _, _, _, _ => false

/-- Generic post-state transformer for single-`sret` hooks returning to `x30`. -/
@[expose, inline] def applySretHook (ps : Arm64PartialFastState) (stackNeed outLen : Nat)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  match resolveRegPtr ps Reg.x8 outLen with
  | some sretRa =>
    some (ps.applyHookReturn (ps.fs.readReg64 Reg.x30) []
      [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }]
      [(ps.fs.sp - BitVec.ofNat 64 stackNeed, stackNeed)])
  | none => none

/-- Generic `rfl_kernel` LHS combining a precondition checker and post-state transformer on `src ps0`. -/
@[expose, inline] def runElfHookLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (chk : Arm64PartialFastState → Bool)
    (app : Arm64PartialFastState → Option Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 =>
    let ps1 := src ps0
    if chk ps1 then app ps1 else none

/-! ## 2. Stage-1 Hook Precondition Checkers, Transformers, & `ElfFullSpecPlaced` LHS Wrappers -/

@[expose] def checkHookPre_dh (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (skBs pkBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre2 ps entryPc 1808 32 32 32 frozenRanges skBs pkBs expectedOut

@[expose] def checkHookPre_derivePk (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (skBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre1 ps entryPc 1920 32 32 frozenRanges skBs expectedOut

/-- Scalar precondition check for `PublicKey::verify_signature` (`stackNeed = 9472`). -/
@[expose, inline] def checkVerifySigScalar (ps : Arm64PartialFastState)
    (entryPc storageAddr libcAddr auxvPtr : BitVec 64)
    (pkBs msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (needStorageConc : Bool) : Bool :=
  let errnoAddr : BitVec 64 := ps.fs.tpidrEl0 - 0xa4#64
  let libcAuxvAddr : BitVec 64 := libcAddr + 8#64
  let auxvLen : Nat := (pairs.length + 1) * 16
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  (ps.getGprTag Reg.x2 == .conc) &&
  (ps.getGprTag Reg.x4 == .conc) &&
  (ps.fs.readReg64 Reg.x2 == BitVec.ofNat 64 msgBs.length) &&
  (ps.fs.readReg64 Reg.x4 == BitVec.ofNat 64 sigBs.length) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (9472 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  (pkBs.length == 32) &&
  decide (msgBs.length < 2 ^ 61) &&
  decide (sigBs.length < 2 ^ 61) &&
  decide (storageAddr.toNat + 1 ≤ USER_VA_LIMIT) &&
  decide (errnoAddr.toNat + 4 ≤ USER_VA_LIMIT) &&
  decide (libcAuxvAddr.toNat + 8 ≤ USER_VA_LIMIT) &&
  decide (auxvPtr.toNat + auxvLen ≤ USER_VA_LIMIT) &&
  (pairs.all fun p => p.1 != 0#64) &&
  ((lookupAuxvFirst pairs 16#64 &&& 2228224#64) != 0#64) &&
  (if needStorageConc then
    (ps.memTags.get storageAddr).isConc &&
    (ps.fs.mem.read8 storageAddr == 0xff#8 || ps.fs.mem.read8 storageAddr == 1#8)
  else
    ps.guardedStatic.any (fun p => p.1 == storageAddr && p.2 == 1))

/-- Shared RW + RO + disjointness check for one RO slice against the 3 `verify_sig` RW regions. -/
@[expose, inline] def checkVerifySigRoIn (ps : Arm64PartialFastState)
    (frozenRanges : List FrozenRange) (storageAddr : BitVec 64)
    (ra : ResolvedAddr) (bs : List (BitVec 8)) : Bool :=
  let stackRa : ResolvedAddr := .static (ps.fs.sp - 9472#64)
  let storageRa : ResolvedAddr := .static storageAddr
  let errnoRa : ResolvedAddr := .static (ps.fs.tpidrEl0 - 0xa4#64)
  checkShadowReadableBytes ps frozenRanges ra bs &&
  resolvedDisjoint stackRa 9472 ra bs.length &&
  resolvedDisjoint storageRa 1 ra bs.length &&
  resolvedDisjoint errnoRa 4 ra bs.length

/-- `rfl_kernel`-checkable precondition for `PublicKey::verify_signature` (`stackNeed = 9472`). -/
@[expose] def checkHookPre_verifySig (ps : Arm64PartialFastState)
    (entryPc storageAddr libcAddr auxvPtr : BitVec 64)
    (frozenRanges : List FrozenRange)
    (pkBs msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (needStorageConc : Bool) : Bool :=
  checkVerifySigScalar ps entryPc storageAddr libcAddr auxvPtr pkBs msgBs sigBs pairs needStorageConc &&
  match resolveRegPtr ps Reg.x0 32,
        resolveRegPtr ps Reg.x1 msgBs.length,
        resolveRegPtr ps Reg.x3 sigBs.length with
  | some pkRa, some msgRa, some sigRa =>
    let stackRa : ResolvedAddr := .static (ps.fs.sp - 9472#64)
    let storageRa : ResolvedAddr := .static storageAddr
    let errnoRa : ResolvedAddr := .static (ps.fs.tpidrEl0 - 0xa4#64)
    checkShadowPermRw ps.fs.mem stackRa 9472 &&
    checkShadowPermRw ps.fs.mem storageRa 1 &&
    checkShadowPermRw ps.fs.mem errnoRa 4 &&
    resolvedDisjoint stackRa 9472 storageRa 1 &&
    resolvedDisjoint stackRa 9472 errnoRa 4 &&
    resolvedDisjoint storageRa 1 errnoRa 4 &&
    checkVerifySigRoIn ps frozenRanges storageAddr pkRa pkBs &&
    checkVerifySigRoIn ps frozenRanges storageAddr msgRa msgBs &&
    checkVerifySigRoIn ps frozenRanges storageAddr sigRa sigBs &&
    checkVerifySigRoIn ps frozenRanges storageAddr (.static (libcAddr + 8#64)) (Arm64.leBytes64 auxvPtr) &&
    checkVerifySigRoIn ps frozenRanges storageAddr (.static auxvPtr) (encodeAuxvPairs pairs)
  | _, _, _ => false

@[expose] def applyDhHook (ps : Arm64PartialFastState) (expectedOut : List (BitVec 8)) :
    Option Arm64PartialFastState :=
  applySretHook ps 1808 32 expectedOut

@[expose] def applyDerivePkHook (ps : Arm64PartialFastState) (expectedOut : List (BitVec 8)) :
    Option Arm64PartialFastState :=
  applySretHook ps 1920 32 expectedOut

@[expose] def applyVerifySigHook (ps : Arm64PartialFastState) (storageAddr : BitVec 64)
    (retBool : Bool) : Arm64PartialFastState :=
  let ps' := ps.applyHookReturn (ps.fs.readReg64 Reg.x30)
    [{ reg := 0#5, val := if retBool then 1#64 else 0#64, tag := .conc }]
    []
    [(ps.fs.sp - 9472#64, 9472), (storageAddr, 1), (ps.fs.tpidrEl0 - 0xa4#64, 4)]
  let gs' :=
    if ps'.guardedStatic.any (fun p => p.1 == storageAddr && p.2 == 1) then
      ps'.guardedStatic
    else
      (storageAddr, 1) :: ps'.guardedStatic
  ps'.withGuardedStatic gs'

@[expose] def runElfHookDhLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (skBs pkBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut)
    (fun ps1 => applyDhHook ps1 expectedOut)

@[expose] def runElfHookDerivePkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (skBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut)
    (fun ps1 => applyDerivePkHook ps1 expectedOut)

@[expose] def runElfHookVerifySigLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc storageAddr libcAddr auxvPtr : BitVec 64)
    (frozenRanges : List FrozenRange) (pkBs msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64)) (retBool needStorageConc : Bool) :
    Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs needStorageConc)
    (fun ps1 => some (applyVerifySigHook ps1 storageAddr retBool))

/-! ## 3. Soundness Lemmas for Low-Level Precondition Checkers (Shared API) -/

@[expose] def StaticMappedIfStatic (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (len : Nat) : Prop :=
  ra.isStatic = true → ∀ k < len, (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true

private theorem bv64_add_succ (a : BitVec 64) (k : Nat) :
    (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_add_sub_toNat_eq {b a : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem bv64_add_add_ofNat (a b : BitVec 64) (k : Nat) :
    (a + b) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (b.toNat + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem mem_allPerm_index {m : Memory} {pred : Option Perm → Bool} :
    ∀ {n : Nat} {base : BitVec 64},
      m.allPerm pred base n = true →
      ∀ i, i < n → pred (m.perm (base + BitVec.ofNat 64 i)) = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, h, i, hi => by
    unfold Mem.allPerm at h; simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [BitVec.add_zero] using h.1
    | succ i' =>
      have ih := mem_allPerm_index h.2 i' (by omega)
      rwa [bv64_add_succ] at ih

private theorem perm_mapped_of_r {op : Option Perm} (hr : op.r = true) : op.mapped = true := by
  cases op with
  | none => cases hr
  | some _ => rfl

private theorem byteTag_eq_conc_of_isConc {t : ByteTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> first | rfl | cases h

theorem execStatus_eq_running_of_beq {st : ExecStatus}
    (h : (st == .Running) = true) : st = .Running := by
  cases st <;> first | rfl | cases h

theorem resolveRegPtr_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {r : Reg} {len : Nat} {ra : ResolvedAddr}
    (hres : resolveRegPtr ps r len = some ra) :
    ra.shadowEa = ps.fs.readReg64 r ∧
    ra.realEa ρ = s.readReg64 r ∧
    ps.ResolvedAddrValid len ra :=
  ps.resolvePtr_sound hres (hag.readReg64_agrees r)

theorem static_resolvedAddrValid {ps : Arm64PartialFastState} {a : BitVec 64} {len : Nat}
    (hpos : 0 < len) (hlim : a.toNat + len ≤ USER_VA_LIMIT) :
    ps.ResolvedAddrValid len (.static a) :=
  ⟨by omega, hlim⟩

theorem stack_resolvedAddrValid {ps : Arm64PartialFastState} {cap : Nat}
    (hpos : 0 < cap) (hge : cap ≤ ps.fs.sp.toNat) (hlim : ps.fs.sp.toNat ≤ USER_VA_LIMIT) :
    ps.ResolvedAddrValid cap (.static (ps.fs.sp - BitVec.ofNat 64 cap)) := by
  have hsp := ps.fs.sp.isLt
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hsub : (ps.fs.sp - BitVec.ofNat 64 cap).toNat = ps.fs.sp.toNat - cap := by
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]; exact hge)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
  exact ⟨by omega, by omega⟩

theorem resolved_realEa_bounds {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {len : Nat}
    (hv : ps.ResolvedAddrValid len ra) :
    (ra.realEa ρ).toNat + len ≤ USER_VA_LIMIT := by
  cases ra with
  | static _ => exact hv.2
  | rel _ off _ =>
    rcases hv with ⟨_, r, hlu, hact, hle⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu; subst hid
    have hrb := (hag.placementOk.2.2.2.2.1 r hmem hact).2.2.2.2.2
    have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
      unfold USER_VA_LIMIT at hrb; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    dsimp only [ResolvedAddr.realEa]; omega

theorem resolved_realEa_noWrap {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {len : Nat}
    (hv : ps.ResolvedAddrValid len ra) :
    (ra.realEa ρ).toNat + len ≤ 2 ^ 64 := by
  have h := resolved_realEa_bounds hag hv; unfold USER_VA_LIMIT at h; omega

theorem inRange_bounds_of_noWrap {base a : BitVec 64} {len : Nat}
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) (ha : inRange base len a = true) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len :=
  (inRange_iff_noWrap hnoWrap a).mp ha

theorem stackRange_iff_bounds {sp a : BitVec 64} {cap : Nat} (hge : cap ≤ sp.toNat) :
    stackRange sp cap a = true ↔ sp.toNat - cap ≤ a.toNat ∧ a.toNat < sp.toNat :=
  stackRange_iff hge a

theorem read8_of_readBytes_eq {m : Memory} :
    ∀ {n : Nat} {base : BitVec 64} {bs : List (BitVec 8)},
      m.readBytes base n = bs →
      ∀ k (hk : k < bs.length), m.read8 (base + BitVec.ofNat 64 k) = bs[k]'hk
  | 0, _, bs, h, _, hk => by subst h; cases hk
  | n + 1, base, bs, h, k, hk => by
    subst h
    cases k with
    | zero => simp [Mem.readBytes]
    | succ k' =>
      have hk' : k' < (m.readBytes (base + 1#64) n).length := by simpa [Mem.readBytes] using hk
      have ih := read8_of_readBytes_eq (m := m) (n := n) (base := base + 1#64) rfl k' hk'
      rw [bv64_add_succ] at ih
      simpa [Mem.readBytes] using ih

theorem checkShadowPermRw_shadow {fm : FastMem} (hs : fm.PermSound)
    {ra : ResolvedAddr} {len : Nat} (h : checkShadowPermRw fm ra len = true) :
    ∀ i, i < len → fm.perm (ra.shadowEa + BitVec.ofNat 64 i) = some Perm.rw := by
  unfold checkShadowPermRw at h; rw [FastMem.fastAllRw_eq hs] at h
  intro i hi
  have hi' := mem_allPerm_index h i hi
  rw [← FastMem.perm_eq] at hi'
  exact eq_of_beq hi'

theorem checkShadowPermRw_mapped {ps : Arm64PartialFastState} (hs : ps.fs.mem.PermSound)
    {ra : ResolvedAddr} {len : Nat} (h : checkShadowPermRw ps.fs.mem ra len = true) :
    StaticMappedIfStatic ps ra len := by
  intro _ i hi; rw [checkShadowPermRw_shadow hs h i hi]; rfl

theorem checkShadowPermRw_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {len : Nat}
    (hv : ps.ResolvedAddrValid len ra)
    (h : checkShadowPermRw ps.fs.mem ra len = true) :
    WritableRange s.mem (ra.realEa ρ) len := by
  have hsh := checkShadowPermRw_shadow hag.permSound h
  have hpt := hag.resolvedAddr_mem_agrees hv (checkShadowPermRw_mapped hag.permSound h)
  intro i hi; exact ⟨(hpt i hi).1.trans (hsh i hi), hag.actual_isLazyFree_false _⟩

/-- Pointwise `Perm.rw` extraction from `WritableRange` over any valid resolved address. -/
theorem perm_rw_of_inRange_resolved {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {ra : ResolvedAddr} {len : Nat}
    (hv : ps.ResolvedAddrValid len ra)
    (hrw : WritableRange s.mem (ra.realEa ρ) len)
    {a : BitVec 64} (ha : inRange (ra.realEa ρ) len a = true) :
    s.mem.perm a = some Perm.rw := by
  have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv) ha
  have hp := (hrw (a.toNat - (ra.realEa ρ).toNat) (by omega)).1
  rwa [bv64_add_sub_toNat_eq hb.1] at hp

private theorem checkNonExecOrFrozenLoop_sound {fm : FastMem} {frozenRanges : List FrozenRange} :
    ∀ {n : Nat} {base : BitVec 64},
      checkNonExecOrFrozenLoop fm frozenRanges base n = true →
      ∀ i, i < n →
        (fm.perm (base + BitVec.ofNat 64 i)).x = false ∨
        inFrozenRanges frozenRanges (base + BitVec.ofNat 64 i) = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, h, i, hi => by
    unfold checkNonExecOrFrozenLoop at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero => simpa only [BitVec.add_zero] using h.1
    | succ i' =>
      have ih := checkNonExecOrFrozenLoop_sound h.2 i' (by omega)
      rwa [bv64_add_succ] at ih

theorem checkShadowReadableBytes_mapped {ps : Arm64PartialFastState} (hs : ps.fs.mem.PermSound)
    {frozenRanges : List FrozenRange} {ra : ResolvedAddr} {bs : List (BitVec 8)}
    (h : checkShadowReadableBytes ps frozenRanges ra bs = true) :
    StaticMappedIfStatic ps ra bs.length := by
  unfold checkShadowReadableBytes at h; simp only [Bool.and_eq_true] at h
  have hcr := h.1.1.1
  unfold FastMem.fastCanRead at hcr; rw [FastMem.fastAllPerm_eq hs] at hcr
  intro _ i hi
  have hr := mem_allPerm_index hcr i hi
  rw [← FastMem.perm_eq] at hr
  exact perm_mapped_of_r hr

theorem checkShadowReadableBytes_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) {frozenRanges : List FrozenRange}
    {ra : ResolvedAddr} {bs : List (BitVec 8)}
    (hv : ps.ResolvedAddrValid bs.length ra)
    (h : checkShadowReadableBytes ps frozenRanges ra bs = true) :
    ReadableBytes s.mem (inFrozenRanges frozenRanges) (ra.realEa ρ) bs := by
  have hmap := checkShadowReadableBytes_mapped hag.permSound h
  unfold checkShadowReadableBytes at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hcr, hnx_or⟩, hconc⟩, hrb⟩ := h
  unfold FastMem.fastCanRead at hcr
  rw [FastMem.fastAllPerm_eq hag.permSound] at hcr
  rw [FastMem.readBytes_eq] at hrb
  have hpt := hag.resolvedAddr_mem_agrees hv hmap
  have hall_conc := PartialMemTags.isRangeAllConc_sound hconc
  intro i hi
  have hr_sh : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).r = true := by
    rw [FastMem.perm_eq]; exact mem_allPerm_index hcr i hi
  have hbt := (hpt i hi).2.2; rw [hall_conc i hi] at hbt
  have hread_sh : ps.fs.mem.read8 (ra.shadowEa + BitVec.ofNat 64 i) = bs[i]'hi := by
    rw [FastMem.read8_eq]; exact read8_of_readBytes_eq hrb i hi
  refine ⟨by rw [(hpt i hi).1, hr_sh], ?_, hag.actual_isLazyFree_false _, hbt.trans hread_sh⟩
  rcases hnx_or with hnx | ⟨hstat, hloop⟩
  · rw [FastMem.fastAllPerm_eq hag.permSound] at hnx
    have hnx_i := mem_allPerm_index hnx i hi
    simp only [Bool.not_eq_true'] at hnx_i; rw [← FastMem.perm_eq] at hnx_i
    exact Or.inl (by rw [(hpt i hi).1, hnx_i])
  · rcases checkNonExecOrFrozenLoop_sound hloop i hi with hnx_i | hfrz_i
    · exact Or.inl (by rw [(hpt i hi).1, hnx_i])
    · cases ra with
      | static _ => exact Or.inr hfrz_i
      | rel _ _ _ => cases hstat

private theorem resolved_static_disj_rel {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : State} (hag : ps.Agrees ρ s)
    {a1 : BitVec 64} {len1 : Nat} {id2 : Nat} {off2 sa2 : BitVec 64} {len2 : Nat}
    (hv1 : ps.ResolvedAddrValid len1 (.static a1))
    (hv2 : ps.ResolvedAddrValid len2 (.rel id2 off2 sa2))
    (hmap1 : ∀ i < len1, (ps.fs.mem.perm (a1 + BitVec.ofNat 64 i)).mapped = true)
    {a : BitVec 64} (h1 : inRange a1 len1 a = true) (h2 : inRange (ρ id2 + off2) len2 a = true) :
    False := by
  have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv1) h1
  have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv2) h2
  dsimp only [ResolvedAddr.realEa] at hb1 hb2
  rcases hv2 with ⟨_, r, hlu, hact, hle⟩
  obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu; subst hid
  have hrb := (hag.placementOk.2.2.2.2.1 r hmem hact).2.2.2.2.2
  have hadd2 : (ρ r.id + off2).toNat = (ρ r.id).toNat + off2.toNat := by
    unfold USER_VA_LIMIT at hrb; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hm_true : (ps.fs.mem.perm a).mapped = true := by
    rw [← bv64_add_sub_toNat_eq hb1.1]; exact hmap1 _ (by omega)
  have hm_none := hag.relDisjointStatic r hmem hact (a.toNat - (ρ r.id).toNat) (by omega)
  rw [bv64_add_sub_toNat_eq (by omega)] at hm_none
  rw [hm_none] at hm_true; cases hm_true

theorem resolvedDisjoint_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {ra1 ra2 : ResolvedAddr} {len1 len2 : Nat}
    (hv1 : ps.ResolvedAddrValid len1 ra1) (hv2 : ps.ResolvedAddrValid len2 ra2)
    (hmap1 : StaticMappedIfStatic ps ra1 len1) (hmap2 : StaticMappedIfStatic ps ra2 len2)
    (hdisj : resolvedDisjoint ra1 len1 ra2 len2 = true) :
    ∀ a : BitVec 64,
      inRange (ra1.realEa ρ) len1 a = true →
      inRange (ra2.realEa ρ) len2 a = false := by
  intro a h1
  cases h2 : inRange (ra2.realEa ρ) len2 a with
  | false => rfl
  | true =>
    exfalso
    cases ra1 with
    | static _ =>
      cases ra2 with
      | static _ =>
        have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv1) h1
        have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv2) h2
        have hd := of_decide_eq_true hdisj
        dsimp only [ResolvedAddr.realEa] at hb1 hb2; omega
      | rel _ _ _ => exact resolved_static_disj_rel hag hv1 hv2 (hmap1 rfl) h1 h2
    | rel _ off1 _ =>
      cases ra2 with
      | static _ => exact resolved_static_disj_rel hag hv2 hv1 (hmap2 rfl) h2 h1
      | rel _ off2 _ =>
        have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv1) h1
        have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv2) h2
        rcases hv1 with ⟨_, r1, hlu1, hact1, hle1⟩
        rcases hv2 with ⟨_, r2, hlu2, hact2, hle2⟩
        obtain ⟨hm1, hid1⟩ := lookupMmapRegion_mem hlu1; subst hid1
        obtain ⟨hm2, hid2⟩ := lookupMmapRegion_mem hlu2; subst hid2
        have hrb1 := (hag.placementOk.2.2.2.2.1 r1 hm1 hact1).2.2.2.2.2
        have hrb2 := (hag.placementOk.2.2.2.2.1 r2 hm2 hact2).2.2.2.2.2
        have hadd1 : (ρ r1.id + off1).toNat = (ρ r1.id).toNat + off1.toNat := by
          unfold USER_VA_LIMIT at hrb1; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hadd2 : (ρ r2.id + off2).toNat = (ρ r2.id).toNat + off2.toNat := by
          unfold USER_VA_LIMIT at hrb2; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        dsimp only [ResolvedAddr.realEa] at hb1 hb2
        dsimp only [resolvedDisjoint] at hdisj
        by_cases heq : r1.id = r2.id
        · simp [heq] at hdisj; rw [heq] at hadd1 hb1; omega
        · have hrel_d := hag.placementOk.2.2.2.2.2 r1 hm1 r2 hm2 hact1 hact2 heq; omega

theorem resolvedOverlapsGuarded_static (ps : Arm64PartialFastState) (addr : BitVec 64) (len : Nat) :
    ps.resolvedOverlapsGuarded (.static addr) len = overlapsGuarded ps.guardedStatic addr len := by
  cases h : ps.guardedStatic <;>
    simp [Arm64PartialFastState.resolvedOverlapsGuarded, h, ResolvedAddr.isStatic,
      ResolvedAddr.shadowEa]

theorem guarded_not_in_range {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} {len : Nat}
    (hv : ps.ResolvedAddrValid len ra)
    (hno : ps.resolvedOverlapsGuarded ra len = false)
    {p : BitVec 64 × Nat} (hp : p ∈ ps.guardedStatic) {a : BitVec 64}
    (ha : inAddrRange p.1 p.2 a = true) :
    inRange (ra.realEa ρ) len a = false := by
  cases ra with
  | static _ =>
    rw [resolvedOverlapsGuarded_static] at hno
    have hlim_p : p.1.toNat + p.2 ≤ 2 ^ 64 := by
      have := (hgm p hp).1; unfold USER_VA_LIMIT at this; omega
    exact overlapsGuarded_false_not_inAddrRange hno (resolved_realEa_noWrap hag hv) p hp hlim_p a ha
  | rel id off _ =>
    cases hin : inRange (ρ id + off) len a with
    | false => exact hin
    | true =>
      exfalso
      have hmap_a : (ps.fs.mem.perm a).mapped = true := (hgm p hp).2 a ha
      have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hv) hin
      dsimp only [ResolvedAddr.realEa] at hb
      rcases hv with ⟨_, r, hlu, hact, hle⟩
      obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu; subst hid
      have hrb := (hag.placementOk.2.2.2.2.1 r hmem hact).2.2.2.2.2
      have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
        unfold USER_VA_LIMIT at hrb; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hnone := hag.relDisjointStatic r hmem hact (a.toNat - (ρ r.id).toNat) (by omega)
      rw [bv64_add_sub_toNat_eq (by omega)] at hnone
      rw [hnone] at hmap_a; cases hmap_a

theorem writableDom_false_of_gap {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s0 : State}
    {w : BitVec 64 → Bool} (hag : ps.Agrees ρ s0)
    (hw_rw : ∀ a, w a = true → s0.mem.perm a = some Perm.rw) :
    ∀ a : BitVec 64, ps.staticLoEnd ≤ a.toNat → a.toNat < ps.staticHiStart →
      (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) → w a = false := by
  intro a hlo hhi hno
  cases hw : w a with
  | false => rfl
  | true =>
    have hcell := hag.gapUnmapped a hlo hhi hno
    have hp := hw_rw a hw
    simp [Mem.perm, hcell] at hp

theorem shadowMapsTo_inRange_real_imp_shadow {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s0 : State}
    (hag : ps.Agrees ρ s0) {raW : ResolvedAddr} {len : Nat}
    (hval : ps.ResolvedAddrValid len raW)
    (hmap : StaticMappedIfStatic ps raW len)
    {sa ra : BitVec 64} (hsm : ShadowMapsTo ρ ps sa ra)
    (hin : inRange (raW.realEa ρ) len ra = true) :
    inAddrRange raW.shadowEa len sa = true := by
  have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag hval) hin
  rcases hsm with ⟨rfl, _, hno⟩ | ⟨r, hr, hact, off', hoff', rfl, rfl⟩
  · cases raW with
    | static _ => exact hin
    | rel _ off0 _ =>
      exfalso
      rcases hval with ⟨_, r0, hlu0, hact0, hle0⟩
      obtain ⟨hmem0, hid0⟩ := lookupMmapRegion_mem hlu0; subst hid0
      have hrb0 := (hag.placementOk.2.2.2.2.1 r0 hmem0 hact0).2.2.2.2.2
      have hadd0 : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
        unfold USER_VA_LIMIT at hrb0; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only [ResolvedAddr.realEa] at hb
      exact hno r0 hmem0 ⟨hact0, by omega, by omega⟩
  · cases raW with
    | static _ =>
      exfalso; dsimp only [ResolvedAddr.realEa] at hb
      have hmp : (ps.fs.mem.perm (ρ r.id + BitVec.ofNat 64 off')).mapped = true := by
        rw [← bv64_add_sub_toNat_eq hb.1]; exact hmap rfl _ (by omega)
      rw [hag.relDisjointStatic r hr hact off' hoff'] at hmp; cases hmp
    | rel _ off0 _ =>
      rcases hval with ⟨rfl, r0, hlu0, hact0, hle0⟩
      obtain ⟨hmem0, hid0⟩ := lookupMmapRegion_mem hlu0; subst hid0
      have hrb := (hag.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
      have hrb0 := (hag.placementOk.2.2.2.2.1 r0 hmem0 hact0).2.2.2.2.2
      have hadd_r := MmapPlacementOk.realAdd_toNat_of_lt hag.placementOk hr hact hoff'
      have hadd0 : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
        unfold USER_VA_LIMIT at hrb0; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only [ResolvedAddr.realEa] at hb
      have hid_eq : r0.id = r.id := by
        by_contra hne
        have hd := hag.placementOk.2.2.2.2.2 r0 hmem0 r hr hact0 hact hne; omega
      have hr_eq : r0 = r := by
        have hlu_r := lookupMmapRegion_of_mem_pairwise hag.mmapsWf.2 hr
        rw [← hid_eq, hlu0] at hlu_r; exact Option.some.inj hlu_r
      subst r0
      have hlen_lt : len ≤ 2 ^ 64 := by
        have hrv := (hag.mmapsWf.1 r hr).2.2.2; unfold MAX_MMAP_LEN at hrv; omega
      have hsa_eq : r.shadowBase + BitVec.ofNat 64 off' =
          (shadowBaseOfId r.id + off0) + BitVec.ofNat 64 (off' - off0.toNat) := by
        dsimp only [MmapRegion.shadowBase]
        rw [bv64_add_add_ofNat, Nat.add_sub_of_le (by omega)]
      rw [hsa_eq, inAddrRange_iff]
      have hsub : ((shadowBaseOfId r.id + off0) + BitVec.ofNat 64 (off' - off0.toNat) -
          (shadowBaseOfId r.id + off0)).toNat = off' - off0.toNat := by
        rw [BitVec.add_comm (shadowBaseOfId r.id + off0), BitVec.add_sub_cancel,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [ResolvedAddr.shadowEa]; omega

/-- Reusable post-hook agreement combiner for single-`sret` AAPCS64 hooks. -/
theorem applyHookReturn_singleSret_agrees
    {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState} {s sf sf_sub : State}
    {keepDom : BitVec 64 → Bool}
    {stackNeed outLen : Nat} {sretRa : ResolvedAddr} {expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hrel : MaskedPostRel keepDom
      (fun a => inAddrRange (s.sp - BitVec.ofNat 64 stackNeed) stackNeed a ||
        inAddrRange (sretRa.realEa ρ) outLen a) s sf sf_sub)
    (hstatus : sf.status = .Running)
    (hpc : sf.pc = s.readReg64 Reg.x30)
    (hcs : CalleeSavedPreserved (MachineRegs.ofState s) (MachineRegs.ofState sf))
    (htp : sf.tpidrEl0 = s.tpidrEl0)
    (hrunEq : ps1.fs.status = .Running)
    (hexcl : ps1.fs.exclFails = [])
    (hlr : ps1.getGprTag Reg.x30 = .conc)
    (hout_len : expectedOut.length = outLen)
    (hstack_v : ps1.ResolvedAddrValid stackNeed (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)))
    (hsret_v : ps1.ResolvedAddrValid outLen sretRa)
    (hstack_rw_b : checkShadowPermRw ps1.fs.mem (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)) stackNeed = true)
    (hsret_rw_b : checkShadowPermRw ps1.fs.mem sretRa outLen = true)
    (hng_st : overlapsGuarded ps1.guardedStatic (ps1.fs.sp - BitVec.ofNat 64 stackNeed) stackNeed = false)
    (hng_sr : ps1.resolvedOverlapsGuarded sretRa outLen = false)
    (hrb : sf.mem.readBytes (sretRa.realEa ρ) outLen = expectedOut) :
    let ps2 := ps1.applyHookReturn (ps1.fs.readReg64 Reg.x30) []
      [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }]
      [(ps1.fs.sp - BitVec.ofNat 64 stackNeed, stackNeed)]
    ps2.Agrees ρ sf ∧
    GuardedStaticMapped ps2 ∧
    s.mem.KeepsFrozen sf.mem ∧
    GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
  have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
  have hsret_map := checkShadowPermRw_mapped hag.permSound hsret_rw_b
  have hstack_rw := checkShadowPermRw_sound hag hstack_v hstack_rw_b
  have hsret_rw := checkShadowPermRw_sound hag hsret_v hsret_rw_b
  have hw_rw : ∀ a, (inAddrRange (s.sp - BitVec.ofNat 64 stackNeed) stackNeed a ||
      inAddrRange (sretRa.realEa ρ) outLen a) = true → s.mem.perm a = some Perm.rw := by
    intro a hw
    rcases Bool.or_eq_true _ _ |>.mp hw with hst | hsr
    · rw [hag.sp] at hst; exact perm_rw_of_inRange_resolved hag hstack_v hstack_rw hst
    · exact perm_rw_of_inRange_resolved hag hsret_v hsret_rw hsr
  have hag' : (ps1.applyHookReturn (ps1.fs.readReg64 Reg.x30) []
      [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }]
      [(ps1.fs.sp - BitVec.ofNat 64 stackNeed, stackNeed)]).Agrees ρ sf :=
    Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel hag hrel
      (hstatus.trans (hag.status.trans hrunEq).symm)
      (hpc.trans (hag.readReg64_eq_of_conc hlr))
      hcs htp hexcl
      (writableDom_false_of_gap hag hw_rw)
      (fun _ hm _ => nomatch hm)
      (fun w hw => by
        rcases List.mem_singleton.mp hw with rfl
        exact ⟨sretRa, rfl, hout_len ▸ hsret_v, hout_len ▸ hsret_map, hout_len ▸ hrb⟩)
      (fun sa ra hsm hun hmw => by
        cases hw : (inAddrRange (s.sp - BitVec.ofNat 64 stackNeed) stackNeed ra ||
            inAddrRange (sretRa.realEa ρ) outLen ra) with
        | false => rfl
        | true =>
          exfalso
          rcases Bool.or_eq_true _ _ |>.mp hw with hst | hsr
          · rw [hag.sp] at hst
            have hin := shadowMapsTo_inRange_real_imp_shadow hag hstack_v hstack_map hsm hst
            dsimp only [ResolvedAddr.shadowEa] at hin; simp [hin] at hun
          · have hin := shadowMapsTo_inRange_real_imp_shadow hag hsret_v hsret_map hsm hsr
            simp [hout_len, hin] at hmw)
  have hgm' :=
    Arm64PartialFastState.applyHookReturn_guardedStaticMapped (ps1.fs.readReg64 Reg.x30) []
      [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }]
      [(ps1.fs.sp - BitVec.ofNat 64 stackNeed, stackNeed)] hgm
  have hgp : GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
    intro p hp a ha
    apply hrel.mem_outside a
    have hst_f : inAddrRange (s.sp - BitVec.ofNat 64 stackNeed) stackNeed a = false := by
      rw [hag.sp]
      exact guarded_not_in_range hag hgm hstack_v
        ((resolvedOverlapsGuarded_static ps1 _ _).trans hng_st) hp ha
    have hsr_f : inAddrRange (sretRa.realEa ρ) outLen a = false :=
      guarded_not_in_range hag hgm hsret_v hng_sr hp ha
    simp [hst_f, hsr_f]
  exact ⟨hag', hgm', hrel.keeps_frozen, hgp⟩

/-! ## 4. Generic Single-`sret` Partial-Hook Bridges (1 / 2 / 3 RO Inputs) -/

theorem applySretHook_guardedStatic {ps1 ps2 : Arm64PartialFastState}
    {stackNeed outLen : Nat} {expectedOut : List (BitVec 8)}
    (happly : applySretHook ps1 stackNeed outLen expectedOut = some ps2) :
    ps2.guardedStatic = ps1.guardedStatic := by
  unfold applySretHook at happly
  cases hsret : resolveRegPtr ps1 Reg.x8 outLen with
  | none => rw [hsret] at happly; nomatch happly
  | some _ =>
    rw [hsret] at happly; injection happly with h; subst h
    exact Arm64PartialFastState.applyHookReturn_guardedStatic ..

private theorem checkSretRoIn_sound {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState} {s : State}
    {frozenRanges : List FrozenRange} {stackNeed outLen inLen : Nat}
    {sretRa inRa : ResolvedAddr} {inBs : List (BitVec 8)}
    (hag : ps1.Agrees ρ s)
    (hstack_v : ps1.ResolvedAddrValid stackNeed (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)))
    (hsret_v : ps1.ResolvedAddrValid outLen sretRa)
    (hin_v : ps1.ResolvedAddrValid inLen inRa)
    (hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)) stackNeed)
    (hsret_map : StaticMappedIfStatic ps1 sretRa outLen)
    (hin_len : inBs.length = inLen)
    (hchk : checkSretRoIn ps1 frozenRanges stackNeed outLen inLen sretRa inRa inBs = true) :
    ReadableBytes s.mem (inFrozenRanges frozenRanges) (inRa.realEa ρ) inBs ∧
    (∀ a, (stackRange s.sp stackNeed a || inRange (sretRa.realEa ρ) outLen a) = true →
      inRange (inRa.realEa ρ) inLen a = false) := by
  unfold checkSretRoIn at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hrd_b, hd_st⟩, hd_sr⟩ := hchk
  have hin_map : StaticMappedIfStatic ps1 inRa inLen :=
    hin_len ▸ checkShadowReadableBytes_mapped hag.permSound hrd_b
  refine ⟨checkShadowReadableBytes_sound hag (hin_len.symm ▸ hin_v) hrd_b, fun a hw => ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp hw with hst | hsr
  · rw [hag.sp] at hst
    exact resolvedDisjoint_sound hag hstack_v hin_v hstack_map hin_map hd_st a hst
  · exact resolvedDisjoint_sound hag hsret_v hin_v hsret_map hin_map hd_sr a hsr

private theorem partial_sret_hook_base
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {entryPc : BitVec 64} {stackNeed outLen : Nat}
    {sretRa : ResolvedAddr} {expectedOut : List (BitVec 8)}
    (hstack_pos : 0 < stackNeed)
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hcomm : checkSretHookPreCommon ps1 entryPc stackNeed outLen expectedOut = true)
    (hsret : resolveRegPtr ps1 Reg.x8 outLen = some sretRa)
    (hbase : checkSretOutBase ps1 stackNeed outLen sretRa = true)
    (happly : applySretHook ps1 stackNeed outLen expectedOut = some ps2)
    (hrule :
      s.status = .Running → s.pc = entryPc →
      s.sp.toNat % 16 = 0 → stackNeed ≤ s.sp.toNat →
      s.readReg64 Reg.x8 = sretRa.realEa ρ →
      (sretRa.realEa ρ).toNat + outLen ≤ 2 ^ 64 →
      WritableRange s.mem (s.sp - BitVec.ofNat 64 stackNeed) stackNeed →
      WritableRange s.mem (sretRa.realEa ρ) outLen →
      (∀ a, stackRange s.sp stackNeed a = true → inRange (sretRa.realEa ρ) outLen a = false) →
      StaticMappedIfStatic ps1 (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)) stackNeed →
      StaticMappedIfStatic ps1 sretRa outLen →
      ps1.ResolvedAddrValid stackNeed (.static (ps1.fs.sp - BitVec.ofNat 64 stackNeed)) →
      ps1.ResolvedAddrValid outLen sretRa →
      StepReaches Program.pureMem (fun sf =>
        StageHookPost (fun a => stackRange s.sp stackNeed a || inRange (sretRa.realEa ρ) outLen a)
          (s.readReg64 Reg.x30) s sf ∧
        sf.mem.readBytes (sretRa.realEa ρ) outLen = expectedOut) s) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkSretHookPreCommon at hcomm
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomm
  obtain ⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hsp16⟩, hsp_ge⟩, hsp_lim⟩, hout_len⟩ := hcomm
  unfold checkSretOutBase at hbase
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbase
  obtain ⟨⟨⟨⟨hstack_rw_b, hsret_rw_b⟩, hd_st_sr⟩, hng_st⟩, hng_sr⟩ := hbase
  unfold applySretHook at happly; rw [hsret] at happly
  injection happly with hps2_eq; subst hps2_eq
  have hrunEq := execStatus_eq_running_of_beq hrun
  have hexcl := List.isEmpty_iff.mp hexcl_b
  obtain ⟨_, hsret_re, hsret_v⟩ := resolveRegPtr_sound hag hsret
  have hstack_v := stack_resolvedAddrValid hstack_pos hsp_ge hsp_lim
  have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
  have hsret_map := checkShadowPermRw_mapped hag.permSound hsret_rw_b
  have hreach := hrule
    (hag.status.trans hrunEq) (hag.pc.trans hpc_sh)
    (by rw [hag.sp]; exact hsp16) (by rw [hag.sp]; exact hsp_ge)
    hsret_re.symm (resolved_realEa_noWrap hag hsret_v)
    (by rw [hag.sp]; exact checkShadowPermRw_sound hag hstack_v hstack_rw_b)
    (checkShadowPermRw_sound hag hsret_v hsret_rw_b)
    (fun a ha => by
      rw [hag.sp] at ha
      exact resolvedDisjoint_sound hag hstack_v hsret_v hstack_map hsret_map hd_st_sr a ha)
    hstack_map hsret_map hstack_v hsret_v
  refine stepReaches_mono ?_ hreach
  intro sf ⟨hpost, hrb⟩
  exact applyHookReturn_singleSret_agrees hag hgm hpost.toMaskedPostRel
    hpost.status_eq hpost.pc_eq hpost.calleeSaved hpost.tpidrEl0_eq
    hrunEq hexcl hlr hout_len hstack_v hsret_v hstack_rw_b hsret_rw_b hng_st hng_sr hrb

/-- Generic turnkey bridge for 1-input (`x0` → `x8`) single-`sret` hooks. -/
theorem partial_sret_hook_1
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {entryPc : BitVec 64} {stackNeed in0Len outLen : Nat}
    {frozenRanges : List FrozenRange} {in0Bs expectedOut : List (BitVec 8)}
    (hstack_pos : 0 < stackNeed)
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkSretHookPre1 ps1 entryPc stackNeed in0Len outLen frozenRanges in0Bs expectedOut = true)
    (happly : applySretHook ps1 stackNeed outLen expectedOut = some ps2)
    (hrule : ∀ (in0Ptr sretPtr : BitVec 64),
      s.status = .Running → s.pc = entryPc →
      s.sp.toNat % 16 = 0 → stackNeed ≤ s.sp.toNat →
      s.readReg64 Reg.x0 = in0Ptr → s.readReg64 Reg.x8 = sretPtr →
      in0Bs.length = in0Len →
      in0Ptr.toNat + in0Len ≤ 2 ^ 64 → sretPtr.toNat + outLen ≤ 2 ^ 64 →
      WritableRange s.mem (s.sp - BitVec.ofNat 64 stackNeed) stackNeed →
      WritableRange s.mem sretPtr outLen →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in0Ptr in0Bs →
      (∀ a, stackRange s.sp stackNeed a = true → inRange sretPtr outLen a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in0Ptr in0Len a = false) →
      StepReaches Program.pureMem (fun sf =>
        StageHookPost (fun a => stackRange s.sp stackNeed a || inRange sretPtr outLen a)
          (s.readReg64 Reg.x30) s sf ∧
        sf.mem.readBytes sretPtr outLen = expectedOut) s) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkSretHookPre1 at hpre
  simp only [Bool.and_eq_true, beq_iff_eq] at hpre
  obtain ⟨⟨hcomm, hin0_len⟩, hrest⟩ := hpre
  cases h0 : resolveRegPtr ps1 Reg.x0 in0Len with
  | none => rw [h0] at hrest; cases hrest
  | some ra0 =>
    cases hsret : resolveRegPtr ps1 Reg.x8 outLen with
    | none => rw [h0, hsret] at hrest; cases hrest
    | some sretRa =>
      rw [h0, hsret] at hrest; simp only [Bool.and_eq_true] at hrest
      obtain ⟨hbase, hin0_chk⟩ := hrest
      obtain ⟨_, h0_re, h0_v⟩ := resolveRegPtr_sound hag h0
      refine partial_sret_hook_base hstack_pos hag hgm hcomm hsret hbase happly
        fun hrun hpc hsp16 hsp_ge hsret_re hsret_nw hstack_rw hsret_rw hd_st_sr hstack_map hsret_map hstack_v hsret_v => ?_
      obtain ⟨h0_rd, h0_disj⟩ :=
        checkSretRoIn_sound hag hstack_v hsret_v h0_v hstack_map hsret_map hin0_len hin0_chk
      exact hrule (ra0.realEa ρ) (sretRa.realEa ρ) hrun hpc hsp16 hsp_ge h0_re.symm hsret_re
        hin0_len (resolved_realEa_noWrap hag h0_v) hsret_nw hstack_rw hsret_rw h0_rd hd_st_sr h0_disj

/-- Generic turnkey bridge for 2-input (`x0`, `x1` → `x8`) single-`sret` hooks. -/
theorem partial_sret_hook_2
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {entryPc : BitVec 64} {stackNeed in0Len in1Len outLen : Nat}
    {frozenRanges : List FrozenRange} {in0Bs in1Bs expectedOut : List (BitVec 8)}
    (hstack_pos : 0 < stackNeed)
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkSretHookPre2 ps1 entryPc stackNeed in0Len in1Len outLen frozenRanges in0Bs in1Bs expectedOut = true)
    (happly : applySretHook ps1 stackNeed outLen expectedOut = some ps2)
    (hrule : ∀ (in0Ptr in1Ptr sretPtr : BitVec 64),
      s.status = .Running → s.pc = entryPc →
      s.sp.toNat % 16 = 0 → stackNeed ≤ s.sp.toNat →
      s.readReg64 Reg.x0 = in0Ptr → s.readReg64 Reg.x1 = in1Ptr → s.readReg64 Reg.x8 = sretPtr →
      in0Bs.length = in0Len → in1Bs.length = in1Len →
      in0Ptr.toNat + in0Len ≤ 2 ^ 64 → in1Ptr.toNat + in1Len ≤ 2 ^ 64 →
      sretPtr.toNat + outLen ≤ 2 ^ 64 →
      WritableRange s.mem (s.sp - BitVec.ofNat 64 stackNeed) stackNeed →
      WritableRange s.mem sretPtr outLen →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in0Ptr in0Bs →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in1Ptr in1Bs →
      (∀ a, stackRange s.sp stackNeed a = true → inRange sretPtr outLen a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in0Ptr in0Len a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in1Ptr in1Len a = false) →
      StepReaches Program.pureMem (fun sf =>
        StageHookPost (fun a => stackRange s.sp stackNeed a || inRange sretPtr outLen a)
          (s.readReg64 Reg.x30) s sf ∧
        sf.mem.readBytes sretPtr outLen = expectedOut) s) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkSretHookPre2 at hpre
  simp only [Bool.and_eq_true, beq_iff_eq] at hpre
  obtain ⟨⟨⟨hcomm, hin0_len⟩, hin1_len⟩, hrest⟩ := hpre
  cases h0 : resolveRegPtr ps1 Reg.x0 in0Len with
  | none => rw [h0] at hrest; cases hrest
  | some ra0 =>
    cases h1 : resolveRegPtr ps1 Reg.x1 in1Len with
    | none => rw [h0, h1] at hrest; cases hrest
    | some ra1 =>
      cases hsret : resolveRegPtr ps1 Reg.x8 outLen with
      | none => rw [h0, h1, hsret] at hrest; cases hrest
      | some sretRa =>
        rw [h0, h1, hsret] at hrest; simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨hbase, hin0_chk⟩, hin1_chk⟩ := hrest
        obtain ⟨_, h0_re, h0_v⟩ := resolveRegPtr_sound hag h0
        obtain ⟨_, h1_re, h1_v⟩ := resolveRegPtr_sound hag h1
        refine partial_sret_hook_base hstack_pos hag hgm hcomm hsret hbase happly
          fun hrun hpc hsp16 hsp_ge hsret_re hsret_nw hstack_rw hsret_rw hd_st_sr hstack_map hsret_map hstack_v hsret_v => ?_
        obtain ⟨h0_rd, h0_disj⟩ :=
          checkSretRoIn_sound hag hstack_v hsret_v h0_v hstack_map hsret_map hin0_len hin0_chk
        obtain ⟨h1_rd, h1_disj⟩ :=
          checkSretRoIn_sound hag hstack_v hsret_v h1_v hstack_map hsret_map hin1_len hin1_chk
        exact hrule (ra0.realEa ρ) (ra1.realEa ρ) (sretRa.realEa ρ) hrun hpc hsp16 hsp_ge
          h0_re.symm h1_re.symm hsret_re hin0_len hin1_len
          (resolved_realEa_noWrap hag h0_v) (resolved_realEa_noWrap hag h1_v) hsret_nw
          hstack_rw hsret_rw h0_rd h1_rd hd_st_sr h0_disj h1_disj

/-- Generic turnkey bridge for 3-input (`x0`, `x1`, `x2` → `x8`) single-`sret` hooks. -/
theorem partial_sret_hook_3
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {entryPc : BitVec 64} {stackNeed in0Len in1Len in2Len outLen : Nat}
    {frozenRanges : List FrozenRange} {in0Bs in1Bs in2Bs expectedOut : List (BitVec 8)}
    (hstack_pos : 0 < stackNeed)
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkSretHookPre3 ps1 entryPc stackNeed in0Len in1Len in2Len outLen frozenRanges
      in0Bs in1Bs in2Bs expectedOut = true)
    (happly : applySretHook ps1 stackNeed outLen expectedOut = some ps2)
    (hrule : ∀ (in0Ptr in1Ptr in2Ptr sretPtr : BitVec 64),
      s.status = .Running → s.pc = entryPc →
      s.sp.toNat % 16 = 0 → stackNeed ≤ s.sp.toNat →
      s.readReg64 Reg.x0 = in0Ptr → s.readReg64 Reg.x1 = in1Ptr →
      s.readReg64 Reg.x2 = in2Ptr → s.readReg64 Reg.x8 = sretPtr →
      in0Bs.length = in0Len → in1Bs.length = in1Len → in2Bs.length = in2Len →
      in0Ptr.toNat + in0Len ≤ 2 ^ 64 → in1Ptr.toNat + in1Len ≤ 2 ^ 64 →
      in2Ptr.toNat + in2Len ≤ 2 ^ 64 → sretPtr.toNat + outLen ≤ 2 ^ 64 →
      WritableRange s.mem (s.sp - BitVec.ofNat 64 stackNeed) stackNeed →
      WritableRange s.mem sretPtr outLen →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in0Ptr in0Bs →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in1Ptr in1Bs →
      ReadableBytes s.mem (inFrozenRanges frozenRanges) in2Ptr in2Bs →
      (∀ a, stackRange s.sp stackNeed a = true → inRange sretPtr outLen a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in0Ptr in0Len a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in1Ptr in1Len a = false) →
      (∀ a, (stackRange s.sp stackNeed a || inRange sretPtr outLen a) = true →
        inRange in2Ptr in2Len a = false) →
      StepReaches Program.pureMem (fun sf =>
        StageHookPost (fun a => stackRange s.sp stackNeed a || inRange sretPtr outLen a)
          (s.readReg64 Reg.x30) s sf ∧
        sf.mem.readBytes sretPtr outLen = expectedOut) s) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkSretHookPre3 at hpre
  simp only [Bool.and_eq_true, beq_iff_eq] at hpre
  obtain ⟨⟨⟨⟨hcomm, hin0_len⟩, hin1_len⟩, hin2_len⟩, hrest⟩ := hpre
  cases h0 : resolveRegPtr ps1 Reg.x0 in0Len with
  | none => rw [h0] at hrest; cases hrest
  | some ra0 =>
    cases h1 : resolveRegPtr ps1 Reg.x1 in1Len with
    | none => rw [h0, h1] at hrest; cases hrest
    | some ra1 =>
      cases h2 : resolveRegPtr ps1 Reg.x2 in2Len with
      | none => rw [h0, h1, h2] at hrest; cases hrest
      | some ra2 =>
        cases hsret : resolveRegPtr ps1 Reg.x8 outLen with
        | none => rw [h0, h1, h2, hsret] at hrest; cases hrest
        | some sretRa =>
          rw [h0, h1, h2, hsret] at hrest; simp only [Bool.and_eq_true] at hrest
          obtain ⟨⟨⟨hbase, hin0_chk⟩, hin1_chk⟩, hin2_chk⟩ := hrest
          obtain ⟨_, h0_re, h0_v⟩ := resolveRegPtr_sound hag h0
          obtain ⟨_, h1_re, h1_v⟩ := resolveRegPtr_sound hag h1
          obtain ⟨_, h2_re, h2_v⟩ := resolveRegPtr_sound hag h2
          refine partial_sret_hook_base hstack_pos hag hgm hcomm hsret hbase happly
            fun hrun hpc hsp16 hsp_ge hsret_re hsret_nw hstack_rw hsret_rw hd_st_sr hstack_map hsret_map hstack_v hsret_v => ?_
          obtain ⟨h0_rd, h0_disj⟩ :=
            checkSretRoIn_sound hag hstack_v hsret_v h0_v hstack_map hsret_map hin0_len hin0_chk
          obtain ⟨h1_rd, h1_disj⟩ :=
            checkSretRoIn_sound hag hstack_v hsret_v h1_v hstack_map hsret_map hin1_len hin1_chk
          obtain ⟨h2_rd, h2_disj⟩ :=
            checkSretRoIn_sound hag hstack_v hsret_v h2_v hstack_map hsret_map hin2_len hin2_chk
          exact hrule (ra0.realEa ρ) (ra1.realEa ρ) (ra2.realEa ρ) (sretRa.realEa ρ)
            hrun hpc hsp16 hsp_ge h0_re.symm h1_re.symm h2_re.symm hsret_re
            hin0_len hin1_len hin2_len
            (resolved_realEa_noWrap hag h0_v) (resolved_realEa_noWrap hag h1_v)
            (resolved_realEa_noWrap hag h2_v) hsret_nw
            hstack_rw hsret_rw h0_rd h1_rd h2_rd hd_st_sr h0_disj h1_disj h2_disj

/-! ## 5. Turnkey Stage-1 `Arm64PartialFastState` Hook Transition Theorems -/

theorem partial_hook_x25519_dh
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut = true)
    (happly : applyDhHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = expectedOut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Curve25519Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_2 (by omega) hag hgm hpre happly fun
      skPtr pkPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx1 hx8 hsk_len hpk_len
      hsk_nw hpk_nw hsret_nw hstack_rw hsret_rw hsk_rd hpk_rd hd_st_sr hd_w_sk hd_w_pk => by
    rw [← hspec]
    exact hook_x25519_dh_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx1 hx8
      hsk_len hpk_len hsk_nw hpk_nw hsret_nw hstack_rw hsret_rw hsk_rd hpk_rd
      hd_st_sr hd_w_sk hd_w_pk hag.userVa hag.sigInv hfrozen hns_svc hpl hctx

theorem partial_hook_derive_pk
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut = true)
    (happly : applyDerivePkHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = expectedOut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Curve25519Placement pl) (hplExtra : ProtocolPlacementExtra pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_1 (by omega) hag hgm hpre happly fun
      skPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx8 hsk_len hsk_nw hsret_nw
      hstack_rw hsret_rw hsk_rd hd_st_sr hd_w_sk => by
    rw [← hspec]
    exact hook_derive_pk_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx8
      hsk_len hsk_nw hsret_nw hstack_rw hsret_rw hsk_rd hd_st_sr hd_w_sk
      hag.userVa hag.sigInv hfrozen hns_svc hpl hplExtra hctx

private theorem encodeAuxvPairs_length :
    ∀ pairs : List (BitVec 64 × BitVec 64), (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16
  | [] => by simp [encodeAuxvPairs, Arm64.leBytes64]
  | _ :: tl => by
    have ih := encodeAuxvPairs_length tl
    simp [encodeAuxvPairs, Arm64.leBytes64] at ih ⊢; omega

private theorem guardedStaticMapped_addStorageGuard {ps' : Arm64PartialFastState}
    {storageAddr : BitVec 64}
    (hgm : GuardedStaticMapped ps')
    (hlim : storageAddr.toNat + 1 ≤ USER_VA_LIMIT)
    (hmap : (ps'.fs.mem.perm storageAddr).mapped = true) :
    GuardedStaticMapped (ps'.withGuardedStatic
      (if ps'.guardedStatic.any (fun p => p.1 == storageAddr && p.2 == 1) then
        ps'.guardedStatic
      else (storageAddr, 1) :: ps'.guardedStatic)) := by
  by_cases hany : ps'.guardedStatic.any (fun p => p.1 == storageAddr && p.2 == 1) = true
  · simp only [hany, ↓reduceIte]; exact hgm
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    refine guardedStaticMapped_withGuardedStatic_cons hgm hlim fun a ha => ?_
    have ha_eq := (inRange_one_iff storageAddr a).mp ha; subst ha_eq; exact hmap

private theorem checkVerifySigRoIn_sound {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState}
    {s : State} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {storageAddr : BitVec 64} {ra : ResolvedAddr} {bs : List (BitVec 8)}
    (hag : ps1.Agrees ρ s) (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hstack_v : ps1.ResolvedAddrValid 9472 (.static (ps1.fs.sp - 9472#64)))
    (hst_v : ps1.ResolvedAddrValid 1 (.static storageAddr))
    (herr_v : ps1.ResolvedAddrValid 4 (.static (ps1.fs.tpidrEl0 - 0xa4#64)))
    (hra_v : ps1.ResolvedAddrValid bs.length ra)
    (hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - 9472#64)) 9472)
    (hst_map : StaticMappedIfStatic ps1 (.static storageAddr) 1)
    (herr_map : StaticMappedIfStatic ps1 (.static (ps1.fs.tpidrEl0 - 0xa4#64)) 4)
    (hchk : checkVerifySigRoIn ps1 frozenRanges storageAddr ra bs = true) :
    ReadableBytes s.mem (inFrozenRanges frozenRanges) (ra.realEa ρ) bs ∧
    (∀ a, verifySigWritableDom pl s.sp s.tpidrEl0 a = true →
      inRange (ra.realEa ρ) bs.length a = false) := by
  unfold checkVerifySigRoIn at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hrd, hd1⟩, hd2⟩, hd3⟩ := hchk
  have hra_map := checkShadowReadableBytes_mapped hag.permSound hrd
  refine ⟨checkShadowReadableBytes_sound hag hra_v hrd, fun a hw => ?_⟩
  simp only [verifySigWritableDom, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with (hst | heq_s) | herr
  · rw [hag.sp] at hst; exact resolvedDisjoint_sound hag hstack_v hra_v hstack_map hra_map hd1 a hst
  · rw [heq_s, hstorage_eq]
    exact resolvedDisjoint_sound hag hst_v hra_v hst_map hra_map hd2 storageAddr
      ((inRange_one_iff storageAddr storageAddr).mpr rfl)
  · rw [hag.tpidrEl0] at herr
    exact resolvedDisjoint_sound hag herr_v hra_v herr_map hra_map hd3 a herr

private theorem verifySig_post_agrees {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState}
    {s sf : State} {pl : LinkPlacement} {storageAddr : BitVec 64} {retBool : Bool}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hrunEq : ps1.fs.status = .Running) (hexcl : ps1.fs.exclFails = [])
    (hlr : ps1.getGprTag Reg.x30 = .conc) (hst_lim : storageAddr.toNat + 1 ≤ USER_VA_LIMIT)
    (hstack_v : ps1.ResolvedAddrValid 9472 (.static (ps1.fs.sp - 9472#64)))
    (hst_v : ps1.ResolvedAddrValid 1 (.static storageAddr))
    (herr_v : ps1.ResolvedAddrValid 4 (.static (ps1.fs.tpidrEl0 - 0xa4#64)))
    (hstack_rw_b : checkShadowPermRw ps1.fs.mem (.static (ps1.fs.sp - 9472#64)) 9472 = true)
    (hst_rw_b : checkShadowPermRw ps1.fs.mem (.static storageAddr) 1 = true)
    (herr_rw_b : checkShadowPermRw ps1.fs.mem (.static (ps1.fs.tpidrEl0 - 0xa4#64)) 4 = true)
    (hpost : Stage1HookPost (verifySigWritableDom pl s.sp s.tpidrEl0) s sf)
    (hx0_out : sf.readReg64 Reg.x0 = if retBool then 1#64 else 0#64) :
    (applyVerifySigHook ps1 storageAddr retBool).Agrees ρ sf ∧
    GuardedStaticMapped (applyVerifySigHook ps1 storageAddr retBool) := by
  have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
  have hst_map := checkShadowPermRw_mapped hag.permSound hst_rw_b
  have herr_map := checkShadowPermRw_mapped hag.permSound herr_rw_b
  have hstack_rw := checkShadowPermRw_sound hag hstack_v hstack_rw_b
  have hst_rw := checkShadowPermRw_sound hag hst_v hst_rw_b
  have herr_rw := checkShadowPermRw_sound hag herr_v herr_rw_b
  have hw_rw : ∀ a, verifySigWritableDom pl s.sp s.tpidrEl0 a = true →
      s.mem.perm a = some Perm.rw := by
    intro a hw
    simp only [verifySigWritableDom, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with (hst | heq_s) | herr
    · rw [hag.sp] at hst; exact perm_rw_of_inRange_resolved hag hstack_v hstack_rw hst
    · rw [heq_s, hstorage_eq]
      simpa only [ResolvedAddr.realEa, BitVec.add_zero] using (hst_rw 0 (by omega)).1
    · rw [hag.tpidrEl0] at herr; exact perm_rw_of_inRange_resolved hag herr_v herr_rw herr
  let nextPc := ps1.fs.readReg64 Reg.x30
  let regWrites : List HookRegWrite :=
    [{ reg := 0#5, val := if retBool then 1#64 else 0#64, tag := .conc }]
  let uninitRanges : List (BitVec 64 × Nat) :=
    [(ps1.fs.sp - 9472#64, 9472), (storageAddr, 1), (ps1.fs.tpidrEl0 - 0xa4#64, 4)]
  have hag0 : (ps1.applyHookReturn nextPc regWrites [] uninitRanges).Agrees ρ sf :=
    Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel hag hpost.toMaskedPostRel
      (hpost.status_eq.trans (hag.status.trans hrunEq).symm)
      (hpost.pc_eq.trans (hag.readReg64_eq_of_conc hlr))
      hpost.calleeSaved hpost.tpidrEl0_eq hexcl (writableDom_false_of_gap hag hw_rw)
      (fun w hw _ => by
        rcases List.mem_singleton.mp hw with rfl
        exact ⟨by simpa [RegTag.agrees, Arm64.CpuState.readReg64] using hx0_out, trivial⟩)
      (fun _ hm => nomatch hm)
      (fun sa ra hsm hun _ => by
        cases hw : verifySigWritableDom pl s.sp s.tpidrEl0 ra with
        | false => rfl
        | true =>
          exfalso
          simp only [verifySigWritableDom, Bool.or_eq_true, beq_iff_eq] at hw
          rcases hw with (hst | heq_s) | herr
          · rw [hag.sp] at hst
            have hin := shadowMapsTo_inRange_real_imp_shadow hag hstack_v hstack_map hsm hst
            dsimp only [ResolvedAddr.shadowEa] at hin; simp [uninitRanges, hin] at hun
          · have hin_st : inRange (ResolvedAddr.static storageAddr |>.realEa ρ) 1 ra = true := by
              rw [heq_s, hstorage_eq]; exact (inRange_one_iff storageAddr storageAddr).mpr rfl
            have hin := shadowMapsTo_inRange_real_imp_shadow hag hst_v hst_map hsm hin_st
            dsimp only [ResolvedAddr.shadowEa] at hin; simp [uninitRanges, hin] at hun
          · rw [hag.tpidrEl0] at herr
            have hin := shadowMapsTo_inRange_real_imp_shadow hag herr_v herr_map hsm herr
            dsimp only [ResolvedAddr.shadowEa] at hin; simp [uninitRanges, hin] at hun)
  have hgm0 := Arm64PartialFastState.applyHookReturn_guardedStaticMapped nextPc regWrites [] uninitRanges hgm
  refine ⟨agrees_withGuardedStatic hag0 _, guardedStaticMapped_addStorageGuard hgm0 hst_lim ?_⟩
  rw [Arm64PartialFastState.applyHookReturn_perm_eq]
  simpa only [ResolvedAddr.shadowEa, BitVec.add_zero] using hst_map rfl 0 (by omega)

theorem partial_hook_verify_sig
    {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs needStorageConc = true)
    (hpk_len : pkBs.length = 32)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hstorage_inv : needStorageConc = false → (storageAddr, 1) ∈ ps1.guardedStatic →
      s.mem.read8 storageAddr = 0xff#8 ∨ s.mem.read8 storageAddr = 1#8)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : VerifySigPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl) :
    let ps2 := applyVerifySigHook ps1 storageAddr retBool
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧ s.mem.KeepsFrozen sf.mem ∧
      (sf.mem.read8 storageAddr = 0xff#8 ∨ sf.mem.read8 storageAddr = 1#8)) s := by
  unfold checkHookPre_verifySig at hpre
  simp only [Bool.and_eq_true] at hpre
  obtain ⟨hscal, hrest⟩ := hpre
  unfold checkVerifySigScalar at hscal; dsimp only at hscal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hscal
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hx2_c⟩, hx4_c⟩, hx2_val⟩, hx4_val⟩,
    hsp16⟩, hsp_ge⟩, hsp_lim⟩, _⟩, hmsg_lt⟩, hsig_lt⟩, hst_lim⟩, herr_lim⟩, hlibc_lim⟩, hauxv_lim⟩,
    hauxv_nz_b⟩, hhw_b⟩, hst_chk⟩ := hscal
  cases hpk : resolveRegPtr ps1 Reg.x0 32 with
  | none => rw [hpk] at hrest; cases hrest
  | some pkRa =>
    cases hmsg : resolveRegPtr ps1 Reg.x1 msgBs.length with
    | none => rw [hpk, hmsg] at hrest; cases hrest
    | some msgRa =>
      cases hsig : resolveRegPtr ps1 Reg.x3 sigBs.length with
      | none => rw [hpk, hmsg, hsig] at hrest; cases hrest
      | some sigRa =>
        rw [hpk, hmsg, hsig] at hrest; dsimp only at hrest
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, hst_rw_b⟩, herr_rw_b⟩, hd_st_sto⟩, hd_st_err⟩, hd_sto_err⟩,
          hpk_chk⟩, hmsg_chk⟩, hsig_chk⟩, hlibc_chk⟩, hauxv_chk⟩ := hrest
        have hrunEq := execStatus_eq_running_of_beq hrun
        have hexcl := List.isEmpty_iff.mp hexcl_b
        obtain ⟨_, hpk_re, hpk_v⟩ := resolveRegPtr_sound hag hpk
        obtain ⟨_, hmsg_re, hmsg_v⟩ := resolveRegPtr_sound hag hmsg
        obtain ⟨_, hsig_re, hsig_v⟩ := resolveRegPtr_sound hag hsig
        have hstack_v := stack_resolvedAddrValid (by omega) hsp_ge hsp_lim
        have hst_v := static_resolvedAddrValid (ps := ps1) (by omega) hst_lim
        have herr_v := static_resolvedAddrValid (ps := ps1) (by omega) herr_lim
        have hlibc_v := static_resolvedAddrValid (ps := ps1) (by omega) hlibc_lim
        have hauxv_v := static_resolvedAddrValid (ps := ps1) (by omega) hauxv_lim
        have hlibc_len : (Arm64.leBytes64 auxvPtr).length = 8 := by simp [Arm64.leBytes64]
        have hauxv_len : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := encodeAuxvPairs_length pairs
        have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
        have hst_map := checkShadowPermRw_mapped hag.permSound hst_rw_b
        have herr_map := checkShadowPermRw_mapped hag.permSound herr_rw_b
        have hpk_v' : ps1.ResolvedAddrValid pkBs.length pkRa := hpk_len.symm ▸ hpk_v
        have hlibc_v' : ps1.ResolvedAddrValid (Arm64.leBytes64 auxvPtr).length (.static (libcAddr + 8#64)) :=
          hlibc_len.symm ▸ hlibc_v
        have hauxv_v' : ps1.ResolvedAddrValid (encodeAuxvPairs pairs).length (.static auxvPtr) :=
          hauxv_len.symm ▸ hauxv_v
        obtain ⟨hpk_rd, hpk_disj⟩ :=
          checkVerifySigRoIn_sound hag hstorage_eq hstack_v hst_v herr_v hpk_v' hstack_map hst_map herr_map hpk_chk
        obtain ⟨hmsg_rd, hmsg_disj⟩ :=
          checkVerifySigRoIn_sound hag hstorage_eq hstack_v hst_v herr_v hmsg_v hstack_map hst_map herr_map hmsg_chk
        obtain ⟨hsig_rd, hsig_disj⟩ :=
          checkVerifySigRoIn_sound hag hstorage_eq hstack_v hst_v herr_v hsig_v hstack_map hst_map herr_map hsig_chk
        obtain ⟨hlibc_rd, hlibc_disj⟩ :=
          checkVerifySigRoIn_sound hag hstorage_eq hstack_v hst_v herr_v hlibc_v' hstack_map hst_map herr_map hlibc_chk
        obtain ⟨hauxv_rd, hauxv_disj⟩ :=
          checkVerifySigRoIn_sound hag hstorage_eq hstack_v hst_v herr_v hauxv_v' hstack_map hst_map herr_map hauxv_chk
        have hstorage_val : s.mem.read8 storageAddr = 0xff#8 ∨ s.mem.read8 storageAddr = 1#8 := by
          cases hnc : needStorageConc with
          | true =>
            rw [hnc] at hst_chk
            simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst_chk
            have hbt := (hag.resolvedAddr_mem_agrees hst_v hst_map 0 (by omega)).2.2
            simp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa, BitVec.add_zero] at hbt
            rw [byteTag_eq_conc_of_isConc hst_chk.1] at hbt; rw [hbt]; exact hst_chk.2
          | false =>
            rw [hnc] at hst_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hst_chk
            obtain ⟨⟨_, _⟩, hp_mem, hp_eq⟩ := List.any_eq_true.mp hst_chk
            simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq
            obtain ⟨rfl, rfl⟩ := hp_eq; exact hstorage_inv hnc hp_mem
        have hd_st_sto' : stackRange s.sp 9472 (sha512HwStorageAddr pl) = false := by
          rw [hag.sp, hstorage_eq]
          cases hst : stackRange ps1.fs.sp 9472 storageAddr with
          | false => rfl
          | true =>
            have hf := resolvedDisjoint_sound hag hstack_v hst_v hstack_map hst_map hd_st_sto storageAddr hst
            dsimp only [ResolvedAddr.realEa] at hf
            rw [(inRange_one_iff storageAddr storageAddr).mpr rfl] at hf; cases hf
        have hd_st_err' : ∀ a, stackRange s.sp 9472 a = true → inRange (s.tpidrEl0 - 0xa4#64) 4 a = false := fun a hst => by
          rw [hag.sp] at hst; rw [hag.tpidrEl0]
          exact resolvedDisjoint_sound hag hstack_v herr_v hstack_map herr_map hd_st_err a hst
        have hd_sto_err' : inRange (s.tpidrEl0 - 0xa4#64) 4 (sha512HwStorageAddr pl) = false := by
          rw [hag.tpidrEl0, hstorage_eq]
          exact resolvedDisjoint_sound hag hst_v herr_v hst_map herr_map hd_sto_err
            storageAddr ((inRange_one_iff storageAddr storageAddr).mpr rfl)
        have hreach := hook_verify_sig_stepReaches
          (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
          (pkPtr := pkRa.realEa ρ) (msgPtr := msgRa.realEa ρ)
          (sigPtr := sigRa.realEa ρ) (auxvPtr := auxvPtr)
          (pk := ⟨⟨pkBs, hpk_len⟩⟩) (msgBs := msgBs) (sigBs := sigBs) (pairs := pairs)
          (hag.status.trans hrunEq) (hag.pc.trans (hpc_sh.trans hentry.symm))
          (by rw [hag.sp]; exact hsp16) (by rw [hag.sp]; exact hsp_ge)
          hpk_re.symm hmsg_re.symm (by rw [hag.readReg64_eq_of_conc hx2_c, hx2_val])
          hsig_re.symm (by rw [hag.readReg64_eq_of_conc hx4_c, hx4_val])
          (resolved_realEa_noWrap hag hpk_v) hmsg_lt hsig_lt
          (resolved_realEa_noWrap hag hmsg_v) (resolved_realEa_noWrap hag hsig_v)
          (fun p hp => by simpa [bne_iff_ne] using List.all_eq_true.mp hauxv_nz_b p hp)
          (resolved_realEa_noWrap hag hauxv_v) (by simpa [bne_iff_ne] using hhw_b)
          (by rw [hag.sp]; exact checkShadowPermRw_sound hag hstack_v hstack_rw_b)
          (by rw [hstorage_eq]; exact checkShadowPermRw_sound hag hst_v hst_rw_b)
          (by rw [hstorage_eq]; exact hstorage_val)
          (by rw [hag.tpidrEl0]; exact checkShadowPermRw_sound hag herr_v herr_rw_b)
          hpk_rd hmsg_rd hsig_rd
          (by rw [hlibc_eq]; exact hlibc_rd) hauxv_rd
          hd_st_sto' hd_st_err' hd_sto_err'
          (by simpa only [hpk_len] using hpk_disj) hmsg_disj hsig_disj
          (by rw [hlibc_eq]; simpa only [hlibc_len, ResolvedAddr.realEa] using hlibc_disj)
          (by simpa only [hauxv_len, ResolvedAddr.realEa] using hauxv_disj)
          hag.userVa hag.sigInv hfrozen hns_svc hpl hctx
        refine stepReaches_mono ?_ hreach
        intro sf ⟨hpost, hx0_out, hst_out⟩
        rw [hspec] at hx0_out; rw [hstorage_eq] at hst_out
        obtain ⟨hag_f, hgm_f⟩ := verifySig_post_agrees hag hgm hstorage_eq hrunEq hexcl hlr
          hst_lim hstack_v hst_v herr_v hstack_rw_b hst_rw_b herr_rw_b hpost hx0_out
        exact ⟨hag_f, hgm_f, hpost.keepsFrozen, hst_out⟩

/-! ## 6. Unified `PartialExecInv` Across Interleaved Chunks & Verified Hooks -/

@[expose] def StorageGuardInv (storageAddr? : Option (BitVec 64))
    (ps : Arm64PartialFastState) (s : State) : Prop :=
  match storageAddr? with
  | none => True
  | some sa =>
    (sa, 1) ∈ ps.guardedStatic →
      s.mem.read8 sa = 0xff#8 ∨ s.mem.read8 sa = 1#8

@[expose] def PartialExecInv (s0 : State) (storageAddr? : Option (BitVec 64))
    (ps : Arm64PartialFastState) (s : State) : Prop :=
  (∃ ρ : Nat → BitVec 64, ps.Agrees ρ s) ∧
  GuardedStaticMapped ps ∧
  s0.mem.KeepsFrozen s.mem ∧
  StorageGuardInv storageAddr? ps s

theorem partialExecInv_storage_of_guardedPreserved
    {s0 s1 s2 : State} {ps1 ps2 : Arm64PartialFastState} {storageAddr? : Option (BitVec 64)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hgs_eq : ps2.guardedStatic = ps1.guardedStatic)
    (hgp : GuardedPreserved ps1.guardedStatic s1.mem s2.mem) :
    StorageGuardInv storageAddr? ps2 s2 := by
  cases storageAddr? with
  | none => trivial
  | some sa =>
    intro hmem; rw [hgs_eq] at hmem
    have hcell := hgp (sa, 1) hmem sa (by simp [inAddrRange])
    have hread : s2.mem.read8 sa = s1.mem.read8 sa := by simp only [Mem.read8, hcell]
    rw [hread]; exact hinv.2.2.2 hmem

/-- Generic `PartialExecInv` step lifter for any hook preserving `guardedStatic`. -/
theorem partialExecInv_step_of_guardedPreserved
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)} {ps1 ps2 : Arm64PartialFastState}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hgs_eq : ps2.guardedStatic = ps1.guardedStatic)
    (hstep : ∀ {ρ : Nat → BitVec 64}, ps1.Agrees ρ s1 → GuardedStaticMapped ps1 →
      s0.mem.KeepsFrozen s1.mem →
      StepReaches Program.pureMem (fun sf =>
        ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
        s1.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s1.mem sf.mem) s1) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ := hinv
  refine stepReaches_mono ?_ (hstep hag hgm hkf)
  intro sf ⟨hag', hgm', hkf', hgp⟩
  exact ⟨⟨ρ, hag'⟩, hgm', keepsFrozen_trans hkf hkf',
    partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ hgs_eq hgp⟩

theorem partialExecInv_init
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {storageAddr? : Option (BitVec 64)}
    {ps0 : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs pinputs = some ps0) :
    ∃ s0 : State, elf.loadState pinputs = .ok s0 ∧ PartialExecInv s0 storageAddr? ps0 s0 := by
  obtain ⟨s0, hload, hag, hgs_nil, hgm⟩ := initPartialStateForElf_sound hv hinit
  have hst : StorageGuardInv storageAddr? ps0 s0 := by
    cases storageAddr? with
    | none => trivial
    | some sa => intro hmem; rw [hgs_nil] at hmem; cases hmem
  exact ⟨s0, hload, ⟨⟨fun _ => 0#64, hag⟩, hgm, keepsFrozen_refl s0.mem, hst⟩⟩

theorem partialExecInv_step_reachableGuarded
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)} {ps1 ps2 : Arm64PartialFastState}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1) (hreach : PartialReachableGuarded ps1 ps2) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  obtain ⟨⟨ρ1, hag1⟩, hgm1, hkf01, hst1⟩ := hinv
  refine stepReaches_mono ?_ (hreach.run_mapped hag1 hgm1)
  intro s2 ⟨ρ2, hag2, hkf12, hgs_eq, hgm2, hgp⟩
  exact ⟨⟨ρ2, hag2⟩, hgm2, keepsFrozen_trans hkf01 hkf12,
    partialExecInv_storage_of_guardedPreserved ⟨⟨ρ1, hag1⟩, hgm1, hkf01, hst1⟩ hgs_eq hgp⟩

theorem partialExecInv_step_fastChunk
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)} {ps1 ps2 : Arm64PartialFastState} {k : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1) (hrun : fastRunChunkPartial k ps1 = some ps2) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_reachableGuarded hinv (PartialReachableGuarded.of_fastRunChunkPartial hrun)

theorem partialExecInv_step_fastExact
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)} {ps1 ps2 : Arm64PartialFastState} {n : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1) (hrun : fastRunExactPartial n ps1 = some ps2) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_reachableGuarded hinv (PartialReachableGuarded.of_fastRunExactPartial hrun)

theorem partialExecInv_step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : Arm64PartialFastState}
    {k : Nat} {src dst : MkPartialCkpt}
    (hinit : initPartialStateForElf fs pinputs = some ps0)
    (hprev : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (src ps0)) s0)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s0 := by
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk; rw [hinit] at hchunk
  exact stepReaches_bind hprev fun _ hinv => partialExecInv_step_fastChunk hinv hchunk

theorem partialExecInv_step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : Arm64PartialFastState}
    {n : Nat} {src dst : MkPartialCkpt}
    (hinit : initPartialStateForElf fs pinputs = some ps0)
    (hprev : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (src ps0)) s0)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s0 := by
  unfold runPartialExactLHS runPartialChunkRHS at hchunk; rw [hinit] at hchunk
  exact stepReaches_bind hprev fun _ hinv => partialExecInv_step_fastExact hinv hchunk

theorem partialExecInv_step_dh
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs expectedOut : List (BitVec 8)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut = true)
    (happly : applyDhHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = expectedOut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hpl : Curve25519Placement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_x25519_dh hag hgm hpre happly hspec hentry hfrozen hns hpl hctx

theorem partialExecInv_step_derivePk
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs expectedOut : List (BitVec 8)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut = true)
    (happly : applyDerivePkHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = expectedOut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hpl : Curve25519Placement pl) (hplExtra : ProtocolPlacementExtra pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_derive_pk hag hgm hpre happly hspec hentry hfrozen hns hpl hplExtra hctx

theorem partialExecInv_step_verifySig
    {s0 s1 : State} {ps1 ps2 : Arm64PartialFastState}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hinv : PartialExecInv s0 (some storageAddr) ps1 s1)
    (hpre : checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs needStorageConc = true)
    (happly : applyVerifySigHook ps1 storageAddr retBool = ps2)
    (hpk_len : pkBs.length = 32)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hpl : VerifySigPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 (some storageAddr) ps2) s1 := by
  subst happly
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst_in⟩ := hinv
  obtain ⟨hfrozen, hns, hctx⟩ := hcarve hkf
  refine stepReaches_mono ?_
    (partial_hook_verify_sig hag hgm hpre hpk_len hspec hentry hstorage_eq hlibc_eq
      (fun _ hmem => hst_in hmem) hfrozen hns hpl hctx)
  intro sf ⟨hag', hgm', hkf', hst_out⟩
  exact ⟨⟨ρ, hag'⟩, hgm', keepsFrozen_trans hkf hkf', fun _ => hst_out⟩

theorem elf_eq_of_elfFullValidElf
    {addrs1 addrs2 : CliElfAddrs} {elf1 elf2 : ElfImage} {fs : ElfFullSpecPlaced}
    (hv1 : ElfFullValidElf addrs1 elf1 fs) (hv2 : ElfFullValidElf addrs2 elf2 fs) :
    elf1 = elf2 :=
  Except.ok.inj (hv1.1.symm.trans hv2.1)

theorem loadMem_eq_of_elfFullValidElf
    {addrs1 addrs2 : CliElfAddrs} {elf1 elf2 : ElfImage} {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {s1 : State}
    (hv1 : ElfFullValidElf addrs1 elf1 fs) (hv2 : ElfFullValidElf addrs2 elf2 fs)
    (hload1 : elf1.loadState pinputs = .ok s1) :
    ∃ s2 : State, elf2.loadState pinputs = .ok s2 ∧ s2.mem = s1.mem := by
  have heq := elf_eq_of_elfFullValidElf hv1 hv2; subst heq; exact ⟨s1, hload1, rfl⟩

end Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge

end
