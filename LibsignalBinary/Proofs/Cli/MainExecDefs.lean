/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Shared Specifications, Commit Model, & Frame Helpers (`Cli.MainExecDefs`)

Defines:
1. `cliAddressAllocLen` and `cliAddressSpec` (`rfl`-aligned with `Cli.ParseFmt.cliAddressSpec`),
2. Pure `Stores::commit` path-validity and sequential `fsEntries` fold (`CommitEntryValid`,
   `CommitDirValid`, `CommitStoresValid`, `commitDirChanges`, `commitStoresEntries`),
3. Callee dependency bundle `MainCalleeDeps` decoupling `MainExec*.lean` from in-flight sibling
   `.olean`s in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved
  ValidRelFilePath cStringOfBytes updateFsEntries
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliOptAddressOwn DirEntrySliceOwn DirOwn StoresState StoresOwn CliCallVal
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirEffectivePath identitiesDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx DirChanges HrmEval cliRunSpec cliRunAtom
)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
)

/-! ## 1. `rfl`-Aligned `cliAddressSpec` & Static `.rodata` Literals -/

abbrev addressAtom := rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom

/-- Exact heap allocation size requested by `libsignal_cli::address(bs)` (`rfl`-aligned with
`Cli.ParseFmt.cliAddressAllocLen`). -/
@[expose] def cliAddressAllocLen (bs : List (BitVec 8)) : Nat :=
  match parseCliAddress uuidTryParse bs with
  | some (nameBs, _) => nameBs.length
  | none => 0

/-- `AbiSpec` for `libsignal_cli::address(sretPtr @ x0, strPtr @ x1, strLen @ x2)`
(`rfl`-aligned with `Cli.ParseFmt.cliAddressSpec`). -/
@[expose] def cliAddressSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1200 + m.mallocStackNeed
  pre := fun rb =>
    let allocLen := cliAddressAllocLen bs
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let allocLen := cliAddressAllocLen bs
    CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
    ptsTo strPtr dqStr bs ∗
    m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen)

#derive_abi_frames cliAddressSpec

/-- `"coins"` (`5` B, `lanon_003f00a79e91920624d59726495b7b90_97Atom`). -/
@[expose] def coinsPathBytes : List (BitVec 8) :=
  [0x63#8, 0x6f#8, 0x69#8, 0x6e#8, 0x73#8]

/-- `"public"` (`6` B, `lanon_003f00a79e91920624d59726495b7b90_53Atom`). -/
@[expose] def pubDirBytes : List (BitVec 8) :=
  [0x70#8, 0x75#8, 0x62#8, 0x6c#8, 0x69#8, 0x63#8]

/-- `"init"` (`4` B). -/
@[expose] def cmdInitBytes : List (BitVec 8) := [0x69#8, 0x6e#8, 0x69#8, 0x74#8]

/-- `"send"` (`4` B). -/
@[expose] def cmdSendBytes : List (BitVec 8) := [0x73#8, 0x65#8, 0x6e#8, 0x64#8]

/-- `"recv"` (`4` B). -/
@[expose] def cmdRecvBytes : List (BitVec 8) := [0x72#8, 0x65#8, 0x63#8, 0x76#8]

/-- `"keygen"` (`6` B). -/
@[expose] def cmdKeygenBytes : List (BitVec 8) :=
  [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8]

/-- UTF-8 byte list of a Lean `String`. -/
@[expose] def strToBvBytes (s : String) : List (BitVec 8) :=
  s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat

/-! ## 2. Pure `Stores::commit` Model & Heap/Stack Budgets -/

/-- Precondition ensuring a single `(k, v)` entry in `Dir::commit` succeeds through `write_file`. -/
@[expose] def CommitEntryValid (entries : FsPath → Option FsEntry)
    (dirBytes k v : List (BitVec 8)) : Prop :=
  let eff := dirEffectivePath dirBytes k
  1 ≤ k.length ∧
  k.length ≤ 4096 ∧
  dirBytes.length + 1 + k.length ≤ 8192 ∧
  eff.length < 4096 ∧
  0#8 ∉ eff ∧
  v.length ≤ FS_SAFE_MAX_FILESIZE ∧
  ValidRelFilePath (cStringOfBytes eff) ∧
  entries (normalizePath (cStringOfBytes eff)) ≠ some .dir ∧
  ancestorWalkErrno? { entries := entries } (cStringOfBytes eff) = none

/-- Sequential `fsEntries` update performed by `Dir::commit` over `changed`. -/
@[expose] def commitDirChanges (dirBytes : List (BitVec 8))
    (entries : FsPath → Option FsEntry) : DirChanges → (FsPath → Option FsEntry)
  | [] => entries
  | (k, v) :: rest =>
    commitDirChanges dirBytes
      (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)))
        (some (.file v)))
      rest

/-- Sequential `write_file` validity across all `(k, v)` pairs in one `Dir`. -/
@[expose] def CommitDirValid (dirBytes : List (BitVec 8)) :
    (FsPath → Option FsEntry) → DirChanges → Prop
  | _, [] => True
  | entries, (k, v) :: rest =>
    CommitEntryValid entries dirBytes k v ∧
    CommitDirValid dirBytes
      (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)))
        (some (.file v)))
      rest

/-- Total number of queued `(name, bytes)` changes across all 8 `Dir`s of `st`. -/
@[expose] def totalStoresEntries (st : StoresState) : Nat :=
  st.identityOwn.length + st.identityPeers.length + st.signed.length +
    st.kyberOneTime.length + st.kyberLastResort.length + st.oneTime.length +
    st.sessions.length + st.pubDir.length

/-- Sequential `fsEntries` update performed by `Stores::commit` across all 8 `Dir`s (`0..7`). -/
@[expose] def commitStoresEntries (entries : FsPath → Option FsEntry)
    (st : StoresState) : FsPath → Option FsEntry :=
  let e0 := commitDirChanges [] entries st.identityOwn
  let e1 := commitDirChanges identitiesDirBytes e0 st.identityPeers
  let e2 := commitDirChanges signedPreKeysDirBytes e1 st.signed
  let e3 := commitDirChanges oneTimeKyberDirBytes e2 st.kyberOneTime
  let e4 := commitDirChanges lastResortKyberDirBytes e3 st.kyberLastResort
  let e5 := commitDirChanges oneTimePreKeysDirBytes e4 st.oneTime
  let e6 := commitDirChanges sessionsDirBytes e5 st.sessions
  commitDirChanges pubDirBytes e6 st.pubDir

/-- Validity of `Stores::commit` across all 8 `Dir`s, bounded to `≤ 6` total file writes. -/
@[expose] def CommitStoresValid (entries : FsPath → Option FsEntry)
    (st : StoresState) : Prop :=
  totalStoresEntries st ≤ 6 ∧
  let e0 := commitDirChanges [] entries st.identityOwn
  let e1 := commitDirChanges identitiesDirBytes e0 st.identityPeers
  let e2 := commitDirChanges signedPreKeysDirBytes e1 st.signed
  let e3 := commitDirChanges oneTimeKyberDirBytes e2 st.kyberOneTime
  let e4 := commitDirChanges lastResortKyberDirBytes e3 st.kyberLastResort
  let e5 := commitDirChanges oneTimePreKeysDirBytes e4 st.oneTime
  let e6 := commitDirChanges sessionsDirBytes e5 st.sessions
  CommitDirValid [] entries st.identityOwn ∧
  CommitDirValid identitiesDirBytes e0 st.identityPeers ∧
  CommitDirValid signedPreKeysDirBytes e1 st.signed ∧
  CommitDirValid oneTimeKyberDirBytes e2 st.kyberOneTime ∧
  CommitDirValid lastResortKyberDirBytes e3 st.kyberLastResort ∧
  CommitDirValid oneTimePreKeysDirBytes e4 st.oneTime ∧
  CommitDirValid sessionsDirBytes e5 st.sessions ∧
  CommitDirValid pubDirBytes e6 st.pubDir

/-- Generalized `Stores::commit` validity across all 8 `Dir`s, bounded by `maxEntries` total
file writes (`409` for `keygen(n ≤ 100)`, `6` for `init`/`send`/`recv`). -/
@[expose] def CommitStoresValidBounded (maxEntries : Nat) (entries : FsPath → Option FsEntry)
    (st : StoresState) : Prop :=
  totalStoresEntries st ≤ maxEntries ∧
  let e0 := commitDirChanges [] entries st.identityOwn
  let e1 := commitDirChanges identitiesDirBytes e0 st.identityPeers
  let e2 := commitDirChanges signedPreKeysDirBytes e1 st.signed
  let e3 := commitDirChanges oneTimeKyberDirBytes e2 st.kyberOneTime
  let e4 := commitDirChanges lastResortKyberDirBytes e3 st.kyberLastResort
  let e5 := commitDirChanges oneTimePreKeysDirBytes e4 st.oneTime
  let e6 := commitDirChanges sessionsDirBytes e5 st.sessions
  CommitDirValid [] entries st.identityOwn ∧
  CommitDirValid identitiesDirBytes e0 st.identityPeers ∧
  CommitDirValid signedPreKeysDirBytes e1 st.signed ∧
  CommitDirValid oneTimeKyberDirBytes e2 st.kyberOneTime ∧
  CommitDirValid lastResortKyberDirBytes e3 st.kyberLastResort ∧
  CommitDirValid oneTimePreKeysDirBytes e4 st.oneTime ∧
  CommitDirValid sessionsDirBytes e5 st.sessions ∧
  CommitDirValid pubDirBytes e6 st.pubDir

/-- Per-entry heap budget for `Stores::commit` (`alloc(dir.len)` + up to 2 `do_reserve` grows). -/
@[expose] def COMMIT_ENTRY_PHYS : Nat := 3 * IO_STEP_PHYS
@[expose] def COMMIT_ENTRY_SLOTS : Nat := 3 * IO_STEP_SLOTS

/-- Total heap budget reserved for `Stores::commit` (`≤ 6` entries). -/
@[expose] def COMMIT_PHYS : Nat := 6 * COMMIT_ENTRY_PHYS
@[expose] def COMMIT_SLOTS : Nat := 6 * COMMIT_ENTRY_SLOTS

/-- Generous physical heap budget for malformed `argv` rejection (`ArgvFitsInitialStack`, `≤ 2048` args). -/
@[expose] def MAIN_MALFORMED_PHYS : Nat := 16 * IO_STEP_PHYS
@[expose] def MAIN_MALFORMED_SLOTS : Nat := 16 * IO_STEP_SLOTS

/-- Physical heap budget for valid `init`/`send`/`recv` execution in `main`
(`parse` + `read_stdin` + `read_file("coins")` + `run` + `Stores::commit`). -/
@[expose] def mainValidPhys (runPhys : Nat → Nat) (stdinLen : Nat) : Nat :=
  4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS +
    Nat.max (runPhys 0) (runPhys (Nat.min STDIN_CAP stdinLen)) + COMMIT_PHYS

/-- VA-slot budget for valid `init`/`send`/`recv` execution in `main`. -/
@[expose] def mainValidSlots (runSlots : Nat → Nat) (stdinLen : Nat) : Nat :=
  4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS +
    Nat.max (runSlots 0) (runSlots (Nat.min STDIN_CAP stdinLen)) + COMMIT_SLOTS

/-- Hardware stack budget for `main` (`1248` B local frame + max callee stack). -/
@[expose] def mainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runStack : Nat) : Nat :=
  1248 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack

/-! ## 3. Callee Dependency Bundle, Saved Frame, & `Dir` Header Helpers -/

/-- Callee contracts required by `MainExec` (`addressAtom` + `cliRunAtom` + warm `Runtime`/`CliAll`). -/
structure MainCalleeDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (runPhys runSlots : Nat → Nat) (runStack : Nat)
    (abortEnv : SepProp) : Prop where
  placement : CliAllPlacement pl
  loadedCtx : ctx ⊢ CliAllLoadedCtx pl
  mainCode : ctx ⊢ CodeAtomLoaded mainAtom pl
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  mallocCtx : ctx ⊢ m.Ctx
  address_ok : ∀ sretPtr strPtr dq bs pa sa,
    AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dq bs pa sa)
  run_ok : ∀ sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa,
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m runDom runEval runPhys runSlots runStack abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa)

/-- 96-byte saved callee-saved register area `[rb0.sp - 0x60 .. rb0.sp)` written by `main` prologue. -/
@[expose] def MainSavedFrame (rb0 : MachineRegs) : SepProp :=
  ptsToU64 (rb0.sp - 0x60#64) .full rb0.x29 ∗
  ptsToU64 (rb0.sp - 0x58#64) .full rb0.x30 ∗
  ptsToU64 (rb0.sp - 0x50#64) .full rb0.x28 ∗
  ptsToU64 (rb0.sp - 0x48#64) .full rb0.x27 ∗
  ptsToU64 (rb0.sp - 0x40#64) .full rb0.x26 ∗
  ptsToU64 (rb0.sp - 0x38#64) .full rb0.x25 ∗
  ptsToU64 (rb0.sp - 0x30#64) .full rb0.x24 ∗
  ptsToU64 (rb0.sp - 0x28#64) .full rb0.x23 ∗
  ptsToU64 (rb0.sp - 0x20#64) .full rb0.x22 ∗
  ptsToU64 (rb0.sp - 0x18#64) .full rb0.x21 ∗
  ptsToU64 (rb0.sp - 0x10#64) .full rb0.x20 ∗
  ptsToU64 (rb0.sp - 0x08#64) .full rb0.x19

/-- Preservation of `d8..d15` across `main` body (`main` uses only caller-saved `q0..q2`). -/
@[expose] def MainSimdPreserved (rb0 r : MachineRegs) : Prop :=
  BitVec.truncate 64 r.simd.v8 = BitVec.truncate 64 rb0.simd.v8 ∧
  BitVec.truncate 64 r.simd.v9 = BitVec.truncate 64 rb0.simd.v9 ∧
  BitVec.truncate 64 r.simd.v10 = BitVec.truncate 64 rb0.simd.v10 ∧
  BitVec.truncate 64 r.simd.v11 = BitVec.truncate 64 rb0.simd.v11 ∧
  BitVec.truncate 64 r.simd.v12 = BitVec.truncate 64 rb0.simd.v12 ∧
  BitVec.truncate 64 r.simd.v13 = BitVec.truncate 64 rb0.simd.v13 ∧
  BitVec.truncate 64 r.simd.v14 = BitVec.truncate 64 rb0.simd.v14 ∧
  BitVec.truncate 64 r.simd.v15 = BitVec.truncate 64 rb0.simd.v15

theorem mainSimdPreserved_refl (rb : MachineRegs) : MainSimdPreserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mainSimdPreserved_trans {a b c : MachineRegs}
    (hab : MainSimdPreserved a b) (hbc : MainSimdPreserved b c) : MainSimdPreserved a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.1.trans hab.2.2.1,
   hbc.2.2.2.1.trans hab.2.2.2.1, hbc.2.2.2.2.1.trans hab.2.2.2.2.1,
   hbc.2.2.2.2.2.1.trans hab.2.2.2.2.2.1, hbc.2.2.2.2.2.2.1.trans hab.2.2.2.2.2.2.1,
   hbc.2.2.2.2.2.2.2.trans hab.2.2.2.2.2.2.2⟩

theorem mainSimdPreserved_of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    MainSimdPreserved a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩

/-- Heap-only payload of a `Dir` independent of its 40-byte stack header. -/
@[expose] def DirHeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (changed : DirChanges) : SepProp :=
  ⌜changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else DirEntrySliceOwn block bufPtr .full changed ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
     block bufPtr (48 * cap))

/-- 40-byte raw byte slice of a `Dir` header `(cap, bufPtr, len, pathPtr, pathLen)`. -/
@[expose] def dirHdrBytes (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 cap) ++
  leBytes64 bufPtr ++
  leBytes64 (BitVec.ofNat 64 len) ++
  leBytes64 pathPtr ++
  leBytes64 (BitVec.ofNat 64 pathLen)

@[simp] theorem dirHdrBytes_length (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) :
    (dirHdrBytes cap bufPtr len pathPtr pathLen).length = 40 := rfl

private theorem ptsToU64_five_eq_hdr (ptr : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 ptr .full w0 ∗
      ptsToU64 (ptr + 8#64) .full w1 ∗
      ptsToU64 (ptr + 16#64) .full w2 ∗
      ptsToU64 (ptr + 24#64) .full w3 ∗
      ptsToU64 (ptr + 32#64) .full w4) =
    ptsTo ptr .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4) := by
  unfold ptsToU64
  have h1 : BitVec.ofNat 64 (leBytes64 w0).length = 8#64 := rfl
  have h2 : BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1).length = 16#64 := rfl
  have h3 : BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24#64 := rfl
  have h4 : BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 32#64 := rfl
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 24 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      h1, h2, h3, h4]
  simp only [AtomSep.sepConj_assoc]

theorem dirOwn_to_hdrBytes (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges) :
    DirOwn block ptr pathPtr pathLen .full changed ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsTo ptr .full (dirHdrBytes cap bufPtr changed.length pathPtr pathLen) ∗
        DirHeapOwn block cap bufPtr changed := by
  unfold DirOwn DirHeapOwn dirHdrBytes
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨hp40, hle, hc63, h48, hnz, hal, hbnd⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hp40 ?_
  rw [← ptsToU64_five_eq_hdr]
  refine Entails.trans ?_
    (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, h48, hnz, hal, hbnd⟩ Entails.rfl))
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem dirOwn_of_hdrBytes (block : BitVec 64 → Nat → SepProp)
    {ptr pathPtr : BitVec 64} {pathLen cap : Nat} {bufPtr : BitVec 64}
    {changed : DirChanges} (hp40 : ptr.toNat + 40 ≤ 2 ^ 64) :
    (ptsTo ptr .full (dirHdrBytes cap bufPtr changed.length pathPtr pathLen) ∗
      DirHeapOwn block cap bufPtr changed) ⊢
      DirOwn block ptr pathPtr pathLen .full changed := by
  unfold DirOwn DirHeapOwn dirHdrBytes
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [← ptsToU64_five_eq_hdr]
  have hperm :
      ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (ptr + 24#64) .full pathPtr ∗
        ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 pathLen)) ∗
       (⌜changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
        if cap = 0 then emp
        else DirEntrySliceOwn block bufPtr .full changed ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
          block bufPtr (48 * cap))) ⊢
      (⌜changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
         bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ptr + 8#64) .full bufPtr ∗
       ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
       ptsToU64 (ptr + 24#64) .full pathPtr ∗
       ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
       if cap = 0 then emp
       else DirEntrySliceOwn block bufPtr .full changed ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
         block bufPtr (48 * cap)) := by sep_perm
  refine Entails.trans hperm ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, h48, hnz, hal, hbnd⟩
  refine pure_sepConj_intro_left ⟨hp40, hle, hc63, h48, hnz, hal, hbnd⟩ ?_
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

/-- Static `.rodata` `(pathPtr, pathLen, pathBytes)` descriptor of `Dir` index `0..7` in `Stores`. -/
@[expose] def storesDirInfo (pl : LinkPlacement) : Nat → BitVec 64 × Nat × List (BitVec 8)
  | 0 => (1#64, 0, [])
  | 1 => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id, 10, identitiesDirBytes)
  | 2 => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id, 15, signedPreKeysDirBytes)
  | 3 => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id, 23, oneTimeKyberDirBytes)
  | 4 => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id, 26, lastResortKyberDirBytes)
  | 5 => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id, 17, oneTimePreKeysDirBytes)
  | 6 => (pl.atomAddr cst8Atom.id, 8, sessionsDirBytes)
  | _ => (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id, 6, pubDirBytes)

/-- `changed` list of `Dir` index `0..7` in `st : StoresState`. -/
@[expose] def storesDirChanges (st : StoresState) : Nat → DirChanges
  | 0 => st.identityOwn
  | 1 => st.identityPeers
  | 2 => st.signed
  | 3 => st.kyberOneTime
  | 4 => st.kyberLastResort
  | 5 => st.oneTime
  | 6 => st.sessions
  | _ => st.pubDir

/-- Empty `StoresOwn` constructed from the 320-byte `Stores::open()` stack image. -/
theorem empty_storesOwn_of_hdrs (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) :
    (ptsTo ptr .full (dirHdrBytes 0 8#64 0 1#64 0) ∗
      ptsTo (ptr + 40#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10) ∗
      ptsTo (ptr + 80#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15) ∗
      ptsTo (ptr + 120#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23) ∗
      ptsTo (ptr + 160#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26) ∗
      ptsTo (ptr + 200#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17) ∗
      ptsTo (ptr + 240#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr cst8Atom.id) 8) ∗
      ptsTo (ptr + 280#64) .full
        (dirHdrBytes 0 8#64 0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6)) ⊢
      StoresOwn pl block ptr .full {} := by
  have hd : ∀ (p pp : BitVec 64) (plen : Nat), p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) ⊢ DirOwn block p pp plen .full [] := by
    intro p pp plen hp40
    refine Entails.trans ?_ (dirOwn_of_hdrBytes block (cap := 0) (bufPtr := 8#64) (changed := []) hp40)
    unfold DirHeapOwn
    simp only [List.length_nil, ↓reduceIte]
    have hpure : ([] : DirChanges).length ≤ 0 ∧ 0 < 2 ^ 63 ∧ 48 * 0 < 2 ^ 63 ∧
        (8#64 : BitVec 64) ≠ 0#64 ∧ (8#64 : BitVec 64).toNat % 8 = 0 ∧
        (8#64 : BitVec 64).toNat + 48 * 0 ≤ 2 ^ 64 := by decide
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hpure Entails.rfl))
    sep_cancel
  unfold StoresOwn
  refine pure_sepConj_intro_left hp320 ?_
  refine sepConj_mono (hd _ _ _ (by omega))
    (sepConj_mono (hd _ _ _ (by bv_omega))
      (sepConj_mono (hd _ _ _ (by bv_omega))
        (sepConj_mono (hd _ _ _ (by bv_omega))
          (sepConj_mono (hd _ _ _ (by bv_omega))
            (sepConj_mono (hd _ _ _ (by bv_omega))
              (sepConj_mono (hd _ _ _ (by bv_omega)) (hd _ _ _ (by bv_omega))))))))

#derive_code_word_tree mainAtom

end LibsignalBinary.Proofs.Cli.MainExecDefs
