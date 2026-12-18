/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Shared CLI Whole-Subsystem Placement, Loaded Context, & HRM `AbiSpec`s (`Cli.HrmSpecs`)

Defines:
1. `CliAllPlacement pl` (every field defaulted via `:= by exact {}` / `:= by decide`) and
   `CliAllLoadedCtx pl` (100% primary carved atoms in `libsignalCliBinStaticConfig`).
2. `CliHrmModelOps` and the shared `AbiSpec` + `AbiCallOk` contracts decoupling `Cli/Handshake*.lean`,
   `Cli/Ratchet*.lean`, `Cli/MainRun*.lean`, and `Cli/Main*.lean` in
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HrmSpecs

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RWDataAtomInit BssDataAtomInit
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_persist
  fdCredit fsEntries bupd_frame_l bupd_frame_r bupd_mono sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocDepsCtx errno_locationAtom lockAtom unlockAtom vm_waitAtom syscall_retAtom
  mmapAtom mprotectAtom munmapAtom mremapAtom memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngIface MallocngExtPlacement MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
  memrchrSym rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.LibsignalSession (SignalMessage)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Base (CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsState_empty_of_writableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeInitiateSym handshakeDecryptPrekeySym ratchetEncryptSym ratchetDecryptSignalSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn PreKeyBundleData PreKeyBundleOwn PreKeySignalMessageOwn CiphertextMessageVal
  PollReadyUnitResultOwn PollReadyVecResultOwn PollReadyCiphertextResultOwn
  DirOwn StoresState StoresOwn CliCallVal CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  rNvCs1I412x8Eqqt_13libsignal_cli3runAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvCsgkHwHkA7nyL_3log5STATEAtom
)
attribute [local irreducible] CliHwStorageInv

/-! ## 1. Whole-CLI Placement (`CliAllPlacement`) & Loaded Context (`CliAllLoadedCtx`) -/

export LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx instSepPersistentCliAllLoadedCtx
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_fmtHelpers
)
export LibsignalBinary.Proofs.LinkBase (
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop cliAllLoadedCtx_to_stores
  cliAllLoadedCtx_to_spqrSend cliAllLoadedCtx_to_muslAllocDeps
)
export LibsignalBinary.Proofs.LinkBase (
  cliAllLoadedCtx_to_mallocngExt
)

/-- Unpacks `CliWritableInit pl` at `execve(2)` into empty `CoinsState` plus persistent
`MaxLogOffCtx pl` (`MAX_LOG_LEVEL_FILTER = 0`). -/
theorem cliWritableInit_unpack {pl : LinkPlacement} (hpl : CliAllPlacement pl) :
    CliWritableInit pl ⊢
      |==> (CoinsState pl .discarded 1#64 [] ∗ MaxLogOffCtx pl ∗
            RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
            BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl) := by
  unfold CliWritableInit MaxLogOffCtx
  have hcoins := coinsState_empty_of_writableInit pl .discarded
  have hlog0 : BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ⊢
      |==> ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
    rw [hpl.sym_max_log_filter]; unfold BssDataAtomInit ptsToU64
    have hz : List.replicate rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom.size (0#8 : BitVec 8) =
        leBytes64 0#64 := by decide
    rw [hz]; exact ptsTo_persist _ _ _
  have hperm :
      (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
        BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl ∗
        RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl) ⊢
      (BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        ((RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
          BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl) ∗
         RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
         BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl)) := by sep_perm
  refine Entails.trans hperm (Entails.trans (sepConj_mono hlog0 (sepConj_mono hcoins Entails.rfl)) ?_)
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

/-! ## 2. Pure Evaluation Sum & `CliHrmModelOps` -/

abbrev DirChanges := List (List (BitVec 8) × List (BitVec 8))

inductive HrmEval (α : Type) where
  | panic
  | err
  | ok (val : α)

@[expose] def HrmEval.isPanic {α : Type} : HrmEval α → Bool
  | .panic => true
  | _ => false

structure CliHrmModelOps where
  initDom : (FsPath → Option FsEntry) → List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → PreKeyBundleData → List (BitVec 8) → Prop
  initEval : (FsPath → Option FsEntry) → List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → PreKeyBundleData → List (BitVec 8) →
    HrmEval (DirChanges × DirChanges × DirChanges)
  decPrekeyDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
    List (BitVec 8) → Prop
  decPrekeyEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
    List (BitVec 8) →
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges)
  encDom : (FsPath → Option FsEntry) → List (BitVec 8) →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → List (BitVec 8) → Prop
  encEval :
    (FsPath → Option FsEntry) → List (BitVec 8) →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → List (BitVec 8) →
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)
  decSignalDom :
    (FsPath → Option FsEntry) → SignalMessage →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → List (BitVec 8) → Prop
  decSignalEval :
    (FsPath → Option FsEntry) → SignalMessage →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
    DirChanges → DirChanges → DirChanges → List (BitVec 8) →
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)
  initPhys : Nat
  initSlots : Nat
  hrmPhys : Nat → Nat
  hrmSlots : Nat → Nat
  hrmStack : Nat

/-! ## 3. `Handshake`, `Ratchet`, & `MainRun` `AbiSpec`s -/

/-- `libsignal_cli_handshake::initiate` (`x8 = sretPtr (48 B)`, `x0 = remotePtr`, `x1 = localPtr`,
`x2 = sessPtr`, `x3 = vt34`, `x4 = idPtr`, `x5 = vt35`, `x6 = bundlePtr`, `x7 = 0#64`,
`[rb.sp] = 0#32`). -/
@[expose] def handshakeInitiateSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := hops.hrmStack
  pre := fun rb =>
    let res := hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
    ⌜rb.x8 = sretPtr ∧ rb.x0 = remotePtr ∧ rb.x1 = localPtr ∧
      rb.x2 = sessPtr ∧ rb.x3 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x4 = idPtr ∧ rb.x5 = pl.atomAddr identityStoreVtAtom.id ∧
      rb.x6 = bundlePtr ∧ rb.x7 = 0#64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      bundlePtr ≠ 0#64 ∧ bundlePtr.toNat % 8 = 0 ∧
      hops.initDom entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape ∧
      hops.initPhys ≤ physAvail ∧ hops.initSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    ptsToU32 rb.sp dqSp 0#32 ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
    CoinsState pl dqTape nextPtr tape ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun rb _ =>
    let res := hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.initPhys ≤ pa ∧ slotsAvail - hops.initSlots ≤ sa⌝ ∗
        PollReadyUnitResultOwn m.Block sretPtr false ∗
        ptsToU32 rb.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape np' tp' ∗
        openatCap ∗
        fsEntries dqFs entries ∗
        m.Heap pa sa
    | .ok (chIdOwn', chIdPeers', chSess') =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.initPhys ≤ pa ∧ slotsAvail - hops.initSlots ≤ sa⌝ ∗
        PollReadyUnitResultOwn m.Block sretPtr true ∗
        ptsToU32 rb.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape np' tp' ∗
        openatCap ∗
        fsEntries dqFs entries ∗
        m.Heap pa sa

#derive_abi_frames handshakeInitiateSpec

/-- `libsignal_cli_handshake::decrypt_prekey` (`x8 = sretPtr (48 B)`, `x0 = ctPtr`, `x1 = remotePtr`,
`x2 = localPtr`, `x3 = sessPtr`, `x4 = vt34`, `x5 = idPtr`, `x6 = vt35`, `x7 = opkPtr`,
`[rb.sp .. rb.sp + 40]` = `[vt36, spkPtr, vt37, kpkPtr, vt38]`). -/
@[expose] def handshakeDecryptPrekeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := hops.hrmStack
  pre := fun rb =>
    let res := hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    let stackArgs :=
      leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
      leBytes64 spkPtr ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
      leBytes64 kpkPtr ++
      leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rb.x7 = opkPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      innerAddrs = pm.message.addresses ∧
      (res.isPanic = true → dqFs = .full) ∧
      hops.decPrekeyDom entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      hops.hrmPhys pm.serialized.length ≤ physAvail ∧
      hops.hrmSlots pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    ptsTo rb.sp dqSp stackArgs ∗
    PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
    DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
    DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun rb _ =>
    let res := hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    let stackArgs :=
      leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
      leBytes64 spkPtr ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
      leBytes64 kpkPtr ++
      leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys pm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr none ∗
        ptsTo rb.sp dqSp stackArgs ∗
        PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
        DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
        DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
        CoinsState pl dqTape np' tp' ∗
        CliHwStorageInv pl ∗
        openatCap ∗
        fsEntries dqFs entries ∗
        m.Heap pa sa
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys pm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        ptsTo rb.sp dqSp stackArgs ∗
        PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
        DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
        DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
        CoinsState pl dqTape np' tp' ∗
        CliHwStorageInv pl ∗
        openatCap ∗
        fsEntries dqFs entries ∗
        m.Heap pa sa

#derive_abi_frames handshakeDecryptPrekeySpec

/-- `libsignal_cli_ratchet::encrypt` (`x8 = sretPtr (248 B)`, `x0 = ptPtr`, `x1 = ptext.length`,
`x2 = remotePtr`, `x3 = localPtr`, `x4 = sessPtr`, `x5 = vt34`, `x6 = idPtr`, `x7 = vt35`,
`[rb.sp .. rb.sp + 12]` = `(0#64, 0#32)`). -/
@[expose] def ratchetEncryptSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (abortEnv : SepProp)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := hops.hrmStack
  pre := fun rb =>
    let res := hops.encEval entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ptPtr ∧ rb.x1 = BitVec.ofNat 64 ptext.length ∧
      rb.x2 = remotePtr ∧ rb.x3 = localPtr ∧
      rb.x4 = sessPtr ∧ rb.x5 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x6 = idPtr ∧ rb.x7 = pl.atomAddr identityStoreVtAtom.id ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      ptPtr.toNat + ptext.length ≤ 2 ^ 64 ∧ ptext.length < 2 ^ 30 ∧
      (res.isPanic = true → dqFs = .full) ∧
      hops.encDom entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
      hops.hrmPhys ptext.length ≤ physAvail ∧ hops.hrmSlots ptext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗
    ptsToU64 rb.sp dqSp 0#64 ∗
    ptsToU32 (rb.sp + 8#64) dqSp 0#32 ∗
    ptsTo ptPtr dqPt ptext ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun rb _ =>
    let res := hops.encEval entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys ptext.length ≤ pa ∧ slotsAvail - hops.hrmSlots ptext.length ≤ sa⌝ ∗
        PollReadyCiphertextResultOwn m.Block sretPtr none ∗ ptsToU64 rb.sp dqSp 0#64 ∗
        ptsToU32 (rb.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
    | .ok (cm, c1, c2, c3) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys ptext.length ≤ pa ∧ slotsAvail - hops.hrmSlots ptext.length ≤ sa⌝ ∗
        PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ ptsToU64 rb.sp dqSp 0#64 ∗
        ptsToU32 (rb.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

#derive_abi_frames ratchetEncryptSpec

/-- `libsignal_cli_ratchet::decrypt_signal` (`x8 = sretPtr (48 B)`, `x0 = smPtr`, `x1 = remotePtr`,
`x2 = localPtr`, `x3 = sessPtr`, `x4 = vt34`, `x5 = idPtr`, `x6 = vt35`). -/
@[expose] def ratchetDecryptSignalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := hops.hrmStack
  pre := fun rb =>
    let res := hops.decSignalEval entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape
    ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      smAddrs = sm.addresses ∧
      (res.isPanic = true → dqFs = .full) ∧
      hops.decSignalDom entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
      hops.hrmPhys sm.serialized.length ≤ physAvail ∧
      hops.hrmSlots sm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
    fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ (if res.isPanic then abortEnv else emp)
  post := fun _ _ =>
    let res := hops.decSignalEval entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys sm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots sm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
    | .ok (pt, c1, c2, c3) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys sm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots sm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

#derive_abi_frames ratchetDecryptSignalSpec

/-- Combined `AbiCallOk` contract bundle for `Handshake` (`initiate`, `decrypt_prekey`) and
`Ratchet` (`encrypt`, `decrypt_signal`) consumed by `Cli/MainRun.lean`. -/
structure CliHrmContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hops : CliHrmModelOps) (abortEnv : SepProp) : Prop where
  initiate_ok :
    ∀ sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
        (handshakeInitiateSpec m hops abortEnv sr rp lp sp ip bp np dr dl db df dt dsp
          ent rn rd ln ld c1 c2 c3 b tp pa sa)
  decrypt_prekey_ok :
    ∀ sr cp rp lp sp ip op spkp kp np dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (handshakeDecryptPrekeySpec m hops abortEnv sr cp rp lp sp ip op spkp kp np
          dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa)
  encrypt_ok :
    ∀ sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          ent pt rn rd ln ld c1 c2 c3 tp pa sa)
  decrypt_signal_ok :
    ∀ sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (ratchetDecryptSignalSpec m hops abortEnv sr smp rp lp sp ip np dsm dr dl df dt
          ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa)

/-- `libsignal_cli::run` (`x0 = sretPtr (344 B)`, `x1 = callPtr (56 B, moved)`,
`x2 = storesPtr (320 B, moved)`, `x3 = inputPtr`, `x4 = input.length`) on live `init`/`send`/`recv`
variants. -/
@[expose] def cliRunSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (runPhys runSlots : Nat → Nat) (runStack : Nat)
    (abortEnv : SepProp)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := runStack
  pre := fun rb =>
    let res := runEval entries call st input tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 input.length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + input.length ≤ 2 ^ 64 ∧ input.length < 2 ^ 30 ∧
      (res.isPanic = true → dqFs = .full) ∧
      runDom entries call st input tape ∧
      runPhys input.length ≤ physAvail ∧ runSlots input.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn m.Block callPtr .full call ∗
    StoresOwn pl m.Block storesPtr .full st ∗
    ptsTo inputPtr dqIn input ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun _ _ =>
    let res := runEval entries call st input tape
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - runPhys input.length ≤ pa ∧ slotsAvail - runSlots input.length ≤ sa⌝ ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
    | .ok (st', out) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - runPhys input.length ≤ pa ∧ slotsAvail - runSlots input.length ≤ sa⌝ ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

#derive_abi_frames cliRunSpec

abbrev cliRunAtom := rNvCs1I412x8Eqqt_13libsignal_cli3runAtom
#derive_code_word_tree cliRunAtom

end LibsignalBinary.Proofs.Cli.HrmSpecs
