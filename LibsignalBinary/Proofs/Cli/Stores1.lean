/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropRec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ParseFmt
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.StoresDir

/-!
# `libsignal_cli::stores` Placement, Budgets, & Leaf Contracts (`Cli.Stores1`)

Symbol-to-atom trait placement (`CliStoresTraitSymPlacement`), uniform per-poll heap/stack budgets,
`StoresDrop` noop export, and `StoresDir` / `Parse` intra-crate leaf contracts
(`CliMainRunLeafDeps`, `CliStoresIntraDeps`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Stores1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches CodeAtomLoaded
  sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx cliDropGlueGetIdentityClosureAtom
  drop_glue_get_identity_closure_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDefs (decimalSpec pathSpec addressTextSpec
  decodeKyberPreKeySpec dirGetSpec dirPutStringSpec dirPutStrSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (noopRetSpec)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliAddressSpec CliMainRunLeafDeps)
open LibsignalBinary.Generated.Cli (
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom)

/-! ## 1. Trait-Method Symbol Placement & Unified Per-Poll Budgets -/

export LibsignalBinary.Proofs.LinkBase (CliStoresTraitSymPlacement)

@[expose] def STORES_POLL_FIXED_PHYS : Nat := 18000000
@[expose] def STORES_POLL_FIXED_SLOTS : Nat := 684
@[expose] def STORES_SPK_POLL_PHYS : Nat := 68000000
@[expose] def STORES_SPK_POLL_SLOTS : Nat := 1440
@[expose] def STORES_KPK_POLL_PHYS : Nat := 83200000
@[expose] def STORES_KPK_POLL_SLOTS : Nat := 2016
@[expose] def storesSessPollPhys (sessCodecPhys : Nat) : Nat := 21800000 + sessCodecPhys
@[expose] def storesSessPollSlots (sessCodecSlots : Nat) : Nat := 684 + sessCodecSlots
@[expose] def storesKeyPollPhys (keyCodecPhys : Nat) : Nat := Nat.max 44100000 (15200000 + keyCodecPhys)
@[expose] def storesKeyPollSlots (keyCodecSlots : Nat) : Nat := Nat.max 1404 (576 + keyCodecSlots)

@[expose] def storesPollStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

theorem reallocPhysCost_le_6144 {req : Nat} (hle : req ≤ 6144) :
    reallocPhysCost req ≤ 425984 := by
  unfold reallocPhysCost mallocPhysCost MMAP_THRESHOLD
  split_ifs with hlt
  · have hmin : Nat.min 1081344 (131072 + 48 * req) ≤ 131072 + 48 * req := Nat.min_le_right _ _
    omega
  · omega

theorem mallocSlotsCost_le_step (req : Nat) : mallocSlotsCost req ≤ IO_STEP_SLOTS := by
  unfold mallocSlotsCost IO_STEP_SLOTS; split_ifs <;> omega

theorem abiCallOk_of_pre_false {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hf : ∀ rb, spec.pre rb ⊢ ⌜False⌝) :
    AbiCallOk onExit entry ctx spec := fun rb cap _ _ =>
  Reaches.assert_pure (φ := False)
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hf rb))))
      (by sep_frame)) False.elim

/-! ## 2. `StoresDrop` Noop & Intra-Crate Leaf Contracts -/

section LeafContracts

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]

theorem fut_drop_noop_ok (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec :=
  drop_glue_get_identity_closure_atom_ok hctx

theorem fut_drop_noop_of_stores_ctx (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueGetIdentityClosureAtom pl :=
    Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro _rb _hsp; dsimp only [noopRetSpec]; sym_ret

theorem decimal_stores_ok (m : MallocngIface onExit pl) (hpl : CliStoresPlacement pl)
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ∀ sretPtr id pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id) ctx
        (decimalSpec m sretPtr id pa sa) :=
  fun sretPtr id pa sa => Parse.decimal_stores_ok m sretPtr id pa sa hpl hctx hrt hm

theorem address_text_stores_ok (m : MallocngIface onExit pl) (hpl : CliStoresPlacement pl)
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ∀ sretPtr addrPtr dq nm dev pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id) ctx
        (addressTextSpec m sretPtr addrPtr dq nm dev pa sa) :=
  fun sretPtr addrPtr dq nm dev pa sa =>
    Parse.address_text_stores_ok m sretPtr addrPtr dq nm dev pa sa hpl hctx hrt hm

theorem decode_kyber_pre_key_ok (m : MallocngIface onExit pl) (hpl : CliParsePlacement pl)
    (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    ∀ sretPtr slicePtr dqSlice bs pa sa, bs ≠ [] →
      AbiCallOk onExit
        (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx
        (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs pa sa) :=
  fun sretPtr slicePtr dqSlice bs pa sa hne =>
    Parse.decode_kyber_pre_key_ok m sretPtr slicePtr dqSlice bs pa sa hne hpl hctx hext

private theorem ext_parseDecimalU8Digits_eq (acc : Nat) (bs : List (BitVec 8)) :
    ParseDefs.parseDecimalU8Digits acc bs = ExtDepsTypes.parseDecimalU8Digits acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons _ _ ih =>
    simp only [ParseDefs.parseDecimalU8Digits, ExtDepsTypes.parseDecimalU8Digits]
    split_ifs <;> [rfl; rfl; exact ih _]

private theorem ext_parseDeviceIdBytes_eq (bs : List (BitVec 8)) :
    ParseDefs.parseDeviceIdBytes bs = ExtDepsTypes.parseDeviceIdBytes bs := by
  cases bs with
  | nil => rfl
  | cons b0 rest =>
    cases rest with
    | nil =>
      by_cases h1 : b0 = 0x2b#8
      · subst h1; rfl
      · by_cases h2 : b0 = 0x2d#8
        · subst h2; rfl
        · simp only [ParseDefs.parseDeviceIdBytes, ExtDepsTypes.parseDeviceIdBytes,
            ext_parseDecimalU8Digits_eq]
          cases ExtDepsTypes.parseDecimalU8Digits 0 [b0] <;> rfl
    | cons b1 tl =>
      by_cases h1 : b0 = 0x2b#8
      · subst h1
        simp only [ParseDefs.parseDeviceIdBytes, ExtDepsTypes.parseDeviceIdBytes,
          ext_parseDecimalU8Digits_eq]
        cases ExtDepsTypes.parseDecimalU8Digits 0 (b1 :: tl) <;> rfl
      · simp only [ParseDefs.parseDeviceIdBytes, ExtDepsTypes.parseDeviceIdBytes, h1,
          ext_parseDecimalU8Digits_eq]
        cases ExtDepsTypes.parseDecimalU8Digits 0 (b0 :: b1 :: tl) <;> rfl

private theorem ext_parseCliAddress_eq
    (f : List (BitVec 8) → Option (List.Vector (BitVec 8) 16)) (bs : List (BitVec 8)) :
    ParseDefs.parseCliAddress f bs = ExtDepsTypes.parseCliAddress f bs := by
  unfold ParseDefs.parseCliAddress ExtDepsTypes.parseCliAddress
  cases VerifiedLibraries.RustStd.Pure.findLastByte bs 0x2e#8 with
  | none => rfl
  | some idx =>
    dsimp only
    cases CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse f (bs.take idx) with
    | none => rfl
    | some _ =>
      dsimp only; rw [ext_parseDeviceIdBytes_eq]
      cases ExtDepsTypes.parseDeviceIdBytes (bs.drop (idx + 1)) <;> rfl

private theorem ext_cliAddressSpec_eq (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64)
    (dqStr : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    ParseFmt.cliAddressSpec m sretPtr strPtr dqStr bs pa sa =
      cliAddressSpec m sretPtr strPtr dqStr bs pa sa := by
  have hown : ∀ opt, ParseDefs.CliOptAddressOwn m.Block sretPtr .full opt =
      ExtDepsTypes.CliOptAddressOwn m.Block sretPtr .full opt := fun opt => by
    cases opt with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
  have halen : ParseFmt.cliAddressAllocLen bs = MainRunDefs.cliAddressAllocLen bs := by
    unfold ParseFmt.cliAddressAllocLen MainRunDefs.cliAddressAllocLen
    rw [ext_parseCliAddress_eq]
    cases ExtDepsTypes.parseCliAddress _ bs with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
  unfold ParseFmt.cliAddressSpec cliAddressSpec
  simp only [halen, ext_parseCliAddress_eq, hown]

theorem cli_address_ok (m : MallocngIface onExit pl) (hpl : CliParsePlacement pl)
    (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    ∀ sretPtr strPtr dqStr bs pa sa,
      AbiCallOk onExit (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
        (cliAddressSpec m sretPtr strPtr dqStr bs pa sa) := fun sretPtr strPtr dqStr bs pa sa => by
  rw [← ext_cliAddressSpec_eq]
  exact Parse.cli_address_ok m sretPtr strPtr dqStr bs pa sa hpl hctx hext

section WithStoresExt

variable {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop}
  {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

theorem dir_get_ok (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
        (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    ∀ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id)
        ctx (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa) :=
  StoresDir.dir_get_ok hpl hctx hext hpath

theorem cliMainRunLeafDeps_mk (hplP : CliParsePlacement pl) (hctxP : ctx ⊢ CliParseLoadedCtx pl)
    (hextP : CliParseExtDeps onExit pl ctx m) (hplS : CliStoresPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hextS : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
        (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    CliMainRunLeafDeps onExit pl ctx m where
  dir_get_ok := StoresDir.dir_get_ok hplS hctxS hextS hpath
  path_ok := fun sr dp np dqD dqN db nb pa sa =>
    Parse.path_ok m sr dp np dqD dqN db nb pa sa hplP hctxP hextP.runtimeCtx hextP.mallocCtx
  cli_address_ok := fun sr sp dq bs pa sa => by
    rw [← ext_cliAddressSpec_eq]
    exact Parse.cli_address_ok m sr sp dq bs pa sa hplP hctxP hextP
  kem_pub_deserialize_ok := fun sr sp dq bs pa sa =>
    Parse.kem_public_key_deserialize_ok m sr sp dq bs pa sa hplP hctxP hextP

theorem cliStoresIntraDeps_mk (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ s dP nP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
        (pathSpec m s dP nP dqD dqN d n pa sa))
    (hkpk : ∀ s sP dq bs pa sa, bs ≠ [] →
      AbiCallOk onExit
        (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx
        (decodeKyberPreKeySpec m s sP dq bs pa sa)) :
    CliStoresIntraDeps onExit pl ctx m :=
  StoresDir.cliStoresIntraDeps_of_parse hpl hctx hdirPut hext
    (decimal_stores_ok m hpl hctx hext.runtimeCtx hext.mallocCtx)
    hpath (address_text_stores_ok m hpl hctx hext.runtimeCtx hext.mallocCtx) hkpk

end WithStoresExt

theorem cliStoresIntraDeps_mk_with_put {m : MallocngIface onExit pl} {allowDirPut : Prop}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ s dP nP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
        (pathSpec m s dP nP dqD dqN d n pa sa))
    (hkpk : ∀ s sP dq bs pa sa, bs ≠ [] →
      AbiCallOk onExit
        (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx
        (decodeKyberPreKeySpec m s sP dq bs pa sa))
    (hputString : allowDirPut → ∀ dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa,
      AbiCallOk onExit
        (pl.atomAddr rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id)
        ctx (dirPutStringSpec m dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa))
    (hputStr : allowDirPut → ∀ dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa,
      AbiCallOk onExit
        (pl.atomAddr rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id)
        ctx (dirPutStrSpec m dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa)) :
    CliStoresIntraDeps onExit pl ctx m allowDirPut :=
  ⟨decimal_stores_ok m hpl hctx hext.runtimeCtx hext.mallocCtx,
    hpath, address_text_stores_ok m hpl hctx hext.runtimeCtx hext.mallocCtx,
    hkpk, StoresDir.dir_get_ok hpl hctx hext hpath, hputString, hputStr⟩

end LeafContracts

end LibsignalBinary.Proofs.Cli.Stores1
