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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmtPath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtAddrText
import LibsignalBinary.Proofs.Cli.ParseProstDecode

/-!
# `libsignal_cli` Parsing, Formatting, & Prost Decoding Subsystem (`Cli.Parse`)

Top-level assembly module for `LibsignalBinary` exporting `0-sorry` `AbiCallOk` contracts for
`stores::{decimal, path, address_text, decode_kyber_pre_key}`, `libsignal_cli::address`,
`<kem::Key<Public>>::deserialize`, `RawVec<(String, Vec<u8>)>::grow_one`, and `<str as ToOwned>::to_owned`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Parse

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  growOneDirEntryAtom strToOwnedAtom rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec strToOwnedSpec
  grow_one_dir_entry_fresh_atom_ok grow_one_dir_entry_grow_atom_ok str_to_owned_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (decimalAtom stores_decimal_atom_ok stores_decimal_stores_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (
  cliKemPubDeserializeAtom kemPublicKeyDeserializeSpec kem_public_key_deserialize_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt (addressAtom cliAddressSpec cli_address_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  pathAtom storesPathSpec stores_path_atom_ok stores_path_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtAddrText (
  addressTextAtom stores_address_text_atom_ok stores_address_text_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode (decode_kyber_pre_key_nonempty_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDefs (decimalSpec addressTextSpec decodeKyberPreKeySpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
)

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

/-! ## 1. `stores::{decimal, path, address_text}` (`CliParse*` & `CliStores*` Contexts) -/

theorem decimal_ok (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem decimal_stores_ok (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_stores_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem path_ok (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) :=
  stores_path_atom_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail hpl hctx hrt hm

theorem path_stores_ok (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) :=
  stores_path_stores_atom_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
    physAvail slotsAvail hpl hctx hrt hm

theorem address_text_ok (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_atom_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail hpl hctx hrt hm

theorem address_text_stores_ok (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_stores_atom_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail hpl hctx hrt hm

/-! ## 2. `decode_kyber_pre_key`, `address`, & `<kem::Key<Public>>::deserialize` -/

theorem decode_kyber_pre_key_ok (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  decode_kyber_pre_key_nonempty_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hne hpl hctx hext

theorem cli_address_ok (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dqStr bs physAvail slotsAvail) :=
  cli_address_atom_ok m sretPtr strPtr dqStr bs physAvail slotsAvail hpl hctx hext

theorem kem_public_key_deserialize_ok (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

/-! ## 3. `grow_one` & `ToOwned` Helpers (`MainExecParse*`) -/

theorem grow_one_dir_entry_fresh_ok (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) :=
  grow_one_dir_entry_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm

theorem grow_one_dir_entry_grow_ok (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  grow_one_dir_entry_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm

theorem str_to_owned_ok (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dq bs physAvail slotsAvail m.mallocStackNeed) :=
  str_to_owned_atom_ok m sretPtr srcPtr dq bs physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Cli.Parse
