/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Static Placement & Loaded Context for the 8 New `keygen` `CliAtoms` (`Cli.KeygenPlacement`)

Cycle-free leaf module imported by `LinkBase`, `CliElfCarve`, and `KeygenPoolDefs`, pinning the
8 mangled symbol names, `CodeAtom` abbreviations, `CliKeygenPlacement`, and `CliKeygenLoadedCtx`
for the non-crypto `libsignal-cli` `keygen` helpers (`C07`–`C11`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPlacement

open AtomSep (SepProp SepPersistent CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Cli (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECs1I412x8Eqqt_13libsignal_cliAtom
  rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecCs1I412x8Eqqt_13libsignal_cliAtom
  rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom
  rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom
  rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom
  rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom
  rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom
)

/-- Mangled symbol for `prost::encoding::varint::encode_varint::<Vec<u8>>` (`C002`). -/
@[expose] def cliEncodeVarintSym : String :=
  "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `<SignedPreKeyRecordStructure as prost::Message>::encode_to_vec` (`C001`). -/
@[expose] def cliSpkEncodeToVecSym : String :=
  "_RNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecCs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `<KyberPreKeyRecord as GenericSignedPreKey>::new`. -/
@[expose] def cliKyberPreKeyNewSym : String :=
  "_RNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `libsignal_cli::stores::OneTimePreKeyFiles::save`. -/
@[expose] def cliOneTimePreKeyFilesSaveSym : String :=
  "_RNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4save"

/-- Mangled symbol for `libsignal_cli::stores::KyberPreKeyFiles::save_one_time`. -/
@[expose] def cliKyberPreKeyFilesSaveOneTimeSym : String :=
  "_RNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_time"

/-- Mangled symbol for `libsignal_cli::stores::KyberPreKeyFiles::save_last_resort`. -/
@[expose] def cliKyberPreKeyFilesSaveLastResortSym : String :=
  "_RNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resort"

/-- Mangled symbol for `libsignal_cli::public::PublicFiles::one_time_pre_key`. -/
@[expose] def cliPublicFilesOneTimePreKeySym : String :=
  "_RNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_key"

/-- Mangled symbol for `libsignal_cli::public::PublicFiles::kyber_pre_key`. -/
@[expose] def cliPublicFilesKyberPreKeySym : String :=
  "_RNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_key"

abbrev cliEncodeVarintAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECs1I412x8Eqqt_13libsignal_cliAtom
#derive_code_word_tree cliEncodeVarintAtom
abbrev cliSpkEncodeToVecAtom :=
  rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecCs1I412x8Eqqt_13libsignal_cliAtom
#derive_code_word_tree cliSpkEncodeToVecAtom
abbrev cliKyberPreKeyNewAtom :=
  rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliOneTimePreKeyFilesSaveAtom :=
  rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom
abbrev cliKyberPreKeyFilesSaveOneTimeAtom :=
  rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom
abbrev cliKyberPreKeyFilesSaveLastResortAtom :=
  rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom
abbrev cliPublicFilesOneTimePreKeyAtom :=
  rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom
abbrev cliPublicFilesKyberPreKeyAtom :=
  rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom

/-- Static symbol-to-atom and veneer-absence invariants for the 8 new `keygen` `CliAtoms`. -/
structure CliKeygenPlacement (pl : LinkPlacement) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl
  sym_encode_varint :
    pl.symAddr cliEncodeVarintSym = pl.atomAddr cliEncodeVarintAtom.id := by decide
  sym_spk_encode_to_vec :
    pl.symAddr cliSpkEncodeToVecSym = pl.atomAddr cliSpkEncodeToVecAtom.id := by decide
  sym_kyber_pre_key_new :
    pl.symAddr cliKyberPreKeyNewSym = pl.atomAddr cliKyberPreKeyNewAtom.id := by decide
  sym_opk_save :
    pl.symAddr cliOneTimePreKeyFilesSaveSym = pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id := by decide
  sym_kpk_save_one_time :
    pl.symAddr cliKyberPreKeyFilesSaveOneTimeSym =
      pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id := by decide
  sym_kpk_save_last_resort :
    pl.symAddr cliKyberPreKeyFilesSaveLastResortSym =
      pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id := by decide
  sym_pub_one_time_pre_key :
    pl.symAddr cliPublicFilesOneTimePreKeySym =
      pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id := by decide
  sym_pub_kyber_pre_key :
    pl.symAddr cliPublicFilesKyberPreKeySym =
      pl.atomAddr cliPublicFilesKyberPreKeyAtom.id := by decide

/-- Persistent code-atom bundle for the 8 new non-crypto `keygen` `CliAtoms`. -/
@[expose] def CliKeygenLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded cliEncodeVarintAtom pl ∗
  CodeAtomLoaded cliSpkEncodeToVecAtom pl ∗
  CodeAtomLoaded cliKyberPreKeyNewAtom pl ∗
  CodeAtomLoaded cliOneTimePreKeyFilesSaveAtom pl ∗
  CodeAtomLoaded cliKyberPreKeyFilesSaveOneTimeAtom pl ∗
  CodeAtomLoaded cliKyberPreKeyFilesSaveLastResortAtom pl ∗
  CodeAtomLoaded cliPublicFilesOneTimePreKeyAtom pl ∗
  CodeAtomLoaded cliPublicFilesKyberPreKeyAtom pl

instance instSepPersistentCliKeygenLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliKeygenLoadedCtx pl) := by
  unfold CliKeygenLoadedCtx; infer_instance

end LibsignalBinary.Proofs.Cli.KeygenPlacement
