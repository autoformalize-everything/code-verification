/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import

/-!
# Placement, Loaded Context, and `AbiSpec` for `cpufeatures` & `aes`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Base

open AtomSep (SepProp SepPersistent Dfrac AbiSpec ptsTo ptsToU64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (encodeAuxvPairs lookupAuxvFirst ErrnoOwn)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice8bitsliceAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice12inv_bitsliceAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice9sub_bytesAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13inv_sub_bytesAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_1Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_3Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_1Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_2Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_3Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice10memshift32Atom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice11xor_columnsAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom
  rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom
  cst16_off0Atom cst16_off10Atom cst16_off20Atom
)

/-- Mangled symbol name for `cpufeatures::aarch64::getauxval_hwcap`. -/
@[expose] def getauxvalHwcapSym : String :=
  "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap"

/-- Static symbol-to-atom and veneer-absence placement conditions for `cpufeatures::getauxval_hwcap`. -/
structure AesPlacement (pl : LinkPlacement) : Prop where
  sym_hwcap :
    pl.symAddr getauxvalHwcapSym =
      pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id := by decide
  ven_hwcap_getauxval :
    pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none := by
    decide

/-- Persistent loaded `.text` and `.rodata.cst16` atoms for `cpufeatures` and `aes::soft::fixslice`. -/
@[expose] def AesLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice8bitsliceAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice12inv_bitsliceAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice9sub_bytesAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13inv_sub_bytesAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_1Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice13mix_columns_3Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_1Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_2Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice17inv_mix_columns_3Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice10memshift32Atom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice11xor_columnsAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice19aes256_key_scheduleAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_encryptAtom pl ∗
  CodeAtomLoaded rNvNtNtCsb7bNH8B6C8Z_3aes4soft8fixslice14aes256_decryptAtom pl ∗
  RODataAtomLoaded cst16_off0Atom pl ∗
  RODataAtomLoaded cst16_off10Atom pl ∗
  RODataAtomLoaded cst16_off20Atom pl

instance instSepPersistentAesLoadedCtx (pl : LinkPlacement) :
    SepPersistent (AesLoadedCtx pl) := by
  unfold AesLoadedCtx; infer_instance

/-- AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap()` (`AT_HWCAP = 16`). -/
@[expose] def getauxvalHwcapSpec (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 32
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = lookupAuxvFirst pairs 16#64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn

end LibsignalBinary.Proofs.Crypto.Aes.Base
