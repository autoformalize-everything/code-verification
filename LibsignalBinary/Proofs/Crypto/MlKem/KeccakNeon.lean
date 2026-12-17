/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136

/-!
# Dual-Lane NEON `libcrux_sha3` Bundled Contract Proof (`KeccakNeon`)

Assembles `keccak_neon_holds : KeccakNeonContracts pl` from the verified `0-sorry` `AbiCallOk`
contracts for `keccak2<136, 0x06>` (`SHA3-256`), `keccak2<136, 0x1f>` (`SHAKE-256`), and
`keccak2<72, 0x06>` (`SHA3-512`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon

open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136 (
  keccak2_136_06_atom_ok keccak2_136_06_single_atom_ok
  keccak2_136_1f_atom_ok keccak2_136_1f_single_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72 (
  keccak2_72_06_atom_ok keccak2_72_06_single_atom_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx
)
export LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts
)

/-- Bundled `0-sorry` proof of all 6 dual-lane and single-buffer NEON `libcrux_sha3` contracts. -/
theorem keccak_neon_holds {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl) :
    KeccakNeonContracts pl where
  keccak2_136_06_ok := keccak2_136_06_atom_ok hpl
  keccak2_136_06_single_ok := keccak2_136_06_single_atom_ok hpl
  keccak2_136_1f_ok := keccak2_136_1f_atom_ok hpl
  keccak2_136_1f_single_ok := keccak2_136_1f_single_atom_ok hpl
  keccak2_72_06_ok := keccak2_72_06_atom_ok hpl
  keccak2_72_06_single_ok := keccak2_72_06_single_atom_ok hpl

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
