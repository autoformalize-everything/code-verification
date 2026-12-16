/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import ProofLib
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import GeneratedLean.ProtocolAtoms
import BugInjection.Proofs.Computational.PrekeyReject.RecvWiring
import BugInjection.Proofs.Computational.PrekeyReject.BaseFixture
import BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness
import BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms
import BugInjection.Proofs.Computational.PrekeyReject.Bug05Carve
import BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh

/-!
# Computational Disproof Carrier of `Natural/Bug05` (`natural-05-kem-ciphertext-prefix-slice`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-05-kem-ciphertext-prefix-slice` (`<Pqxdh as Handshake>::accept` checks
`kem_ciphertext.len() >= 1569` instead of `== 1569` and slices `[1..1569]`, accepting
oversized Kyber ciphertexts with trailing bytes).

## Proof Structure
1. **Static ELF64 carving (`PrekeyReject.Bug05Carve`):** carves `mutantCliElfBytes` against
   `bug05Pl`, projecting `CliNonProtocolLoaded`, `CliHrmLoadedCtx`, `ProtocolCoreSubCtxs`,
   all RatchetCore sub-contexts, `ProtocolInitBobSessionCtx`, and `bug05PqxdhAcceptAtom`.
2. **Patched machine-code contract (`PrekeyReject.Bug05Pqxdh` + `PrekeyReject.Bug05InitBob`):**
   verifies `bug05PqxdhAcceptAtom` on `bug05BobPre` (`ctBs.length = 1570`, `ourOpkKp = none`,
   prefix `ctBs.take 1569` valid) via 7 literal sub-atom windows and composes it with
   byte-identical `initialize_bob_session` (`ProtoInitBobSessionDecomp`).
3. **Whole-process Clause-6 refutation (`PrekeyReject.RecvWiring` + `PrekeyReject.Bug05Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `prekeyStB`
   receiving `wirePrekey :: bug05Body` (carrying a 1,570-byte `kyber_ciphertext`), proving the
   mutant exits `0` while Clause 6 of `CliPqxdhElfCorrect` requires exit `1`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug05

open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Wire.Top (wire_satisfies)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractAtom)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoAtom)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptSym)
open BugInjection.Proofs.Computational.PrekeyReject.RecvWiring (prekeyReject_bob_recv_disproof)
open BugInjection.Proofs.Computational.PrekeyReject.BaseFixture (
  prekeyStB prekeyStB_in_domain
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness (
  bug05BobPreDecapsOk bug05BobPre bug05BobEval
  bug05Body bug05Body_stdin_cap bug05_pksm_rejected bug05_recv_exec_and_ne
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms (
  bug05PqxdhAcceptAtom bug05HkdfExtractId bug05HkdfExpandId bug05PqxdhInfoId
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Carve (
  bug05Pl bug05LoadedCtx bug05WritableInit bug05FullPlacement bug05TlsLayout
  bug05_parse_ok bug05_carve_static bug05_nonProtocol_loaded_ok bug05_cliStoresDirPut_ok
  bug05_cliHrm_loaded_ok bug05_cliTryDecryptCode_ok
  bug05_protocolCoreSubCtxs_ok bug05_protocolCodecsCore_ok bug05_protocolSession_ok
  bug05_pqxdhCanon_ok bug05_edwardsTorsionFree_ok
  bug05_protocolCodecs_ok bug05_protocolInitBobSession_ok
  bug05_setSessionState_ok bug05_sessionSerialize_ok bug05_findRecvChain_ok
  bug05_ratchetPanicLoc_ok bug05_handshakeKeysDerive_ok bug05_rootKeyCreateChain_ok
  bug05_mkgGen_ok bug05_consumeMk_ok bug05_ckMsgKeys_ok bug05_ckNext_ok
  bug05_mutantPqxdhAccept_loaded_ok bug05_writable_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh (
  cli_bug05_initialize_bob_session_ok
)

private theorem bug05_sym_pqxdhAccept :
    bug05Pl.symAddr pqxdhAcceptSym = bug05Pl.atomAddr bug05PqxdhAcceptAtom.id := by
  decide

private theorem bug05_addr_hkdfExtract :
    bug05Pl.atomAddr bug05HkdfExtractId = bug05Pl.atomAddr hkdfExtractAtom.id := by
  decide

private theorem bug05_addr_hkdfExpand :
    bug05Pl.atomAddr bug05HkdfExpandId = bug05Pl.atomAddr hkdfExpandMultiInfoAtom.id := by
  decide

private theorem bug05_addr_pqxdhInfo :
    bug05Pl.atomAddr bug05PqxdhInfoId =
      bug05Pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id := by
  decide

set_option maxRecDepth 4000000 in
/-- Live-ELF computational disproof of `Natural/Bug05` (`natural-05-kem-ciphertext-prefix-slice`):
the mutant `libsignal-cli` ELF refutes `CliPqxdhElfCorrect` under Clause 6. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  exact prekeyReject_bob_recv_disproof mutantCliElfBytes bug05Pl
    0x241ad0#64 0x200040#64 mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx
    mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes bug05LoadedCtx bug05WritableInit
    bug05BobPreDecapsOk bug05BobPre bug05BobEval
    prekeyStB bug05Body 0#256
    bug05_parse_ok bug05FullPlacement bug05TlsLayout bug05_carve_static
    bug05_nonProtocol_loaded_ok bug05_cliStoresDirPut_ok bug05_cliHrm_loaded_ok
    bug05_cliTryDecryptCode_ok bug05_protocolCoreSubCtxs_ok bug05_protocolCodecsCore_ok
    bug05_protocolSession_ok bug05_protocolCodecs_ok bug05_setSessionState_ok bug05_sessionSerialize_ok
    bug05_findRecvChain_ok bug05_ratchetPanicLoc_ok bug05_handshakeKeysDerive_ok
    bug05_rootKeyCreateChain_ok bug05_mkgGen_ok bug05_consumeMk_ok
    bug05_ckMsgKeys_ok bug05_ckNext_ok bug05_writable_ok
    prekeyStB_in_domain bug05Body_stdin_cap bug05_pksm_rejected bug05_recv_exec_and_ne
    (fun sp0 γ lseFlag featWord _ _ _ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
        oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa =>
      cli_bug05_initialize_bob_session_ok
        (sp0 := sp0) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        bug05FullPlacement
        (runtime_satisfies bug05FullPlacement.runtime)
        (wire_satisfies bug05FullPlacement.wire)
        bug05_nonProtocol_loaded_ok bug05_protocolCoreSubCtxs_ok {} {}
        bug05_pqxdhCanon_ok bug05_edwardsTorsionFree_ok
        bug05_handshakeKeysDerive_ok bug05_protocolInitBobSession_ok
        bug05_mutantPqxdhAccept_loaded_ok
        bug05_sym_pqxdhAccept bug05_addr_hkdfExtract bug05_addr_hkdfExpand bug05_addr_pqxdhInfo
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
        oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa)

end BugInjection.Proofs.Computational.Natural.Bug05
