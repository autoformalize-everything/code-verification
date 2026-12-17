/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Proofs.AsmConstants -- proof-setup: allow-public-import

/-!
# Untrusted Ghost Layouts, Niche Tags, and Session Byte Helpers

**Checked by Lean.** Backward-compatibility re-export of ghost-layout definitions from
`LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs`, plus kernel-checked length and
`AsmConstants` alignment guards.
-/

public section

namespace CryptoVerification.LibsignalTripleRatchetRepr

open CryptoVerification.LibsignalSessionRepr

/-- Guard (kernel-checked): the lengths the binary stores with the literals. -/
theorem issStr_lengths :
    (invalidSessionStructureStr .missingSenderChain).length = 20 ∧
      (invalidSessionStructureStr .missingReceiverChainKey).length = 26 ∧
      (invalidSessionStructureStr .missingRemoteIdentity).length = 27 ∧
      (invalidSessionStructureStr .versionTooLarge).length = 26 := by
  decide +kernel

/-- Guard (kernel-checked): 23 bytes, and `tooFarInFutureStr` is 36 bytes. -/
theorem macFailedStr_length : macFailedStr.length = 23 ∧ tooFarInFutureStr.length = 36 := by
  decide +kernel

-- Kernel-checked alignment between `TripleRatchetDefs` literals and `AsmConstants`.
example : optChainKeyNone = asm64% optionVecNoneWord := rfl
example : noneCap = asm64% optionVecNoneWord := rfl
example : errTag = asm64% resultErrTag := rfl
example : okTagVec = asm64% resultVecOkTag := rfl
example (i : Nat) : speWord i = asm64% speNicheBase + BitVec.ofNat 64 i := rfl

end CryptoVerification.LibsignalTripleRatchetRepr
