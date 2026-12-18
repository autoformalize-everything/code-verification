/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 Scalar `rej_sample` 24-Byte Sub-Atoms & Register-Binder (`KyberSampleRej0`)

Exports the two `772`-byte (`0x304`-B) relocation-free scalar rejection-sampling sub-atoms
(`rejInnerSegAtom`, `rejInnerDec2SegAtom`) verified by `AutoRejEngine`, plus `bind_regs_code`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn)
open AtomSep.ObjLink (CodeAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom subAtom
)

/-- Shared `772`-byte (`0x304`-B) scalar `rej_sample` 24-byte-chunk loop (`enc1`, `enc2`, `dec1`). -/
@[expose] def rejInnerSegAtom : CodeAtom :=
  subAtom 1000 (slice_atom_bytes% kyberEncapsNeonAtom 0x2600 0x304)

theorem rejInnerSegAtom_len : rejInnerSegAtom.bytes.length = 0x304 := by decide +kernel

/-- `772`-byte (`0x304`-B) scalar `rej_sample` loop variant at `dec +0x6d10..+0x7014`. -/
@[expose] def rejInnerDec2SegAtom : CodeAtom :=
  subAtom 1001 (slice_atom_bytes% kyberDecapsNeonAtom 0x6d10 0x304)
#derive_code_word_tree rejInnerDec2SegAtom

theorem rejInnerDec2SegAtom_len : rejInnerDec2SegAtom.bytes.length = 0x304 := by decide +kernel

theorem bind_regs_code {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
