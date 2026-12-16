/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` `SendEk` Fine-Grained Sub-Atom Window (`StatesRecvArmSendEkSubAtoms2`)

Compact `CodeAtom` slice `ekSentAd0SubAtom` of `statesRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2

open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (ekSentCt1RecvRecvCt2ChunkAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (checkSubCodeAtom)

@[expose] def ekSentAd0SubAtom : AtomSep.ObjLink.CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0xad0 }
    align := 4
    bytes := [
      0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0x7e#8, 0x08#8, 0x00#8, 0x14#8,
      0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x95#8, 0x01#8, 0x80#8, 0x52#8,
      0x7b#8, 0x08#8, 0x00#8, 0x14#8, 0xe9#8, 0x22#8, 0x40#8, 0x39#8,
      0x3f#8, 0x19#8, 0x00#8, 0x71#8, 0xa1#8, 0x0d#8, 0x00#8, 0x54#8,
      0xe0#8, 0x43#8, 0x1c#8, 0x91#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8,
      0x02#8, 0x3f#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x83#8, 0x0e#8, 0x91#8, 0xe1#8, 0x43#8, 0x1c#8, 0x91#8,
      0xe3#8, 0x2a#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd3#8, 0x41#8, 0xf9#8,
      0xef#8, 0xd7#8, 0x41#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x41#8, 0xf9#8,
      0xee#8, 0xdf#8, 0x41#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8,
      0xe9#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe0#8, 0x62#8, 0x00#8, 0x54#8
    ]
    relocs := [
      { offset := 0x2c, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x40, kind := .call26,
        target := .atom ekSentCt1RecvRecvCt2ChunkAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ekSentAd0SubAtom_ok :
    checkSubCodeAtom statesRecvAtom ekSentAd0SubAtom 0xad0 = true := by decide

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
