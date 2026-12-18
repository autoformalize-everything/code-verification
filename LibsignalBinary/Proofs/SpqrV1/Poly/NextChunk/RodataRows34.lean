/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRowsCommon
import LibsignalBinary.Proofs.SpqrV1.Poly.GF16Fast
import LibsignalBinary.Proofs.SpqrV1Sync.GF16Laws

/-!
# `COMPLETE_POINTS_POLYS_34` Row Evaluation

**Checked by Lean.**

Kernel-checked evaluation of the 34 precomputed degree-33 Lagrange basis polynomials in
`COMPLETE_POINTS_POLYS_34`.
-/

public section


namespace CryptoVerification.SpqrV1.Poly.NextChunk

open CryptoVerification.LibsignalSpqrV1

@[expose] def cp34Row0 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0001#16⟩, ⟨0x4074#16⟩, ⟨0xe159#16⟩, ⟨0xd324#16⟩, ⟨0x59e4#16⟩, ⟨0x59e4#16⟩, ⟨0x0000#16⟩, ⟨0x84dd#16⟩, ⟨0x9d00#16⟩,
    ⟨0x9d00#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x7a77#16⟩, ⟨0xb316#16⟩, ⟨0xb316#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x8ca2#16⟩, ⟨0x96ab#16⟩, ⟨0x96ab#16⟩ ] }


@[expose] def cp34Row1 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0001#16⟩, ⟨0x4075#16⟩, ⟨0xa12c#16⟩, ⟨0x7208#16⟩, ⟨0x2bec#16⟩, ⟨0x7208#16⟩, ⟨0x7208#16⟩, ⟨0xf6d5#16⟩,
    ⟨0x6bd5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0x8ca2#16⟩, ⟨0x3fb4#16⟩,
    ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩,
    ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x0000#16⟩, ⟨0x96ab#16⟩ ] }


@[expose] def cp34Row2 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x78c9#16⟩, ⟨0xee1d#16⟩, ⟨0xc8a1#16⟩, ⟨0xad53#16⟩, ⟨0x837f#16⟩, ⟨0x9469#16⟩, ⟨0xc231#16⟩, ⟨0x2a0f#16⟩,
    ⟨0xe695#16⟩, ⟨0x80d8#16⟩, ⟨0x406c#16⟩, ⟨0x2036#16⟩, ⟨0x101b#16⟩, ⟨0x8008#16⟩, ⟨0x4004#16⟩, ⟨0xec88#16⟩, ⟨0x920b#16⟩,
    ⟨0x254f#16⟩, ⟨0x9aa2#16⟩, ⟨0x4d51#16⟩, ⟨0xaead#16⟩, ⟨0xdf53#16⟩, ⟨0xe7ac#16⟩, ⟨0x73d6#16⟩, ⟨0x39eb#16⟩, ⟨0x94f0#16⟩,
    ⟨0x4a78#16⟩, ⟨0x253c#16⟩, ⟨0x129e#16⟩, ⟨0x094f#16⟩, ⟨0x8ca2#16⟩, ⟨0x1dd0#16⟩, ⟨0xfb49#16⟩ ] }


@[expose] def cp34Row3 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x508e#16⟩, ⟨0xac2b#16⟩, ⟨0xb12c#16⟩, ⟨0xe119#16⟩, ⟨0xc66c#16⟩, ⟨0x2b46#16⟩, ⟨0xe93b#16⟩, ⟨0xdaf5#16⟩,
    ⟨0x1b49#16⟩, ⟨0x5bdd#16⟩, ⟨0xc6b2#16⟩, ⟨0x426e#16⟩, ⟨0xce23#16⟩, ⟨0x45e1#16⟩, ⟨0xcca6#16⟩, ⟨0x3c97#16⟩, ⟨0xac07#16⟩,
    ⟨0xdc77#16⟩, ⟨0xbbd4#16⟩, ⟨0x694c#16⟩, ⟨0xd73d#16⟩, ⟨0xbd12#16⟩, ⟨0x6b0e#16⟩, ⟨0x26fa#16⟩, ⟨0xedaf#16⟩, ⟨0x5b65#16⟩,
    ⟨0xc6da#16⟩, ⟨0xb24f#16⟩, ⟨0x9e3c#16⟩, ⟨0x85ed#16⟩, ⟨0x8ca2#16⟩, ⟨0xe699#16⟩, ⟨0xfb49#16⟩ ] }


@[expose] def cp34Row4 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x10c5#16⟩, ⟨0xd189#16⟩, ⟨0xc0ef#16⟩, ⟨0xfbec#16⟩, ⟨0x4a51#16⟩, ⟨0xaa39#16⟩, ⟨0xe689#16⟩, ⟨0xd716#16⟩,
    ⟨0x56f3#16⟩, ⟨0xba8d#16⟩, ⟨0xe2a4#16⟩, ⟨0x38a9#16⟩, ⟨0xc22d#16⟩, ⟨0xfc8c#16⟩, ⟨0x3f23#16⟩, ⟨0x99ff#16⟩, ⟨0xe070#16⟩,
    ⟨0xba11#16⟩, ⟨0xe283#16⟩, ⟨0x7ca2#16⟩, ⟨0x972d#16⟩, ⟨0xe9cc#16⟩, ⟨0x3a73#16⟩, ⟨0x4a9e#16⟩, ⟨0x9aa2#16⟩, ⟨0xaead#16⟩,
    ⟨0xe7ac#16⟩, ⟨0x39eb#16⟩, ⟨0x4a78#16⟩, ⟨0x129e#16⟩, ⟨0x8ca2#16⟩, ⟨0xe58e#16⟩, ⟨0x9478#16⟩ ] }


@[expose] def cp34Row5 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xb5aa#16⟩, ⟨0x9a40#16⟩, ⟨0x481f#16⟩, ⟨0x11b9#16⟩, ⟨0x3a52#16⟩, ⟨0xc29c#16⟩, ⟨0x6f7b#16⟩, ⟨0x9475#16⟩,
    ⟨0xf28d#16⟩, ⟨0x4cbb#16⟩, ⟨0xb689#16⟩, ⟨0xd484#16⟩, ⟨0x3bd4#16⟩, ⟨0x5d93#16⟩, ⟨0xb381#16⟩, ⟨0x6dbf#16⟩, ⟨0x1479#16⟩,
    ⟨0x5c10#16⟩, ⟨0xb3fe#16⟩, ⟨0xd59f#16⟩, ⟨0x6b84#16⟩, ⟨0x4d83#16⟩, ⟨0xb6d1#16⟩, ⟨0x7492#16⟩, ⟨0xbbd4#16⟩, ⟨0xd73d#16⟩,
    ⟨0x6b0e#16⟩, ⟨0xedaf#16⟩, ⟨0xc6da#16⟩, ⟨0x9e3c#16⟩, ⟨0x8ca2#16⟩, ⟨0x71f6#16⟩, ⟨0x9478#16⟩ ] }


@[expose] def cp34Row6 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x1377#16⟩, ⟨0x6fcb#16⟩, ⟨0xb0ff#16⟩, ⟨0x757e#16⟩, ⟨0x1aa2#16⟩, ⟨0xf801#16⟩, ⟨0xa3fa#16⟩, ⟨0x685c#16⟩,
    ⟨0x0f84#16⟩, ⟨0xeed9#16⟩, ⟨0x5527#16⟩, ⟨0x918b#16⟩, ⟨0x4040#16⟩, ⟨0x1fe0#16⟩, ⟨0x0550#16⟩, ⟨0x6803#16⟩, ⟨0xe3a5#16⟩,
    ⟨0xdf14#16⟩, ⟨0xd57f#16⟩, ⟨0xae6f#16⟩, ⟨0x4aee#16⟩, ⟨0xecd4#16⟩, ⟨0xdddf#16⟩, ⟨0x5da6#16⟩, ⟨0xea48#16⟩, ⟨0xdce5#16⟩,
    ⟨0xadd4#16⟩, ⟨0xc25f#16⟩, ⟨0x58e6#16⟩, ⟨0x1bd1#16⟩, ⟨0x8ca2#16⟩, ⟨0xef82#16⟩, ⟨0x9fe9#16⟩ ] }


@[expose] def cp34Row7 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xa8b9#16⟩, ⟨0xf8a3#16⟩, ⟨0x6aa4#16⟩, ⟨0x271c#16⟩, ⟨0xbf3d#16⟩, ⟨0xe733#16⟩, ⟨0xf7d7#16⟩, ⟨0xdc48#16⟩,
    ⟨0x8c6b#16⟩, ⟨0x470c#16⟩, ⟨0x7101#16⟩, ⟨0xc6b1#16⟩, ⟨0x9154#16⟩, ⟨0x8dc3#16⟩, ⟨0x89f2#16⟩, ⟨0x9f52#16⟩, ⟨0x3233#16⟩,
    ⟨0xdd22#16⟩, ⟨0x29d6#16⟩, ⟨0xd840#16⟩, ⟨0x4375#16⟩, ⟨0xa678#16⟩, ⟨0x517d#16⟩, ⟨0xcb15#16⟩, ⟨0x93d8#16⟩, ⟨0xe642#16⟩,
    ⟨0x2176#16⟩, ⟨0x0dca#16⟩, ⟨0xd444#16⟩, ⟨0x9773#16⟩, ⟨0x8ca2#16⟩, ⟨0x706b#16⟩, ⟨0x9fe9#16⟩ ] }


@[expose] def cp34Row8 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x8479#16⟩, ⟨0x540a#16⟩, ⟨0xaf3a#16⟩, ⟨0xf9b1#16⟩, ⟨0xb677#16⟩, ⟨0xfb8d#16⟩, ⟨0x7972#16⟩, ⟨0xb83a#16⟩,
    ⟨0xb485#16⟩, ⟨0x1f16#16⟩, ⟨0x47e0#16⟩, ⟨0x08fc#16⟩, ⟨0x891a#16⟩, ⟨0xdd24#16⟩, ⟨0x93a1#16⟩, ⟨0x951a#16⟩, ⟨0xac4a#16⟩,
    ⟨0xab60#16⟩, ⟨0x156c#16⟩, ⟨0x8aa8#16⟩, ⟨0x1155#16⟩, ⟨0x6429#16⟩, ⟨0xe283#16⟩, ⟨0x3e51#16⟩, ⟨0xe9cc#16⟩, ⟨0x953c#16⟩,
    ⟨0x9aa2#16⟩, ⟨0xdf53#16⟩, ⟨0x39eb#16⟩, ⟨0x253c#16⟩, ⟨0x8ca2#16⟩, ⟨0xa8ff#16⟩, ⟨0x8c8b#16⟩ ] }


@[expose] def cp34Row9 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0dc4#16⟩, ⟨0xf11a#16⟩, ⟨0xe3e6#16⟩, ⟨0x502b#16⟩, ⟨0x9321#16⟩, ⟨0xe34e#16⟩, ⟨0x84f2#16⟩, ⟨0x0c0f#16⟩,
    ⟨0x2ff9#16⟩, ⟨0xb073#16⟩, ⟨0xc241#16⟩, ⟨0x8045#16⟩, ⟨0xaff2#16⟩, ⟨0xe71b#16⟩, ⟨0x1f03#16⟩, ⟨0x0d2e#16⟩, ⟨0x8cd7#16⟩,
    ⟨0x9ea6#16⟩, ⟨0xe1ef#16⟩, ⟨0x5271#16⟩, ⟨0x469f#16⟩, ⟨0x2f34#16⟩, ⟨0x6e21#16⟩, ⟨0x9725#16⟩, ⟨0xc627#16⟩, ⟨0xa600#16⟩,
    ⟨0x1600#16⟩, ⟨0x4f26#16⟩, ⟨0xb549#16⟩, ⟨0xa99e#16⟩, ⟨0x8ca2#16⟩, ⟨0x2474#16⟩, ⟨0x8c8b#16⟩ ] }


@[expose] def cp34Row10 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x06c2#16⟩, ⟨0x70af#16⟩, ⟨0xec25#16⟩, ⟨0x5544#16⟩, ⟨0x75d9#16⟩, ⟨0x0899#16⟩, ⟨0xd944#16⟩, ⟨0xfdea#16⟩,
    ⟨0x7e49#16⟩, ⟨0xb374#16⟩, ⟨0xb2dc#16⟩, ⟨0x42e1#16⟩, ⟨0x72e6#16⟩, ⟨0x5d18#16⟩, ⟨0xa9d2#16⟩, ⟨0x4bde#16⟩, ⟨0xbc16#16⟩,
    ⟨0x54db#16⟩, ⟨0xd0b1#16⟩, ⟨0xc540#16⟩, ⟨0x4f77#16⟩, ⟨0x2326#16⟩, ⟨0x052f#16⟩, ⟨0xd883#16⟩, ⟨0x3414#16⟩, ⟨0x5755#16⟩,
    ⟨0xd0da#16⟩, ⟨0x1d49#16⟩, ⟨0x2b75#16⟩, ⟨0x2c73#16⟩, ⟨0x8ca2#16⟩, ⟨0xd630#16⟩, ⟨0xd997#16⟩ ] }


@[expose] def cp34Row11 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xedaa#16⟩, ⟨0x3d08#16⟩, ⟨0xa789#16⟩, ⟨0x0f5e#16⟩, ⟨0x9a26#16⟩, ⟨0xa3cf#16⟩, ⟨0xf91b#16⟩, ⟨0xbb33#16⟩,
    ⟨0x54b8#16⟩, ⟨0xd23c#16⟩, ⟨0x4776#16⟩, ⟨0x5220#16⟩, ⟨0x7ce3#16⟩, ⟨0x541b#16⟩, ⟨0x2570#16⟩, ⟨0x2269#16⟩, ⟨0x65e6#16⟩,
    ⟨0x853d#16⟩, ⟨0x89e6#16⟩, ⟨0x3ad3#16⟩, ⟨0xed8f#16⟩, ⟨0x86d8#16⟩, ⟨0x898d#16⟩, ⟨0xfdf5#16⟩, ⟨0x4319#16⟩, ⟨0x275e#16⟩,
    ⟨0x5c78#16⟩, ⟨0x96ed#16⟩, ⟨0xa7d7#16⟩, ⟨0xa0d1#16⟩, ⟨0x8ca2#16⟩, ⟨0x0fa7#16⟩, ⟨0xd997#16⟩ ] }


@[expose] def cp34Row12 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xe3ec#16⟩, ⟨0xe6de#16⟩, ⟨0xee8c#16⟩, ⟨0xb790#16⟩, ⟨0xcce2#16⟩, ⟨0x4eac#16⟩, ⟨0x0e99#16⟩, ⟨0x8153#16⟩,
    ⟨0xb8b2#16⟩, ⟨0xf967#16⟩, ⟨0x29c9#16⟩, ⟨0xb22a#16⟩, ⟨0x6385#16⟩, ⟨0xbc5b#16⟩, ⟨0xd6f5#16⟩, ⟨0x7a56#16⟩, ⟨0xcb35#16⟩,
    ⟨0x1cfa#16⟩, ⟨0x7ae9#16⟩, ⟨0x4e6b#16⟩, ⟨0x3288#16⟩, ⟨0xf467#16⟩, ⟨0xd8f0#16⟩, ⟨0x1214#16⟩, ⟨0x0383#16⟩, ⟨0x3c5e#16⟩,
    ⟨0x7d0e#16⟩, ⟨0x72c2#16⟩, ⟨0x7393#16⟩, ⟨0x37a2#16⟩, ⟨0x8ca2#16⟩, ⟨0xbd9f#16⟩, ⟨0x52ba#16⟩ ] }


@[expose] def cp34Row13 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x63b2#16⟩, ⟨0x42b3#16⟩, ⟨0x4c9c#16⟩, ⟨0x6a63#16⟩, ⟨0x6242#16⟩, ⟨0xbd0c#16⟩, ⟨0x8c3e#16⟩, ⟨0xb8d8#16⟩,
    ⟨0xa5b7#16⟩, ⟨0x4050#16⟩, ⟨0x0e90#16⟩, ⟨0x0150#16⟩, ⟨0x4a41#16⟩, ⟨0xd1ae#16⟩, ⟨0x5a57#16⟩, ⟨0x6d92#16⟩, ⟨0xda18#16⟩,
    ⟨0xb0d4#16⟩, ⟨0x53b5#16⟩, ⟨0xea25#16⟩, ⟨0x1549#16⟩, ⟨0x9797#16⟩, ⟨0x5452#16⟩, ⟨0xea96#16⟩, ⟨0x81bc#16⟩, ⟨0xfa50#16⟩,
    ⟨0xf1ac#16⟩, ⟨0xba51#16⟩, ⟨0xff31#16⟩, ⟨0xbb00#16⟩, ⟨0x8ca2#16⟩, ⟨0xef25#16⟩, ⟨0x52ba#16⟩ ] }


@[expose] def cp34Row14 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x83cd#16⟩, ⟨0xace6#16⟩, ⟨0xbb8c#16⟩, ⟨0xa847#16⟩, ⟨0xbada#16⟩, ⟨0xe71a#16⟩, ⟨0xad30#16⟩, ⟨0x54bc#16⟩,
    ⟨0xa11a#16⟩, ⟨0xb287#16⟩, ⟨0x2b1a#16⟩, ⟨0x6c5a#16⟩, ⟨0x0a0f#16⟩, ⟨0x5f03#16⟩, ⟨0xec86#16⟩, ⟨0x144d#16⟩, ⟨0xbce8#16⟩,
    ⟨0xfe2c#16⟩, ⟨0x126a#16⟩, ⟨0xbeb8#16⟩, ⟨0x1fc4#16⟩, ⟨0x6923#16⟩, ⟨0x3f5c#16⟩, ⟨0xb93d#16⟩, ⟨0x975a#16⟩, ⟨0x188f#16⟩,
    ⟨0x3776#16⟩, ⟨0x6e50#16⟩, ⟨0x610d#16⟩, ⟨0x3eed#16⟩, ⟨0x8ca2#16⟩, ⟨0x903f#16⟩, ⟨0xeaa8#16⟩ ] }


@[expose] def cp34Row15 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x6a13#16⟩, ⟨0x50d7#16⟩, ⟨0x47c2#16⟩, ⟨0xc776#16⟩, ⟨0x3c54#16⟩, ⟨0x1d9f#16⟩, ⟨0xf248#16⟩, ⟨0x0567#16⟩,
    ⟨0x210a#16⟩, ⟨0xb7ae#16⟩, ⟨0x7c48#16⟩, ⟨0x68c2#16⟩, ⟨0x0b26#16⟩, ⟨0x01ca#16⟩, ⟨0x6024#16⟩, ⟨0x0f6c#16⟩, ⟨0xc399#16⟩,
    ⟨0x278f#16⟩, ⟨0x96e2#16⟩, ⟨0x4a11#16⟩, ⟨0xcd37#16⟩, ⟨0xe430#16⟩, ⟨0xb3fe#16⟩, ⟨0xbc8c#16⟩, ⟨0x4d83#16⟩, ⟨0x9db6#16⟩,
    ⟨0xbbd4#16⟩, ⟨0xbd12#16⟩, ⟨0xedaf#16⟩, ⟨0xb24f#16⟩, ⟨0x8ca2#16⟩, ⟨0x7a97#16⟩, ⟨0xeaa8#16⟩ ] }


@[expose] def cp34Row16 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x9749#16⟩, ⟨0x90ac#16⟩, ⟨0x9fa7#16⟩, ⟨0xe70a#16⟩, ⟨0x47cc#16⟩, ⟨0x6fc1#16⟩, ⟨0x71ff#16⟩, ⟨0x51cf#16⟩,
    ⟨0xa9a3#16⟩, ⟨0xe227#16⟩, ⟨0x5b20#16⟩, ⟨0x05b2#16⟩, ⟨0xee5d#16⟩, ⟨0x3de4#16⟩, ⟨0xcfd9#16⟩, ⟨0xe95f#16⟩, ⟨0x24d8#16⟩,
    ⟨0x7d02#16⟩, ⟨0xe9d6#16⟩, ⟨0x2c9c#16⟩, ⟨0x46cb#16⟩, ⟨0x156c#16⟩, ⟨0x4554#16⟩, ⟨0xc852#16⟩, ⟨0xe283#16⟩, ⟨0x972d#16⟩,
    ⟨0x3a73#16⟩, ⟨0x9aa2#16⟩, ⟨0xe7ac#16⟩, ⟨0x4a78#16⟩, ⟨0x8ca2#16⟩, ⟨0xef75#16⟩, ⟨0xce11#16⟩ ] }


@[expose] def cp34Row17 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x5ea4#16⟩, ⟨0xf567#16⟩, ⟨0x60f2#16⟩, ⟨0x2691#16⟩, ⟨0x7f26#16⟩, ⟨0x7ae1#16⟩, ⟨0x77d0#16⟩, ⟨0x64e2#16⟩,
    ⟨0x60f9#16⟩, ⟨0x20be#16⟩, ⟨0x2228#16⟩, ⟨0xa206#16⟩, ⟨0x4a8a#16⟩, ⟨0x34e7#16⟩, ⟨0x437b#16⟩, ⟨0x5f67#16⟩, ⟨0x7d6f#16⟩,
    ⟨0xaf68#16⟩, ⟨0x1a53#16⟩, ⟨0x81bb#16⟩, ⟨0x6891#16⟩, ⟨0x96e2#16⟩, ⟨0xc9f6#16⟩, ⟨0x3c5b#16⟩, ⟨0xb3fe#16⟩, ⟨0x6b84#16⟩,
    ⟨0xb6d1#16⟩, ⟨0xbbd4#16⟩, ⟨0x6b0e#16⟩, ⟨0xc6da#16⟩, ⟨0x8ca2#16⟩, ⟨0x2164#16⟩, ⟨0xce11#16⟩ ] }


@[expose] def cp34Row18 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x333f#16⟩, ⟨0x6325#16⟩, ⟨0x46ff#16⟩, ⟨0x58b0#16⟩, ⟨0x4927#16⟩, ⟨0xe6c6#16⟩, ⟨0x94f7#16⟩, ⟨0x96d1#16⟩,
    ⟨0x4b02#16⟩, ⟨0x82e4#16⟩, ⟨0xb4bd#16⟩, ⟨0x820f#16⟩, ⟨0xea6b#16⟩, ⟨0x5196#16⟩, ⟨0xf5aa#16⟩, ⟨0xe207#16⟩, ⟨0x0957#16⟩,
    ⟨0xd0d5#16⟩, ⟨0x849b#16⟩, ⟨0x1a08#16⟩, ⟨0xd74e#16⟩, ⟨0xda35#16⟩, ⟨0xa2f8#16⟩, ⟨0x6029#16⟩, ⟨0xa806#16⟩, ⟨0x9097#16⟩,
    ⟨0x700b#16⟩, ⟨0x5926#16⟩, ⟨0xf532#16⟩, ⟨0x4337#16⟩, ⟨0x8ca2#16⟩, ⟨0x5f93#16⟩, ⟨0x4ca5#16⟩ ] }


@[expose] def cp34Row19 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x5d2c#16⟩, ⟨0xc604#16⟩, ⟨0x49d5#16⟩, ⟨0x79f4#16⟩, ⟨0xce37#16⟩, ⟨0x6155#16⟩, ⟨0x4f07#16⟩, ⟨0x6ce0#16⟩,
    ⟨0x41e3#16⟩, ⟨0xbd6c#16⟩, ⟨0xbdbe#16⟩, ⟨0xafd9#16⟩, ⟨0x6651#16⟩, ⟨0x6ba9#16⟩, ⟨0x7908#16⟩, ⟨0x41a7#16⟩, ⟨0x59e7#16⟩,
    ⟨0x038a#16⟩, ⟨0xdaca#16⟩, ⟨0xd60a#16⟩, ⟨0x0c26#16⟩, ⟨0xb758#16⟩, ⟨0x2e5a#16⟩, ⟨0x4b32#16⟩, ⟨0xa19d#16⟩, ⟨0x2f09#16⟩,
    ⟨0xfca9#16⟩, ⟨0x6381#16⟩, ⟨0x7990#16⟩, ⟨0xcf95#16⟩, ⟨0x8ca2#16⟩, ⟨0x1336#16⟩, ⟨0x4ca5#16⟩ ] }


@[expose] def cp34Row20 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xcac8#16⟩, ⟨0xed3d#16⟩, ⟨0x8251#16⟩, ⟨0x32ea#16⟩, ⟨0x21be#16⟩, ⟨0xd0d6#16⟩, ⟨0x76a7#16⟩, ⟨0xcf5c#16⟩,
    ⟨0xdec0#16⟩, ⟨0xdf8b#16⟩, ⟨0x1a60#16⟩, ⟨0xa1d6#16⟩, ⟨0x801e#16⟩, ⟨0x22aa#16⟩, ⟨0x8a8d#16⟩, ⟨0xf603#16⟩, ⟨0x3cfe#16⟩,
    ⟨0xaf88#16⟩, ⟨0x08ca#16⟩, ⟨0xd8a2#16⟩, ⟨0x2609#16⟩, ⟨0x6ed6#16⟩, ⟨0x7f27#16⟩, ⟨0xe26e#16⟩, ⟨0xd57f#16⟩, ⟨0x4aee#16⟩,
    ⟨0xdddf#16⟩, ⟨0xea48#16⟩, ⟨0xadd4#16⟩, ⟨0x58e6#16⟩, ⟨0x8ca2#16⟩, ⟨0x50ff#16⟩, ⟨0xacfb#16⟩ ] }


@[expose] def cp34Row21 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x3984#16⟩, ⟨0x5117#16⟩, ⟨0x428b#16⟩, ⟨0x4048#16⟩, ⟨0x25d2#16⟩, ⟨0xcbe3#16⟩, ⟨0x0faf#16⟩, ⟨0x6e60#16⟩,
    ⟨0xe7e5#16⟩, ⟨0x2eb9#16⟩, ⟨0xc190#16⟩, ⟨0x1a37#16⟩, ⟨0x2be5#16⟩, ⟨0x7c63#16⟩, ⟨0x062f#16⟩, ⟨0xb11d#16⟩, ⟨0x44cc#16⟩,
    ⟨0xf5c6#16⟩, ⟨0x2690#16⟩, ⟨0x7c82#16⟩, ⟨0x7858#16⟩, ⟨0xc5b5#16⟩, ⟨0xf385#16⟩, ⟨0x33f8#16⟩, ⟨0x29d6#16⟩, ⟨0x4375#16⟩,
    ⟨0x517d#16⟩, ⟨0x93d8#16⟩, ⟨0x2176#16⟩, ⟨0xd444#16⟩, ⟨0x8ca2#16⟩, ⟨0xfc04#16⟩, ⟨0xacfb#16⟩ ] }


@[expose] def cp34Row22 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x4c35#16⟩, ⟨0x0297#16⟩, ⟨0xe11b#16⟩, ⟨0x616a#16⟩, ⟨0x706a#16⟩, ⟨0xc3ee#16⟩, ⟨0x9030#16⟩, ⟨0xc5a9#16⟩,
    ⟨0xe87d#16⟩, ⟨0x2d4c#16⟩, ⟨0x0212#16⟩, ⟨0x002f#16⟩, ⟨0x165e#16⟩, ⟨0x2dbc#16⟩, ⟨0xb0fe#16⟩, ⟨0x8a75#16⟩, ⟨0x61f7#16⟩,
    ⟨0xdf24#16⟩, ⟨0xc8d9#16⟩, ⟨0x340e#16⟩, ⟨0xc4e2#16⟩, ⟨0x7bc4#16⟩, ⟨0x988b#16⟩, ⟨0x69c3#16⟩, ⟨0xd6fb#16⟩, ⟨0xabec#16⟩,
    ⟨0x97a7#16⟩, ⟨0xf744#16⟩, ⟨0xbf4a#16⟩, ⟨0x51a9#16⟩, ⟨0x8ca2#16⟩, ⟨0x7cf4#16⟩, ⟨0xe180#16⟩ ] }


@[expose] def cp34Row23 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x67c8#16⟩, ⟨0x17bc#16⟩, ⟨0x8890#16⟩, ⟨0x4f4b#16⟩, ⟨0x297b#16⟩, ⟨0xf0d8#16⟩, ⟨0x34e7#16⟩, ⟨0x9fcf#16⟩,
    ⟨0x3e7b#16⟩, ⟨0x535c#16⟩, ⟨0xa9e9#16⟩, ⟨0x1e36#16⟩, ⟨0x9548#16⟩, ⟨0x4049#16⟩, ⟨0x3c5c#16⟩, ⟨0xf9aa#16⟩, ⟨0x87f3#16⟩,
    ⟨0x15f2#16⟩, ⟨0x4b57#16⟩, ⟨0x86a6#16⟩, ⟨0x6f81#16⟩, ⟨0x3e44#16⟩, ⟨0x1429#16⟩, ⟨0x1676#16⟩, ⟨0x72b4#16⟩, ⟨0xe140#16⟩,
    ⟨0x1b05#16⟩, ⟨0x9505#16⟩, ⟨0x33e8#16⟩, ⟨0xdd0b#16⟩, ⟨0x8ca2#16⟩, ⟨0x9d74#16⟩, ⟨0xe180#16⟩ ] }


@[expose] def cp34Row24 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x1995#16⟩, ⟨0x11f9#16⟩, ⟨0x0465#16⟩, ⟨0xb84f#16⟩, ⟨0x2e61#16⟩, ⟨0xec25#16⟩, ⟨0x297d#16⟩, ⟨0xe74f#16⟩,
    ⟨0x6a6f#16⟩, ⟨0x950a#16⟩, ⟨0x4a62#16⟩, ⟨0x4339#16⟩, ⟨0x5ddf#16⟩, ⟨0x6095#16⟩, ⟨0x260f#16⟩, ⟨0x2ae7#16⟩, ⟨0xf0ff#16⟩,
    ⟨0x09c7#16⟩, ⟨0x96ed#16⟩, ⟨0x2c4a#16⟩, ⟨0x477a#16⟩, ⟨0xb3a1#16⟩, ⟨0xa7d7#16⟩, ⟨0x9a53#16⟩, ⟨0xe0c0#16⟩, ⟨0xfbf1#16⟩,
    ⟨0xa0d1#16⟩, ⟨0xa60d#16⟩, ⟨0xde47#16⟩, ⟨0x6f44#16⟩, ⟨0x8ca2#16⟩, ⟨0xdcbc#16⟩, ⟨0x099c#16⟩ ] }


@[expose] def cp34Row25 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xdce6#16⟩, ⟨0x7aac#16⟩, ⟨0x5c3c#16⟩, ⟨0xefe0#16⟩, ⟨0xce84#16⟩, ⟨0x7452#16⟩, ⟨0x2407#16⟩, ⟨0xb02b#16⟩,
    ⟨0x4929#16⟩, ⟨0x2134#16⟩, ⟨0x401e#16⟩, ⟨0xc3d0#16⟩, ⟨0x2935#16⟩, ⟨0xa57c#16⟩, ⟨0xaaad#16⟩, ⟨0x806b#16⟩, ⟨0x944b#16⟩,
    ⟨0x339a#16⟩, ⟨0x1d49#16⟩, ⟨0xe4ea#16⟩, ⟨0xb248#16⟩, ⟨0xf790#16⟩, ⟨0x2b75#16⟩, ⟨0xba1f#16⟩, ⟨0x12f4#16⟩, ⟨0xb8c6#16⟩,
    ⟨0x2c73#16⟩, ⟨0x9bac#16⟩, ⟨0x52e5#16⟩, ⟨0xe3e6#16⟩, ⟨0x8ca2#16⟩, ⟨0xd520#16⟩, ⟨0x099c#16⟩ ] }


@[expose] def cp34Row26 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x90c8#16⟩, ⟨0x1f21#16⟩, ⟨0xfe92#16⟩, ⟨0x1b5c#16⟩, ⟨0xaf8c#16⟩, ⟨0x9acb#16⟩, ⟨0x2aaf#16⟩, ⟨0x2588#16⟩,
    ⟨0xe1e1#16⟩, ⟨0xbedd#16⟩, ⟨0x10af#16⟩, ⟨0x24e5#16⟩, ⟨0xb20e#16⟩, ⟨0x0cd3#16⟩, ⟨0x1c7c#16⟩, ⟨0xcf68#16⟩, ⟨0x148a#16⟩,
    ⟨0xc2d4#16⟩, ⟨0xa4df#16⟩, ⟨0x287d#16⟩, ⟨0x2670#16⟩, ⟨0xe4a4#16⟩, ⟨0x407b#16⟩, ⟨0x6806#16⟩, ⟨0x4e76#16⟩, ⟨0xaad2#16⟩,
    ⟨0xeaa9#16⟩, ⟨0x82af#16⟩, ⟨0xccd9#16⟩, ⟨0x660b#16⟩, ⟨0x8ca2#16⟩, ⟨0x6e92#16⟩, ⟨0x22ed#16⟩ ] }


@[expose] def cp34Row27 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xa452#16⟩, ⟨0x870c#16⟩, ⟨0x5a41#16⟩, ⟨0x8cfd#16⟩, ⟨0x0d21#16⟩, ⟨0xeebd#16⟩, ⟨0xfa0a#16⟩, ⟨0x2e8b#16⟩,
    ⟨0xbb98#16⟩, ⟨0x140f#16⟩, ⟨0x6ad8#16⟩, ⟨0x229b#16⟩, ⟨0xee09#16⟩, ⟨0xfa06#16⟩, ⟨0x90de#16⟩, ⟨0xd5ef#16⟩, ⟨0x32fa#16⟩,
    ⟨0x6806#16⟩, ⟨0x82af#16⟩, ⟨0x0e0d#16⟩, ⟨0x2670#16⟩, ⟨0x4e76#16⟩, ⟨0xccd9#16⟩, ⟨0xc2d4#16⟩, ⟨0xe4a4#16⟩, ⟨0xaad2#16⟩,
    ⟨0x660b#16⟩, ⟨0xa4df#16⟩, ⟨0x407b#16⟩, ⟨0xeaa9#16⟩, ⟨0x8ca2#16⟩, ⟨0x4c7f#16⟩, ⟨0x22ed#16⟩ ] }


@[expose] def cp34Row28 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xd964#16⟩, ⟨0x57cf#16⟩, ⟨0x760f#16⟩, ⟨0x4c47#16⟩, ⟨0x2651#16⟩, ⟨0xab0e#16⟩, ⟨0x3b9a#16⟩, ⟨0x45ed#16⟩,
    ⟨0xc55a#16⟩, ⟨0xb956#16⟩, ⟨0x87af#16⟩, ⟨0x1723#16⟩, ⟨0x1b2e#16⟩, ⟨0xe228#16⟩, ⟨0x635b#16⟩, ⟨0x80c4#16⟩, ⟨0xc6be#16⟩,
    ⟨0x2351#16⟩, ⟨0xfaf7#16⟩, ⟨0x1389#16⟩, ⟨0x9348#16⟩, ⟨0xb199#16⟩, ⟨0x9da4#16⟩, ⟨0x0ca3#16⟩, ⟨0xa7d1#16⟩, ⟨0x21fd#16⟩,
    ⟨0x477d#16⟩, ⟨0x429d#16⟩, ⟨0x943f#16⟩, ⟨0x7dda#16⟩, ⟨0x8ca2#16⟩, ⟨0xbe1d#16⟩, ⟨0x5603#16⟩ ] }


@[expose] def cp34Row29 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x14b7#16⟩, ⟨0x6cbd#16⟩, ⟨0x05ed#16⟩, ⟨0xfcda#16⟩, ⟨0x73cf#16⟩, ⟨0xcca2#16⟩, ⟨0x49c7#16⟩, ⟨0xd918#16⟩,
    ⟨0xc2b1#16⟩, ⟨0x2872#16⟩, ⟨0x2f2b#16⟩, ⟨0xaaa4#16⟩, ⟨0x60e8#16⟩, ⟨0x700b#16⟩, ⟨0xeff9#16⟩, ⟨0xd908#16⟩, ⟨0xca94#16⟩,
    ⟨0x6263#16⟩, ⟨0xac8c#16⟩, ⟨0x8b26#16⟩, ⟨0x1671#16⟩, ⟨0xdd45#16⟩, ⟨0x1106#16⟩, ⟨0xea28#16⟩, ⟨0xf831#16⟩, ⟨0x97f8#16⟩,
    ⟨0xcbdf#16⟩, ⟨0x27da#16⟩, ⟨0x189d#16⟩, ⟨0xf178#16⟩, ⟨0x8ca2#16⟩, ⟨0xe81e#16⟩, ⟨0x5603#16⟩ ] }


@[expose] def cp34Row30 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x38a3#16⟩, ⟨0x5b55#16⟩, ⟨0x2fbb#16⟩, ⟨0xfc39#16⟩, ⟨0x4595#16⟩, ⟨0xdb2c#16⟩, ⟨0x3bd7#16⟩, ⟨0x263e#16⟩,
    ⟨0x7c87#16⟩, ⟨0x338b#16⟩, ⟨0x2a8d#16⟩, ⟨0x4bc2#16⟩, ⟨0x6689#16⟩, ⟨0xed0a#16⟩, ⟨0x5928#16⟩, ⟨0xf59f#16⟩, ⟨0xaf15#16⟩,
    ⟨0x681e#16⟩, ⟨0x659b#16⟩, ⟨0xed21#16⟩, ⟨0x812c#16⟩, ⟨0x3cd7#16⟩, ⟨0x7a08#16⟩, ⟨0xf435#16⟩, ⟨0x4066#16⟩, ⟨0x9666#16⟩,
    ⟨0x0d05#16⟩, ⟨0xb8b7#16⟩, ⟨0x86a1#16⟩, ⟨0x7495#16⟩, ⟨0x8ca2#16⟩, ⟨0x3c1a#16⟩, ⟨0x671a#16⟩ ] }


@[expose] def cp34Row31 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x1121#16⟩, ⟨0x113f#16⟩, ⟨0xf9fd#16⟩, ⟨0x2ccd#16⟩, ⟨0xb0c4#16⟩, ⟨0xea31#16⟩, ⟨0x9455#16⟩, ⟨0x33c7#16⟩,
    ⟨0x2ecb#16⟩, ⟨0xce70#16⟩, ⟨0xf202#16⟩, ⟨0x5f48#16⟩, ⟨0x35a2#16⟩, ⟨0x4c15#16⟩, ⟨0xd58a#16⟩, ⟨0x94cc#16⟩, ⟨0x76ca#16⟩,
    ⟨0x280e#16⟩, ⟨0x9e34#16⟩, ⟨0xecf3#16⟩, ⟨0xf127#16⟩, ⟨0xbee8#16⟩, ⟨0xf6aa#16⟩, ⟨0xe911#16⟩, ⟨0x4760#16⟩, ⟨0x6354#16⟩,
    ⟨0x81a7#16⟩, ⟨0xc621#16⟩, ⟨0x0a03#16⟩, ⟨0xf837#16⟩, ⟨0x8ca2#16⟩, ⟨0x5b00#16⟩, ⟨0x671a#16⟩ ] }


@[expose] def cp34Row32 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xd107#16⟩, ⟨0x28fe#16⟩, ⟨0x64db#16⟩, ⟨0xcf53#16⟩, ⟨0x82e8#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0xceff#16⟩,
    ⟨0x17c9#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0xdabb#16⟩, ⟨0xb811#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x35df#16⟩, ⟨0x5eda#16⟩ ] }


@[expose] def cp34Row33 : PolyConst 34 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xc636#16⟩, ⟨0x4c25#16⟩, ⟨0x64db#16⟩, ⟨0x4dbb#16⟩, ⟨0x82e8#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0xd936#16⟩,
    ⟨0x17c9#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x62aa#16⟩, ⟨0xb811#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x6b05#16⟩, ⟨0x5eda#16⟩ ] }


@[expose] def cp34Polys : List (PolyConst 34) :=
  [cp34Row0, cp34Row1, cp34Row2, cp34Row3, cp34Row4, cp34Row5, cp34Row6, cp34Row7, cp34Row8, cp34Row9, cp34Row10, cp34Row11, cp34Row12, cp34Row13, cp34Row14, cp34Row15, cp34Row16, cp34Row17, cp34Row18, cp34Row19, cp34Row20, cp34Row21, cp34Row22, cp34Row23, cp34Row24, cp34Row25, cp34Row26, cp34Row27, cp34Row28, cp34Row29, cp34Row30, cp34Row31, cp34Row32, cp34Row33]

private def gfOfNat (n : Nat) : GF16 := ⟨BitVec.ofNat 16 n⟩

private def gfMulNat (a b : Nat) : Nat :=
  match a with
  | 0 => 0
  | _ => match b with
    | 0 => 0
    | _ => GF16Fast.mulFastNat a b &&& 0xffff

private theorem gfMulNat_lt : ∀ (a b : Nat), gfMulNat a b < 65536
  | 0, _ => by show 0 < 65536; decide
  | _ + 1, 0 => by show 0 < 65536; decide
  | a + 1, b + 1 => by
    unfold gfMulNat
    have h : (0xffff : Nat) = 2 ^ 16 - 1 := rfl
    rw [h, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)

private theorem gfOfNat_xor (a b : Nat) :
    gfOfNat (a ^^^ b) = GF16.add (gfOfNat a) (gfOfNat b) := by
  unfold gfOfNat GF16.add
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem gfOfNat_mul {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    gfOfNat (gfMulNat a b) = GF16.mul (gfOfNat a) (gfOfNat b) := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  cases a with
  | zero =>
    show gfOfNat 0 = GF16.mul GF16.ZERO (gfOfNat b)
    exact (zero_mul' _).symm
  | succ a' =>
    cases b with
    | zero =>
      show gfOfNat 0 = GF16.mul (gfOfNat (a' + 1)) GF16.ZERO
      exact (mul_zero' _).symm
    | succ b' =>
      rw [← constMul_eq_mul, GF16Fast.gf16_constMul_eq_mulFast]
      unfold gfOfNat gfMulNat GF16Fast.mulFast GF16Fast.mulFastBV
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hmask : (0xffff : Nat) = 2 ^ 16 - 1 := rfl
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem gfOfNat_toNat (g : GF16) : gfOfNat g.value.toNat = g := by
  cases g with | mk v => unfold gfOfNat; congr 1; apply BitVec.eq_of_toNat_eq; simp

private def mulLinAux (c prev : GF16) : List GF16 → List GF16
  | [] => []
  | x :: xs => GF16.add prev (GF16.mul x c) :: mulLinAux c x xs

private def mulLin (c : GF16) (p : List GF16) : List GF16 :=
  mulLinAux c GF16.ZERO p

private theorem mulLinAux_length (c prev : GF16) :
    ∀ p : List GF16, (mulLinAux c prev p).length = p.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mulLinAux_length c _ xs)

private theorem mulLin_length (c : GF16) (p : List GF16) :
    (mulLin c p).length = p.length :=
  mulLinAux_length c GF16.ZERO p

private theorem mulLinAux_getElem (c : GF16) :
    ∀ (prev : GF16) (p : List GF16) (k : Nat) (hk : k < p.length),
      (mulLinAux c prev p)[k]'(by rw [mulLinAux_length]; exact hk) =
        GF16.add (if _h0 : k = 0 then prev else p[k - 1]'(by omega)) (GF16.mul (p[k]'hk) c)
  | _, [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _ :: _, 0, _ => rfl
  | _, x :: xs, k + 1, hk => by
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    have ih := mulLinAux_getElem c x xs k hk'
    cases k with
    | zero => exact ih
    | succ k' => exact ih

private theorem mulLin_getElem (c : GF16) (p : List GF16) (k : Nat) (hk : k < p.length) :
    (mulLin c p)[k]'(by rw [mulLin_length]; exact hk) =
      GF16.add (if _h0 : k = 0 then GF16.ZERO else p[k - 1]'(by omega)) (GF16.mul (p[k]'hk) c) :=
  mulLinAux_getElem c GF16.ZERO p k hk

private theorem mulLin_comm (a b : GF16) (p : List GF16) :
    mulLin a (mulLin b p) = mulLin b (mulLin a p) := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  apply List.ext_getElem
  · simp [mulLin_length]
  · intro k hk _
    have hkp : k < p.length := by simpa [mulLin_length] using hk
    rw [mulLin_getElem a (mulLin b p) k (by simpa [mulLin_length] using hkp),
        mulLin_getElem b (mulLin a p) k (by simpa [mulLin_length] using hkp)]
    cases k with
    | zero =>
      simp only [↓reduceDIte, mulLin_getElem b p 0 hkp, mulLin_getElem a p 0 hkp,
        zero_add', mul_assoc', mul_comm' a b]
    | succ k1 =>
      have hk1 : k1 < p.length := by omega
      have hne : k1 + 1 ≠ 0 := Nat.succ_ne_zero k1
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
      rw [mulLin_getElem b p k1 hk1, mulLin_getElem b p (k1 + 1) hkp,
          mulLin_getElem a p k1 hk1, mulLin_getElem a p (k1 + 1) hkp]
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, right_distrib', mul_assoc', mul_comm' b a]
      set u := if _h0 : k1 = 0 then GF16.ZERO else p[k1 - 1]'(by omega)
      set t1 := GF16.mul p[k1] b
      set t2 := GF16.mul p[k1] a
      set t3 := GF16.mul p[k1 + 1] (GF16.mul a b)
      rw [add_assoc' u t1, add_assoc' u t2, ← add_assoc' t1 t2 t3, add_comm' t1 t2, add_assoc' t2 t1 t3]

private theorem mulLin_scale (c s : GF16) (p : List GF16) :
    mulLin c (p.map (fun x => GF16.mul x s)) = (mulLin c p).map (fun x => GF16.mul x s) := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  apply List.ext_getElem
  · simp [mulLin_length]
  · intro k hk _
    have hkp : k < p.length := by simpa [mulLin_length] using hk
    rw [List.getElem_map, mulLin_getElem c p k hkp, mulLin_getElem c _ k (by simpa using hkp),
      List.getElem_map, right_distrib', mul_assoc']
    cases k with
    | zero => simp [zero_mul', mul_assoc', mul_comm' s c]
    | succ k1 => simp [List.getElem_map, mul_assoc', mul_comm' s c]

private theorem mulLin_pad_inj (c : GF16) {p q : List GF16} (hlen : p.length = q.length)
    (heq : mulLin c (p ++ [GF16.ZERO]) = mulLin c (q ++ [GF16.ZERO])) : p = q := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  have hrev : ∀ (d : Nat) (hd : d < p.length),
      p[p.length - 1 - d]'(by omega) = q[p.length - 1 - d]'(by omega) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hidx := congrArg (fun l => l[p.length]?) heq
      have h1 : p.length < (p ++ [GF16.ZERO]).length := by simp
      have h2 : p.length < (q ++ [GF16.ZERO]).length := by simp [hlen]
      rw [List.getElem?_eq_getElem (by rw [mulLin_length]; exact h1),
          List.getElem?_eq_getElem (by rw [mulLin_length]; exact h2)] at hidx
      injection hidx with hidx
      rw [mulLin_getElem c (p ++ [GF16.ZERO]) p.length h1,
          mulLin_getElem c (q ++ [GF16.ZERO]) p.length h2] at hidx
      have hne : p.length ≠ 0 := by omega
      simp only [hne, ↓reduceDIte] at hidx
      rw [List.getElem_append_left (by omega : p.length - 1 < p.length),
          List.getElem_append_left (by omega : p.length - 1 < q.length),
          List.getElem_append_right (Nat.le_refl p.length),
          List.getElem_append_right (by omega : q.length ≤ p.length)] at hidx
      simp only [Nat.sub_self, show p.length - q.length = 0 by omega, List.getElem_singleton,
        zero_mul', add_zero'] at hidx
      simpa using hidx
    | succ d' ih =>
      intro hd
      have hnext := ih (by omega)
      let k := p.length - 1 - d'
      have hk1 : k < (p ++ [GF16.ZERO]).length := by simp [k]; omega
      have hk2 : k < (q ++ [GF16.ZERO]).length := by simp [k, hlen]; omega
      have hidx := congrArg (fun l => l[k]?) heq
      rw [List.getElem?_eq_getElem (by rw [mulLin_length]; exact hk1),
          List.getElem?_eq_getElem (by rw [mulLin_length]; exact hk2)] at hidx
      injection hidx with hidx
      rw [mulLin_getElem c (p ++ [GF16.ZERO]) k hk1,
          mulLin_getElem c (q ++ [GF16.ZERO]) k hk2] at hidx
      have hkne : k ≠ 0 := by omega
      simp only [hkne, ↓reduceDIte] at hidx
      rw [List.getElem_append_left (by omega : k - 1 < p.length),
          List.getElem_append_left (by omega : k - 1 < q.length),
          List.getElem_append_left (by omega : k < p.length),
          List.getElem_append_left (by omega : k < q.length)] at hidx
      have hk_eq : p[k]'(by omega) = q[k]'(by omega) := hnext
      rw [hk_eq] at hidx
      have hcancel := congrArg (fun x => GF16.add x (GF16.mul (q[k]'(by omega)) c)) hidx
      simp only [add_assoc', add_self', add_zero'] at hcancel
      simpa [k, show p.length - 1 - (d' + 1) = p.length - 1 - d' - 1 by omega] using hcancel
  apply List.ext_getElem hlen
  intro i hi _
  have := hrev (p.length - 1 - i) (by omega)
  simpa [show p.length - 1 - (p.length - 1 - i) = i by omega] using this

private theorem mulLin_append_zero (c : GF16) (p : List GF16) (hp : 1 ≤ p.length)
    (htop : p[p.length - 1]'(by omega) = GF16.ZERO) :
    mulLin c p ++ [GF16.ZERO] = mulLin c (p ++ [GF16.ZERO]) := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  apply List.ext_getElem
  · simp [mulLin_length]
  · intro k hk _
    have hk_le : k ≤ p.length := by simp [mulLin_length] at hk; omega
    by_cases hlt : k < p.length
    · rw [List.getElem_append_left (by rw [mulLin_length]; exact hlt),
          mulLin_getElem c p k hlt,
          mulLin_getElem c (p ++ [GF16.ZERO]) k (by simp; omega)]
      cases k with
      | zero => simp [List.getElem_append_left hlt]
      | succ k1 =>
        have hne : k1 + 1 ≠ 0 := Nat.succ_ne_zero k1
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel,
          List.getElem_append_left (by omega : k1 < p.length),
          List.getElem_append_left hlt]
    · have hkeq : k = p.length := by omega
      subst hkeq
      rw [List.getElem_append_right (by rw [mulLin_length]; exact Nat.le_refl _),
          mulLin_getElem c (p ++ [GF16.ZERO]) p.length (by simp)]
      have hne : p.length ≠ 0 := by omega
      simp only [mulLin_length, Nat.sub_self, List.getElem_singleton, hne, ↓reduceDIte,
        List.getElem_append_left (by omega : p.length - 1 < p.length),
        List.getElem_append_right (Nat.le_refl p.length),
        htop, zero_mul', add_zero']

private theorem multXdiff_eq_mulLin {n : Nat} (hn : 1 ≤ n) (p : PolyConst n) (c : GF16)
    (hlen : p.coefficients.length = n) (htop : p.coefficients[n - 1]'(by omega) = GF16.ZERO) :
    p.multXdiff c = .ok ⟨mulLin c p.coefficients⟩ := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  unfold PolyConst.multXdiff
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by omega : n - 1 < p.coefficients.length), htop]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change Except.ok (PolyConst.mk _) = Except.ok (PolyConst.mk _)
  congr 2
  apply List.ext_getElem
  · simp [mulLin_length, hlen]; omega
  · intro k hk _
    have hkn : k < p.coefficients.length := by simp [hlen] at hk; omega
    rw [List.getElem_map, List.getElem_zip, mulLin_getElem c p.coefficients k hkn]
    simp only [GF16.constSub, GF16.add, List.getElem_map, constMul_eq_mul]
    cases k with
    | zero => simp
    | succ k1 => simp [List.getElem_take]

private def prodRangeGF (n : Nat) : Nat → List GF16
  | 0 => GF16.ONE :: List.replicate n GF16.ZERO
  | j + 1 => mulLin (gfOfNat j) (prodRangeGF n j)

private def prodDiffsGF (i : Nat) : Nat → GF16
  | 0 => GF16.ONE
  | j + 1 =>
    if i == j then prodDiffsGF i j
    else GF16.mul (prodDiffsGF i j) (GF16.add (gfOfNat i) (gfOfNat j))

private theorem testBit_two_mul (n b : Nat) :
    Nat.testBit (2 * n) b = match b with | 0 => false | b' + 1 => Nat.testBit n b' := by
  cases b with
  | zero => simp [Nat.testBit_zero]
  | succ b' =>
    rw [Nat.testBit_succ, show 2 * n / 2 = n by omega]

private theorem testBit_two_mul_succ (n b : Nat) :
    Nat.testBit (2 * n + 1) b = match b with | 0 => true | b' + 1 => Nat.testBit n b' := by
  cases b with
  | zero => simp [Nat.testBit_zero]
  | succ b' =>
    rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]

private theorem xor_pair_eq (k j : Nat) :
    (2 * k + 1) ^^^ (2 * j) = (2 * k) ^^^ (2 * j + 1) ∧
    (2 * k + 1) ^^^ (2 * j + 1) = (2 * k) ^^^ (2 * j) := by
  constructor <;> (apply Nat.eq_of_testBit_eq; intro b; cases b <;>
    simp [Nat.testBit_xor, testBit_two_mul, testBit_two_mul_succ])

private theorem prodDiffsGF_pair (k : Nat) :
    ∀ m, prodDiffsGF (2 * k + 1) (2 * m) = prodDiffsGF (2 * k) (2 * m)
  | 0 => rfl
  | m + 1 => by
    open CryptoVerification.SpqrV1Sync.GF16Field in
    have ih := prodDiffsGF_pair k m
    change prodDiffsGF (2 * k + 1) (2 * m + 1 + 1) = prodDiffsGF (2 * k) (2 * m + 1 + 1)
    simp only [prodDiffsGF]
    by_cases hkm : k = m
    · subst hkm
      have h1 : (2 * k + 1 == 2 * k + 1) = true := beq_self_eq_true _
      have h2 : (2 * k + 1 == 2 * k) = false := beq_false_of_ne (by omega)
      have h3 : (2 * k == 2 * k + 1) = false := beq_false_of_ne (by omega)
      have h4 : (2 * k == 2 * k) = true := beq_self_eq_true _
      simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, ih, add_comm']
    · have h1 : (2 * k + 1 == 2 * m + 1) = false := beq_false_of_ne (by omega)
      have h2 : (2 * k + 1 == 2 * m) = false := beq_false_of_ne (by omega)
      have h3 : (2 * k == 2 * m + 1) = false := beq_false_of_ne (by omega)
      have h4 : (2 * k == 2 * m) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, ih]
      have ⟨hx1, hx2⟩ := xor_pair_eq k m
      have ha1 : GF16.add (gfOfNat (2 * k + 1)) (gfOfNat (2 * m)) =
          GF16.add (gfOfNat (2 * k)) (gfOfNat (2 * m + 1)) := by
        rw [← gfOfNat_xor, ← gfOfNat_xor, hx1]
      have ha2 : GF16.add (gfOfNat (2 * k + 1)) (gfOfNat (2 * m + 1)) =
          GF16.add (gfOfNat (2 * k)) (gfOfNat (2 * m)) := by
        rw [← gfOfNat_xor, ← gfOfNat_xor, hx2]
      rw [ha1, ha2, mul_assoc', mul_assoc', mul_comm' (GF16.add (gfOfNat (2 * k)) (gfOfNat (2 * m + 1)))]

private theorem lagrangeLoop_spec (n : Nat) (hn : 2 ≤ n) (hn16 : n < 2 ^ 16) (i : Nat) (hi : i < n) :
    ∀ (rem j : Nat), j + rem = n →
      ∀ (p : PolyConst n) (denom : GF16) (hlen : p.coefficients.length = n),
        (∀ k, (if j ≤ i then j else j - 1) < k → (hk : k < n) → p.coefficients[k]'(hlen.symm ▸ hk) = GF16.ZERO) →
        (if j ≤ i then p.coefficients ++ [GF16.ZERO] = prodRangeGF n j
         else mulLin (gfOfNat i) (p.coefficients ++ [GF16.ZERO]) = prodRangeGF n j) →
        denom = prodDiffsGF i j →
        ∃ p' : PolyConst n,
          PolyConst.lagrangeInterpolatePtLoop n (completeOnes n) (gfOfNat i) j rem p denom =
            .ok (p', prodDiffsGF i n) ∧
          p'.coefficients.length = n ∧
          mulLin (gfOfNat i) (p'.coefficients ++ [GF16.ZERO]) = prodRangeGF n n
  | 0, j, hj, p, denom, hlen, _, hinv, hden => by
    have hjn : j = n := by omega
    subst hjn
    have hnot : ¬(j ≤ i) := by omega
    simp only [hnot, ↓reduceIte] at hinv
    exact ⟨p, by simp [PolyConst.lagrangeInterpolatePtLoop, hden], hlen, hinv⟩
  | rem + 1, j, hj, p, denom, hlen, hdeg, hinv, hden => by
    open CryptoVerification.SpqrV1Sync.GF16Field in
    unfold PolyConst.lagrangeInterpolatePtLoop
    have hj_lt : j < (completeOnes n).length := by simp [completeOnes]; omega
    have hget : (completeOnes n)[j]? = some { x := gfOfNat j, y := GF16.ONE } := by
      rw [List.getElem?_eq_getElem hj_lt]
      simp [completeOnes, gfOfNat, GF16.new]
    rw [hget]; dsimp only
    by_cases heq : i = j
    · subst heq
      have hbeq : (gfOfNat i == gfOfNat i) = true := beq_self_eq_true _
      rw [hbeq]; simp only [↓reduceIte]
      have hle : i ≤ i := Nat.le_refl i
      simp only [hle, ↓reduceIte] at hinv
      apply lagrangeLoop_spec n hn hn16 i hi rem (i + 1) (by omega) p denom hlen
      · intro k hk hkn
        have hnot : ¬(i + 1 ≤ i) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at hk
        exact hdeg k (by simp only [hle, ↓reduceIte]; exact hk) hkn
      · have hnot : ¬(i + 1 ≤ i) := by omega
        simp only [hnot, ↓reduceIte, prodRangeGF]
        rw [hinv]
      · simp [prodDiffsGF, hden]
    · have hbeq : (gfOfNat i == gfOfNat j) = false := by
        apply beq_false_of_ne
        intro hgf
        have hv : (BitVec.ofNat 16 i).toNat = (BitVec.ofNat 16 j).toNat :=
          congrArg (fun g : GF16 => g.value.toNat) hgf
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)] at hv
        exact heq hv
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have htop : p.coefficients[n - 1]'(by omega) = GF16.ZERO := by
        apply hdeg (n - 1) _ (by omega)
        split <;> omega
      rw [multXdiff_eq_mulLin (by omega) p (gfOfNat j) hlen htop]
      dsimp only [bind, Except.bind]
      let p1 : PolyConst n := ⟨mulLin (gfOfNat j) p.coefficients⟩
      have hlen1 : p1.coefficients.length = n := by simp [p1, mulLin_length, hlen]
      have htop' : p.coefficients[p.coefficients.length - 1]'(by omega) = GF16.ZERO := by
        simpa [hlen] using htop
      apply lagrangeLoop_spec n hn hn16 i hi rem (j + 1) (by omega) p1
        (GF16.constMul denom (GF16.constSub (gfOfNat i) (gfOfNat j))) hlen1
      · intro k hk hkn
        dsimp only [p1]
        rw [mulLin_getElem (gfOfNat j) p.coefficients k (by omega)]
        have hkgt1 : (if j ≤ i then j else j - 1) < k := by split at hk <;> split <;> omega
        have hkgt0 : (if j ≤ i then j else j - 1) < k - 1 := by split at hk <;> split <;> omega
        have hkne : k ≠ 0 := by omega
        simp only [hkne, ↓reduceDIte]
        rw [hdeg (k - 1) hkgt0 (by omega), hdeg k hkgt1 hkn, zero_mul', add_zero']
      · dsimp only [p1]
        rw [mulLin_append_zero (gfOfNat j) p.coefficients (by omega) htop']
        by_cases hlt : j < i
        · have hle1 : j + 1 ≤ i := by omega
          have hle0 : j ≤ i := by omega
          simp only [hle1, ↓reduceIte, prodRangeGF]
          simp only [hle0, ↓reduceIte] at hinv
          rw [hinv]
        · have hgt : i < j := by omega
          have hnot1 : ¬(j + 1 ≤ i) := by omega
          have hnot0 : ¬(j ≤ i) := by omega
          simp only [hnot1, ↓reduceIte, prodRangeGF]
          simp only [hnot0, ↓reduceIte] at hinv
          rw [mulLin_comm, hinv]
      · simp only [prodDiffsGF, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte,
          constMul_eq_mul, GF16.constSub, GF16.add, hden]

private def mulLinNatAux (c prev : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (prev ^^^ gfMulNat x c) :: mulLinNatAux c x xs

private def mulLinNat (c : Nat) (p : List Nat) : List Nat :=
  mulLinNatAux c 0 p

private theorem mulLinNatAux_sound (c : Nat) (hc : c < 65536) :
    ∀ (prev : Nat) (_hprev : prev < 65536) (p : List Nat) (_hp : ∀ x ∈ p, x < 65536),
      (mulLinNatAux c prev p).map gfOfNat = mulLinAux (gfOfNat c) (gfOfNat prev) (p.map gfOfNat)
  | _, _, [], _ => rfl
  | prev, _, x :: xs, hp => by
    have hx : x < 65536 := hp x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < 65536 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    simp only [mulLinNatAux, mulLinAux, List.map_cons]
    rw [gfOfNat_xor, gfOfNat_mul hx hc, mulLinNatAux_sound c hc x hx xs hxs]

private theorem mulLinNatAux_lt (c : Nat) :
    ∀ (prev : Nat) (_hprev : prev < 65536) (p : List Nat) (_hp : ∀ x ∈ p, x < 65536),
      ∀ y ∈ mulLinNatAux c prev p, y < 65536
  | _, _, [], _, _, hy => nomatch hy
  | prev, hprev, x :: xs, hp, y, hy => by
    have hx : x < 65536 := hp x (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, z < 65536 := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    simp only [mulLinNatAux, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact Nat.xor_lt_two_pow (n := 16) hprev (gfMulNat_lt x c)
    · exact mulLinNatAux_lt c x hx xs hxs y hy'

private def prodRangeNat (n : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate n 0
  | j + 1 => mulLinNat j (prodRangeNat n j)

private theorem prodRangeNat_lt (n : Nat) :
    ∀ j, ∀ x ∈ prodRangeNat n j, x < 65536
  | 0, x, hx => by
    simp only [prodRangeNat, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> decide
  | j + 1, x, hx =>
    mulLinNatAux_lt j 0 (by decide) (prodRangeNat n j) (prodRangeNat_lt n j) x hx

private theorem prodRangeNat_sound (n : Nat) :
    ∀ j, j ≤ 65536 → (prodRangeNat n j).map gfOfNat = prodRangeGF n j
  | 0, _ => by simp [prodRangeNat, prodRangeGF, gfOfNat, GF16.ONE, GF16.ZERO]
  | j + 1, hj => by
    simp only [prodRangeNat, prodRangeGF, mulLinNat, mulLin]
    rw [mulLinNatAux_sound j (by omega) 0 (by decide) (prodRangeNat n j) (prodRangeNat_lt n j),
      prodRangeNat_sound n j (by omega)]
    rfl

private def prodDiffsNat (i : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    if Nat.beq i j then prodDiffsNat i j
    else gfMulNat (prodDiffsNat i j) (i ^^^ j)

private theorem prodDiffsNat_lt (i : Nat) : ∀ j, prodDiffsNat i j < 65536
  | 0 => by unfold prodDiffsNat; decide
  | j + 1 => by
    unfold prodDiffsNat
    split
    · exact prodDiffsNat_lt i j
    · exact gfMulNat_lt _ _

private theorem prodDiffsNat_sound (i : Nat) (hi : i < 65536) :
    ∀ j, j ≤ 65536 → gfOfNat (prodDiffsNat i j) = prodDiffsGF i j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [prodDiffsNat, prodDiffsGF]
    have hbeq : Nat.beq i j = (i == j) := rfl
    rw [hbeq]
    split
    · exact prodDiffsNat_sound i hi j (by omega)
    · rw [gfOfNat_mul (prodDiffsNat_lt i j) (Nat.xor_lt_two_pow (n := 16) hi (by omega)),
        prodDiffsNat_sound i hi j (by omega), gfOfNat_xor]

private def natListBeq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a b with | true => natListBeq as bs | false => false
  | _, _ => false

private theorem eq_of_natListBeq : ∀ {xs ys : List Nat}, natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | a :: as, b :: bs, h => by
    dsimp only [natListBeq] at h
    cases hb : Nat.beq a b with
    | false => rw [hb] at h; nomatch h
    | true => rw [hb] at h; rw [Nat.eq_of_beq_eq_true hb, eq_of_natListBeq h]

private def checkRowLinNat (i : Nat) (scaledMaster : List Nat) (row : List Nat) : Bool :=
  Nat.beq row.length 34 &&
  natListBeq (mulLinNat i (row ++ [0])) scaledMaster

private def checkGroup2Nat (master : List Nat) (k : Nat) (r0 r1 : List Nat) : Bool :=
  let inv := r0.getD 33 0
  Nat.beq (gfMulNat (prodDiffsNat (2 * k) 34) inv) 1 &&
  let sm := master.map (fun a => gfMulNat a inv)
  checkRowLinNat (2 * k) sm r0 &&
  checkRowLinNat (2 * k + 1) sm r1

private def checkAllRows34Nat (rows : List (List Nat)) : Bool :=
  let master := prodRangeNat 34 34
  let rec go (k : Nat) : List (List Nat) → Bool
    | [] => Nat.beq k 17
    | r0 :: r1 :: rest =>
      checkGroup2Nat master k r0 r1 && go (k + 1) rest
    | _ => false
  go 0 rows

private theorem row_ok_of_checkRowLinNat {i inv : Nat} (hi : i < 34) (hinv : inv < 65536)
    (row : PolyConst 34)
    (hinv_gf : GF16.mul (prodDiffsGF i 34) (gfOfNat inv) = GF16.ONE)
    (hchk : checkRowLinNat i
      ((prodRangeNat 34 34).map (fun a => gfMulNat a inv))
      (row.coefficients.map (fun g => g.value.toNat)) = true) :
    PolyConst.lagrangeInterpolatePt 34 (completeOnes 34) i = .ok row := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  simp only [checkRowLinNat, Bool.and_eq_true] at hchk
  obtain ⟨hlenB, hlinB⟩ := hchk
  have hlenNat := Nat.eq_of_beq_eq_true hlenB
  have hlen : row.coefficients.length = 34 := by simpa using hlenNat
  have hlinNat : mulLinNat i (row.coefficients.map (fun g => g.value.toNat) ++ [0]) =
      (prodRangeNat 34 34).map (fun a => gfMulNat a inv) := eq_of_natListBeq hlinB
  have hrow_lt : ∀ x ∈ row.coefficients.map (fun g => g.value.toNat) ++ [0], x < 65536 := by
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨g, _, rfl⟩ | rfl
    · exact g.value.isLt
    · decide
  have hrow_map : (row.coefficients.map (fun g => g.value.toNat)).map gfOfNat = row.coefficients := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id row.coefficients]
    apply List.map_congr_left
    intro g _; exact gfOfNat_toNat g
  have hlinGF : mulLin (gfOfNat i) (row.coefficients ++ [GF16.ZERO]) =
      (prodRangeGF 34 34).map (fun x => GF16.mul x (gfOfNat inv)) := by
    have h1 := congrArg (List.map gfOfNat) hlinNat
    rw [mulLinNat, mulLinNatAux_sound i (by omega) 0 (by decide) _ hrow_lt] at h1
    simp only [List.map_append, hrow_map, List.map_singleton] at h1
    change mulLin (gfOfNat i) (row.coefficients ++ [GF16.ZERO]) = _ at h1
    rw [h1, ← prodRangeNat_sound 34 34 (by decide), List.map_map, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact gfOfNat_mul (prodRangeNat_lt 34 34 a ha) hinv
  have hden_ne : prodDiffsGF i 34 ≠ GF16.ZERO := by
    intro hz; rw [hz, zero_mul'] at hinv_gf; exact zero_ne_one' hinv_gf
  have hdiv_eq : GF16.constDiv GF16.ONE (prodDiffsGF i 34) = gfOfNat inv := by
    rw [constDiv_eq_div]
    have hc := mul_inv_cancel' (prodDiffsGF i 34) hden_ne
    calc GF16.div GF16.ONE (prodDiffsGF i 34)
      _ = GF16.mul GF16.ONE (GF16.div GF16.ONE (prodDiffsGF i 34)) := (one_mul' _).symm
      _ = GF16.mul (GF16.mul (gfOfNat inv) (prodDiffsGF i 34)) (GF16.div GF16.ONE (prodDiffsGF i 34)) := by
            rw [mul_comm' (gfOfNat inv), hinv_gf]
      _ = GF16.mul (gfOfNat inv) (GF16.mul (prodDiffsGF i 34) (GF16.div GF16.ONE (prodDiffsGF i 34))) :=
            mul_assoc' _ _ _
      _ = GF16.mul (gfOfNat inv) GF16.ONE := by rw [hc]
      _ = gfOfNat inv := mul_one' _
  let p0 : PolyConst 34 := { coefficients := GF16.ONE :: List.replicate 33 GF16.ZERO }
  have hp0_len : p0.coefficients.length = 34 := by simp [p0]
  have hp0_deg : ∀ k, (if 0 ≤ i then 0 else 0 - 1) < k → (hk : k < 34) →
      p0.coefficients[k]'(hp0_len.symm ▸ hk) = GF16.ZERO := by
    intro k hk hkn
    have hkpos : 0 < k := by split at hk <;> omega
    cases k with
    | zero => omega
    | succ k1 =>
      simp only [p0, List.getElem_cons_succ, List.getElem_replicate]
  have hp0_inv : (if 0 ≤ i then p0.coefficients ++ [GF16.ZERO] = prodRangeGF 34 0
      else mulLin (gfOfNat i) (p0.coefficients ++ [GF16.ZERO]) = prodRangeGF 34 0) := by
    simp only [Nat.zero_le, ↓reduceIte, p0, prodRangeGF, List.cons_append]
    rw [← List.replicate_succ', show (33 : Nat) + 1 = 34 from rfl]
  obtain ⟨p', hloop, hp'len, hp'inv⟩ :=
    lagrangeLoop_spec 34 (by decide) (by decide) i hi 34 0 rfl p0 GF16.ONE
      hp0_len hp0_deg hp0_inv rfl
  unfold PolyConst.lagrangeInterpolatePt
  have hi_lt : i < (completeOnes 34).length := by simp [completeOnes]; omega
  rw [List.getElem?_eq_getElem hi_lt]
  simp only [completeOnes, List.getElem_map, List.getElem_range, GF16.new]
  change (do let (p, denominator) ← PolyConst.lagrangeInterpolatePtLoop 34 (completeOnes 34) (gfOfNat i) 0 34 p0 GF16.ONE
             pure (p.mult (GF16.constDiv GF16.ONE denominator))) = Except.ok row
  rw [hloop]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [hdiv_eq]
  congr 1
  cases row with
  | mk rcoeffs =>
    unfold PolyConst.mult
    congr 1
    apply mulLin_pad_inj (gfOfNat i)
    · simp [hp'len, hlen]
    · have hmap_eq : p'.coefficients.map (fun c => GF16.constMul c (gfOfNat inv)) ++ [GF16.ZERO] =
          (p'.coefficients ++ [GF16.ZERO]).map (fun x => GF16.mul x (gfOfNat inv)) := by
        simp only [constMul_eq_mul, List.map_append, List.map_singleton, zero_mul']
      rw [hmap_eq, mulLin_scale, hp'inv, ← hlinGF]

private theorem checkAllRows34_len :
    ∀ (k : Nat) (xs : List (List Nat)),
      checkAllRows34Nat.go (prodRangeNat 34 34) k xs = true → 2 * k + xs.length = 34
  | k, [], hb => by simp [checkAllRows34Nat.go] at hb; simp only [List.length_nil]; omega
  | _, [_], hf => by simp [checkAllRows34Nat.go] at hf
  | k, _ :: _ :: ts, hf => by
    simp only [checkAllRows34Nat.go, Bool.and_eq_true] at hf
    have ih := checkAllRows34_len (k + 1) ts hf.2
    simp only [List.length_cons] at ih ⊢; omega

private theorem checkAllRows34_go_sound :
    ∀ (k : Nat) (rem : List (PolyConst 34)),
      checkAllRows34Nat.go (prodRangeNat 34 34) k
        (rem.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true →
      (List.range' (2 * k) rem.length).mapM
        (fun i => PolyConst.lagrangeInterpolatePt 34 (completeOnes 34) i) = .ok rem
  | _, [], _ => rfl
  | _, [_], hchk => by simp [checkAllRows34Nat.go] at hchk
  | k, p0 :: p1 :: tail, hchk => by
    simp only [List.map_cons, checkAllRows34Nat.go, Bool.and_eq_true, checkGroup2Nat] at hchk
    obtain ⟨⟨hmulB, h0, h1⟩, htail⟩ := hchk
    have hlen_base : 2 * k + (tail.length + 2) = 34 := by
      have := checkAllRows34_len (k + 1)
        (tail.map (fun p => p.coefficients.map (fun g => g.value.toNat))) htail
      simp only [List.length_map] at this; omega
    have hinv_lt : (p0.coefficients.map (fun g => g.value.toNat)).getD 33 0 < 65536 := by
      rw [List.getD_eq_getElem?_getD]
      cases hopt : (p0.coefficients.map (fun g => g.value.toNat))[33]? with
      | none => decide
      | some v =>
        have hmem := List.mem_of_getElem? hopt
        simp only [List.mem_map] at hmem
        obtain ⟨g, _, rfl⟩ := hmem
        exact g.value.isLt
    have hmul1 : gfMulNat (prodDiffsNat (2 * k) 34)
        ((p0.coefficients.map (fun g => g.value.toNat)).getD 33 0) = 1 :=
      Nat.eq_of_beq_eq_true hmulB
    have hinv_gf0 : GF16.mul (prodDiffsGF (2 * k) 34)
        (gfOfNat ((p0.coefficients.map (fun g => g.value.toNat)).getD 33 0)) = GF16.ONE := by
      have h := congrArg gfOfNat hmul1
      rw [gfOfNat_mul (prodDiffsNat_lt (2 * k) 34) hinv_lt,
          prodDiffsNat_sound (2 * k) (by omega) 34 (by decide)] at h
      exact h
    have hinv_gf1 : GF16.mul (prodDiffsGF (2 * k + 1) 34)
        (gfOfNat ((p0.coefficients.map (fun g => g.value.toNat)).getD 33 0)) = GF16.ONE := by
      have hp : prodDiffsGF (2 * k + 1) 34 = prodDiffsGF (2 * k) 34 := prodDiffsGF_pair k 17
      rw [hp]; exact hinv_gf0
    have hr0 := row_ok_of_checkRowLinNat (by omega : 2 * k < 34) hinv_lt p0 hinv_gf0 h0
    have hr1 := row_ok_of_checkRowLinNat (by omega : 2 * k + 1 < 34) hinv_lt p1 hinv_gf1 h1
    have hrec := checkAllRows34_go_sound (k + 1) tail htail
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, hr0, hr1]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hrec]

private theorem mapM_range_eq_of_checkAllRows34Nat (ps : List (PolyConst 34))
    (h : checkAllRows34Nat (ps.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true) :
    COMPLETE_POINTS_POLYS_34 = .ok ps := by
  have hmapM : COMPLETE_POINTS_POLYS_34 =
      (List.range 34).mapM (fun i => PolyConst.lagrangeInterpolatePt 34 (completeOnes 34) i) :=
    lagrangePolysForCompletePoints_eq_mapM 34
  rw [hmapM, List.range_eq_range']
  have hlen34 : ps.length = 34 := by
    have := checkAllRows34_len 0 _ h
    simp only [Nat.mul_zero, Nat.zero_add, List.length_map] at this
    exact this
  have hres := checkAllRows34_go_sound 0 ps h
  rw [Nat.mul_zero, hlen34] at hres
  exact hres

theorem completePointsPolys34_eq : COMPLETE_POINTS_POLYS_34 = .ok cp34Polys :=
  mapM_range_eq_of_checkAllRows34Nat cp34Polys (by decide +kernel)

end CryptoVerification.SpqrV1.Poly.NextChunk
