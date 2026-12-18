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
# `COMPLETE_POINTS_POLYS_36` Row Evaluation

**Checked by Lean.**

Kernel-checked evaluation of the 36 precomputed degree-35 Lagrange basis polynomials in
`COMPLETE_POINTS_POLYS_36`.
-/

public section


namespace CryptoVerification.SpqrV1.Poly.NextChunk

open CryptoVerification.LibsignalSpqrV1

@[expose] def cp36Row0 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0001#16⟩, ⟨0x1030#16⟩, ⟨0x98df#16⟩, ⟨0xbfe7#16⟩, ⟨0xf490#16⟩, ⟨0x9e8e#16⟩, ⟨0x0000#16⟩, ⟨0xabc2#16⟩, ⟨0x6a2e#16⟩,
    ⟨0x7923#16⟩, ⟨0x0000#16⟩, ⟨0x130d#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x7a77#16⟩, ⟨0x6b83#16⟩, ⟨0xf0c6#16⟩,
    ⟨0x0000#16⟩, ⟨0x9b45#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x8ca2#16⟩, ⟨0x6de2#16⟩, ⟨0x8fb4#16⟩, ⟨0x0000#16⟩, ⟨0xe256#16⟩ ] }


@[expose] def cp36Row1 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0001#16⟩, ⟨0x1031#16⟩, ⟨0x88ee#16⟩, ⟨0x3709#16⟩, ⟨0xc399#16⟩, ⟨0x5d17#16⟩, ⟨0x5d17#16⟩, ⟨0xf6d5#16⟩,
    ⟨0x9cfb#16⟩, ⟨0xe5d8#16⟩, ⟨0xe5d8#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0xf6d5#16⟩, ⟨0x8ca2#16⟩, ⟨0xe721#16⟩,
    ⟨0x17e7#16⟩, ⟨0x17e7#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩,
    ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x8ca2#16⟩, ⟨0x0000#16⟩, ⟨0x6de2#16⟩, ⟨0xe256#16⟩, ⟨0xe256#16⟩ ] }


@[expose] def cp36Row2 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x8805#16⟩, ⟨0xc41f#16⟩, ⟨0x2e60#16⟩, ⟨0xc0c6#16⟩, ⟨0x1a2b#16⟩, ⟨0xca57#16⟩, ⟨0xed2e#16⟩, ⟨0x2376#16⟩,
    ⟨0x24ac#16⟩, ⟨0xa6c2#16⟩, ⟨0x5361#16⟩, ⟨0x2036#16⟩, ⟨0x101b#16⟩, ⟨0x8008#16⟩, ⟨0x4004#16⟩, ⟨0x953c#16⟩, ⟨0xf75a#16⟩,
    ⟨0x03ce#16⟩, ⟨0x01e7#16⟩, ⟨0x4d51#16⟩, ⟨0xaead#16⟩, ⟨0xdf53#16⟩, ⟨0xe7ac#16⟩, ⟨0x73d6#16⟩, ⟨0x39eb#16⟩, ⟨0x94f0#16⟩,
    ⟨0x4a78#16⟩, ⟨0x253c#16⟩, ⟨0x129e#16⟩, ⟨0x094f#16⟩, ⟨0x8ca2#16⟩, ⟨0x0000#16⟩, ⟨0x36f1#16⟩, ⟨0xd4a7#16⟩, ⟨0xe256#16⟩ ] }


@[expose] def cp36Row3 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0xafeb#16⟩, ⟨0x12ec#16⟩, ⟨0x64f9#16⟩, ⟨0x7027#16⟩, ⟨0x5a67#16⟩, ⟨0xc624#16⟩, ⟨0x24a2#16⟩,
    ⟨0xca7d#16⟩, ⟨0x6eca#16⟩, ⟨0xd5bf#16⟩, ⟨0x426e#16⟩, ⟨0xce23#16⟩, ⟨0x45e1#16⟩, ⟨0xcca6#16⟩, ⟨0x9db6#16⟩, ⟨0x5213#16⟩,
    ⟨0x61b3#16⟩, ⟨0x2091#16⟩, ⟨0x694c#16⟩, ⟨0xd73d#16⟩, ⟨0xbd12#16⟩, ⟨0x6b0e#16⟩, ⟨0x26fa#16⟩, ⟨0xedaf#16⟩, ⟨0x5b65#16⟩,
    ⟨0xc6da#16⟩, ⟨0xb24f#16⟩, ⟨0x9e3c#16⟩, ⟨0x85ed#16⟩, ⟨0x8ca2#16⟩, ⟨0x0000#16⟩, ⟨0xd4a7#16⟩, ⟨0x36f1#16⟩, ⟨0xe256#16⟩ ] }


@[expose] def cp36Row4 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x2cf0#16⟩, ⟨0x2a26#16⟩, ⟨0xd166#16⟩, ⟨0xce54#16⟩, ⟨0x9183#16⟩, ⟨0x1a27#16⟩, ⟨0x428b#16⟩, ⟨0x339c#16⟩,
    ⟨0xf585#16⟩, ⟨0xd392#16⟩, ⟨0xbce1#16⟩, ⟨0x38a9#16⟩, ⟨0xc22d#16⟩, ⟨0xfc8c#16⟩, ⟨0x3f23#16⟩, ⟨0x8aab#16⟩, ⟨0xa0d5#16⟩,
    ⟨0x8b5f#16⟩, ⟨0x66d5#16⟩, ⟨0x7ca2#16⟩, ⟨0x972d#16⟩, ⟨0xe9cc#16⟩, ⟨0x3a73#16⟩, ⟨0x4a9e#16⟩, ⟨0x9aa2#16⟩, ⟨0xaead#16⟩,
    ⟨0xe7ac#16⟩, ⟨0x39eb#16⟩, ⟨0x4a78#16⟩, ⟨0x129e#16⟩, ⟨0x8ca2#16⟩, ⟨0xf92b#16⟩, ⟨0xb4ab#16⟩, ⟨0x0d1e#16⟩, ⟨0x8b42#16⟩ ] }


@[expose] def cp36Row5 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x7597#16⟩, ⟨0x6064#16⟩, ⟨0xacc5#16⟩, ⟨0xebcf#16⟩, ⟨0x4582#16⟩, ⟨0xd680#16⟩, ⟨0xcb79#16⟩, ⟨0xe4d3#16⟩,
    ⟨0x0fbe#16⟩, ⟨0x7be1#16⟩, ⟨0xe8cc#16⟩, ⟨0xd484#16⟩, ⟨0x3bd4#16⟩, ⟨0x5d93#16⟩, ⟨0xb381#16⟩, ⟨0x8b56#16⟩, ⟨0xd08a#16⟩,
    ⟨0xe908#16⟩, ⟨0x37a8#16⟩, ⟨0xd59f#16⟩, ⟨0x6b84#16⟩, ⟨0x4d83#16⟩, ⟨0xb6d1#16⟩, ⟨0x7492#16⟩, ⟨0xbbd4#16⟩, ⟨0xd73d#16⟩,
    ⟨0x6b0e#16⟩, ⟨0xedaf#16⟩, ⟨0xc6da#16⟩, ⟨0x9e3c#16⟩, ⟨0x8ca2#16⟩, ⟨0xcbdc#16⟩, ⟨0x3fe9#16⟩, ⟨0x865c#16⟩, ⟨0x8b42#16⟩ ] }


@[expose] def cp36Row6 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xc759#16⟩, ⟨0x9772#16⟩, ⟨0x5bdb#16⟩, ⟨0xcf51#16⟩, ⟨0x997f#16⟩, ⟨0x1010#16⟩, ⟨0x07f8#16⟩, ⟨0xb485#16⟩,
    ⟨0x1078#16⟩, ⟨0x3b4c#16⟩, ⟨0x0b62#16⟩, ⟨0x918b#16⟩, ⟨0x4040#16⟩, ⟨0x1fe0#16⟩, ⟨0x0550#16⟩, ⟨0x8026#16⟩, ⟨0xbba7#16⟩,
    ⟨0xf6fd#16⟩, ⟨0x5129#16⟩, ⟨0xae6f#16⟩, ⟨0x4aee#16⟩, ⟨0xecd4#16⟩, ⟨0xdddf#16⟩, ⟨0x5da6#16⟩, ⟨0xea48#16⟩, ⟨0xdce5#16⟩,
    ⟨0xadd4#16⟩, ⟨0xc25f#16⟩, ⟨0x58e6#16⟩, ⟨0x1bd1#16⟩, ⟨0x8ca2#16⟩, ⟨0xae32#16⟩, ⟨0xb9b5#16⟩, ⟨0x0b91#16⟩, ⟨0x8b42#16⟩ ] }


@[expose] def cp36Row7 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x809f#16⟩, ⟨0x0191#16⟩, ⟨0x74d3#16⟩, ⟨0x52fd#16⟩, ⟨0x98e2#16⟩, ⟨0xab20#16⟩, ⟨0x53d5#16⟩, ⟨0x94bd#16⟩,
    ⟨0xcdd2#16⟩, ⟨0xccdc#16⟩, ⟨0x2f44#16⟩, ⟨0xc6b1#16⟩, ⟨0x9154#16⟩, ⟨0x8dc3#16⟩, ⟨0x89f2#16⟩, ⟨0x82ca#16⟩, ⟨0xee67#16⟩,
    ⟨0x709d#16⟩, ⟨0xad80#16⟩, ⟨0xd840#16⟩, ⟨0x4375#16⟩, ⟨0xa678#16⟩, ⟨0x517d#16⟩, ⟨0xcb15#16⟩, ⟨0x93d8#16⟩, ⟨0xe642#16⟩,
    ⟨0x2176#16⟩, ⟨0x0dca#16⟩, ⟨0xd444#16⟩, ⟨0x9773#16⟩, ⟨0x8ca2#16⟩, ⟨0x9754#16⟩, ⟨0x32f7#16⟩, ⟨0x80d3#16⟩, ⟨0x8b42#16⟩ ] }


@[expose] def cp36Row8 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x40d1#16⟩, ⟨0x9fcb#16⟩, ⟨0xb00b#16⟩, ⟨0xc29d#16⟩, ⟨0x4867#16⟩, ⟨0x5398#16⟩, ⟨0x0a73#16⟩, ⟨0xdd01#16⟩,
    ⟨0xe445#16⟩, ⟨0x14c4#16⟩, ⟨0x8a9d#16⟩, ⟨0x08fc#16⟩, ⟨0x891a#16⟩, ⟨0xdd24#16⟩, ⟨0x93a1#16⟩, ⟨0x4c8a#16⟩, ⟨0xe117#16⟩,
    ⟨0x149d#16⟩, ⟨0x6490#16⟩, ⟨0x8aa8#16⟩, ⟨0x1155#16⟩, ⟨0x6429#16⟩, ⟨0xe283#16⟩, ⟨0x3e51#16⟩, ⟨0xe9cc#16⟩, ⟨0x953c#16⟩,
    ⟨0x9aa2#16⟩, ⟨0xdf53#16⟩, ⟨0x39eb#16⟩, ⟨0x253c#16⟩, ⟨0x8ca2#16⟩, ⟨0x1bea#16⟩, ⟨0x4ddc#16⟩, ⟨0x3c29#16⟩, ⟨0xe983#16⟩ ] }


@[expose] def cp36Row9 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xd284#16⟩, ⟨0x23fa#16⟩, ⟨0xdad4#16⟩, ⟨0x4e03#16⟩, ⟨0x1e30#16⟩, ⟨0x385a#16⟩, ⟨0xf7f3#16⟩, ⟨0xff5b#16⟩,
    ⟨0xb244#16⟩, ⟨0x76dc#16⟩, ⟨0x0f3c#16⟩, ⟨0x8045#16⟩, ⟨0xaff2#16⟩, ⟨0xe71b#16⟩, ⟨0x1f03#16⟩, ⟨0x57e2#16⟩, ⟨0xb076#16⟩,
    ⟨0x50a7#16⟩, ⟨0x9013#16⟩, ⟨0x5271#16⟩, ⟨0x469f#16⟩, ⟨0x2f34#16⟩, ⟨0x6e21#16⟩, ⟨0x9725#16⟩, ⟨0xc627#16⟩, ⟨0xa600#16⟩,
    ⟨0x1600#16⟩, ⟨0x4f26#16⟩, ⟨0xb549#16⟩, ⟨0xa99e#16⟩, ⟨0x8ca2#16⟩, ⟨0x839c#16⟩, ⟨0xa45f#16⟩, ⟨0xd5aa#16⟩, ⟨0xe983#16⟩ ] }


@[expose] def cp36Row10 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf5ba#16⟩, ⟨0x892c#16⟩, ⟨0xbf12#16⟩, ⟨0x2460#16⟩, ⟨0x6dcb#16⟩, ⟨0x468e#16⟩, ⟨0xaa45#16⟩, ⟨0xa404#16⟩,
    ⟨0xa478#16⟩, ⟨0x3257#16⟩, ⟨0x7fa1#16⟩, ⟨0x42e1#16⟩, ⟨0x72e6#16⟩, ⟨0x5d18#16⟩, ⟨0xa9d2#16⟩, ⟨0x84fd#16⟩, ⟨0x12b3#16⟩,
    ⟨0x08de#16⟩, ⟨0xa14d#16⟩, ⟨0xc540#16⟩, ⟨0x4f77#16⟩, ⟨0x2326#16⟩, ⟨0x052f#16⟩, ⟨0xd883#16⟩, ⟨0x3414#16⟩, ⟨0x5755#16⟩,
    ⟨0xd0da#16⟩, ⟨0x1d49#16⟩, ⟨0x2b75#16⟩, ⟨0x2c73#16⟩, ⟨0x8ca2#16⟩, ⟨0x4cdf#16⟩, ⟨0xdbcd#16⟩, ⟨0xff24#16⟩, ⟨0xe983#16⟩ ] }


@[expose] def cp36Row11 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x053a#16⟩, ⟨0xddaa#16⟩, ⟨0xd2bd#16⟩, ⟨0x5b7e#16⟩, ⟨0xf135#16⟩, ⟨0x9ed9#16⟩, ⟨0x8a1a#16⟩, ⟨0x74b2#16⟩,
    ⟨0x43f4#16⟩, ⟨0x9e62#16⟩, ⟨0x8a0b#16⟩, ⟨0x5220#16⟩, ⟨0x7ce3#16⟩, ⟨0x541b#16⟩, ⟨0x2570#16⟩, ⟨0x6e16#16⟩, ⟨0xbabf#16⟩,
    ⟨0xa8c4#16⟩, ⟨0xf81a#16⟩, ⟨0x3ad3#16⟩, ⟨0xed8f#16⟩, ⟨0x86d8#16⟩, ⟨0x898d#16⟩, ⟨0xfdf5#16⟩, ⟨0x4319#16⟩, ⟨0x275e#16⟩,
    ⟨0x5c78#16⟩, ⟨0x96ed#16⟩, ⟨0xa7d7#16⟩, ⟨0xa0d1#16⟩, ⟨0x8ca2#16⟩, ⟨0x81b5#16⟩, ⟨0x324e#16⟩, ⟨0x16a7#16⟩, ⟨0xe983#16⟩ ] }


@[expose] def cp36Row12 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x2108#16⟩, ⟨0x01b0#16⟩, ⟨0x8b43#16⟩, ⟨0x113a#16⟩, ⟨0xe328#16⟩, ⟨0x2810#16⟩, ⟨0xf605#16⟩, ⟨0xe5cb#16⟩,
    ⟨0x2dd4#16⟩, ⟨0xa107#16⟩, ⟨0xd438#16⟩, ⟨0xb22a#16⟩, ⟨0x6385#16⟩, ⟨0xbc5b#16⟩, ⟨0xd6f5#16⟩, ⟨0x3dd2#16⟩, ⟨0xfa5b#16⟩,
    ⟨0x906e#16⟩, ⟨0x640a#16⟩, ⟨0x4e6b#16⟩, ⟨0x3288#16⟩, ⟨0xf467#16⟩, ⟨0xd8f0#16⟩, ⟨0x1214#16⟩, ⟨0x0383#16⟩, ⟨0x3c5e#16⟩,
    ⟨0x7d0e#16⟩, ⟨0x72c2#16⟩, ⟨0x7393#16⟩, ⟨0x37a2#16⟩, ⟨0x8ca2#16⟩, ⟨0x713d#16⟩, ⟨0x2dc7#16⟩, ⟨0x602f#16⟩, ⟨0x3407#16⟩ ] }


@[expose] def cp36Row13 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x1faf#16⟩, ⟨0x3dfc#16⟩, ⟨0x06da#16⟩, ⟨0x7d23#16⟩, ⟨0xb514#16⟩, ⟨0x232c#16⟩, ⟨0x74a2#16⟩, ⟨0xecb7#16⟩,
    ⟨0xcd20#16⟩, ⟨0xe5c1#16⟩, ⟨0xf361#16⟩, ⟨0x0150#16⟩, ⟨0x4a41#16⟩, ⟨0xd1ae#16⟩, ⟨0x5a57#16⟩, ⟨0x890f#16⟩, ⟨0xf595#16⟩,
    ⟨0x22a3#16⟩, ⟨0x4d56#16⟩, ⟨0xea25#16⟩, ⟨0x1549#16⟩, ⟨0x9797#16⟩, ⟨0x5452#16⟩, ⟨0xea96#16⟩, ⟨0x81bc#16⟩, ⟨0xfa50#16⟩,
    ⟨0xf1ac#16⟩, ⟨0xba51#16⟩, ⟨0xff31#16⟩, ⟨0xbb00#16⟩, ⟨0x8ca2#16⟩, ⟨0x08d2#16⟩, ⟨0x19c0#16⟩, ⟨0x5428#16⟩, ⟨0x3407#16⟩ ] }


@[expose] def cp36Row14 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x2cd0#16⟩, ⟨0x6bc1#16⟩, ⟨0x8151#16⟩, ⟨0x7d32#16⟩, ⟨0x7423#16⟩, ⟨0x6095#16⟩, ⟨0x55ac#16⟩, ⟨0x51ca#16⟩,
    ⟨0xdf95#16⟩, ⟨0x010e#16⟩, ⟨0xd6eb#16⟩, ⟨0x6c5a#16⟩, ⟨0x0a0f#16⟩, ⟨0x5f03#16⟩, ⟨0xec86#16⟩, ⟨0x05f0#16⟩, ⟨0xb040#16⟩,
    ⟨0x4f7e#16⟩, ⟨0x0c89#16⟩, ⟨0xbeb8#16⟩, ⟨0x1fc4#16⟩, ⟨0x6923#16⟩, ⟨0x3f5c#16⟩, ⟨0xb93d#16⟩, ⟨0x975a#16⟩, ⟨0x188f#16⟩,
    ⟨0x3776#16⟩, ⟨0x6e50#16⟩, ⟨0x610d#16⟩, ⟨0x3eed#16⟩, ⟨0x8ca2#16⟩, ⟨0x0a37#16⟩, ⟨0xfddb#16⟩, ⟨0x0821#16⟩, ⟨0x3407#16⟩ ] }


@[expose] def cp36Row15 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x7bf7#16⟩, ⟨0x0fd1#16⟩, ⟨0x5296#16⟩, ⟨0xa3e9#16⟩, ⟨0x0a31#16⟩, ⟨0x628c#16⟩, ⟨0x0ad4#16⟩, ⟨0x30e6#16⟩,
    ⟨0xa274#16⟩, ⟨0xf9d6#16⟩, ⟨0x81b9#16⟩, ⟨0x68c2#16⟩, ⟨0x0b26#16⟩, ⟨0x01ca#16⟩, ⟨0x6024#16⟩, ⟨0xbdc8#16⟩, ⟨0xd1d2#16⟩,
    ⟨0x883e#16⟩, ⟨0x8801#16⟩, ⟨0x4a11#16⟩, ⟨0xcd37#16⟩, ⟨0xe430#16⟩, ⟨0xb3fe#16⟩, ⟨0xbc8c#16⟩, ⟨0x4d83#16⟩, ⟨0x9db6#16⟩,
    ⟨0xbbd4#16⟩, ⟨0xbd12#16⟩, ⟨0xedaf#16⟩, ⟨0xb24f#16⟩, ⟨0x8ca2#16⟩, ⟨0xcbca#16⟩, ⟨0xc9dc#16⟩, ⟨0x3c26#16⟩, ⟨0x3407#16⟩ ] }


@[expose] def cp36Row16 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x614c#16⟩, ⟨0x1615#16⟩, ⟨0x9bff#16⟩, ⟨0x6eb7#16⟩, ⟨0x39fd#16⟩, ⟨0x4637#16⟩, ⟨0x5161#16⟩, ⟨0xe2d0#16⟩,
    ⟨0x8f9e#16⟩, ⟨0x64fa#16⟩, ⟨0x604c#16⟩, ⟨0x05b2#16⟩, ⟨0xee5d#16⟩, ⟨0x3de4#16⟩, ⟨0xcfd9#16⟩, ⟨0x576d#16⟩, ⟨0x3866#16⟩,
    ⟨0x556d#16⟩, ⟨0x3657#16⟩, ⟨0x2c9c#16⟩, ⟨0x46cb#16⟩, ⟨0x156c#16⟩, ⟨0x4554#16⟩, ⟨0xc852#16⟩, ⟨0xe283#16⟩, ⟨0x972d#16⟩,
    ⟨0x3a73#16⟩, ⟨0x9aa2#16⟩, ⟨0xe7ac#16⟩, ⟨0x4a78#16⟩, ⟨0x8ca2#16⟩, ⟨0x60f8#16⟩, ⟨0x4a26#16⟩, ⟨0xc37d#16⟩, ⟨0x3f36#16⟩ ] }


@[expose] def cp36Row17 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x9739#16⟩, ⟨0xc8fa#16⟩, ⟨0x9fef#16⟩, ⟨0xd875#16⟩, ⟨0x2189#16⟩, ⟨0x7389#16⟩, ⟨0x574e#16⟩, ⟨0x4c71#16⟩,
    ⟨0x7da8#16⟩, ⟨0x9d0f#16⟩, ⟨0x1944#16⟩, ⟨0xa206#16⟩, ⟨0x4a8a#16⟩, ⟨0x34e7#16⟩, ⟨0x437b#16⟩, ⟨0x0a05#16⟩, ⟨0xbe50#16⟩,
    ⟨0x5886#16⟩, ⟨0xc5d2#16⟩, ⟨0x81bb#16⟩, ⟨0x6891#16⟩, ⟨0x96e2#16⟩, ⟨0xc9f6#16⟩, ⟨0x3c5b#16⟩, ⟨0xb3fe#16⟩, ⟨0x6b84#16⟩,
    ⟨0xb6d1#16⟩, ⟨0xbbd4#16⟩, ⟨0x6b0e#16⟩, ⟨0xc6da#16⟩, ⟨0x8ca2#16⟩, ⟨0xd695#16⟩, ⟨0x7510#16⟩, ⟨0xfc4b#16⟩, ⟨0x3f36#16⟩ ] }


@[expose] def cp36Row18 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xba0a#16⟩, ⟨0x83df#16⟩, ⟨0xa426#16⟩, ⟨0x3fbf#16⟩, ⟨0x762a#16⟩, ⟨0x8e0c#16⟩, ⟨0xb469#16⟩, ⟨0x02dd#16⟩,
    ⟨0x1be7#16⟩, ⟨0x72e1#16⟩, ⟨0x8fd1#16⟩, ⟨0x820f#16⟩, ⟨0xea6b#16⟩, ⟨0x5196#16⟩, ⟨0xf5aa#16⟩, ⟨0x9a9e#16⟩, ⟨0xbae0#16⟩,
    ⟨0x57b3#16⟩, ⟨0x5b1a#16⟩, ⟨0x1a08#16⟩, ⟨0xd74e#16⟩, ⟨0xda35#16⟩, ⟨0xa2f8#16⟩, ⟨0x6029#16⟩, ⟨0xa806#16⟩, ⟨0x9097#16⟩,
    ⟨0x700b#16⟩, ⟨0x5926#16⟩, ⟨0xf532#16⟩, ⟨0x4337#16⟩, ⟨0x8ca2#16⟩, ⟨0x20e6#16⟩, ⟨0xb6fe#16⟩, ⟨0xbd11#16⟩, ⟨0x3f36#16⟩ ] }


@[expose] def cp36Row19 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xeb81#16⟩, ⟨0x9dda#16⟩, ⟨0x5049#16⟩, ⟨0x69a2#16⟩, ⟨0xd1a4#16⟩, ⟨0x2901#16⟩, ⟨0x6f99#16⟩, ⟨0x6360#16⟩,
    ⟨0x2a6a#16⟩, ⟨0x7605#16⟩, ⟨0x86d2#16⟩, ⟨0xafd9#16⟩, ⟨0x6651#16⟩, ⟨0x6ba9#16⟩, ⟨0x7908#16⟩, ⟨0xd26e#16⟩, ⟨0x35d1#16⟩,
    ⟨0x5b6d#16⟩, ⟨0x054b#16⟩, ⟨0xd60a#16⟩, ⟨0x0c26#16⟩, ⟨0xb758#16⟩, ⟨0x2e5a#16⟩, ⟨0x4b32#16⟩, ⟨0xa19d#16⟩, ⟨0x2f09#16⟩,
    ⟨0xfca9#16⟩, ⟨0x6381#16⟩, ⟨0x7990#16⟩, ⟨0xcf95#16⟩, ⟨0x8ca2#16⟩, ⟨0x143f#16⟩, ⟨0x89c8#16⟩, ⟨0x8227#16⟩, ⟨0x3f36#16⟩ ] }


@[expose] def cp36Row20 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x9f3a#16⟩, ⟨0x87ab#16⟩, ⟨0xb5e0#16⟩, ⟨0x63e1#16⟩, ⟨0xec08#16⟩, ⟨0x17bb#16⟩, ⟨0xb532#16⟩, ⟨0x236c#16⟩,
    ⟨0xcb56#16⟩, ⟨0x750e#16⟩, ⟨0x7ee9#16⟩, ⟨0xa1d6#16⟩, ⟨0x801e#16⟩, ⟨0x22aa#16⟩, ⟨0x8a8d#16⟩, ⟨0x8590#16⟩, ⟨0x0e74#16⟩,
    ⟨0x6583#16⟩, ⟨0xe3b3#16⟩, ⟨0xd8a2#16⟩, ⟨0x2609#16⟩, ⟨0x6ed6#16⟩, ⟨0x7f27#16⟩, ⟨0xe26e#16⟩, ⟨0xd57f#16⟩, ⟨0x4aee#16⟩,
    ⟨0xdddf#16⟩, ⟨0xea48#16⟩, ⟨0xadd4#16⟩, ⟨0x58e6#16⟩, ⟨0x8ca2#16⟩, ⟨0x5438#16⟩, ⟨0x45ed#16⟩, ⟨0xbf11#16⟩, ⟨0x9591#16⟩ ] }


@[expose] def cp36Row21 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x818f#16⟩, ⟨0xcd36#16⟩, ⟨0xacce#16⟩, ⟨0xd80d#16⟩, ⟨0x2bf1#16⟩, ⟨0xcf1b#16⟩, ⟨0xcc3a#16⟩, ⟨0x59ca#16⟩,
    ⟨0x96fa#16⟩, ⟨0xe0b5#16⟩, ⟨0xa519#16⟩, ⟨0x1a37#16⟩, ⟨0x2be5#16⟩, ⟨0x7c63#16⟩, ⟨0x062f#16⟩, ⟨0xd176#16⟩, ⟨0x9d3f#16⟩,
    ⟨0xd4b4#16⟩, ⟨0xcde9#16⟩, ⟨0x7c82#16⟩, ⟨0x7858#16⟩, ⟨0xc5b5#16⟩, ⟨0xf385#16⟩, ⟨0x33f8#16⟩, ⟨0x29d6#16⟩, ⟨0x4375#16⟩,
    ⟨0x517d#16⟩, ⟨0x93d8#16⟩, ⟨0x2176#16⟩, ⟨0xd444#16⟩, ⟨0x8ca2#16⟩, ⟨0x3b55#16⟩, ⟨0xd07c#16⟩, ⟨0x2a80#16⟩, ⟨0x9591#16⟩ ] }


@[expose] def cp36Row22 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xd23e#16⟩, ⟨0x9564#16⟩, ⟨0x7549#16⟩, ⟨0xb2f6#16⟩, ⟨0x2afd#16⟩, ⟨0x93a2#16⟩, ⟨0x53a5#16⟩, ⟨0x8ea6#16⟩,
    ⟨0x34f9#16⟩, ⟨0x4edb#16⟩, ⟨0x669b#16⟩, ⟨0x002f#16⟩, ⟨0x165e#16⟩, ⟨0x2dbc#16⟩, ⟨0xb0fe#16⟩, ⟨0xde16#16⟩, ⟨0x9584#16⟩,
    ⟨0xd3d6#16⟩, ⟨0x23a0#16⟩, ⟨0x340e#16⟩, ⟨0xc4e2#16⟩, ⟨0x7bc4#16⟩, ⟨0x988b#16⟩, ⟨0x69c3#16⟩, ⟨0xd6fb#16⟩, ⟨0xabec#16⟩,
    ⟨0x97a7#16⟩, ⟨0xf744#16⟩, ⟨0xbf4a#16⟩, ⟨0x51a9#16⟩, ⟨0x8ca2#16⟩, ⟨0xef14#16⟩, ⟨0x33bf#16⟩, ⟨0x8438#16⟩, ⟨0x9591#16⟩ ] }


@[expose] def cp36Row23 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x143a#16⟩, ⟨0x76f8#16⟩, ⟨0xc536#16⟩, ⟨0x5599#16⟩, ⟨0xb079#16⟩, ⟨0x6301#16⟩, ⟨0xf772#16⟩, ⟨0x0f5a#16⟩,
    ⟨0x8676#16⟩, ⟨0x5442#16⟩, ⟨0xcd60#16⟩, ⟨0x1e36#16⟩, ⟨0x9548#16⟩, ⟨0x4049#16⟩, ⟨0x3c5c#16⟩, ⟨0xbe31#16⟩, ⟨0x98f9#16⟩,
    ⟨0xf279#16⟩, ⟨0xa02e#16⟩, ⟨0x86a6#16⟩, ⟨0x6f81#16⟩, ⟨0x3e44#16⟩, ⟨0x1429#16⟩, ⟨0x1676#16⟩, ⟨0x72b4#16⟩, ⟨0xe140#16⟩,
    ⟨0x1b05#16⟩, ⟨0x9505#16⟩, ⟨0x33e8#16⟩, ⟨0xdd0b#16⟩, ⟨0x8ca2#16⟩, ⟨0xcd02#16⟩, ⟨0xa62e#16⟩, ⟨0x11a9#16⟩, ⟨0x9591#16⟩ ] }


@[expose] def cp36Row24 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x27ea#16⟩, ⟨0x5040#16⟩, ⟨0x608d#16⟩, ⟨0x64a1#16⟩, ⟨0xd54e#16⟩, ⟨0x1b15#16⟩, ⟨0xd326#16⟩, ⟨0x4b65#16⟩,
    ⟨0x934a#16⟩, ⟨0x42a2#16⟩, ⟨0xb3c8#16⟩, ⟨0x4339#16⟩, ⟨0x5ddf#16⟩, ⟨0x6095#16⟩, ⟨0x260f#16⟩, ⟨0x1b34#16⟩, ⟨0x8bda#16⟩,
    ⟨0xe907#16⟩, ⟨0x6d1c#16⟩, ⟨0x2c4a#16⟩, ⟨0x477a#16⟩, ⟨0xb3a1#16⟩, ⟨0xa7d7#16⟩, ⟨0x9a53#16⟩, ⟨0xe0c0#16⟩, ⟨0xfbf1#16⟩,
    ⟨0xa0d1#16⟩, ⟨0xa60d#16⟩, ⟨0xde47#16⟩, ⟨0x6f44#16⟩, ⟨0x8ca2#16⟩, ⟨0x0ad2#16⟩, ⟨0xedea#16⟩, ⟨0xadc4#16⟩, ⟨0x8492#16⟩ ] }


@[expose] def cp36Row25 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x67ba#16⟩, ⟨0x4ef3#16⟩, ⟨0x4446#16⟩, ⟨0xc54a#16⟩, ⟨0xcff0#16⟩, ⟨0x7939#16⟩, ⟨0xde5c#16⟩, ⟨0xcb26#16⟩,
    ⟨0x49a6#16⟩, ⟨0x0f36#16⟩, ⟨0xb9b4#16⟩, ⟨0xc3d0#16⟩, ⟨0x2935#16⟩, ⟨0xa57c#16⟩, ⟨0xaaad#16⟩, ⟨0xd1ac#16⟩, ⟨0x149f#16⟩,
    ⟨0x28ab#16⟩, ⟨0xe6b8#16⟩, ⟨0xe4ea#16⟩, ⟨0xb248#16⟩, ⟨0xf790#16⟩, ⟨0x2b75#16⟩, ⟨0xba1f#16⟩, ⟨0x12f4#16⟩, ⟨0xb8c6#16⟩,
    ⟨0x2c73#16⟩, ⟨0x9bac#16⟩, ⟨0x52e5#16⟩, ⟨0xe3e6#16⟩, ⟨0x8ca2#16⟩, ⟨0xce6e#16⟩, ⟨0x6978#16⟩, ⟨0x2956#16⟩, ⟨0x8492#16⟩ ] }


@[expose] def cp36Row26 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xb4fa#16⟩, ⟨0xb554#16⟩, ⟨0x635e#16⟩, ⟨0x3b31#16⟩, ⟨0xb01e#16⟩, ⟨0x8946#16⟩, ⟨0xd0f4#16⟩, ⟨0x37e7#16⟩,
    ⟨0xfb9b#16⟩, ⟨0x8a2a#16⟩, ⟨0xe905#16⟩, ⟨0x24e5#16⟩, ⟨0xb20e#16⟩, ⟨0x0cd3#16⟩, ⟨0x1c7c#16⟩, ⟨0x3e93#16⟩, ⟨0x8846#16⟩,
    ⟨0xc5fd#16⟩, ⟨0x5f2e#16⟩, ⟨0x287d#16⟩, ⟨0x2670#16⟩, ⟨0xe4a4#16⟩, ⟨0x407b#16⟩, ⟨0x6806#16⟩, ⟨0x4e76#16⟩, ⟨0xaad2#16⟩,
    ⟨0xeaa9#16⟩, ⟨0x82af#16⟩, ⟨0xccd9#16⟩, ⟨0x660b#16⟩, ⟨0x8ca2#16⟩, ⟨0x32b7#16⟩, ⟨0xdfb4#16⟩, ⟨0xb4eb#16⟩, ⟨0x8492#16⟩ ] }


@[expose] def cp36Row27 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0543#16⟩, ⟨0x589f#16⟩, ⟨0xbb1f#16⟩, ⟨0x5ad4#16⟩, ⟨0xe8e8#16⟩, ⟨0x076b#16⟩, ⟨0x0051#16⟩, ⟨0xebc3#16⟩,
    ⟨0x5848#16⟩, ⟨0xd952#16⟩, ⟨0x9372#16⟩, ⟨0x229b#16⟩, ⟨0xee09#16⟩, ⟨0xfa06#16⟩, ⟨0x90de#16⟩, ⟨0x4400#16⟩, ⟨0x55c7#16⟩,
    ⟨0x94de#16⟩, ⟨0x795e#16⟩, ⟨0x0e0d#16⟩, ⟨0x2670#16⟩, ⟨0x4e76#16⟩, ⟨0xccd9#16⟩, ⟨0xc2d4#16⟩, ⟨0xe4a4#16⟩, ⟨0xaad2#16⟩,
    ⟨0x660b#16⟩, ⟨0xa4df#16⟩, ⟨0x407b#16⟩, ⟨0xeaa9#16⟩, ⟨0x8ca2#16⟩, ⟨0xdd7a#16⟩, ⟨0x5b26#16⟩, ⟨0x3079#16⟩, ⟨0x8492#16⟩ ] }


@[expose] def cp36Row28 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xbe6d#16⟩, ⟨0x7c56#16⟩, ⟨0xd06e#16⟩, ⟨0xcbd7#16⟩, ⟨0x7282#16⟩, ⟨0x58c3#16⟩, ⟨0x1d66#16⟩, ⟨0x9e9f#16⟩,
    ⟨0xe76f#16⟩, ⟨0x7660#16⟩, ⟨0xd282#16⟩, ⟨0x1723#16⟩, ⟨0x1b2e#16⟩, ⟨0xe228#16⟩, ⟨0x635b#16⟩, ⟨0x2394#16⟩, ⟨0x5d79#16⟩,
    ⟨0x0705#16⟩, ⟨0xf9f0#16⟩, ⟨0x1389#16⟩, ⟨0x9348#16⟩, ⟨0xb199#16⟩, ⟨0x9da4#16⟩, ⟨0x0ca3#16⟩, ⟨0xa7d1#16⟩, ⟨0x21fd#16⟩,
    ⟨0x477d#16⟩, ⟨0x429d#16⟩, ⟨0x943f#16⟩, ⟨0x7dda#16⟩, ⟨0x8ca2#16⟩, ⟨0xee00#16⟩, ⟨0xf3f1#16⟩, ⟨0xe58a#16⟩, ⟨0x807e#16⟩ ] }


@[expose] def cp36Row29 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x6da4#16⟩, ⟨0xecc8#16⟩, ⟨0x5324#16⟩, ⟨0xfaa8#16⟩, ⟨0x01e0#16⟩, ⟨0x1993#16⟩, ⟨0x6f3b#16⟩, ⟨0xba44#16⟩,
    ⟨0xb5a9#16⟩, ⟨0xb269#16⟩, ⟨0x7a06#16⟩, ⟨0xaaa4#16⟩, ⟨0x60e8#16⟩, ⟨0x700b#16⟩, ⟨0xeff9#16⟩, ⟨0xc6cc#16⟩, ⟨0x5254#16⟩,
    ⟨0x4530#16⟩, ⟨0xaf8b#16⟩, ⟨0x8b26#16⟩, ⟨0x1671#16⟩, ⟨0xdd45#16⟩, ⟨0x1106#16⟩, ⟨0xea28#16⟩, ⟨0xf831#16⟩, ⟨0x97f8#16⟩,
    ⟨0xcbdf#16⟩, ⟨0x27da#16⟩, ⟨0x189d#16⟩, ⟨0xf178#16⟩, ⟨0x8ca2#16⟩, ⟨0x7805#16⟩, ⟨0x738f#16⟩, ⟨0x65f4#16⟩, ⟨0x807e#16⟩ ] }


@[expose] def cp36Row30 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x639e#16⟩, ⟨0x371f#16⟩, ⟨0x7881#16⟩, ⟨0x6866#16⟩, ⟨0x5cbe#16⟩, ⟨0x6519#16⟩, ⟨0x1d2b#16⟩, ⟨0x9d1b#16⟩,
    ⟨0xf4e8#16⟩, ⟨0x56e7#16⟩, ⟨0x7fa0#16⟩, ⟨0x4bc2#16⟩, ⟨0x6689#16⟩, ⟨0xed0a#16⟩, ⟨0x5928#16⟩, ⟨0x3fec#16⟩, ⟨0x32dc#16⟩,
    ⟨0x4a44#16⟩, ⟨0x669c#16⟩, ⟨0xed21#16⟩, ⟨0x812c#16⟩, ⟨0x3cd7#16⟩, ⟨0x7a08#16⟩, ⟨0xf435#16⟩, ⟨0x4066#16⟩, ⟨0x9666#16⟩,
    ⟨0x0d05#16⟩, ⟨0xb8b7#16⟩, ⟨0x86a1#16⟩, ⟨0x7495#16⟩, ⟨0x8ca2#16⟩, ⟨0xfc00#16⟩, ⟨0xd21f#16⟩, ⟨0xf57d#16⟩, ⟨0x807e#16⟩ ] }


@[expose] def cp36Row31 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x5406#16⟩, ⟨0xd699#16⟩, ⟨0x5e6f#16⟩, ⟨0x3970#16⟩, ⟨0x8f13#16⟩, ⟨0x72f8#16⟩, ⟨0xb2a9#16⟩, ⟨0x30cc#16⟩,
    ⟨0xf389#16⟩, ⟨0xfe31#16⟩, ⟨0xa72f#16⟩, ⟨0x5f48#16⟩, ⟨0x35a2#16⟩, ⟨0x4c15#16⟩, ⟨0xd58a#16⟩, ⟨0xe22b#16⟩, ⟨0xe804#16⟩,
    ⟨0x0953#16⟩, ⟨0x9d33#16⟩, ⟨0xecf3#16⟩, ⟨0xf127#16⟩, ⟨0xbee8#16⟩, ⟨0xf6aa#16⟩, ⟨0xe911#16⟩, ⟨0x4760#16⟩, ⟨0x6354#16⟩,
    ⟨0x81a7#16⟩, ⟨0xc621#16⟩, ⟨0x0a03#16⟩, ⟨0xf837#16⟩, ⟨0x8ca2#16⟩, ⟨0x5b1c#16⟩, ⟨0x5261#16⟩, ⟨0x7503#16⟩, ⟨0x807e#16⟩ ] }


@[expose] def cp36Row32 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x11fa#16⟩, ⟨0x781a#16⟩, ⟨0x832e#16⟩, ⟨0x0e0d#16⟩, ⟨0x5291#16⟩, ⟨0x95b1#16⟩, ⟨0x3f2c#16⟩, ⟨0xb41e#16⟩,
    ⟨0xa79a#16⟩, ⟨0xd470#16⟩, ⟨0x8ea6#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x8b79#16⟩, ⟨0xcd9c#16⟩,
    ⟨0xe0ca#16⟩, ⟨0xbc02#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0xc5c8#16⟩, ⟨0xfbde#16⟩, ⟨0x6b7d#16⟩, ⟨0x1adb#16⟩ ] }


@[expose] def cp36Row33 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x46ce#16⟩, ⟨0x2611#16⟩, ⟨0x947d#16⟩, ⟨0xf601#16⟩, ⟨0x6dbd#16⟩, ⟨0xaa9d#16⟩, ⟨0x3f2c#16⟩, ⟨0x4952#16⟩,
    ⟨0x293c#16⟩, ⟨0x5ad6#16⟩, ⟨0x8ea6#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x1a2d#16⟩, ⟨0x719e#16⟩,
    ⟨0x5cc8#16⟩, ⟨0xbc02#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x4fb0#16⟩, ⟨0xe105#16⟩, ⟨0x71a6#16⟩, ⟨0x1adb#16⟩ ] }


@[expose] def cp36Row34 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x40f7#16⟩, ⟨0x2544#16⟩, ⟨0xc953#16⟩, ⟨0x3496#16⟩, ⟨0xae21#16⟩, ⟨0xebe9#16⟩, ⟨0x3f2c#16⟩, ⟨0xbfe0#16⟩,
    ⟨0xbd14#16⟩, ⟨0xd937#16⟩, ⟨0x8ea6#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0348#16⟩, ⟨0x1d82#16⟩,
    ⟨0x88c5#16⟩, ⟨0xbc02#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x4958#16⟩, ⟨0x90b2#16⟩, ⟨0x5ecb#16⟩, ⟨0x1adb#16⟩ ] }


@[expose] def cp36Row35 : PolyConst 36 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x00f2#16⟩, ⟨0x1f94#16⟩, ⟨0xde00#16⟩, ⟨0x4e72#16⟩, ⟨0x910d#16⟩, ⟨0xd4c5#16⟩, ⟨0x3f2c#16⟩, ⟨0x5565#16⟩,
    ⟨0x33b2#16⟩, ⟨0x5791#16⟩, ⟨0x8ea6#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x2a0d#16⟩, ⟨0xa180#16⟩,
    ⟨0x34c7#16⟩, ⟨0xbc02#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩,
    ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x0000#16⟩, ⟨0x9dfa#16⟩, ⟨0x8a69#16⟩, ⟨0x4410#16⟩, ⟨0x1adb#16⟩ ] }


@[expose] def cp36Polys : List (PolyConst 36) :=
  [cp36Row0, cp36Row1, cp36Row2, cp36Row3, cp36Row4, cp36Row5, cp36Row6, cp36Row7, cp36Row8, cp36Row9, cp36Row10, cp36Row11, cp36Row12, cp36Row13, cp36Row14, cp36Row15, cp36Row16, cp36Row17, cp36Row18, cp36Row19, cp36Row20, cp36Row21, cp36Row22, cp36Row23, cp36Row24, cp36Row25, cp36Row26, cp36Row27, cp36Row28, cp36Row29, cp36Row30, cp36Row31, cp36Row32, cp36Row33, cp36Row34, cp36Row35]

private def gfOfNat (n : Nat) : GF16 := ⟨BitVec.ofNat 16 n⟩

private def gfMulNat (a b : Nat) : Nat := GF16Fast.mulFastNat a b &&& 0xffff

private theorem gfMulNat_lt (a b : Nat) : gfMulNat a b < 65536 := by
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
  rw [← CryptoVerification.SpqrV1Sync.GF16Field.constMul_eq_mul,
    GF16Fast.gf16_constMul_eq_mulFast]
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

private def checkRowNat (i : Nat) (inv : Nat) (scaledMaster : List Nat) (row : List Nat) : Bool :=
  Nat.beq row.length 36 &&
  Nat.beq (gfMulNat (prodDiffsNat i 36) inv) 1 &&
  natListBeq (mulLinNat i (row ++ [0])) scaledMaster

private def checkGroup4Nat (master : List Nat) (base : Nat) : List (List Nat) → Bool
  | [r0, r1, r2, r3] =>
    let inv := r0.getD 35 0
    let sm := master.map (fun a => gfMulNat a inv)
    checkRowNat base inv sm r0 &&
    checkRowNat (base + 1) inv sm r1 &&
    checkRowNat (base + 2) inv sm r2 &&
    checkRowNat (base + 3) inv sm r3
  | _ => false

private def checkAllRows36Nat (rows : List (List Nat)) : Bool :=
  let master := prodRangeNat 36 36
  let rec go (base : Nat) : List (List Nat) → Bool
    | [] => Nat.beq base 36
    | r0 :: r1 :: r2 :: r3 :: rest =>
      checkGroup4Nat master base [r0, r1, r2, r3] && go (base + 4) rest
    | _ => false
  go 0 rows

private theorem row_ok_of_checkRowNat {i inv : Nat} (hi : i < 36) (hinv : inv < 65536)
    (row : PolyConst 36)
    (hchk : checkRowNat i inv
      ((prodRangeNat 36 36).map (fun a => gfMulNat a inv))
      (row.coefficients.map (fun g => g.value.toNat)) = true) :
    PolyConst.lagrangeInterpolatePt 36 (completeOnes 36) i = .ok row := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  simp only [checkRowNat, Bool.and_eq_true] at hchk
  obtain ⟨⟨hlenB, hmulB⟩, hlinB⟩ := hchk
  have hlenNat := Nat.eq_of_beq_eq_true hlenB
  have hlen : row.coefficients.length = 36 := by simpa using hlenNat
  have hmul1 : gfMulNat (prodDiffsNat i 36) inv = 1 := Nat.eq_of_beq_eq_true hmulB
  have hlinNat : mulLinNat i (row.coefficients.map (fun g => g.value.toNat) ++ [0]) =
      (prodRangeNat 36 36).map (fun a => gfMulNat a inv) := eq_of_natListBeq hlinB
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
      (prodRangeGF 36 36).map (fun x => GF16.mul x (gfOfNat inv)) := by
    have h1 := congrArg (List.map gfOfNat) hlinNat
    rw [mulLinNat, mulLinNatAux_sound i (by omega) 0 (by decide) _ hrow_lt] at h1
    simp only [List.map_append, hrow_map, List.map_singleton] at h1
    change mulLin (gfOfNat i) (row.coefficients ++ [GF16.ZERO]) = _ at h1
    rw [h1, ← prodRangeNat_sound 36 36 (by decide), List.map_map, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact gfOfNat_mul (prodRangeNat_lt 36 36 a ha) hinv
  have hinv_gf : GF16.mul (prodDiffsGF i 36) (gfOfNat inv) = GF16.ONE := by
    have h1 := congrArg gfOfNat hmul1
    rw [gfOfNat_mul (prodDiffsNat_lt i 36) hinv, prodDiffsNat_sound i (by omega) 36 (by decide)] at h1
    exact h1
  have hden_ne : prodDiffsGF i 36 ≠ GF16.ZERO := by
    intro hz; rw [hz, zero_mul'] at hinv_gf; exact zero_ne_one' hinv_gf
  have hdiv_eq : GF16.constDiv GF16.ONE (prodDiffsGF i 36) = gfOfNat inv := by
    rw [constDiv_eq_div]
    have hc := mul_inv_cancel' (prodDiffsGF i 36) hden_ne
    calc GF16.div GF16.ONE (prodDiffsGF i 36)
      _ = GF16.mul GF16.ONE (GF16.div GF16.ONE (prodDiffsGF i 36)) := (one_mul' _).symm
      _ = GF16.mul (GF16.mul (gfOfNat inv) (prodDiffsGF i 36)) (GF16.div GF16.ONE (prodDiffsGF i 36)) := by
            rw [mul_comm' (gfOfNat inv), hinv_gf]
      _ = GF16.mul (gfOfNat inv) (GF16.mul (prodDiffsGF i 36) (GF16.div GF16.ONE (prodDiffsGF i 36))) :=
            mul_assoc' _ _ _
      _ = GF16.mul (gfOfNat inv) GF16.ONE := by rw [hc]
      _ = gfOfNat inv := mul_one' _
  let p0 : PolyConst 36 := { coefficients := GF16.ONE :: List.replicate 35 GF16.ZERO }
  have hp0_len : p0.coefficients.length = 36 := by simp [p0]
  have hp0_deg : ∀ k, (if 0 ≤ i then 0 else 0 - 1) < k → (hk : k < 36) →
      p0.coefficients[k]'(hp0_len.symm ▸ hk) = GF16.ZERO := by
    intro k hk hkn
    have hkpos : 0 < k := by split at hk <;> omega
    cases k with
    | zero => omega
    | succ k1 =>
      simp only [p0, List.getElem_cons_succ, List.getElem_replicate]
  have hp0_inv : (if 0 ≤ i then p0.coefficients ++ [GF16.ZERO] = prodRangeGF 36 0
      else mulLin (gfOfNat i) (p0.coefficients ++ [GF16.ZERO]) = prodRangeGF 36 0) := by
    simp only [Nat.zero_le, ↓reduceIte, p0, prodRangeGF, List.cons_append]
    rw [← List.replicate_succ', show (35 : Nat) + 1 = 36 from rfl]
  obtain ⟨p', hloop, hp'len, hp'inv⟩ :=
    lagrangeLoop_spec 36 (by decide) (by decide) i hi 36 0 rfl p0 GF16.ONE
      hp0_len hp0_deg hp0_inv rfl
  unfold PolyConst.lagrangeInterpolatePt
  have hi_lt : i < (completeOnes 36).length := by simp [completeOnes]; omega
  rw [List.getElem?_eq_getElem hi_lt]
  simp only [completeOnes, List.getElem_map, List.getElem_range, GF16.new]
  change (do let (p, denominator) ← PolyConst.lagrangeInterpolatePtLoop 36 (completeOnes 36) (gfOfNat i) 0 36 p0 GF16.ONE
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

private theorem checkAllRows36_len :
    ∀ (b : Nat) (xs : List (List Nat)),
      checkAllRows36Nat.go (prodRangeNat 36 36) b xs = true → b + xs.length = 36
  | b, [], hb => by simp [checkAllRows36Nat.go] at hb; omega
  | _, [_], hf => by simp [checkAllRows36Nat.go] at hf
  | _, [_, _], hf => by simp [checkAllRows36Nat.go] at hf
  | _, [_, _, _], hf => by simp [checkAllRows36Nat.go] at hf
  | b, _ :: _ :: _ :: _ :: ts, hf => by
    simp only [checkAllRows36Nat.go, Bool.and_eq_true] at hf
    have ih := checkAllRows36_len (b + 4) ts hf.2
    simp only [List.length_cons] at ih ⊢; omega

private theorem checkAllRows36_go_sound :
    ∀ (base : Nat) (rem : List (PolyConst 36)),
      checkAllRows36Nat.go (prodRangeNat 36 36) base
        (rem.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true →
      (List.range' base rem.length).mapM
        (fun i => PolyConst.lagrangeInterpolatePt 36 (completeOnes 36) i) = .ok rem
  | _, [], _ => rfl
  | _, [_], hchk => by simp [checkAllRows36Nat.go] at hchk
  | _, [_, _], hchk => by simp [checkAllRows36Nat.go] at hchk
  | _, [_, _, _], hchk => by simp [checkAllRows36Nat.go] at hchk
  | base, p0 :: p1 :: p2 :: p3 :: tail, hchk => by
    simp only [List.map_cons, checkAllRows36Nat.go, Bool.and_eq_true, checkGroup4Nat] at hchk
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, htail⟩ := hchk
    have hlen_base : base + (tail.length + 4) = 36 := by
      have := checkAllRows36_len (base + 4)
        (tail.map (fun p => p.coefficients.map (fun g => g.value.toNat))) htail
      simp only [List.length_map] at this; omega
    have hinv_lt : (p0.coefficients.map (fun g => g.value.toNat)).getD 35 0 < 65536 := by
      rw [List.getD_eq_getElem?_getD]
      cases hopt : (p0.coefficients.map (fun g => g.value.toNat))[35]? with
      | none => decide
      | some v =>
        have hmem := List.mem_of_getElem? hopt
        simp only [List.mem_map] at hmem
        obtain ⟨g, _, rfl⟩ := hmem
        exact g.value.isLt
    have hr0 := row_ok_of_checkRowNat (by omega : base < 36) hinv_lt p0 h0
    have hr1 := row_ok_of_checkRowNat (by omega : base + 1 < 36) hinv_lt p1 h1
    have hr2 := row_ok_of_checkRowNat (by omega : base + 2 < 36) hinv_lt p2 h2
    have hr3 := row_ok_of_checkRowNat (by omega : base + 3 < 36) hinv_lt p3 h3
    have hrec := checkAllRows36_go_sound (base + 4) tail htail
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, hr0, hr1, hr2, hr3]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [show base + 1 + 1 = base + 2 from rfl,
        show base + 2 + 1 = base + 3 from rfl,
        show base + 3 + 1 = base + 4 from rfl, hrec]

private theorem mapM_range_eq_of_checkAllRows36Nat (ps : List (PolyConst 36))
    (h : checkAllRows36Nat (ps.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true) :
    COMPLETE_POINTS_POLYS_36 = .ok ps := by
  have hmapM : COMPLETE_POINTS_POLYS_36 =
      (List.range 36).mapM (fun i => PolyConst.lagrangeInterpolatePt 36 (completeOnes 36) i) :=
    lagrangePolysForCompletePoints_eq_mapM 36
  rw [hmapM, List.range_eq_range']
  have hlen36 : ps.length = 36 := by
    have := checkAllRows36_len 0 _ h
    simp only [Nat.zero_add, List.length_map] at this
    exact this
  have hres := checkAllRows36_go_sound 0 ps h
  rw [hlen36] at hres
  exact hres

theorem completePointsPolys36_eq : COMPLETE_POINTS_POLYS_36 = .ok cp36Polys :=
  mapM_range_eq_of_checkAllRows36Nat cp36Polys (by decide +kernel)

end CryptoVerification.SpqrV1.Poly.NextChunk
