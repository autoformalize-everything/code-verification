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
# `COMPLETE_POINTS_POLYS_30` Row Evaluation

**Checked by Lean.**

Kernel-checked evaluation of the 30 precomputed degree-29 Lagrange basis polynomials in
`COMPLETE_POINTS_POLYS_30`.
-/

public section


namespace CryptoVerification.SpqrV1.Poly.NextChunk

open CryptoVerification.LibsignalSpqrV1

@[expose] def cp30Row0 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0001#16⟩, ⟨0x21a5#16⟩, ⟨0x6f52#16⟩, ⟨0xeab8#16⟩, ⟨0x623c#16⟩, ⟨0x412b#16⟩, ⟨0xc44c#16⟩, ⟨0x1a42#16⟩, ⟨0xeb38#16⟩,
    ⟨0x16f6#16⟩, ⟨0xafb7#16⟩, ⟨0x2574#16⟩, ⟨0xcc05#16⟩, ⟨0x47a1#16⟩, ⟨0xf234#16⟩, ⟨0x57ca#16⟩, ⟨0xb39c#16⟩, ⟨0xe6e1#16⟩,
    ⟨0x99cf#16⟩, ⟨0xbbbf#16⟩, ⟨0xfa7d#16⟩, ⟨0x71d9#16⟩, ⟨0xf234#16⟩, ⟨0x0e9d#16⟩, ⟨0x9186#16⟩, ⟨0x1a22#16⟩, ⟨0xf234#16⟩,
    ⟨0x7990#16⟩, ⟨0xf234#16⟩, ⟨0xf234#16⟩ ] }


@[expose] def cp30Row1 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0001#16⟩, ⟨0x21a4#16⟩, ⟨0x4ef6#16⟩, ⟨0xa44e#16⟩, ⟨0xc672#16⟩, ⟨0x8759#16⟩, ⟨0x4315#16⟩, ⟨0x5957#16⟩,
    ⟨0xb26f#16⟩, ⟨0xa499#16⟩, ⟨0x0b2e#16⟩, ⟨0x2e5a#16⟩, ⟨0xe25f#16⟩, ⟨0xa5fe#16⟩, ⟨0x57ca#16⟩, ⟨0x0000#16⟩, ⟨0xb39c#16⟩,
    ⟨0x557d#16⟩, ⟨0xccb2#16⟩, ⟨0x770d#16⟩, ⟨0x8d70#16⟩, ⟨0xfca9#16⟩, ⟨0x0e9d#16⟩, ⟨0x0000#16⟩, ⟨0x9186#16⟩, ⟨0x8ba4#16⟩,
    ⟨0x7990#16⟩, ⟨0x0000#16⟩, ⟨0xf234#16⟩ ] }


@[expose] def cp30Row2 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x418e#16⟩, ⟨0xc06d#16⟩, ⟨0xb55b#16⟩, ⟨0x6b71#16⟩, ⟨0x835b#16⟩, ⟨0x321f#16⟩, ⟨0x13a1#16⟩, ⟨0x413a#16⟩,
    ⟨0xa3d5#16⟩, ⟨0xc492#16⟩, ⟨0xc40d#16⟩, ⟨0xc527#16⟩, ⟨0xf1ec#16⟩, ⟨0x2009#16⟩, ⟨0x64f6#16⟩, ⟨0x58dc#16⟩, ⟨0x0fca#16⟩,
    ⟨0x3ca0#16⟩, ⟨0xc648#16⟩, ⟨0xb488#16⟩, ⟨0x3f62#16⟩, ⟨0x3912#16⟩, ⟨0xe07e#16⟩, ⟨0xd818#16⟩, ⟨0x2dc5#16⟩, ⟨0x9cab#16⟩,
    ⟨0x3aa7#16⟩, ⟨0x2a24#16⟩, ⟨0xe9e5#16⟩ ] }


@[expose] def cp30Row3 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x7ef4#16⟩, ⟨0x9560#16⟩, ⟨0x1a90#16⟩, ⟨0x28e7#16⟩, ⟨0x3319#16⟩, ⟨0xbc2d#16⟩, ⟨0x9729#16⟩, ⟨0x0254#16⟩,
    ⟨0x0c45#16⟩, ⟨0xe26c#16⟩, ⟨0x9a5c#16⟩, ⟨0xb3f5#16⟩, ⟨0x7cff#16⟩, ⟨0x44ff#16⟩, ⟨0x64f6#16⟩, ⟨0x6f68#16⟩, ⟨0xe819#16⟩,
    ⟨0x8588#16⟩, ⟨0x1c91#16⟩, ⟨0x9147#16⟩, ⟨0x36f9#16⟩, ⟨0xd96c#16⟩, ⟨0xe07e#16⟩, ⟨0x9010#16⟩, ⟨0xfe87#16⟩, ⟨0xa60c#16⟩,
    ⟨0x3aa7#16⟩, ⟨0xc3c1#16⟩, ⟨0xe9e5#16⟩ ] }


@[expose] def cp30Row4 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x8691#16⟩, ⟨0xa14a#16⟩, ⟨0x8cc5#16⟩, ⟨0x901c#16⟩, ⟨0x2c80#16⟩, ⟨0xaa01#16⟩, ⟨0xe608#16⟩, ⟨0xf14e#16⟩,
    ⟨0x85ef#16⟩, ⟨0xd2cb#16⟩, ⟨0x95f1#16⟩, ⟨0xa684#16⟩, ⟨0xd92b#16⟩, ⟨0xaad2#16⟩, ⟨0x0000#16⟩, ⟨0x5e31#16⟩, ⟨0x79d2#16⟩,
    ⟨0x3395#16⟩, ⟨0x879d#16⟩, ⟨0x8197#16⟩, ⟨0x36d3#16⟩, ⟨0x3312#16⟩, ⟨0x2670#16⟩, ⟨0xaf88#16⟩, ⟨0x9c98#16⟩, ⟨0xb84c#16⟩,
    ⟨0x8ca2#16⟩, ⟨0x218c#16⟩, ⟨0xaad2#16⟩ ] }


@[expose] def cp30Row5 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x5ded#16⟩, ⟨0x19ea#16⟩, ⟨0xd273#16⟩, ⟨0x0c90#16⟩, ⟨0xa9d2#16⟩, ⟨0xf3b9#16⟩, ⟨0xc078#16⟩, ⟨0x6a46#16⟩,
    ⟨0x73dd#16⟩, ⟨0xd906#16⟩, ⟨0x1953#16⟩, ⟨0x5e23#16⟩, ⟨0x73f9#16⟩, ⟨0xaad2#16⟩, ⟨0x0000#16⟩, ⟨0xbd6d#16⟩, ⟨0x5404#16⟩,
    ⟨0x9584#16⟩, ⟨0x2d4f#16⟩, ⟨0x2978#16⟩, ⟨0xba71#16⟩, ⟨0x1562#16⟩, ⟨0x2670#16⟩, ⟨0x8ca0#16⟩, ⟨0xbae8#16⟩, ⟨0x34ee#16⟩,
    ⟨0x8ca2#16⟩, ⟨0x8b5e#16⟩, ⟨0xaad2#16⟩ ] }


@[expose] def cp30Row6 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xbc67#16⟩, ⟨0xe28e#16⟩, ⟨0xce67#16⟩, ⟨0x4b5d#16⟩, ⟨0x6ecb#16⟩, ⟨0x9a03#16⟩, ⟨0xec74#16⟩, ⟨0xe624#16⟩,
    ⟨0xad95#16⟩, ⟨0x6d62#16⟩, ⟨0x8367#16⟩, ⟨0x26b2#16⟩, ⟨0xfd10#16⟩, ⟨0x1b8b#16⟩, ⟨0x333c#16⟩, ⟨0x5c6a#16⟩, ⟨0xf05b#16⟩,
    ⟨0xd6b0#16⟩, ⟨0x5734#16⟩, ⟨0x50fe#16⟩, ⟨0x0b06#16⟩, ⟨0x227f#16⟩, ⟨0xc893#16⟩, ⟨0x82f8#16⟩, ⟨0xe27e#16⟩, ⟨0x306b#16⟩,
    ⟨0xcf95#16⟩, ⟨0x2714#16⟩, ⟨0xb103#16⟩ ] }


@[expose] def cp30Row7 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xe873#16⟩, ⟨0x08ba#16⟩, ⟨0xc27a#16⟩, ⟨0x87f7#16⟩, ⟨0x3e05#16⟩, ⟨0xb42c#16⟩, ⟨0x17db#16⟩, ⟨0x5fce#16⟩,
    ⟨0x7c36#16⟩, ⟨0x394c#16⟩, ⟨0x7fce#16⟩, ⟨0x6502#16⟩, ⟨0x7f2f#16⟩, ⟨0x28b7#16⟩, ⟨0x333c#16⟩, ⟨0x95ce#16⟩, ⟨0xf812#16⟩,
    ⟨0x9496#16⟩, ⟨0x5032#16⟩, ⟨0x2703#16⟩, ⟨0x7296#16⟩, ⟨0xeaec#16⟩, ⟨0xc893#16⟩, ⟨0x096f#16⟩, ⟨0x9ce8#16⟩, ⟨0xfffe#16⟩,
    ⟨0xcf95#16⟩, ⟨0x9617#16⟩, ⟨0xb103#16⟩ ] }


@[expose] def cp30Row8 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xb2a1#16⟩, ⟨0xe31d#16⟩, ⟨0xbfc1#16⟩, ⟨0xa324#16⟩, ⟨0x37cb#16⟩, ⟨0xa722#16⟩, ⟨0xcbda#16⟩, ⟨0x5b4f#16⟩,
    ⟨0x5c30#16⟩, ⟨0x2f48#16⟩, ⟨0xc6d6#16⟩, ⟨0x60a9#16⟩, ⟨0x77f5#16⟩, ⟨0x77cf#16⟩, ⟨0x9b20#16⟩, ⟨0x035f#16⟩, ⟨0x4304#16⟩,
    ⟨0x1239#16⟩, ⟨0x039a#16⟩, ⟨0x7e45#16⟩, ⟨0xd0c9#16⟩, ⟨0xc7c9#16⟩, ⟨0xc922#16⟩, ⟨0x46f7#16⟩, ⟨0xcbde#16⟩, ⟨0xbea9#16⟩,
    ⟨0xc60e#16⟩, ⟨0xe9ca#16⟩, ⟨0xeee3#16⟩ ] }


@[expose] def cp30Row9 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x3d04#16⟩, ⟨0x52ba#16⟩, ⟨0x255b#16⟩, ⟨0xa4ea#16⟩, ⟨0xe7cc#16⟩, ⟨0x8efc#16⟩, ⟨0x99d8#16⟩, ⟨0xe7f5#16⟩,
    ⟨0x9500#16⟩, ⟨0x7dd6#16⟩, ⟨0x9bf8#16⟩, ⟨0xfc9a#16⟩, ⟨0x0236#16⟩, ⟨0xecef#16⟩, ⟨0x9b20#16⟩, ⟨0x0338#16⟩, ⟨0xba46#16⟩,
    ⟨0x67ef#16⟩, ⟨0x0cb6#16⟩, ⟨0xa74e#16⟩, ⟨0xf708#16⟩, ⟨0x0eeb#16⟩, ⟨0xc922#16⟩, ⟨0xf2a7#16⟩, ⟨0xe333#16⟩, ⟨0x78a7#16⟩,
    ⟨0xc60e#16⟩, ⟨0x0729#16⟩, ⟨0xeee3#16⟩ ] }


@[expose] def cp30Row10 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xfa54#16⟩, ⟨0xed4e#16⟩, ⟨0xfdca#16⟩, ⟨0xcd06#16⟩, ⟨0x34c1#16⟩, ⟨0x360c#16⟩, ⟨0x24e3#16⟩, ⟨0xb64e#16⟩,
    ⟨0xbd7c#16⟩, ⟨0x68d7#16⟩, ⟨0x92ff#16⟩, ⟨0x03a0#16⟩, ⟨0x2a5f#16⟩, ⟨0xa5c6#16⟩, ⟨0xa81c#16⟩, ⟨0x1120#16⟩, ⟨0xc4ee#16⟩,
    ⟨0x6da2#16⟩, ⟨0x2112#16⟩, ⟨0x3209#16⟩, ⟨0x6efd#16⟩, ⟨0x94b3#16⟩, ⟨0x27c1#16⟩, ⟨0x9a6d#16⟩, ⟨0x180a#16⟩, ⟨0x86af#16⟩,
    ⟨0x8539#16⟩, ⟨0xd6fc#16⟩, ⟨0xf532#16⟩ ] }


@[expose] def cp30Row11 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x7ebd#16⟩, ⟨0x09cd#16⟩, ⟨0x6020#16⟩, ⟨0x0345#16⟩, ⟨0x2e6f#16⟩, ⟨0xac47#16⟩, ⟨0xab3e#16⟩, ⟨0x7700#16⟩,
    ⟨0xc5c1#16⟩, ⟨0xf464#16⟩, ⟨0xbfda#16⟩, ⟨0x07eb#16⟩, ⟨0x7771#16⟩, ⟨0x0dda#16⟩, ⟨0xa81c#16⟩, ⟨0xd4c7#16⟩, ⟨0xc4c1#16⟩,
    ⟨0xfc54#16⟩, ⟨0x83ea#16⟩, ⟨0xcc48#16⟩, ⟨0xbc0e#16⟩, ⟨0xb372#16⟩, ⟨0x27c1#16⟩, ⟨0xa23f#16⟩, ⟨0x6801#16⟩, ⟨0x0396#16⟩,
    ⟨0x8539#16⟩, ⟨0x23ce#16⟩, ⟨0xf532#16⟩ ] }


@[expose] def cp30Row12 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xe54c#16⟩, ⟨0x8d3f#16⟩, ⟨0xcec4#16⟩, ⟨0x417f#16⟩, ⟨0x0106#16⟩, ⟨0xd677#16⟩, ⟨0x222f#16⟩, ⟨0x026b#16⟩,
    ⟨0x9333#16⟩, ⟨0x0ec8#16⟩, ⟨0xfade#16⟩, ⟨0x8857#16⟩, ⟨0xc1cd#16⟩, ⟨0xb2da#16⟩, ⟨0xccea#16⟩, ⟨0x3785#16⟩, ⟨0x8b7a#16⟩,
    ⟨0xb5e8#16⟩, ⟨0xb2be#16⟩, ⟨0xbdce#16⟩, ⟨0x2333#16⟩, ⟨0x7f6d#16⟩, ⟨0xe1cf#16⟩, ⟨0x1e22#16⟩, ⟨0x3d89#16⟩, ⟨0xf31e#16⟩,
    ⟨0x333c#16⟩, ⟨0xae08#16⟩, ⟨0xb605#16⟩ ] }


@[expose] def cp30Row13 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x2fe3#16⟩, ⟨0x6453#16⟩, ⟨0xba92#16⟩, ⟨0x9bd9#16⟩, ⟨0x5af7#16⟩, ⟨0x14ca#16⟩, ⟨0x0f0a#16⟩, ⟨0xa960#16⟩,
    ⟨0xdc7a#16⟩, ⟨0x4a04#16⟩, ⟨0x0508#16⟩, ⟨0x2fa7#16⟩, ⟨0xbb22#16⟩, ⟨0x7e30#16⟩, ⟨0xccea#16⟩, ⟨0x4072#16⟩, ⟨0x4388#16⟩,
    ⟨0x59d6#16⟩, ⟨0x604d#16⟩, ⟨0x1852#16⟩, ⟨0x74f9#16⟩, ⟨0x9ea2#16⟩, ⟨0xe1cf#16⟩, ⟨0xfb84#16⟩, ⟨0xb8b0#16⟩, ⟨0xc022#16⟩,
    ⟨0x333c#16⟩, ⟨0x180d#16⟩, ⟨0xb605#16⟩ ] }


@[expose] def cp30Row14 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xea0d#16⟩, ⟨0x4874#16⟩, ⟨0xd793#16⟩, ⟨0x4263#16⟩, ⟨0xbec9#16⟩, ⟨0x1dfb#16⟩, ⟨0xce89#16⟩, ⟨0x5794#16⟩,
    ⟨0x0233#16⟩, ⟨0xaed5#16⟩, ⟨0x5918#16⟩, ⟨0x7f33#16⟩, ⟨0x0e11#16⟩, ⟨0x03b7#16⟩, ⟨0xffd6#16⟩, ⟨0x4843#16⟩, ⟨0x1958#16⟩,
    ⟨0xd71e#16⟩, ⟨0x3d68#16⟩, ⟨0x4eb9#16⟩, ⟨0xee69#16⟩, ⟨0xf65c#16⟩, ⟨0x0f2c#16⟩, ⟨0x8f43#16⟩, ⟨0xa75c#16⟩, ⟨0x2da0#16⟩,
    ⟨0x700b#16⟩, ⟨0x4fb6#16⟩, ⟨0xadd4#16⟩ ] }


@[expose] def cp30Row15 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x58c4#16⟩, ⟨0x0994#16⟩, ⟨0xfd9b#16⟩, ⟨0x1959#16⟩, ⟨0xcd16#16⟩, ⟨0xd663#16⟩, ⟨0x3e73#16⟩, ⟨0xb8ff#16⟩,
    ⟨0xd06f#16⟩, ⟨0x5607#16⟩, ⟨0xd6c5#16⟩, ⟨0x6f21#16⟩, ⟨0x5c13#16⟩, ⟨0xfc61#16⟩, ⟨0xffd6#16⟩, ⟨0x751b#16⟩, ⟨0xbff6#16⟩,
    ⟨0x4ead#16⟩, ⟨0x424f#16⟩, ⟨0xbbc2#16⟩, ⟨0x4c91#16⟩, ⟨0xf970#16⟩, ⟨0x0f2c#16⟩, ⟨0x97d6#16⟩, ⟨0x7a83#16⟩, ⟨0x5dab#16⟩,
    ⟨0x700b#16⟩, ⟨0xe262#16⟩, ⟨0xadd4#16⟩ ] }


@[expose] def cp30Row16 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x07c6#16⟩, ⟨0x11ee#16⟩, ⟨0x21b0#16⟩, ⟨0xc72a#16⟩, ⟨0x7878#16⟩, ⟨0x8a40#16⟩, ⟨0xb70e#16⟩, ⟨0x01e0#16⟩,
    ⟨0xa003#16⟩, ⟨0x6249#16⟩, ⟨0x26db#16⟩, ⟨0x911c#16⟩, ⟨0xcb6b#16⟩, ⟨0x7e6e#16⟩, ⟨0xa81c#16⟩, ⟨0xd13f#16⟩, ⟨0x0b7f#16⟩,
    ⟨0xa5e1#16⟩, ⟨0x18f0#16⟩, ⟨0xcbc1#16⟩, ⟨0x4793#16⟩, ⟨0x44f0#16⟩, ⟨0x01b1#16⟩, ⟨0x9b9f#16⟩, ⟨0x88c1#16⟩, ⟨0xc650#16⟩,
    ⟨0x099b#16⟩, ⟨0xf1c7#16⟩, ⟨0x5fe0#16⟩ ] }


@[expose] def cp30Row17 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x87b8#16⟩, ⟨0xa86b#16⟩, ⟨0x08a3#16⟩, ⟨0x692d#16⟩, ⟨0xb5c3#16⟩, ⟨0xae7d#16⟩, ⟨0x1ea3#16⟩, ⟨0x1bc6#16⟩,
    ⟨0x3b15#16⟩, ⟨0x5d2b#16⟩, ⟨0x875c#16⟩, ⟨0x2222#16⟩, ⟨0x3c97#16⟩, ⟨0xd672#16⟩, ⟨0xa81c#16⟩, ⟨0xdcf0#16⟩, ⟨0x8b17#16⟩,
    ⟨0x379b#16⟩, ⟨0x10da#16⟩, ⟨0x6734#16⟩, ⟨0x19c2#16⟩, ⟨0x4541#16⟩, ⟨0x01b1#16⟩, ⟨0x72b2#16⟩, ⟨0xdeba#16⟩, ⟨0xcfcb#16⟩,
    ⟨0x099b#16⟩, ⟨0xae27#16⟩, ⟨0x5fe0#16⟩ ] }


@[expose] def cp30Row18 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xed5a#16⟩, ⟨0x5fbd#16⟩, ⟨0x7363#16⟩, ⟨0x065b#16⟩, ⟨0x4f7e#16⟩, ⟨0x617d#16⟩, ⟨0x1d09#16⟩, ⟨0x0388#16⟩,
    ⟨0x7d52#16⟩, ⟨0xe977#16⟩, ⟨0x6853#16⟩, ⟨0x3fb5#16⟩, ⟨0x690b#16⟩, ⟨0x4029#16⟩, ⟨0x9b20#16⟩, ⟨0x7fdb#16⟩, ⟨0x6455#16⟩,
    ⟨0x8816#16⟩, ⟨0x92e8#16⟩, ⟨0xfef1#16⟩, ⟨0x3600#16⟩, ⟨0x9fdc#16⟩, ⟨0xef52#16⟩, ⟨0x09ac#16⟩, ⟨0xcc48#16⟩, ⟨0x3b85#16⟩,
    ⟨0x4aac#16⟩, ⟨0xcf6f#16⟩, ⟨0x4431#16⟩ ] }


@[expose] def cp30Row19 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xc65e#16⟩, ⟨0x11de#16⟩, ⟨0xaa0f#16⟩, ⟨0x8bc7#16⟩, ⟨0x3d3f#16⟩, ⟨0xd7f3#16⟩, ⟨0x697b#16⟩, ⟨0x4dda#16⟩,
    ⟨0x25ff#16⟩, ⟨0x2b04#16⟩, ⟨0xb9df#16⟩, ⟨0x06e9#16⟩, ⟨0xb61a#16⟩, ⟨0xdb09#16⟩, ⟨0x9b20#16⟩, ⟨0x869c#16⟩, ⟨0xed3a#16⟩,
    ⟨0x1b59#16⟩, ⟨0x3716#16⟩, ⟨0x3321#16⟩, ⟨0x9d63#16⟩, ⟨0x708e#16⟩, ⟨0xef52#16⟩, ⟨0x3f93#16⟩, ⟨0xc2d5#16⟩, ⟨0x7129#16⟩,
    ⟨0x4aac#16⟩, ⟨0x8b5e#16⟩, ⟨0x4431#16⟩ ] }


@[expose] def cp30Row20 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xe12f#16⟩, ⟨0xfdd3#16⟩, ⟨0x6c80#16⟩, ⟨0xb8b7#16⟩, ⟨0xaf51#16⟩, ⟨0xf123#16⟩, ⟨0x2e48#16⟩, ⟨0x667e#16⟩,
    ⟨0x5dd4#16⟩, ⟨0x9814#16⟩, ⟨0x35ba#16⟩, ⟨0x6750#16⟩, ⟨0xf98f#16⟩, ⟨0xc54a#16⟩, ⟨0xffd6#16⟩, ⟨0x0890#16⟩, ⟨0x3af7#16⟩,
    ⟨0x6720#16⟩, ⟨0x274d#16⟩, ⟨0x38b7#16⟩, ⟨0xf776#16⟩, ⟨0x17a0#16⟩, ⟨0x295c#16⟩, ⟨0xc533#16⟩, ⟨0xa325#16⟩, ⟨0xff46#16⟩,
    ⟨0xfca9#16⟩, ⟨0x6b7e#16⟩, ⟨0x0706#16⟩ ] }


@[expose] def cp30Row21 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf99b#16⟩, ⟨0xa474#16⟩, ⟨0x7a1c#16⟩, ⟨0xf18b#16⟩, ⟨0x5e6c#16⟩, ⟨0xdb0b#16⟩, ⟨0xf8c2#16⟩, ⟨0x3bc6#16⟩,
    ⟨0x36bd#16⟩, ⟨0x94dd#16⟩, ⟨0x36c5#16⟩, ⟨0xc83b#16⟩, ⟨0x015f#16⟩, ⟨0x3a9c#16⟩, ⟨0xffd6#16⟩, ⟨0x8ab6#16⟩, ⟨0x9b1a#16⟩,
    ⟨0x7d7e#16⟩, ⟨0xf2b8#16⟩, ⟨0x9d45#16⟩, ⟨0xd92c#16⟩, ⟨0x3efc#16⟩, ⟨0x295c#16⟩, ⟨0x0981#16⟩, ⟨0x588a#16⟩, ⟨0x03ef#16⟩,
    ⟨0xfca9#16⟩, ⟨0x6c78#16⟩, ⟨0x0706#16⟩ ] }


@[expose] def cp30Row22 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x0e15#16⟩, ⟨0x54fe#16⟩, ⟨0x2a9c#16⟩, ⟨0xc4c0#16⟩, ⟨0xad44#16⟩, ⟨0x8021#16⟩, ⟨0x87d0#16⟩, ⟨0x97cc#16⟩,
    ⟨0x84cc#16⟩, ⟨0x812e#16⟩, ⟨0x8cdd#16⟩, ⟨0xefbd#16⟩, ⟨0xc999#16⟩, ⟨0x9869#16⟩, ⟨0xccea#16⟩, ⟨0x9fb1#16⟩, ⟨0x9f4b#16⟩,
    ⟨0x97ac#16⟩, ⟨0x000b#16⟩, ⟨0xd7bf#16⟩, ⟨0xf58b#16⟩, ⟨0x16c7#16⟩, ⟨0xc7bf#16⟩, ⟨0x74d6#16⟩, ⟨0xaead#16⟩, ⟨0xe42b#16⟩,
    ⟨0xbf9e#16⟩, ⟨0x8b5e#16⟩, ⟨0x1cd7#16⟩ ] }


@[expose] def cp30Row23 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xa3ef#16⟩, ⟨0x3d89#16⟩, ⟨0x9551#16⟩, ⟨0x7817#16⟩, ⟨0x0104#16⟩, ⟨0x820a#16⟩, ⟨0x8c85#16⟩, ⟨0x7a13#16⟩,
    ⟨0x0086#16⟩, ⟨0x02c5#16⟩, ⟨0xffa9#16⟩, ⟨0xe52e#16⟩, ⟨0x19a4#16⟩, ⟨0x5483#16⟩, ⟨0xccea#16⟩, ⟨0x7256#16⟩, ⟨0xa090#16⟩,
    ⟨0x1d6a#16⟩, ⟨0x782a#16⟩, ⟨0x64c5#16⟩, ⟨0x2ee3#16⟩, ⟨0xd178#16⟩, ⟨0xc7bf#16⟩, ⟨0x1647#16⟩, ⟨0x0de4#16⟩, ⟨0x5bb5#16⟩,
    ⟨0xbf9e#16⟩, ⟨0x9789#16⟩, ⟨0x1cd7#16⟩ ] }


@[expose] def cp30Row24 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x3119#16⟩, ⟨0x5229#16⟩, ⟨0xacc9#16⟩, ⟨0xedd0#16⟩, ⟨0x0dc0#16⟩, ⟨0x9147#16⟩, ⟨0xc3bb#16⟩, ⟨0x19e7#16⟩,
    ⟨0xf8e8#16⟩, ⟨0x8a8d#16⟩, ⟨0x93db#16⟩, ⟨0x73c7#16⟩, ⟨0xc1a7#16⟩, ⟨0x7bc0#16⟩, ⟨0x64f6#16⟩, ⟨0x9f1f#16⟩, ⟨0xd7e4#16⟩,
    ⟨0xf1b2#16⟩, ⟨0xca82#16⟩, ⟨0xc587#16⟩, ⟨0xf667#16⟩, ⟨0xb3e9#16⟩, ⟨0xc60e#16⟩, ⟨0x20be#16⟩, ⟨0xb2b2#16⟩, ⟨0x732d#16⟩,
    ⟨0xb605#16⟩, ⟨0x09c5#16⟩, ⟨0x4337#16⟩ ] }


@[expose] def cp30Row25 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf746#16⟩, ⟨0x2183#16⟩, ⟨0x22d6#16⟩, ⟨0x134f#16⟩, ⟨0x1874#16⟩, ⟨0x382d#16⟩, ⟨0x6143#16⟩, ⟨0x48d9#16⟩,
    ⟨0x89e2#16⟩, ⟨0xc348#16⟩, ⟨0x4128#16⟩, ⟨0xe7a4#16⟩, ⟨0xe666#16⟩, ⟨0x1f36#16⟩, ⟨0x64f6#16⟩, ⟨0x281a#16⟩, ⟨0x6a8f#16⟩,
    ⟨0x8bff#16⟩, ⟨0xba89#16⟩, ⟨0x0cf5#16⟩, ⟨0x735e#16⟩, ⟨0x75e7#16⟩, ⟨0xc60e#16⟩, ⟨0x1dd6#16⟩, ⟨0x4780#16⟩, ⟨0xc528#16⟩,
    ⟨0xb605#16⟩, ⟨0x4af2#16⟩, ⟨0x4337#16⟩ ] }


@[expose] def cp30Row26 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf900#16⟩, ⟨0x0b69#16⟩, ⟨0x804e#16⟩, ⟨0x584a#16⟩, ⟨0x4b48#16⟩, ⟨0x8593#16⟩, ⟨0x8f66#16⟩, ⟨0x584c#16⟩,
    ⟨0xe214#16⟩, ⟨0x4aa7#16⟩, ⟨0x6803#16⟩, ⟨0x3d0f#16⟩, ⟨0x8820#16⟩, ⟨0x45b3#16⟩, ⟨0x57ca#16⟩, ⟨0x6b44#16⟩, ⟨0xa814#16⟩,
    ⟨0xba81#16⟩, ⟨0x1fe5#16⟩, ⟨0xc214#16⟩, ⟨0x777b#16⟩, ⟨0xf099#16⟩, ⟨0x28ed#16⟩, ⟨0xe8a3#16⟩, ⟨0x1208#16⟩, ⟨0xd861#16⟩,
    ⟨0xf532#16⟩, ⟨0xd04b#16⟩, ⟨0x58e6#16⟩ ] }


@[expose] def cp30Row27 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xbf26#16⟩, ⟨0xe14c#16⟩, ⟨0xf2db#16⟩, ⟨0x5b17#16⟩, ⟨0x1cb4#16⟩, ⟨0xc0f8#16⟩, ⟨0xf041#16⟩, ⟨0x60ff#16⟩,
    ⟨0xea21#16⟩, ⟨0x1d8e#16⟩, ⟨0xcafb#16⟩, ⟨0x2ffb#16⟩, ⟨0x870c#16⟩, ⟨0x1279#16⟩, ⟨0x57ca#16⟩, ⟨0x547a#16⟩, ⟨0x57bb#16⟩,
    ⟨0x5043#16⟩, ⟨0xc23a#16⟩, ⟨0xe5b6#16⟩, ⟨0x0770#16⟩, ⟨0xd874#16⟩, ⟨0x28ed#16⟩, ⟨0x5f55#16⟩, ⟨0xbfdc#16⟩, ⟨0x2d53#16⟩,
    ⟨0xf532#16⟩, ⟨0x88ad#16⟩, ⟨0x58e6#16⟩ ] }


@[expose] def cp30Row28 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0xf42a#16⟩, ⟨0x6b09#16⟩, ⟨0x7e55#16⟩, ⟨0xdf2d#16⟩, ⟨0x4f65#16⟩, ⟨0x1218#16⟩, ⟨0x4f42#16⟩, ⟨0x2466#16⟩,
    ⟨0xf3a0#16⟩, ⟨0x6120#16⟩, ⟨0x0c37#16⟩, ⟨0x75f5#16⟩, ⟨0xdbf1#16⟩, ⟨0x5d17#16⟩, ⟨0x333c#16⟩, ⟨0x6417#16⟩, ⟨0xc00c#16⟩,
    ⟨0xcb6f#16⟩, ⟨0x7839#16⟩, ⟨0xfd0c#16⟩, ⟨0xf272#16⟩, ⟨0x993b#16⟩, ⟨0xeee3#16⟩, ⟨0xc2de#16⟩, ⟨0xe9bb#16⟩, ⟨0x4df4#16⟩,
    ⟨0x4337#16⟩, ⟨0x0706#16⟩, ⟨0x1bd1#16⟩ ] }


@[expose] def cp30Row29 : PolyConst 30 :=
  { coefficients := [
    ⟨0x0000#16⟩, ⟨0x88fb#16⟩, ⟨0x8177#16⟩, ⟨0xdbf1#16⟩, ⟨0x694c#16⟩, ⟨0xefaa#16⟩, ⟨0x44a9#16⟩, ⟨0x929d#16⟩, ⟨0x438f#16⟩,
    ⟨0xa607#16⟩, ⟨0x0dff#16⟩, ⟨0x7c3c#16⟩, ⟨0xdcf8#16⟩, ⟨0xf31c#16⟩, ⟨0x6e2b#16⟩, ⟨0x333c#16⟩, ⟨0x569a#16⟩, ⟨0x15f9#16⟩,
    ⟨0xca4d#16⟩, ⟨0xd5ed#16⟩, ⟨0x6471#16⟩, ⟨0x0740#16⟩, ⟨0x77d8#16⟩, ⟨0xeee3#16⟩, ⟨0x3971#16⟩, ⟨0xb15d#16⟩, ⟨0x0ec3#16⟩,
    ⟨0x4337#16⟩, ⟨0x1cd7#16⟩, ⟨0x1bd1#16⟩ ] }


@[expose] def cp30Polys : List (PolyConst 30) :=
  [cp30Row0, cp30Row1, cp30Row2, cp30Row3, cp30Row4, cp30Row5, cp30Row6, cp30Row7, cp30Row8, cp30Row9, cp30Row10, cp30Row11, cp30Row12, cp30Row13, cp30Row14, cp30Row15, cp30Row16, cp30Row17, cp30Row18, cp30Row19, cp30Row20, cp30Row21, cp30Row22, cp30Row23, cp30Row24, cp30Row25, cp30Row26, cp30Row27, cp30Row28, cp30Row29]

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
  Nat.beq row.length 30 &&
  natListBeq (mulLinNat i (row ++ [0])) scaledMaster

private def checkGroup2Nat (master : List Nat) (k : Nat) (r0 r1 : List Nat) : Bool :=
  let inv := r0.getD 29 0
  Nat.beq (gfMulNat (prodDiffsNat (2 * k) 30) inv) 1 &&
  let sm := master.map (fun a => gfMulNat a inv)
  checkRowLinNat (2 * k) sm r0 &&
  checkRowLinNat (2 * k + 1) sm r1

private def checkAllRows30Nat (rows : List (List Nat)) : Bool :=
  let master := prodRangeNat 30 30
  let rec go (k : Nat) : List (List Nat) → Bool
    | [] => Nat.beq k 15
    | r0 :: r1 :: rest =>
      checkGroup2Nat master k r0 r1 && go (k + 1) rest
    | _ => false
  go 0 rows

private theorem row_ok_of_checkRowLinNat {i inv : Nat} (hi : i < 30) (hinv : inv < 65536)
    (row : PolyConst 30)
    (hinv_gf : GF16.mul (prodDiffsGF i 30) (gfOfNat inv) = GF16.ONE)
    (hchk : checkRowLinNat i
      ((prodRangeNat 30 30).map (fun a => gfMulNat a inv))
      (row.coefficients.map (fun g => g.value.toNat)) = true) :
    PolyConst.lagrangeInterpolatePt 30 (completeOnes 30) i = .ok row := by
  open CryptoVerification.SpqrV1Sync.GF16Field in
  simp only [checkRowLinNat, Bool.and_eq_true] at hchk
  obtain ⟨hlenB, hlinB⟩ := hchk
  have hlenNat := Nat.eq_of_beq_eq_true hlenB
  have hlen : row.coefficients.length = 30 := by simpa using hlenNat
  have hlinNat : mulLinNat i (row.coefficients.map (fun g => g.value.toNat) ++ [0]) =
      (prodRangeNat 30 30).map (fun a => gfMulNat a inv) := eq_of_natListBeq hlinB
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
      (prodRangeGF 30 30).map (fun x => GF16.mul x (gfOfNat inv)) := by
    have h1 := congrArg (List.map gfOfNat) hlinNat
    rw [mulLinNat, mulLinNatAux_sound i (by omega) 0 (by decide) _ hrow_lt] at h1
    simp only [List.map_append, hrow_map, List.map_singleton] at h1
    change mulLin (gfOfNat i) (row.coefficients ++ [GF16.ZERO]) = _ at h1
    rw [h1, ← prodRangeNat_sound 30 30 (by decide), List.map_map, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact gfOfNat_mul (prodRangeNat_lt 30 30 a ha) hinv
  have hden_ne : prodDiffsGF i 30 ≠ GF16.ZERO := by
    intro hz; rw [hz, zero_mul'] at hinv_gf; exact zero_ne_one' hinv_gf
  have hdiv_eq : GF16.constDiv GF16.ONE (prodDiffsGF i 30) = gfOfNat inv := by
    rw [constDiv_eq_div]
    have hc := mul_inv_cancel' (prodDiffsGF i 30) hden_ne
    calc GF16.div GF16.ONE (prodDiffsGF i 30)
      _ = GF16.mul GF16.ONE (GF16.div GF16.ONE (prodDiffsGF i 30)) := (one_mul' _).symm
      _ = GF16.mul (GF16.mul (gfOfNat inv) (prodDiffsGF i 30)) (GF16.div GF16.ONE (prodDiffsGF i 30)) := by
            rw [mul_comm' (gfOfNat inv), hinv_gf]
      _ = GF16.mul (gfOfNat inv) (GF16.mul (prodDiffsGF i 30) (GF16.div GF16.ONE (prodDiffsGF i 30))) :=
            mul_assoc' _ _ _
      _ = GF16.mul (gfOfNat inv) GF16.ONE := by rw [hc]
      _ = gfOfNat inv := mul_one' _
  let p0 : PolyConst 30 := { coefficients := GF16.ONE :: List.replicate 29 GF16.ZERO }
  have hp0_len : p0.coefficients.length = 30 := by simp [p0]
  have hp0_deg : ∀ k, (if 0 ≤ i then 0 else 0 - 1) < k → (hk : k < 30) →
      p0.coefficients[k]'(hp0_len.symm ▸ hk) = GF16.ZERO := by
    intro k hk hkn
    have hkpos : 0 < k := by split at hk <;> omega
    cases k with
    | zero => omega
    | succ k1 =>
      simp only [p0, List.getElem_cons_succ, List.getElem_replicate]
  have hp0_inv : (if 0 ≤ i then p0.coefficients ++ [GF16.ZERO] = prodRangeGF 30 0
      else mulLin (gfOfNat i) (p0.coefficients ++ [GF16.ZERO]) = prodRangeGF 30 0) := by
    simp only [Nat.zero_le, ↓reduceIte, p0, prodRangeGF, List.cons_append]
    rw [← List.replicate_succ', show (29 : Nat) + 1 = 30 from rfl]
  obtain ⟨p', hloop, hp'len, hp'inv⟩ :=
    lagrangeLoop_spec 30 (by decide) (by decide) i hi 30 0 rfl p0 GF16.ONE
      hp0_len hp0_deg hp0_inv rfl
  unfold PolyConst.lagrangeInterpolatePt
  have hi_lt : i < (completeOnes 30).length := by simp [completeOnes]; omega
  rw [List.getElem?_eq_getElem hi_lt]
  simp only [completeOnes, List.getElem_map, List.getElem_range, GF16.new]
  change (do let (p, denominator) ← PolyConst.lagrangeInterpolatePtLoop 30 (completeOnes 30) (gfOfNat i) 0 30 p0 GF16.ONE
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

private theorem checkAllRows30_len :
    ∀ (k : Nat) (xs : List (List Nat)),
      checkAllRows30Nat.go (prodRangeNat 30 30) k xs = true → 2 * k + xs.length = 30
  | k, [], hb => by simp [checkAllRows30Nat.go] at hb; simp only [List.length_nil]; omega
  | _, [_], hf => by simp [checkAllRows30Nat.go] at hf
  | k, _ :: _ :: ts, hf => by
    simp only [checkAllRows30Nat.go, Bool.and_eq_true] at hf
    have ih := checkAllRows30_len (k + 1) ts hf.2
    simp only [List.length_cons] at ih ⊢; omega

private theorem checkAllRows30_go_sound :
    ∀ (k : Nat) (rem : List (PolyConst 30)),
      checkAllRows30Nat.go (prodRangeNat 30 30) k
        (rem.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true →
      (List.range' (2 * k) rem.length).mapM
        (fun i => PolyConst.lagrangeInterpolatePt 30 (completeOnes 30) i) = .ok rem
  | _, [], _ => rfl
  | _, [_], hchk => by simp [checkAllRows30Nat.go] at hchk
  | k, p0 :: p1 :: tail, hchk => by
    simp only [List.map_cons, checkAllRows30Nat.go, Bool.and_eq_true, checkGroup2Nat] at hchk
    obtain ⟨⟨hmulB, h0, h1⟩, htail⟩ := hchk
    have hlen_base : 2 * k + (tail.length + 2) = 30 := by
      have := checkAllRows30_len (k + 1)
        (tail.map (fun p => p.coefficients.map (fun g => g.value.toNat))) htail
      simp only [List.length_map] at this; omega
    have hinv_lt : (p0.coefficients.map (fun g => g.value.toNat)).getD 29 0 < 65536 := by
      rw [List.getD_eq_getElem?_getD]
      cases hopt : (p0.coefficients.map (fun g => g.value.toNat))[29]? with
      | none => decide
      | some v =>
        have hmem := List.mem_of_getElem? hopt
        simp only [List.mem_map] at hmem
        obtain ⟨g, _, rfl⟩ := hmem
        exact g.value.isLt
    have hmul1 : gfMulNat (prodDiffsNat (2 * k) 30)
        ((p0.coefficients.map (fun g => g.value.toNat)).getD 29 0) = 1 :=
      Nat.eq_of_beq_eq_true hmulB
    have hinv_gf0 : GF16.mul (prodDiffsGF (2 * k) 30)
        (gfOfNat ((p0.coefficients.map (fun g => g.value.toNat)).getD 29 0)) = GF16.ONE := by
      have h := congrArg gfOfNat hmul1
      rw [gfOfNat_mul (prodDiffsNat_lt (2 * k) 30) hinv_lt,
          prodDiffsNat_sound (2 * k) (by omega) 30 (by decide)] at h
      exact h
    have hinv_gf1 : GF16.mul (prodDiffsGF (2 * k + 1) 30)
        (gfOfNat ((p0.coefficients.map (fun g => g.value.toNat)).getD 29 0)) = GF16.ONE := by
      have hp : prodDiffsGF (2 * k + 1) 30 = prodDiffsGF (2 * k) 30 := prodDiffsGF_pair k 15
      rw [hp]; exact hinv_gf0
    have hr0 := row_ok_of_checkRowLinNat (by omega : 2 * k < 30) hinv_lt p0 hinv_gf0 h0
    have hr1 := row_ok_of_checkRowLinNat (by omega : 2 * k + 1 < 30) hinv_lt p1 hinv_gf1 h1
    have hrec := checkAllRows30_go_sound (k + 1) tail htail
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, hr0, hr1]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hrec]

private theorem mapM_range_eq_of_checkAllRows30Nat (ps : List (PolyConst 30))
    (h : checkAllRows30Nat (ps.map (fun p => p.coefficients.map (fun g => g.value.toNat))) = true) :
    COMPLETE_POINTS_POLYS_30 = .ok ps := by
  have hmapM : COMPLETE_POINTS_POLYS_30 =
      (List.range 30).mapM (fun i => PolyConst.lagrangeInterpolatePt 30 (completeOnes 30) i) :=
    lagrangePolysForCompletePoints_eq_mapM 30
  rw [hmapM, List.range_eq_range']
  have hlen30 : ps.length = 30 := by
    have := checkAllRows30_len 0 _ h
    simp only [Nat.mul_zero, Nat.zero_add, List.length_map] at this
    exact this
  have hres := checkAllRows30_go_sound 0 ps h
  rw [Nat.mul_zero, hlen30] at hres
  exact hres

theorem completePointsPolys30_eq : COMPLETE_POINTS_POLYS_30 = .ok cp30Polys :=
  mapM_range_eq_of_checkAllRows30Nat cp30Polys (by decide +kernel)

end CryptoVerification.SpqrV1.Poly.NextChunk
