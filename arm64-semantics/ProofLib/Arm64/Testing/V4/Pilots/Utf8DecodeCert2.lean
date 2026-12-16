/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Arm64.V4
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeCert1

/-!
# ProofLib V4 Cert 2 (`L1 -> L2` Composed Raising) for `utf8DecodeStep`

Auto-generated deterministically by `tools/vdec`.
- `LeakModel`: `.erased` (store-coalesce enabled: false, total rewrites: 112).
- Shallow `OriginMem` hints: 2 origin(s), 28 access(es), flat-fallback=true.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4

@[expose] public def utf8DecodeStep_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w64 2,
        Op.pure (.bin .sub .w64) [0, 2],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 4 [] 1 [6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.store .w32 2 0,
        Op.load .w8 1,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (2147483648#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 5 [16, 15, 14, 13, 5] 2 [16, 14, 13, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 2],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 5 0,
      ],
      term := Term.br 3 [6, 1] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.store .w64 3 0,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (224#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (192#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 10 [13, 12, 11, 10, 9] 6 [13, 12, 11, 10, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 5 0,
        Op.pure (.bin .sub .w64) [1, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 10 4,
      ],
      term := Term.condBr 0 32 [10, 8, 7] 7 [10, 8, 7, 6, 4] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 0,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [17, 16, 15] 8 [17, 16, 15, 14, 13, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [10],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.insertBits .w32 6 5) [0, 1],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [14],
        Op.pure (.const .w32 (254#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (192#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [8],
        Op.store .w32 25 0,
        Op.pure (.cmp .ne .w32) [2, 1],
      ],
      term := Term.condBr 0 3 [27, 23] 9 [27, 26, 25] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 34 [4, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (240#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (224#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 20 [13, 12, 11, 10, 9] 11 [13, 12, 11, 10, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 5 0,
        Op.pure (.bin .sub .w64) [1, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 10 4,
      ],
      term := Term.condBr 0 32 [10, 8, 7] 12 [10, 9, 8, 7, 6, 4] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 0,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [18, 16, 15] 13 [18, 17, 16, 15, 14, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (15#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.const .w32 (12#32)) [],
        Op.pure (.bin .shl .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [13, 0],
        Op.pure (.bin .sub .w64) [0, 16],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 20 3,
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.trunc .w64 .w32) [10],
        Op.pure (.insertBits .w32 6 6) [0, 1],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 23 0,
      ],
      term := Term.condBr 5 32 [25, 23, 22] 14 [25, 23, 22, 21, 8, 10, 1] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 2,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [19, 18, 17] 15 [19, 18, 17, 16, 15, 14, 13, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [8],
        Op.pure (.const .w32 (224#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [13],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 23 0,
        Op.pure (.cmp .ne .w32) [10, 9],
      ],
      term := Term.condBr 0 17 [25, 24, 23, 22, 21, 20] 16 [25, 24, 23, 22, 21, 20] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (160#32)) [],
        Op.pure (.cmp .ult .w32) [1, 0],
      ],
      term := Term.condBr 0 9 [8, 7, 6] 17 [8, 7, 6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (237#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 3 [10, 6] 18 [10, 9, 8, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (160#32)) [],
        Op.pure (.cmp .ult .w32) [1, 0],
      ],
      term := Term.condBr 0 3 [7, 4] 19 [7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (5#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 34 [4, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (248#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (240#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 35 [] 21 [13, 12, 11, 10, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 5 0,
        Op.pure (.bin .sub .w64) [1, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 10 4,
      ],
      term := Term.condBr 0 32 [10, 8, 7] 22 [10, 9, 8, 7, 6, 4] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 0,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [18, 16, 15] 23 [18, 17, 16, 15, 14, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.const .w32 (18#32)) [],
        Op.pure (.bin .shl .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [13, 0],
        Op.pure (.bin .sub .w64) [0, 16],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 20 3,
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.trunc .w64 .w32) [10],
        Op.pure (.insertBits .w32 12 6) [0, 1],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 23 0,
      ],
      term := Term.condBr 5 32 [25, 23, 22] 24 [25, 24, 23, 22, 21, 8, 10, 1] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 2,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [20, 18, 17] 25 [20, 19, 18, 17, 16, 10, 14, 13] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.const .w32 (6#32)) [],
        Op.pure (.bin .shl .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (3#64)) [],
        Op.pure (.bin .add .w64) [15, 0],
        Op.pure (.bin .sub .w64) [0, 18],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.store .w64 22 3,
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.trunc .w64 .w32) [16],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 25 0,
      ],
      term := Term.condBr 5 32 [27, 25, 24] 26 [27, 25, 24, 23, 8, 21, 1] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 2,
        Op.pure (.sext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (65#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .addS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 33 [19, 18, 17] 27 [19, 18, 17, 16, 15, 14, 13, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [8],
        Op.pure (.const .w32 (240#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [13],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 23 0,
        Op.pure (.cmp .ne .w32) [10, 9],
      ],
      term := Term.condBr 0 29 [25, 24, 23, 22, 21, 20] 28 [25, 24, 23, 22, 21, 20] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (144#32)) [],
        Op.pure (.cmp .ult .w32) [1, 0],
      ],
      term := Term.condBr 0 9 [8, 7, 6] 29 [8, 7, 6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (143#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .uge .w32) [3, 2],
        Op.pure (.const .w32 (244#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [9],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.cmp .ne .w32) [6, 5],
        Op.pure .boolAnd [5, 0],
        Op.pure (.bin .sub .w32) [3, 2],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
        Op.pure (.constBool false) [],
        Op.pure (.select .bool) [4, 1, 0],
        Op.pure (.const .w32 (5#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.condBr 2 34 [23, 22, 21, 0] 30 [23, 22, 21, 20, 19, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (244#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
        Op.pure (.cmp .ult .w32) [4, 3],
        Op.pure .boolOr [0, 1],
      ],
      term := Term.condBr 0 3 [12, 8] 31 [12, 11, 10, 7] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
      ],
      term := Term.br 34 [3, 2, 1, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 34 [4, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 34 [4, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.store .w64 3 1,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.store .w32 7 0,
      ],
      term := Term.ret [1] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def utf8DecodeStep_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def utf8DecodeStep_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 18), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 94)]

/-- Legible `OriginMem` hints for `utf8DecodeStep` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
  - origin #2 `arg2` (.mut, len=symbolic, publicBase=true)
Memory accesses (28):
  - b0.s0 load .w64 via v0 -> arg0 (8B)
  - b1.s1 store .w32 via v12 -> arg2 (4B)
  - b1.s2 load .w8 via v13 -> <flat-fallback> [flat]
  - b2.s3 store .w32 via v28 -> arg2 (4B)
  - b3.s2 store .w64 via v34 -> arg0 (8B)
  - b6.s3 store .w32 via v64 -> arg2 (4B)
  - b6.s7 store .w64 via v62 -> arg0 (8B)
  - b7.s0 load .w8 via v80 -> <flat-fallback> [flat]
  - b8.s21 store .w32 via v97 -> arg2 (4B)
  - b11.s3 store .w32 via v153 -> arg2 (4B)
  - b11.s7 store .w64 via v151 -> arg0 (8B)
  - b12.s0 load .w8 via v170 -> <flat-fallback> [flat]
  - b13.s15 store .w64 via v186 -> arg0 (8B)
  - b13.s21 store .w32 via v188 -> arg2 (4B)
  - b14.s0 load .w8 via v219 -> <flat-fallback> [flat]
  - b15.s17 store .w32 via v238 -> arg2 (4B)
  - b21.s3 store .w32 via v336 -> arg2 (4B)
  - b21.s7 store .w64 via v334 -> arg0 (8B)
  - b22.s0 load .w8 via v353 -> <flat-fallback> [flat]
  - b23.s15 store .w64 via v369 -> arg0 (8B)
  - b23.s21 store .w32 via v371 -> arg2 (4B)
  - b24.s0 load .w8 via v403 -> <flat-fallback> [flat]
  - b25.s15 store .w64 via v421 -> arg0 (8B)
  - b25.s21 store .w32 via v423 -> arg2 (4B)
  - b26.s0 load .w8 via v456 -> <flat-fallback> [flat]
  - b27.s17 store .w32 via v475 -> arg2 (4B)
  - b34.s0 store .w64 via v585 -> arg0 (8B)
  - b34.s6 store .w32 via v586 -> arg2 (4B)
-/
@[expose] public def utf8DecodeStep_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
  (2, "arg2", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `utf8DecodeStep_l2`. -/
public theorem utf8DecodeStep_l2_wf :
    utf8DecodeStep_l2.wf arm64RawTable utf8DecodeStep_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def utf8DecodeStep_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers utf8DecodeStep_l2 utf8DecodeStep_l1

end ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode
