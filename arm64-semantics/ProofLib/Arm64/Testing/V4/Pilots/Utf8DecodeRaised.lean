/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeCert1

/-!
# ProofLib V4 Kernel-Certified Raised L2 IR for `utf8DecodeStep`

Canonical `ProofLib.V4.L2.raiseFn .erased utf8DecodeStep_l1 (L2Hints.canonical .erased)` output
(36 blocks, 243 ops vs. 384 ops in Rust L2), certified equal by `utf8DecodeStep_raised_eq`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode

open ProofLib.V4 ProofLib.V4.L2

@[expose] public def utf8L2Hints : L2Hints := L2Hints.canonical .erased

@[expose] public def utf8DecodeStep_raised : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    -- blk 0
    { params := [.int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w64) 2,
        Op.pure (.cmp (.eq) (.w64)) [0, 2]],
      term := Term.condBr 0 4 [] 1 [4, 3, 2, 1] },
    -- blk 1
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.store (.w32) 2 0,
        Op.load (.w8) 1,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x80000000#32) [],
        Op.pure (.bin (.and) (.w32)) [4, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 5 [13, 12, 11, 10, 4] 2 [13, 11, 10, 4] },
    -- blk 2
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000000#64) [],
        Op.pure (.bin (.or) (.w64)) [0, 2],
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.store (.w32) 5 0],
      term := Term.br 3 [6, 1] },
    -- blk 3
    { params := [.int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) [],
        Op.pure (.bin (.add) (.w64)) [1, 0],
        Op.store (.w64) 3 0,
        Op.pure (.const (.w64) 0x0000000000000000#64) []],
      term := Term.ret [0] },
    -- blk 4
    { params := [],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) []],
      term := Term.ret [0] },
    -- blk 5
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000e0#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x000000c0#32) [],
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 10 [9, 8, 7, 6, 5] 6 [9, 8, 7, 6, 5] },
    -- blk 6
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) [],
        Op.pure (.bin (.add) (.w64)) [2, 0],
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.store (.w32) 5 0,
        Op.pure (.cmp (.eq) (.w64)) [1, 6],
        Op.store (.w64) 8 2],
      term := Term.condBr 0 32 [8, 6, 5] 7 [8, 6, 5, 4, 2] },
    -- blk 7
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 0,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [16, 15, 14] 8 [16, 15, 14, 13, 12, 9] },
    -- blk 8
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x0000003f#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [7],
        Op.pure (.insertBits (.w32) 6 5) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [9],
        Op.pure (.const (.w32) 0x000000fe#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x000000c0#32) [],
        Op.store (.w32) 15 4,
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 3 [17, 13] 9 [17, 16, 15] },
    -- blk 9
    { params := [.int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000004#64) []],
      term := Term.br 34 [3, 2, 1, 0] },
    -- blk 10
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000f0#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x000000e0#32) [],
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 20 [9, 8, 7, 6, 5] 11 [9, 8, 7, 6, 5] },
    -- blk 11
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) [],
        Op.pure (.bin (.add) (.w64)) [2, 0],
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.store (.w32) 5 0,
        Op.pure (.cmp (.eq) (.w64)) [1, 6],
        Op.store (.w64) 8 2],
      term := Term.condBr 0 32 [8, 6, 5] 12 [8, 7, 6, 5, 4, 2] },
    -- blk 12
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 0,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [17, 15, 14] 13 [17, 16, 15, 14, 13, 9] },
    -- blk 13
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [1],
        Op.pure (.const (.w32) 0x0000000f#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x0000000c#32) [],
        Op.pure (.bin (.shl) (.w32)) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [5],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w64) 0x0000000000000002#64) [],
        Op.pure (.bin (.add) (.w64)) [12, 0],
        Op.pure (.cmp (.eq) (.w64)) [0, 15],
        Op.store (.w64) 17 1,
        Op.pure (.insertBits (.w32) 6 6) [7, 4],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.store (.w32) 17 1],
      term := Term.condBr 2 32 [19, 17, 16] 14 [19, 17, 16, 15, 3, 5, 0] },
    -- blk 14
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 2,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [18, 17, 16] 15 [18, 17, 16, 15, 14, 13, 12, 9] },
    -- blk 15
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [7],
        Op.pure (.const (.w32) 0x000000e0#32) [],
        Op.pure (.const (.w32) 0x0000003f#32) [],
        Op.pure (.bin (.and) (.w32)) [3, 0],
        Op.pure (.trunc (.w64) (.w32)) [8],
        Op.pure (.bin (.or) (.w32)) [0, 1],
        Op.store (.w32) 15 0,
        Op.pure (.cmp (.ne) (.w32)) [5, 4]],
      term := Term.condBr 0 17 [17, 16, 15, 14, 13, 12] 16 [17, 16, 15, 14, 13, 12] },
    -- blk 16
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000a0#32) [],
        Op.pure (.cmp (.ult) (.w32)) [1, 0]],
      term := Term.condBr 0 9 [8, 7, 6] 17 [8, 7, 6, 5, 4, 3] },
    -- blk 17
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.pure (.const (.w32) 0x000000ed#32) [],
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 3 [8, 4] 18 [8, 7, 6, 4, 3] },
    -- blk 18
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000a0#32) [],
        Op.pure (.cmp (.ult) (.w32)) [1, 0]],
      term := Term.condBr 0 3 [7, 4] 19 [7, 6, 5] },
    -- blk 19
    { params := [.int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000005#64) []],
      term := Term.br 34 [3, 2, 1, 0] },
    -- blk 20
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000f8#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x000000f0#32) [],
        Op.pure (.cmp (.ne) (.w32)) [1, 0]],
      term := Term.condBr 0 35 [] 21 [9, 8, 7, 6, 5] },
    -- blk 21
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) [],
        Op.pure (.bin (.add) (.w64)) [2, 0],
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.store (.w32) 5 0,
        Op.pure (.cmp (.eq) (.w64)) [1, 6],
        Op.store (.w64) 8 2],
      term := Term.condBr 0 32 [8, 6, 5] 22 [8, 7, 6, 5, 4, 2] },
    -- blk 22
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 0,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [17, 15, 14] 23 [17, 16, 15, 14, 13, 9] },
    -- blk 23
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [1],
        Op.pure (.const (.w32) 0x00000007#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x00000012#32) [],
        Op.pure (.bin (.shl) (.w32)) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [5],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w64) 0x0000000000000002#64) [],
        Op.pure (.bin (.add) (.w64)) [12, 0],
        Op.pure (.cmp (.eq) (.w64)) [0, 15],
        Op.store (.w64) 17 1,
        Op.pure (.insertBits (.w32) 12 6) [7, 4],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.store (.w32) 17 1],
      term := Term.condBr 2 32 [19, 17, 16] 24 [19, 18, 17, 16, 15, 3, 5, 0] },
    -- blk 24
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 2,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [19, 17, 16] 25 [19, 18, 17, 16, 15, 9, 13, 12] },
    -- blk 25
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x0000003f#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.const (.w32) 0x00000006#32) [],
        Op.pure (.bin (.shl) (.w32)) [1, 0],
        Op.pure (.const (.w64) 0x0000000000000003#64) [],
        Op.pure (.bin (.add) (.w64)) [12, 0],
        Op.pure (.cmp (.eq) (.w64)) [0, 15],
        Op.store (.w64) 17 1,
        Op.pure (.trunc (.w64) (.w32)) [10],
        Op.pure (.bin (.or) (.w32)) [4, 0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.store (.w32) 18 1],
      term := Term.condBr 3 32 [20, 18, 17] 26 [20, 18, 17, 16, 4, 14, 0] },
    -- blk 26
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.load (.w8) 2,
        Op.pure (.sext (.w8) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000041#32) [],
        Op.pure (.bin (.add) (.w32)) [2, 0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.pure (.cmp (.slt) (.w32)) [1, 0],
        Op.pure (.ovf (OvfPred.addS) (.w32)) [5, 3],
        Op.pure (.cmp (.ne) (.w32)) [3, 2],
        Op.pure (.boolXor) [2, 1],
        Op.pure (.boolNot) [0],
        Op.pure (.boolAnd) [2, 0]],
      term := Term.condBr 0 33 [18, 17, 16] 27 [18, 17, 16, 15, 14, 13, 12, 9] },
    -- blk 27
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x000000ff#32) [],
        Op.pure (.bin (.and) (.w32)) [1, 0],
        Op.pure (.trunc (.w64) (.w32)) [7],
        Op.pure (.const (.w32) 0x000000f0#32) [],
        Op.pure (.const (.w32) 0x0000003f#32) [],
        Op.pure (.bin (.and) (.w32)) [3, 0],
        Op.pure (.trunc (.w64) (.w32)) [8],
        Op.pure (.bin (.or) (.w32)) [0, 1],
        Op.store (.w32) 15 0,
        Op.pure (.cmp (.ne) (.w32)) [5, 4]],
      term := Term.condBr 0 29 [17, 16, 15, 14, 13, 12] 28 [17, 16, 15, 14, 13, 12] },
    -- blk 28
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x00000090#32) [],
        Op.pure (.cmp (.ult) (.w32)) [1, 0]],
      term := Term.condBr 0 9 [8, 7, 6] 29 [8, 7, 6, 5, 4, 3] },
    -- blk 29
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.const (.w32) 0x0000008f#32) [],
        Op.pure (.const (.w32) 0x000000f4#32) [],
        Op.pure (.trunc (.w64) (.w32)) [5],
        Op.pure (.cmp (.ugt) (.w32)) [3, 2],
        Op.pure (.cmp (.eq) (.w32)) [1, 2],
        Op.pure (.constBool false) [],
        Op.pure (.select (.bool)) [2, 1, 0],
        Op.pure (.const (.w64) 0x0000000000000005#64) []],
      term := Term.condBr 1 34 [14, 13, 12, 0] 30 [14, 13, 12, 11, 10, 0] },
    -- blk 30
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.trunc (.w64) (.w32)) [2],
        Op.pure (.const (.w32) 0x000000f4#32) [],
        Op.pure (.cmp (.ule) (.w32)) [1, 0]],
      term := Term.condBr 0 3 [8, 4] 31 [8, 7, 6, 3] },
    -- blk 31
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [],
      term := Term.br 34 [3, 2, 1, 0] },
    -- blk 32
    { params := [.int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000001#64) []],
      term := Term.br 34 [3, 2, 1, 0] },
    -- blk 33
    { params := [.int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000003#64) []],
      term := Term.br 34 [3, 2, 1, 0] },
    -- blk 34
    { params := [.int (.w64), .int (.w64), .int (.w64), .int (.w64)],
      ops := [
        Op.store (.w64) 3 1,
        Op.pure (.trunc (.w64) (.w32)) [0],
        Op.pure (.zext (.w32) (.w64)) [0],
        Op.pure (.const (.w32) 0x00000000#32) [],
        Op.store (.w32) 5 0],
      term := Term.ret [1] },
    -- blk 35
    { params := [],
      ops := [
        Op.pure (.const (.w64) 0x0000000000000002#64) []],
      term := Term.ret [0] },
  ]
}

public theorem utf8DecodeStep_raised_eq :
    raiseFn .erased utf8DecodeStep_l1 utf8L2Hints = utf8DecodeStep_raised :=
  rfl

public theorem utf8DecodeStep_raised_wf :
    utf8DecodeStep_raised.wf ProofLib.Arm64.V4.arm64RawTable utf8DecodeStep_callConvs.sigOf = true := by
  decide

end ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode
