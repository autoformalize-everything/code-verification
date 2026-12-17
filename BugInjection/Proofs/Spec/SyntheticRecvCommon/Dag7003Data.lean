/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Defs

/-!
# Concrete DAG Node IDs, Operation Tree, and Setup Byte Map for Seed 7003 (`Dag7003Data.lean`)

Stores the node IDs, depth-9 `BinTree` operation table `opTree`, shape reconstruction `shapeOf`,
and the concrete seed-7003 setup/randomness byte map `bytesOf` used by `gClean7003`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs (BinTree btGet)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits (compKyber7003Pk)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (pt1M1Bytes pt1M2Bytes pt3M2Bytes addr1Bytes ek0Bytes ent0Bytes dhsA0Bytes coins2Bytes
   infoPqxdhBytes infoRatchetBytes infoMessageKeysBytes pqMsg1Bytes salt1Bytes salt3Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs (DagOp dagShape)

abbrev dagDepth : Nat := 9
abbrev dagSize : Nat := 323
abbrev coin1BaseId : Nat := 57
abbrev coin3BaseId : Nat := 187
def coin1NodeId (cl : Nat) : Nat := coin1BaseId + (cl - 1)
abbrev emptyId : Nat := 0
abbrev b00Id : Nat := 1
abbrev b01Id : Nat := 2
abbrev b02Id : Nat := 3
abbrev b03Id : Nat := 4
abbrev b05Id : Nat := 5
abbrev u32_0Id : Nat := 6
abbrev u32_1Id : Nat := 7
abbrev ff32Id : Nat := 8
abbrev zero32Id : Nat := 9
abbrev wrLblId : Nat := 10
abbrev wmkLblId : Nat := 11
abbrev pqxdhLblId : Nat := 12
abbrev wmkInfo1Id : Nat := 13
abbrev wmkInfo2Id : Nat := 14
abbrev wmkInfo3Id : Nat := 15
abbrev wrInfo1Id : Nat := 16
abbrev wrInfo2Id : Nat := 17
abbrev pqxdhInfo1Id : Nat := 18
abbrev pqxdhInfo2Id : Nat := 19
abbrev pqxdhInfo3Id : Nat := 20
abbrev ikAId : Nat := 21
abbrev ikBId : Nat := 22
abbrev spkBId : Nat := 23
abbrev pqskBId : Nat := 24
abbrev pk0Id : Nat := 25
abbrev pk1Id : Nat := 26
abbrev pk2Id : Nat := 27
abbrev ik0sId : Nat := 28
abbrev ik1sId : Nat := 29
abbrev pqpkId : Nat := 30
abbrev r22Id : Nat := 31
abbrev r23Id : Nat := 32
abbrev dhsAId : Nat := 33
abbrev ekId : Nat := 34
abbrev pk4Id : Nat := 35
abbrev ctKemId : Nat := 36
abbrev ssKemId : Nat := 37
abbrev dh02Id : Nat := 38
abbrev dh13Id : Nat := 39
abbrev dh23Id : Nat := 40
abbrev c3Id : Nat := 41
abbrev c2Id : Nat := 42
abbrev c1Id : Nat := 43
abbrev ikmId : Nat := 44
abbrev prkPqId : Nat := 45
abbrev rkInitId : Nat := 46
abbrev pqi2CId : Nat := 47
abbrev ckInitId : Nat := 48
abbrev pqi3CId : Nat := 49
abbrev pqrInitId : Nat := 50
abbrev sidId : Nat := 51
abbrev dh24Id : Nat := 52
abbrev prkAId : Nat := 53
abbrev stA0RkId : Nat := 54
abbrev wri2CAId : Nat := 55
abbrev stA0CksId : Nat := 56
abbrev pqKey1Id : Nat := 121
abbrev pqMsg1Id : Nat := 122
abbrev seedA0Id : Nat := 123
abbrev stA1CksId : Nat := 124
abbrev a0PrkId : Nat := 125
abbrev a0CkeyId : Nat := 126
abbrev a0Wmki2Id : Nat := 127
abbrev a0MkeyId : Nat := 128
abbrev a0Wmki3Id : Nat := 129
abbrev a0IvId : Nat := 130
abbrev ct1M1Id : Nat := 131
abbrev wire1M1Id : Nat := 132
abbrev miR1M1Id : Nat := 133
abbrev mi1M1Id : Nat := 134
abbrev fmac1M1Id : Nat := 135
abbrev mac1M1Id : Nat := 136
abbrev out1M1Id : Nat := 137
abbrev zA0PrkId : Nat := 145
abbrev zA0CkeyId : Nat := 146
abbrev zA0Wmki2Id : Nat := 147
abbrev zA0MkeyId : Nat := 148
abbrev zA0Wmki3Id : Nat := 149
abbrev zA0IvId : Nat := 150
abbrev zFmac1M1Id : Nat := 151
abbrev zMac1M1Id : Nat := 152
abbrev dhsBId : Nat := 155
abbrev pk5Id : Nat := 156
abbrev dh45Id : Nat := 157
abbrev prkBId : Nat := 158
abbrev stB1RkId : Nat := 159
abbrev wri2CBId : Nat := 160
abbrev stB1CksId : Nat := 161
abbrev dh44Id : Nat := 162
abbrev prkAAId : Nat := 163
abbrev rkAAId : Nat := 164
abbrev wri2CAAId : Nat := 165
abbrev ckAA0Id : Nat := 166
abbrev seedAA0Id : Nat := 167
abbrev ckAA1Id : Nat := 168
abbrev miRAAId : Nat := 169
abbrev miAAId : Nat := 170
abbrev zAAPrkId : Nat := 171
abbrev zAACkeyId : Nat := 172
abbrev zAAWmki2Id : Nat := 173
abbrev zAAMkeyId : Nat := 174
abbrev zAAWmki3Id : Nat := 175
abbrev zAAIvId : Nat := 176
abbrev zAAFmacId : Nat := 177
abbrev zAAMacId : Nat := 178
abbrev p1AAPrkId : Nat := 179
abbrev p1AACkeyId : Nat := 180
abbrev p1AAWmki2Id : Nat := 181
abbrev p1AAMkeyId : Nat := 182
abbrev p1AAWmki3Id : Nat := 183
abbrev p1AAIvId : Nat := 184
abbrev p1AAFmacId : Nat := 185
abbrev p1AAMacId : Nat := 186

def opTree : BinTree DagOp :=
  (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch
  (.branch (.leaf (.lit ([]))) (.leaf (.kdf 255 13))) (.branch
  (.leaf (.kdf 125 127)) .empty)) (.branch (.branch (.leaf (.rand 32 8))
  (.leaf (.kdf 315 319))) (.branch (.leaf (.rand 48 6)) .empty))) (.branch
  (.branch (.branch (.leaf (.rand 23 32)) (.leaf (.kdf 285 271))) (.branch
  (.leaf (.concat 159 17)) .empty)) (.branch (.branch (.leaf (.rand 32 40))
  .empty) (.branch (.leaf (.rand 48 38)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.concat 10 2)) (.leaf (.kdf 258 271))) (.branch
  (.leaf (.concat 139 143)) .empty)) (.branch (.branch (.leaf (.rand 32 24))
  .empty) (.branch (.leaf (.rand 48 22)) .empty))) (.branch (.branch
  (.branch (.leaf (.kdf 45 47)) (.leaf (.kdf 299 303))) (.branch
  (.leaf (.kdf 171 175)) .empty)) (.branch (.branch (.leaf (.rand 32 56))
  .empty) (.branch (.leaf (.rand 48 54)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.lit (List.replicate 32 0xff#8)))
  (.leaf (.concat 29 263))) (.branch (.leaf (.trunc8 135)) .empty)) (.branch
  (.branch (.leaf (.rand 32 16)) .empty) (.branch (.leaf (.rand 48 14))
  .empty))) (.branch (.branch (.branch (.leaf (.dh 27 31))
  (.leaf (.kdf 294 3))) (.branch (.leaf (.kdf 166 3)) .empty)) (.branch
  (.branch (.leaf (.rand 32 48)) .empty) (.branch (.leaf (.rand 48 46))
  .empty)))) (.branch (.branch (.branch (.branch (.leaf (.rand 16 64))
  (.leaf (.kdf 277 271))) (.branch (.leaf (.trunc8 151)) .empty)) (.branch
  (.branch (.leaf (.rand 32 32)) .empty) (.branch (.leaf (.rand 48 30))
  .empty))) (.branch (.branch (.branch (.leaf (.kdf 53 55))
  (.leaf (.kdf 307 311))) (.branch (.leaf (.kdf 179 183)) .empty)) (.branch
  (.branch (.leaf (.rand 32 64)) .empty) (.branch (.leaf (.rand 48 62))
  .empty)))))) (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x03#8]))) (.leaf (.kdf 255 259))) (.branch
  (.leaf (.trWire 4 35 0 0 131 122 addr1Bytes false)) .empty)) (.branch
  (.branch (.leaf (.rand 32 12)) .empty) (.branch (.leaf (.rand 48 10))
  .empty))) (.branch (.branch (.branch (.leaf (.kemEncap 30 32))
  (.leaf (.kdf 291 16))) (.branch (.leaf (.kdf 163 16)) .empty)) (.branch
  (.branch (.leaf (.rand 32 44)) .empty) (.branch (.leaf (.rand 48 42))
  .empty)))) (.branch (.branch (.branch (.branch (.leaf (.concat 12 4))
  (.leaf (.concat 275 14))) (.branch (.leaf (.kdf 145 147)) .empty))
  (.branch (.branch (.leaf (.rand 32 28)) .empty) (.branch
  (.leaf (.rand 48 26)) .empty))) (.branch (.branch (.branch
  (.leaf (.dh 27 33)) (.leaf (.kdf 307 13))) (.branch (.leaf (.kdf 179 13))
  .empty)) (.branch (.branch (.leaf (.rand 32 60)) .empty) (.branch
  (.leaf (.rand 48 58)) .empty))))) (.branch (.branch (.branch (.branch
  (.branch (.leaf (.lit infoPqxdhBytes))
  (.leaf (.trWire 4 156 0 0 261 252 [] true))) (.branch
  (.leaf (.concat 29 139)) .empty)) (.branch (.branch (.leaf (.rand 32 20))
  .empty) (.branch (.leaf (.rand 48 18)) .empty))) (.branch (.branch
  (.branch (.leaf (.concat 8 43)) (.leaf (.kdf 299 13))) (.branch
  (.leaf (.kdf 171 13)) .empty)) (.branch (.branch (.leaf (.rand 32 52))
  .empty) (.branch (.leaf (.rand 48 50)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.concat 5 25)) (.leaf (.concat 283 14)))
  (.branch (.leaf (.dhPk 155)) .empty)) (.branch (.branch
  (.leaf (.rand 32 36)) .empty) (.branch (.leaf (.rand 48 34)) .empty)))
  (.branch (.branch (.branch (.leaf (.rand 32 4)) (.leaf (.kdf 315 13)))
  (.branch (.leaf (.rand 48 2)) .empty)) (.branch (.branch
  (.leaf (.kdf 56 3)) .empty) (.branch
  (.leaf (.lit ([0x01#8, 0x01#8, 0x01#8, 0x00#8]))) .empty))))))) (.branch
  (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x01#8]))) (.leaf (.kdf 255 257))) (.branch
  (.leaf (.kdf 125 129)) .empty)) (.branch (.branch (.leaf (.rand 32 10))
  (.leaf (.trunc8 321))) (.branch (.leaf (.rand 48 8)) .empty))) (.branch
  (.branch (.branch (.leaf (.dhPk 31)) (.leaf (.dh 156 155))) (.branch
  (.leaf (.dh 35 33)) .empty)) (.branch (.branch (.leaf (.rand 32 42))
  .empty) (.branch (.leaf (.rand 48 40)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.concat 12 2)) (.leaf (.kdf 9 253))) (.branch
  (.leaf (.kdf 145 13)) .empty)) (.branch (.branch (.leaf (.rand 32 26))
  .empty) (.branch (.leaf (.rand 48 24)) .empty))) (.branch (.branch
  (.branch (.leaf (.kdf 45 49)) (.leaf (.trunc8 305))) (.branch
  (.leaf (.trunc8 177)) .empty)) (.branch (.branch (.leaf (.rand 32 58))
  .empty) (.branch (.leaf (.rand 48 56)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.lit infoRatchetBytes))
  (.leaf (.trunc8 265))) (.branch (.leaf (.symEncPt 126 130 31 pt1M2Bytes))
  .empty)) (.branch (.branch (.leaf (.rand 32 18)) .empty) (.branch
  (.leaf (.rand 48 16)) .empty))) (.branch (.branch (.branch
  (.leaf (.concat 39 41)) (.leaf (.concat 28 297))) (.branch
  (.leaf (.concat 29 169)) .empty)) (.branch (.branch (.leaf (.rand 32 50))
  .empty) (.branch (.leaf (.rand 48 48)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.dhPk 22)) (.leaf (.kdf 121 253))) (.branch
  (.leaf (.trunc8 153)) .empty)) (.branch (.branch (.leaf (.rand 32 34))
  .empty) (.branch (.leaf (.rand 48 32)) .empty))) (.branch (.branch
  (.branch (.leaf (.rand 32 2)) (.leaf (.trunc8 313))) (.branch
  (.leaf (.trunc8 185)) .empty)) (.branch (.branch
  (.leaf (.lit pqMsg1Bytes)) .empty) (.branch (.leaf (.rand 48 64))
  .empty)))))) (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x00#8, 0x00#8, 0x00#8, 0x00#8])))
  (.leaf (.trWire 4 156 0 0 261 252 [] false))) (.branch
  (.leaf (.concat 28 133)) .empty)) (.branch (.branch (.leaf (.rand 32 14))
  .empty) (.branch (.leaf (.rand 48 12)) .empty))) (.branch (.branch
  (.branch (.leaf (.dh 25 23)) (.leaf (.kdf 291 293))) (.branch
  (.leaf (.kdf 163 165)) .empty)) (.branch (.branch (.leaf (.rand 32 46))
  .empty) (.branch (.leaf (.rand 48 44)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.rand 5 32)) (.leaf (.concat 277 15))) (.branch
  (.leaf (.kdf 145 149)) .empty)) (.branch (.branch (.leaf (.rand 32 30))
  .empty) (.branch (.leaf (.rand 48 28)) .empty))) (.branch (.branch
  (.branch (.leaf (.kdf 53 16)) (.leaf (.kdf 307 309))) (.branch
  (.leaf (.kdf 179 181)) .empty)) (.branch (.branch (.leaf (.rand 32 62))
  .empty) (.branch (.leaf (.rand 48 60)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.concat 11 3))
  (.leaf (.concat 28 268))) (.branch (.leaf (.kdf 128 141)) .empty))
  (.branch (.branch (.leaf (.rand 32 22)) .empty) (.branch
  (.leaf (.rand 48 20)) .empty))) (.branch (.branch (.branch
  (.leaf (.kdf 45 18)) (.leaf (.kdf 299 301))) (.branch
  (.leaf (.kdf 171 173)) .empty)) (.branch (.branch (.leaf (.rand 32 54))
  .empty) (.branch (.leaf (.rand 48 52)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.lit compKyber7003Pk)) (.leaf (.concat 285 15)))
  (.branch (.leaf (.kdf 54 157)) .empty)) (.branch (.branch
  (.leaf (.rand 32 38)) .empty) (.branch (.leaf (.rand 48 36)) .empty)))
  (.branch (.branch (.branch (.leaf (.rand 32 6)) (.leaf (.kdf 315 317)))
  (.branch (.leaf (.rand 48 4)) .empty)) (.branch (.branch
  (.leaf (.kdf 125 13)) .empty) (.branch (.leaf (.kdf 161 3)) .empty))))))))
  (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x00#8]))) (.leaf (.concat 256 14))) (.branch
  (.leaf (.concat 128 15)) .empty)) (.branch (.branch (.leaf (.rand 32 9))
  (.leaf (.kdf 318 298))) (.branch (.leaf (.rand 48 7)) .empty))) (.branch
  (.branch (.branch (.leaf (.rand 24 32)) (.leaf (.trunc8 288))) (.branch
  (.leaf (.kdf 158 160)) .empty)) (.branch (.branch (.leaf (.rand 32 41))
  .empty) (.branch (.leaf (.rand 48 39)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.concat 10 3)) (.leaf (.trunc8 272))) (.branch
  (.leaf (.kdf 9 123)) .empty)) (.branch (.branch (.leaf (.rand 32 25))
  .empty) (.branch (.leaf (.rand 48 23)) .empty))) (.branch (.branch
  (.branch (.leaf (.concat 48 20)) (.leaf (.kdf 302 298))) (.branch
  (.leaf (.kdf 174 170)) .empty)) (.branch (.branch (.leaf (.rand 32 57))
  .empty) (.branch (.leaf (.rand 48 55)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.lit (List.replicate 32 0#8)))
  (.leaf (.kdf 258 264))) (.branch (.leaf (.concat 132 136)) .empty))
  (.branch (.branch (.leaf (.rand 32 17)) .empty) (.branch
  (.leaf (.rand 48 15)) .empty))) (.branch (.branch (.branch
  (.leaf (.concat 40 37)) (.leaf (.concat 29 268))) (.branch
  (.leaf (.concat 28 132)) .empty)) (.branch (.branch (.leaf (.rand 32 49))
  .empty) (.branch (.leaf (.rand 48 47)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.dhPk 21)) (.leaf (.trunc8 280))) (.branch
  (.leaf (.kdf 148 141)) .empty)) (.branch (.branch (.leaf (.rand 32 33))
  .empty) (.branch (.leaf (.rand 48 31)) .empty))) (.branch (.branch
  (.branch (.leaf (.rand 32 1)) (.leaf (.kdf 310 298))) (.branch
  (.leaf (.kdf 182 170)) .empty)) (.branch (.branch
  (.leaf (.lit salt1Bytes)) .empty) (.branch (.leaf (.rand 48 63))
  .empty)))))) (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x05#8]))) (.leaf (.symEncPt 256 260 47 pt3M2Bytes)))
  (.branch (.leaf (.concat 29 132)) .empty)) (.branch (.branch
  (.leaf (.rand 32 13)) .empty) (.branch (.leaf (.rand 48 11)) .empty)))
  (.branch (.branch (.branch (.leaf (.kemSS 30 32))
  (.leaf (.concat 292 17))) (.branch (.leaf (.concat 164 17)) .empty))
  (.branch (.branch (.leaf (.rand 32 45)) .empty) (.branch
  (.leaf (.rand 48 43)) .empty)))) (.branch (.branch (.branch (.branch
  (.leaf (.rand 0 32)) (.leaf (.kdf 274 276))) (.branch
  (.leaf (.concat 148 15)) .empty)) (.branch (.branch (.leaf (.rand 32 29))
  .empty) (.branch (.leaf (.rand 48 27)) .empty))) (.branch (.branch
  (.branch (.leaf (.kdf 46 52)) (.leaf (.concat 308 14))) (.branch
  (.leaf (.concat 180 14)) .empty)) (.branch (.branch (.leaf (.rand 32 61))
  .empty) (.branch (.leaf (.rand 48 59)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.concat 11 2))
  (.leaf (.concat 268 266))) (.branch (.leaf (.concat 28 140)) .empty))
  (.branch (.branch (.leaf (.rand 32 21)) .empty) (.branch
  (.leaf (.rand 48 19)) .empty))) (.branch (.branch (.branch
  (.leaf (.kdf 9 44)) (.leaf (.concat 300 14))) (.branch
  (.leaf (.concat 172 14)) .empty)) (.branch (.branch (.leaf (.rand 32 53))
  .empty) (.branch (.leaf (.rand 48 51)) .empty)))) (.branch (.branch
  (.branch (.branch (.leaf (.concat 5 26)) (.leaf (.kdf 282 284))) (.branch
  (.leaf (.dh 35 155)) .empty)) (.branch (.branch (.leaf (.rand 32 37))
  .empty) (.branch (.leaf (.rand 48 35)) .empty))) (.branch (.branch
  (.branch (.leaf (.rand 32 5)) (.leaf (.concat 316 14))) (.branch
  (.leaf (.rand 48 3)) .empty)) (.branch (.branch (.leaf (.kdf 121 123))
  .empty) (.branch (.leaf (.kdf 161 2)) .empty))))))) (.branch (.branch
  (.branch (.branch (.branch (.branch (.branch (.leaf (.lit ([0x02#8])))
  (.leaf (.concat 258 15))) (.branch
  (.leaf (.symEncPt 126 130 31 pt1M1Bytes)) .empty)) (.branch (.branch
  (.leaf (.rand 32 11)) .empty) (.branch (.leaf (.rand 48 9)) .empty)))
  (.branch (.branch (.branch (.leaf (.dhPk 33)) (.leaf (.kdf 159 290)))
  (.branch (.leaf (.kdf 54 162)) .empty)) (.branch (.branch
  (.leaf (.rand 32 43)) .empty) (.branch (.leaf (.rand 48 41)) .empty))))
  (.branch (.branch (.branch (.branch (.leaf (.concat 12 3))
  (.leaf (.kdf 274 13))) (.branch (.leaf (.concat 146 14)) .empty)) (.branch
  (.branch (.leaf (.rand 32 27)) .empty) (.branch (.leaf (.rand 48 25))
  .empty))) (.branch (.branch (.branch (.leaf (.concat 35 46))
  (.leaf (.kdf 121 295))) (.branch (.leaf (.kdf 121 167)) .empty)) (.branch
  (.branch (.leaf (.rand 32 59)) .empty) (.branch (.leaf (.rand 48 57))
  .empty))))) (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit infoMessageKeysBytes)) (.leaf (.concat 262 266))) (.branch
  (.leaf (.trWire 4 35 0 0 138 122 addr1Bytes false)) .empty)) (.branch
  (.branch (.leaf (.rand 32 19)) .empty) (.branch (.leaf (.rand 48 17))
  .empty))) (.branch (.branch (.branch (.leaf (.concat 38 42))
  (.leaf (.kdf 9 295))) (.branch (.leaf (.kdf 9 167)) .empty)) (.branch
  (.branch (.leaf (.rand 32 51)) .empty) (.branch (.leaf (.rand 48 49))
  .empty)))) (.branch (.branch (.branch (.branch (.leaf (.dhPk 23))
  (.leaf (.kdf 282 13))) (.branch (.leaf (.rand 38 32)) .empty)) (.branch
  (.branch (.leaf (.rand 32 35)) .empty) (.branch (.leaf (.rand 48 33))
  .empty))) (.branch (.branch (.branch (.leaf (.rand 32 3))
  (.leaf (.kdf 251 295))) (.branch (.leaf (.rand 48 1)) .empty)) (.branch
  (.branch (.leaf (.kdf 56 2)) .empty) (.branch (.leaf (.lit salt3Bytes))
  .empty)))))) (.branch (.branch (.branch (.branch (.branch (.branch
  (.leaf (.lit ([0x01#8, 0x00#8, 0x00#8, 0x00#8])))
  (.leaf (.concat 28 262))) (.branch (.leaf (.kdf 128 134)) .empty))
  (.branch (.branch (.leaf (.rand 32 15)) .empty) (.branch
  (.leaf (.rand 48 13)) .empty))) (.branch (.branch (.branch
  (.leaf (.dh 26 31)) (.leaf (.kdf 294 2))) (.branch (.leaf (.kdf 166 2))
  .empty)) (.branch (.branch (.leaf (.rand 32 47)) .empty) (.branch
  (.leaf (.rand 48 45)) .empty)))) (.branch (.branch (.branch (.branch
  (.leaf (.rand 10 32)) (.leaf (.kdf 274 278))) (.branch
  (.leaf (.kdf 148 134)) .empty)) (.branch (.branch (.leaf (.rand 32 31))
  .empty) (.branch (.leaf (.rand 48 29)) .empty))) (.branch (.branch
  (.branch (.leaf (.concat 54 17)) (.leaf (.concat 310 15))) (.branch
  (.leaf (.concat 182 15)) .empty)) (.branch (.branch (.leaf (.rand 32 63))
  .empty) (.branch (.leaf (.rand 48 61)) .empty))))) (.branch (.branch
  (.branch (.branch (.branch (.leaf (.concat 11 4))
  (.leaf (.concat 29 270))) (.branch (.leaf (.trunc8 142)) .empty)) (.branch
  (.branch (.leaf (.rand 32 23)) .empty) (.branch (.leaf (.rand 48 21))
  .empty))) (.branch (.branch (.branch (.leaf (.concat 46 19))
  (.leaf (.concat 302 15))) (.branch (.leaf (.concat 174 15)) .empty))
  (.branch (.branch (.leaf (.rand 32 55)) .empty) (.branch
  (.leaf (.rand 48 53)) .empty)))) (.branch (.branch (.branch (.branch
  (.leaf (.rand 22 32)) (.leaf (.kdf 282 286))) (.branch
  (.leaf (.kdf 158 16)) .empty)) (.branch (.branch (.leaf (.rand 32 39))
  .empty) (.branch (.leaf (.rand 48 37)) .empty))) (.branch (.branch
  (.branch (.leaf (.rand 32 7)) (.leaf (.concat 318 15))) (.branch
  (.leaf (.rand 48 5)) .empty)) (.branch (.branch (.leaf (.concat 126 14))
  .empty) (.branch (.leaf (.kdf 251 253)) .empty)))))))))

def opOf (id : Nat) : DagOp :=
  (btGet dagDepth opTree id).getD (.lit [])

def bytesOf : Nat → HwBytes
  | 21 => leBytes 32 0x7286310c6b658471e11ebd4485207c4c5275282cb596c5a906ca4573898e4460
  | 22 => leBytes 32 0x6a16a7f00349c4fd8edf07ba9b66f84449c3bff2b555b1ce8bb69a2ede284848
  | 23 => leBytes 32 0x4519907308a55597a4de98a907fde84e730967c561fe0e9c99bdea26d9472ac8
  | 24 => leBytes 64 0x10
  | 31 => ek0Bytes
  | 32 => ent0Bytes
  | 33 => dhsA0Bytes
  | 155 => coins2Bytes
  | _ => []

def shapeOf (id : Nat) : DY.Bytes :=
  dagShape opOf id

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
