/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav

/-! # Declarative wire-codec schema ADT & Word-RAM compiler (`CodecSchema/Schema`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Schema

open _root_.MainSecurity (BitCodec LawfulBitCodec RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Interface (numRegs regHp)
open Phase (regC regT regX)
open CodeSizeCompile (SmallF SmallP smallP_append)
open MacroExtDet (QFree)
open MacroWord.Nav (rR rX rC rT rI rONE rZ rN rSB rD navStep navSteps navCode)
open MacroWord.Ser (iteC sEnc)
open MacroWord.OpIface (qfree_lit qfree_navCode qfree_iteC)
open MacroWord.DesComb (desProdP1 desProdP2 desRestoreR desOptArmP desSumArmP)
open Native.Layout (Frame encList Lay TagLay fixBits fixBits_length layEnc tagPay)
open Native.LeafSpec (Frame.size)
open Native.Code (loopC rdBit maxCode rdNatBody rdNat rdFix putBit putD cpBit cpN cpFrame
  cpFrameLen baseFin rdBase wrConst wrNat wrFix blobLen wrBlob putBit_length wrConst_length
  wrNat_length wrFix_length wrBlob_length cpBit_length cpN_length cpFrame_length loopC_length)
open Native.DesI (NDesI ndesUnit ndesBool ndesNat ndesFix ndesBase)
open Native.DesComb (ndesProd ndesOpt ndesOptCode ndesSum ndesSumCode)
open Native.DesList (ndesList ndesListCode nlPre nlB1 nlB2)
open Native.DesTag (TagLay.depth NTagI ntagP ntagCons ntagConsCode ndesTag ndesTagCode)
open Native.Des (LayW TagW ndes ntag)
open Native.DesFOKN (nwP nwCode)
open Native.DesCost (layWB layW_of_le)
open Native.SerI (wrConstSeq wrConstSeq_length qfree_wrConst qfree_wrConstSeq)

local notation "Code" => List (RAMInstr numRegs)

structure BaseCodec (S : Sig) where
  enc : (b : S.Base) → S.den b → List Bool
  dec : (b : S.Base) → List Bool → Option (S.den b × List Bool)
  lawful : ∀ (b : S.Base) (v : S.den b) (rest : List Bool), dec b (enc b v ++ rest) = some (v, rest)

@[expose] def BaseCodec.ofSigCodec (S : Sig) [C : SigCodec S]
    (hlaw : ∀ b : S.Base, @LawfulBitCodec (S.den b) (C.codec b)) : BaseCodec S where
  enc := sEnc; dec b := (C.codec b).decode; lawful b v rest := hlaw b v rest

mutual
inductive WireSchema (S : Sig) : Ty S → Type where
  | unit : WireSchema S .unit
  | bool : WireSchema S .bool
  | nat : WireSchema S .nat
  | fixed (k : Nat) : WireSchema S .nat
  | bytes (b : S.Base) : WireSchema S (.base b)
  | blob (b : S.Base) (fr : Frame) : WireSchema S (.base b)
  | prod {t u : Ty S} : WireSchema S t → WireSchema S u → WireSchema S (.prod t u)
  | opt {t : Ty S} : WireSchema S t → WireSchema S (.opt t)
  | sum {t u : Ty S} : WireSchema S t → WireSchema S u → WireSchema S (.sum t u)
  | list {t : Ty S} : WireSchema S t → WireSchema S (.list t)
  | tagged {t : Ty S} : TagSchema S t → WireSchema S t

inductive TagSchema (S : Sig) : Ty S → Type where
  | one {t : Ty S} : WireSchema S t → TagSchema S t
  | cons {t u : Ty S} : WireSchema S t → TagSchema S u → TagSchema S (.sum t u)
end

section Functional

variable {S : Sig}

local macro "Enc" : term => `((b : S.Base) → S.den b → List Bool)

mutual
@[expose] def WireSchema.toLay : {t : Ty S} → WireSchema S t → Lay t
  | _, .unit => .unit | _, .bool => .bool | _, .nat => .nat | _, .fixed k => .natFix k
  | _, .bytes b => .base b (.listFixed 8) | _, .blob b fr => .base b fr
  | _, .prod A B => .prod A.toLay B.toLay | _, .opt A => .opt A.toLay
  | _, .sum A B => .sum A.toLay B.toLay | _, .list A => .list A.toLay
  | _, .tagged T => .tag T.toLay

@[expose] def TagSchema.toLay : {t : Ty S} → TagSchema S t → TagLay t
  | _, .one A => .one A.toLay | _, .cons A T => .cons A.toLay T.toLay
end

@[expose] def TagSchema.depth : {t : Ty S} → TagSchema S t → Nat
  | _, .one _ => 0 | _, .cons _ T => T.depth + 1

theorem TagSchema.depth_eq_toLay : ∀ {t : Ty S} (T : TagSchema S t), T.depth = TagLay.depth T.toLay
  | _, .one _ => rfl
  | _, .cons _ T => by simp [TagSchema.depth, TagSchema.toLay, TagLay.depth, T.depth_eq_toLay]

@[expose] def TagSchema.idx : {t : Ty S} → TagSchema S t → t.denote → Nat
  | _, .one _, _ => 0 | _, .cons _ _, .inl _ => 0 | _, .cons _ T, .inr b => T.idx b + 1

theorem TagSchema.idx_eq_toLay : ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote), T.idx v = T.toLay.idx v
  | _, .one _, _ | _, .cons _ _, .inl _ => rfl
  | _, .cons _ T, .inr b => by simp [TagSchema.idx, TagSchema.toLay, TagLay.idx, T.idx_eq_toLay b]

theorem TagSchema.idx_le_depth : ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote), T.idx v ≤ T.depth
  | _, .one _, _ => Nat.le_refl 0 | _, .cons _ _, .inl _ => Nat.zero_le _
  | _, .cons _ T, .inr b => Nat.succ_le_succ (T.idx_le_depth b)

mutual
@[expose] def WireSchema.encode (enc : Enc) : {t : Ty S} → WireSchema S t → t.denote → List Bool
  | _, .unit, _ => [] | _, .bool, b => [b] | _, .nat, n => BitCodec.encode n
  | _, .fixed k, n => fixBits k n | _, .bytes b, v => enc b v | _, .blob b _, v => enc b v
  | _, .prod A B, v => A.encode enc v.1 ++ B.encode enc v.2
  | _, .opt _, none => [false] | _, .opt A, some a => true :: A.encode enc a
  | _, .sum A _, .inl a => false :: A.encode enc a | _, .sum _ B, .inr b => true :: B.encode enc b
  | _, .list A, l => encList (A.encode enc) l
  | _, .tagged T, v => BitCodec.encode (T.idx v) ++ T.encodePay enc v

@[expose] def TagSchema.encodePay (enc : Enc) : {t : Ty S} → TagSchema S t → t.denote → List Bool
  | _, .one A, v => A.encode enc v | _, .cons A _, .inl a => A.encode enc a
  | _, .cons _ T, .inr b => T.encodePay enc b
end

mutual
theorem WireSchema.encode_eq_layEnc (enc : Enc) :
    ∀ {t : Ty S} (s : WireSchema S t) (v : t.denote), s.encode enc v = layEnc enc s.toLay v
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .fixed _, _ | _, .bytes _, _ | _, .blob _ _, _
  | _, .opt _, none => by simp [WireSchema.encode, WireSchema.toLay, layEnc]
  | _, .prod A B, v => by simp only [WireSchema.encode, WireSchema.toLay, layEnc,
      A.encode_eq_layEnc enc v.1, B.encode_eq_layEnc enc v.2]
  | _, .opt A, some a => by simp only [WireSchema.encode, WireSchema.toLay, layEnc, A.encode_eq_layEnc enc a]
  | _, .sum A _, .inl a => by simp only [WireSchema.encode, WireSchema.toLay, layEnc, A.encode_eq_layEnc enc a]
  | _, .sum _ B, .inr b => by simp only [WireSchema.encode, WireSchema.toLay, layEnc, B.encode_eq_layEnc enc b]
  | _, .list A, l => by
      simp only [WireSchema.encode, WireSchema.toLay, layEnc, Native.Layout.layEncList_eq]
      induction l with
      | nil => rfl
      | cons a tl ih => simp only [encList, A.encode_eq_layEnc enc a, ih]
  | _, .tagged T, v => by simp only [WireSchema.encode, WireSchema.toLay, layEnc,
      T.idx_eq_toLay v, T.encodePay_eq_tagPay enc v]

theorem TagSchema.encodePay_eq_tagPay (enc : Enc) :
    ∀ {t : Ty S} (T : TagSchema S t) (v : t.denote), T.encodePay enc v = tagPay enc T.toLay v
  | _, .one A, v => by simp only [TagSchema.encodePay, TagSchema.toLay, tagPay, A.encode_eq_layEnc enc v]
  | _, .cons A _, .inl a => by simp only [TagSchema.encodePay, TagSchema.toLay, tagPay, A.encode_eq_layEnc enc a]
  | _, .cons _ T, .inr b => by simp only [TagSchema.encodePay, TagSchema.toLay, tagPay, T.encodePay_eq_tagPay enc b]
end

mutual
@[expose] def WireSchema.Valid (enc : Enc) : {t : Ty S} → WireSchema S t → t.denote → Prop
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .opt _, none => True
  | _, .fixed k, n => n < 2 ^ k
  | _, .bytes b, v => (Frame.listFixed 8).OK (enc b v)
  | _, .blob b fr, v => fr.OK (enc b v)
  | _, .prod A B, v => A.Valid enc v.1 ∧ B.Valid enc v.2
  | _, .opt A, some a => A.Valid enc a
  | _, .sum A _, .inl a => A.Valid enc a | _, .sum _ B, .inr b => B.Valid enc b
  | _, .list A, l => ∀ a ∈ l, A.Valid enc a | _, .tagged T, v => T.Valid enc v

@[expose] def TagSchema.Valid (enc : Enc) : {t : Ty S} → TagSchema S t → t.denote → Prop
  | _, .one A, v => A.Valid enc v | _, .cons A _, .inl a => A.Valid enc a
  | _, .cons _ T, .inr b => T.Valid enc b
end

mutual
@[expose] def WireSchema.WF (w : Nat) : {t : Ty S} → WireSchema S t → Prop
  | _, .unit | _, .bool | _, .nat | _, .bytes _ | _, .blob _ _ => True
  | _, .fixed k => k ≤ w
  | _, .prod A B | _, .sum A B => A.WF w ∧ B.WF w
  | _, .opt A | _, .list A => A.WF w
  | _, .tagged T => T.depth < 2 ^ w ∧ T.WF w

@[expose] def TagSchema.WF (w : Nat) : {t : Ty S} → TagSchema S t → Prop
  | _, .one A => A.WF w | _, .cons A T => A.WF w ∧ T.WF w
end

mutual
theorem WireSchema.wf_iff_layW (w : Nat) : ∀ {t : Ty S} (s : WireSchema S t), s.WF w ↔ LayW w s.toLay
  | _, .unit | _, .bool | _, .nat | _, .fixed _ | _, .bytes _ | _, .blob _ _ => Iff.rfl
  | _, .prod A B | _, .sum A B => and_congr (A.wf_iff_layW w) (B.wf_iff_layW w)
  | _, .opt A | _, .list A => A.wf_iff_layW w
  | _, .tagged T => by simp only [WireSchema.WF, WireSchema.toLay, LayW, T.depth_eq_toLay]
                       exact and_congr Iff.rfl (T.wf_iff_tagW w)

theorem TagSchema.wf_iff_tagW (w : Nat) : ∀ {t : Ty S} (T : TagSchema S t), T.WF w ↔ TagW w T.toLay
  | _, .one A => A.wf_iff_layW w | _, .cons A T => and_congr (A.wf_iff_layW w) (T.wf_iff_tagW w)
end

@[expose] def WireSchema.wordBits {t : Ty S} (s : WireSchema S t) : Nat := layWB s.toLay

theorem WireSchema.wf_of_wordBits_le {w : Nat} {t : Ty S} (s : WireSchema S t)
    (h : s.wordBits ≤ w) : s.WF w := (s.wf_iff_layW w).2 (layW_of_le s.toLay h)

mutual
@[expose] def WireSchema.noList : {t : Ty S} → WireSchema S t → Bool
  | _, .unit | _, .bool | _, .nat | _, .fixed _ | _, .bytes _ | _, .blob _ _ => true
  | _, .prod A B | _, .sum A B => A.noList && B.noList
  | _, .opt A => A.noList | _, .list _ => false | _, .tagged T => T.noList

@[expose] def TagSchema.noList : {t : Ty S} → TagSchema S t → Bool
  | _, .one A => A.noList | _, .cons A T => A.noList && T.noList
end

@[expose] def frameMaxK : Frame → Nat
  | .fixed k | .listFixed k => k | .seq f g => max (frameMaxK f) (frameMaxK g)

mutual
@[expose] def WireSchema.desLen : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 1 | _, .bool | _, .fixed _ => 17 | _, .nat => 49
  | _, .bytes _ => (cpFrameLen (.listFixed 8) + 8) + 1
  | _, .blob _ fr => (cpFrameLen fr + 8) + 1
  | _, .prod A B => 6 + (A.desLen + (1 + (B.desLen + 2)))
  | _, .opt A => 16 + ((5 + (A.desLen + 2)) + 2 + 1)
  | _, .sum A B => 16 + ((7 + (B.desLen + 2)) + 2 + (7 + (A.desLen + 2)))
  | _, .list A => 9 + (16 + ((15 + (A.desLen + (3 + 16)) + 2) + 3))
  | _, .tagged T => 48 + 1 + T.desLen

@[expose] def TagSchema.desLen : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desLen | _, .cons A T => (8 + (T.desLen + 2)) + 2 + (7 + (A.desLen + 2))
end

@[expose] def WireSchema.desCodeLen {t : Ty S} (s : WireSchema S t) : Nat := 8 + s.desLen + 1
@[expose] def WireSchema.desPhaseLen {t : Ty S} (s : WireSchema S t) : Nat := 13 + s.desLen

mutual
@[expose] def WireSchema.desMaxK : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .nat => 0 | _, .bool => 1 | _, .fixed k => k | _, .bytes _ => 8
  | _, .blob _ fr => frameMaxK fr | _, .prod A B => max A.desMaxK B.desMaxK
  | _, .opt A | _, .list A => max 1 A.desMaxK
  | _, .sum A B => max 1 (max A.desMaxK B.desMaxK) | _, .tagged T => T.desMaxK

@[expose] def TagSchema.desMaxK : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desMaxK | _, .cons A T => max A.desMaxK T.desMaxK
end

mutual
@[expose] def WireSchema.desSlope : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool | _, .fixed _ => 0 | _, .nat => 33 | _, .bytes _ | _, .blob _ _ => 65
  | _, .prod A B | _, .sum A B => max A.desSlope B.desSlope
  | _, .opt A | _, .list A => A.desSlope | _, .tagged T => max 33 T.desSlope

@[expose] def TagSchema.desSlope : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desSlope | _, .cons A T => max A.desSlope T.desSlope
end

mutual
@[expose] def WireSchema.desConst : {t : Ty S} → WireSchema S t → Nat
  | _, .unit => 1 | _, .bool => 25 | _, .nat => 33 | _, .fixed k => 16 * k + 9
  | _, .bytes _ => 64 * Frame.size (.listFixed 8) + 83
  | _, .blob _ fr => 64 * Frame.size fr + 83
  | _, .prod A B => A.desConst + B.desConst + 12 | _, .opt A => A.desConst + 35
  | _, .sum A B => max A.desConst B.desConst + 38 | _, .list A => A.desConst + 47
  | _, .tagged T => T.desConst + 33

@[expose] def TagSchema.desConst : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.desConst | _, .cons A T => max A.desConst T.desConst + 15
end

mutual
@[expose] def WireSchema.serStk : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool | _, .nat | _, .fixed _ | _, .bytes _ | _, .blob _ _ => 0
  | _, .prod A B | _, .sum A B => max A.serStk B.serStk
  | _, .opt A => A.serStk | _, .list A => A.serStk + 3 | _, .tagged T => T.serStk

@[expose] def TagSchema.serStk : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.serStk | _, .cons A T => max A.serStk T.serStk
end

mutual
theorem WireSchema.serStk_eq_zero_of_noList : ∀ {t : Ty S} (s : WireSchema S t),
    s.noList = true → s.serStk = 0
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .fixed _, _ | _, .bytes _, _ | _, .blob _ _, _ => rfl
  | _, .prod A B, h | _, .sum A B, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      simp [WireSchema.serStk, A.serStk_eq_zero_of_noList h1, B.serStk_eq_zero_of_noList h2]
  | _, .opt A, h => A.serStk_eq_zero_of_noList h
  | _, .list _, h => Bool.noConfusion h
  | _, .tagged T, h => T.serStk_eq_zero_of_noList h

theorem TagSchema.serStk_eq_zero_of_noList : ∀ {t : Ty S} (T : TagSchema S t),
    T.noList = true → T.serStk = 0
  | _, .one A, h => A.serStk_eq_zero_of_noList h
  | _, .cons A T, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      simp [TagSchema.serStk, A.serStk_eq_zero_of_noList h1, T.serStk_eq_zero_of_noList h2]
end

mutual
@[expose] def WireSchema.serLen : {t : Ty S} → WireSchema S t → List Bool → Nat
  | _, .unit, _ => 0 | _, .bool, π => (navCode π).length + 12
  | _, .nat, π => (navCode π).length + 52 | _, .fixed _, π => (navCode π).length + 18
  | _, .bytes _, π | _, .blob _ _, π => (navCode π).length + 28
  | _, .prod A B, π => A.serLen (π ++ [false]) + B.serLen (π ++ [true])
  | _, .opt A, π => (navCode π).length + ((12 + A.serLen (π ++ [false])) + 2 + 12)
  | _, .sum A B, π =>
      (navCode π).length + (1 + ((12 + B.serLen (π ++ [true])) + 2 + (12 + A.serLen (π ++ [true]))))
  | _, .list A, π => (navCode π).length + (6 + ((A.serLen [] + 26 + 2) + (3 + 12)))
  | _, .tagged T, π => T.serLen 0 π

@[expose] def TagSchema.serLen : {t : Ty S} → TagSchema S t → Nat → List Bool → Nat
  | _, .one A, idx, π => 12 * (BitCodec.encode idx).length + A.serLen π
  | _, .cons A T, idx, π =>
      (navCode π).length + (1 + (T.serLen (idx + 1) (π ++ [true]) + 2 +
        (12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]))))
end

mutual
@[expose] def WireSchema.serMaxK : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool | _, .nat | _, .bytes _ | _, .blob _ _ => 0
  | _, .fixed k => k | _, .prod A B | _, .sum A B => max A.serMaxK B.serMaxK
  | _, .opt A => A.serMaxK | _, .list A => max (A.serStk + 3) A.serMaxK
  | _, .tagged T => T.serMaxK

@[expose] def TagSchema.serMaxK : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => A.serMaxK | _, .cons A T => max A.serMaxK T.serMaxK
end

mutual
@[expose] def WireSchema.serConst : {t : Ty S} → WireSchema S t → List Bool → Nat
  | _, .unit, _ => 0 | _, .bool, π => (navCode π).length + 12
  | _, .nat, π => (navCode π).length + 41 | _, .fixed _, π => (navCode π).length + 9
  | _, .bytes _, π | _, .blob _ _, π => (navCode π).length + 17
  | _, .prod A B, π => A.serConst (π ++ [false]) + B.serConst (π ++ [true])
  | _, .opt A, π => (navCode π).length + 18 + A.serConst (π ++ [false])
  | _, .sum A B, π =>
      (navCode π).length + 19 + max (A.serConst (π ++ [true])) (B.serConst (π ++ [true]))
  | _, .list _, π => (navCode π).length + 26 | _, .tagged T, π => T.serConst π

@[expose] def TagSchema.serConst : {t : Ty S} → TagSchema S t → List Bool → Nat
  | _, .one A, π => A.serConst π
  | _, .cons A T, π =>
      (navCode π).length + 3 + max (A.serConst (π ++ [true])) (T.serConst (π ++ [true]))
end

mutual
@[expose] def WireSchema.serSlope : {t : Ty S} → WireSchema S t → Nat
  | _, .unit | _, .bool => 1 | _, .nat => 32 | _, .fixed _ | _, .bytes _ | _, .blob _ _ => 24
  | _, .prod A B => max A.serSlope B.serSlope | _, .opt A => max 1 A.serSlope
  | _, .sum A B => max 1 (max A.serSlope B.serSlope)
  | _, .list A => max A.serSlope (A.serConst [] + 32) | _, .tagged T => T.serSlope

@[expose] def TagSchema.serSlope : {t : Ty S} → TagSchema S t → Nat
  | _, .one A => max 16 A.serSlope | _, .cons A T => max (max 16 A.serSlope) T.serSlope
end

mutual
@[expose] def WireSchema.serTime (enc : Enc) : {t : Ty S} → WireSchema S t → List Bool → t.denote → Nat
  | _, .unit, _, _ => 0 | _, .bool, π, _ => (navCode π).length + 12
  | _, .nat, π, n => (navCode π).length + 1 + (32 * (BitCodec.encode n).length + 40)
  | _, .fixed k, π, _ => (navCode π).length + 1 + (24 * k + 8)
  | _, .bytes b, π, v | _, .blob b _, π, v => (navCode π).length + 1 + (24 * (enc b v).length + 16)
  | _, .prod A B, π, v => A.serTime enc (π ++ [false]) v.1 + B.serTime enc (π ++ [true]) v.2
  | _, .opt _, π, none => (navCode π).length + 18
  | _, .opt A, π, some a => (navCode π).length + 18 + A.serTime enc (π ++ [false]) a
  | _, .sum A _, π, .inl a => (navCode π).length + 19 + A.serTime enc (π ++ [true]) a
  | _, .sum _ B, π, .inr b => (navCode π).length + 19 + B.serTime enc (π ++ [true]) b
  | _, .list A, π, l => (navCode π).length + 26 + (l.map fun a => A.serTime enc [] a + 32).sum
  | _, .tagged T, π, v => T.serTime enc 0 π v

@[expose] def TagSchema.serTime (enc : Enc) : {t : Ty S} → TagSchema S t → Nat → List Bool → t.denote → Nat
  | _, .one A, idx, π, v => 16 * (BitCodec.encode idx).length + A.serTime enc π v
  | _, .cons A _, idx, π, .inl a =>
      (navCode π).length + 3 + (16 * (BitCodec.encode idx).length + A.serTime enc (π ++ [true]) a)
  | _, .cons _ T, idx, π, .inr b => (navCode π).length + 3 + T.serTime enc (idx + 1) (π ++ [true]) b
end

private theorem encList_sum_le {α : Type} (bits : α → List Bool) (time : α → Nat) (slope c : Nat)
    (h : ∀ a, time a ≤ slope * (bits a).length + c) :
    ∀ l : List α, (l.map fun a => time a + 32).sum ≤ max slope (c + 32) * (encList bits l).length
  | [] => by simp [encList]
  | a :: tl => by
      have := h a; have := encList_sum_le bits time slope c h tl
      have := le_max_left slope (c + 32); have := le_max_right slope (c + 32)
      simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]; nlinarith

mutual
theorem WireSchema.serTime_le (enc : Enc) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (v : t.denote),
      s.serTime enc π v ≤ s.serSlope * (s.encode enc v).length + s.serConst π
  | _, .unit, _, _ | _, .bool, _, _ => by
      simp [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]
  | _, .nat, _, _ | _, .fixed _, _, _ | _, .bytes _, _, _ | _, .blob _ _, _, _ | _, .opt _, _, none => by
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode,
        fixBits_length, List.length_singleton]; omega
  | _, .prod A B, π, v => by
      have := A.serTime_le enc (π ++ [false]) v.1; have := B.serTime_le enc (π ++ [true]) v.2
      have := le_max_left A.serSlope B.serSlope; have := le_max_right A.serSlope B.serSlope
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode,
        List.length_append]; nlinarith
  | _, .opt A, π, some a => by
      have := A.serTime_le enc (π ++ [false]) a; have := le_max_right 1 A.serSlope
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode,
        List.length_cons]; nlinarith
  | _, .sum A B, π, .inl a => by
      have := A.serTime_le enc (π ++ [true]) a
      have := le_trans (le_max_left A.serSlope B.serSlope) (le_max_right 1 _)
      have := le_max_left (A.serConst (π ++ [true])) (B.serConst (π ++ [true]))
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode,
        List.length_cons]; nlinarith
  | _, .sum A B, π, .inr b => by
      have := B.serTime_le enc (π ++ [true]) b
      have := le_trans (le_max_right A.serSlope B.serSlope) (le_max_right 1 _)
      have := le_max_right (A.serConst (π ++ [true])) (B.serConst (π ++ [true]))
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode,
        List.length_cons]; nlinarith
  | _, .list A, π, l => by
      have := encList_sum_le (A.encode enc) (A.serTime enc []) A.serSlope (A.serConst [])
        (fun a => A.serTime_le enc [] a) l
      simp only [WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst, WireSchema.encode]; omega
  | _, .tagged T, π, v => by
      simpa only [Nat.zero_add, WireSchema.serTime, WireSchema.serSlope, WireSchema.serConst,
        WireSchema.encode, List.length_append] using T.serTime_le enc 0 π v

theorem TagSchema.serTime_le (enc : Enc) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (v : t.denote),
      T.serTime enc idx π v ≤
        T.serSlope * ((BitCodec.encode (idx + T.idx v)).length + (T.encodePay enc v).length) + T.serConst π
  | _, .one A, idx, π, v => by
      have := A.serTime_le enc π v; have := le_max_left 16 A.serSlope; have := le_max_right 16 A.serSlope
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, Nat.add_zero]; nlinarith
  | _, .cons A T, idx, π, .inl a => by
      have := A.serTime_le enc (π ++ [true]) a
      have := le_trans (le_max_left 16 A.serSlope) (le_max_left _ T.serSlope)
      have := le_trans (le_max_right 16 A.serSlope) (le_max_left _ T.serSlope)
      have := le_max_left (A.serConst (π ++ [true])) (T.serConst (π ++ [true]))
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, Nat.add_zero]; nlinarith
  | _, .cons A T, idx, π, .inr b => by
      have := T.serTime_le enc (idx + 1) (π ++ [true]) b
      have := le_max_right (max 16 A.serSlope) T.serSlope
      have := le_max_right (A.serConst (π ++ [true])) (T.serConst (π ++ [true]))
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      simp only [TagSchema.serTime, TagSchema.serSlope, TagSchema.serConst, TagSchema.idx,
        TagSchema.encodePay, hidx]; nlinarith
end

mutual
theorem WireSchema.encode_length_le_serTime (enc : Enc) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (v : t.denote),
      (s.encode enc v).length ≤ s.serTime enc π v
  | _, .unit, _, _ => le_rfl
  | _, .bool, _, _ | _, .nat, _, _ | _, .fixed _, _, _ | _, .bytes _, _, _ | _, .blob _ _, _, _
  | _, .opt _, _, none => by
      simp only [WireSchema.encode, WireSchema.serTime, fixBits_length, List.length_singleton]; omega
  | _, .prod A B, π, v => by
      have := A.encode_length_le_serTime enc (π ++ [false]) v.1
      have := B.encode_length_le_serTime enc (π ++ [true]) v.2
      simp only [WireSchema.encode, WireSchema.serTime, List.length_append]; omega
  | _, .opt A, π, some a => by
      have := A.encode_length_le_serTime enc (π ++ [false]) a
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .sum A _, π, .inl a => by
      have := A.encode_length_le_serTime enc (π ++ [true]) a
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .sum _ B, π, .inr b => by
      have := B.encode_length_le_serTime enc (π ++ [true]) b
      simp only [WireSchema.encode, WireSchema.serTime, List.length_cons]; omega
  | _, .list A, π, l => by
      simp only [WireSchema.encode, WireSchema.serTime]
      have hsum : (encList (A.encode enc) l).length ≤ 1 + (l.map fun a => A.serTime enc [] a + 32).sum := by
        induction l with
        | nil => simp [encList]
        | cons a tl ih =>
            have := A.encode_length_le_serTime enc [] a
            simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]; omega
      omega
  | _, .tagged T, π, v => by
      simpa only [Nat.zero_add, WireSchema.encode, WireSchema.serTime, List.length_append] using
        T.encode_length_le_serTime enc 0 π v

theorem TagSchema.encode_length_le_serTime (enc : Enc) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (v : t.denote),
      (BitCodec.encode (idx + T.idx v)).length + (T.encodePay enc v).length ≤ T.serTime enc idx π v
  | _, .one A, idx, π, v => by
      have := A.encode_length_le_serTime enc π v
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, Nat.add_zero]; omega
  | _, .cons A _, idx, π, .inl a => by
      have := A.encode_length_le_serTime enc (π ++ [true]) a
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, Nat.add_zero]; omega
  | _, .cons _ T, idx, π, .inr b => by
      have := T.encode_length_le_serTime enc (idx + 1) (π ++ [true]) b
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      simp only [TagSchema.idx, TagSchema.encodePay, TagSchema.serTime, hidx]; omega
end

@[expose] def compileDesNode (w : Nat) (enc : Enc) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) : NDesI w enc s.toLay :=
  ndes w enc hw s.toLay ((s.wf_iff_layW w).1 hW)

@[expose] def compileTagDesNode (w : Nat) (enc : Enc) (hw : 0 < w)
    {t : Ty S} (T : TagSchema S t) (hW : T.WF w) : NTagI w enc T.toLay :=
  ntag w enc hw T.toLay ((T.wf_iff_tagW w).1 hW)

@[expose] def compileDesCode (w : Nat) (enc : Enc) (hw : 0 < w) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (inp off dstR : Fin numRegs) (o : Nat) : Code :=
  nwCode (compileDesNode w enc hw s hW) inp off dstR o

@[expose] def phaseDesPrologue : Code := [.const regC 1, .const regT 0, .load regT regT, .const rZ 0]

@[expose] def compileDesPhaseCode (w : Nat) (enc : Enc) (hw : 0 < w)
    {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (o : Nat) : Code :=
  phaseDesPrologue ++ compileDesCode w enc hw s hW regC rZ regX (o + 4)

@[expose] def serListPre (stkA : Nat) : Code :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .store rD rR, .load rN rX, .bin .add rT rX rONE, .load rT rT]

@[expose] def serListB1 (stkA : Nat) : Code :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .store rD rT, .bin .add rD rD rONE,
   .bin .sub rN rN rONE, .store rD rN, .load rR rT]

@[expose] def serListB2 (stkA : Nat) : Code :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .load rT rD, .bin .add rD rD rONE,
   .load rN rD, .bin .add rT rT rONE, .load rT rT]

@[expose] def serListPostR (stkA : Nat) : Code :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .load rR rD]

mutual
@[expose] def compileSerCode (lenR : Fin numRegs) : {t : Ty S} → WireSchema S t → List Bool → Nat → Code
  | _, .unit, _, _ => []
  | _, .bool, π, o => navCode π ++ (.copy rT rX :: putBit rC lenR false (o + (navCode π).length + 1))
  | _, .nat, π, o => navCode π ++ (.copy rN rX :: wrNat lenR (o + (navCode π).length + 1))
  | _, .fixed k, π, o => navCode π ++ (.copy rN rX :: wrFix lenR k (o + (navCode π).length + 1))
  | _, .bytes _, π, o | _, .blob _ _, π, o =>
      navCode π ++ (.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))
  | _, .prod A B, π, o =>
      compileSerCode lenR A (π ++ [false]) o ++ compileSerCode lenR B (π ++ [true]) (o + A.serLen (π ++ [false]))
  | _, .opt A, π, o =>
      navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => wrConst lenR true o' ++ compileSerCode lenR A (π ++ [false]) (o' + 12))
        (fun o' => wrConst lenR false o')
  | _, .sum A B, π, o =>
      navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ compileSerCode lenR B (π ++ [true]) (o' + 12))
        (fun o' => wrConst lenR false o' ++ compileSerCode lenR A (π ++ [true]) (o' + 12)))
  | _, .list A, π, o =>
      let oL := o + (navCode π).length + 6
      navCode π ++ (serListPre A.serStk ++
        (loopC (.eq rN rZ) oL (fun o' =>
          serListB1 A.serStk ++ (wrConst lenR true (o' + 7) ++
            (compileSerCode lenR A [] (o' + 19) ++ serListB2 A.serStk))) ++
        (serListPostR A.serStk ++ wrConst lenR false (oL + (A.serLen [] + 26 + 2) + 3))))
  | _, .tagged T, π, o => compileTagSerCode lenR T 0 π o

@[expose] def compileTagSerCode (lenR : Fin numRegs) :
    {t : Ty S} → TagSchema S t → Nat → List Bool → Nat → Code
  | _, .one A, idx, π, o =>
      let pre := BitCodec.encode idx
      wrConstSeq lenR pre o ++ compileSerCode lenR A π (o + 12 * pre.length)
  | _, .cons A T, idx, π, o =>
      let pre := BitCodec.encode idx
      navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => compileTagSerCode lenR T (idx + 1) (π ++ [true]) o')
        (fun o' => wrConstSeq lenR pre o' ++ compileSerCode lenR A (π ++ [true]) (o' + 12 * pre.length)))
end

mutual
theorem compileDesNode_len (w : Nat) (enc : Enc) (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w), (compileDesNode w enc hw s hW).len = s.desLen
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .fixed _, _ | _, .bytes _, _ | _, .blob _ _, _ => rfl
  | _, .prod A B, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesProd, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileDesNode_len w enc hw B hW.2]; rfl
  | _, .opt A, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW]; rfl
  | _, .sum A B, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileDesNode_len w enc hw B hW.2]; rfl
  | _, .list A, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesList, WireSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW]; rfl
  | _, .tagged T, hW => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesTag, WireSchema.desLen]
      rw [← compileTagDesNode_len w enc hw T hW.2]; rfl

theorem compileTagDesNode_len (w : Nat) (enc : Enc) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w), (compileTagDesNode w enc hw T hW).len = T.desLen
  | _, .one A, hW => compileDesNode_len w enc hw A hW
  | _, .cons A T, hW => by
      simp only [compileTagDesNode, TagSchema.toLay, ntag, ntagCons, TagSchema.desLen]
      rw [← compileDesNode_len w enc hw A hW.1, ← compileTagDesNode_len w enc hw T hW.2]; rfl
end

theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs} {E T : Nat → Code}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N) (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  exact ⟨by simp [SmallF]; omega, smallP_append.2 ⟨hE, by simp [SmallF]; omega, hT⟩⟩

theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs} {B : Nat → Code}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N) (hB : SmallP N (B (o + 1))) :
    SmallP N (loopC cnd o B) := by
  unfold loopC; rw [hBl]; simp only [SmallP, SmallF, smallP_append, and_true]; exact ⟨by omega, hB, by omega⟩

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) := by
  refine ⟨trivial, ?_⟩
  induction π with
  | nil => trivial
  | cons b tl ih => cases b <;> simp only [navSteps, List.flatMap_cons, navStep, smallP_append] <;>
      exact ⟨by simp [SmallP, SmallF], ih⟩

theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;> { simp [putBit, iteC, SmallP, SmallF] at ho ⊢; omega }

theorem sp_rdFix {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := by
  unfold rdFix; rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, sp_loopC (lB := 11) (by simp) (by omega) ?_⟩
  rw [smallP_append]; exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩

theorem sp_rdNat {N o : Nat} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat; simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩, sp_rdBit N rC rSB⟩,
    sp_loopC (lB := 24) (by simp [rdNatBody, iteC]) (by omega) ?_, sp_rdBit N rC rSB⟩
  unfold rdNatBody; simp only [smallP_append]
  exact ⟨sp_rdBit N rC rSB, sp_iteC (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega)
    (sp_iteC (lE := 1) (lT := 0) rfl rfl (by omega) (by simp [SmallP, SmallF]) trivial)
    (by simp [SmallP, SmallF]), by simp [SmallF], sp_rdBit N rC rSB⟩

theorem sp_cpN {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) :=
  sp_loopC (lB := 21) (by simp [cpBit_length]) (by omega) <| by
    simp only [smallP_append, cpBit]
    exact ⟨⟨sp_rdBit N rC rSB, sp_putBit regHp rI true (by simpa using by omega)⟩, by simp [SmallP, SmallF]⟩

theorem sp_cpFrame {N : Nat} : ∀ (fr : Frame) (o : Nat),
    frameMaxK fr ≤ N → o + cpFrameLen fr ≤ N → SmallP N (cpFrame fr o)
  | .fixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho; exact ⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩
  | .listFixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      have hflag : ∀ o', o' + 21 ≤ N → SmallP N (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))) :=
        fun o' ho' => smallP_append.2 ⟨sp_rdBit N rC rSB, trivial, sp_putBit regHp rI true (by simpa using by omega)⟩
      unfold cpFrame; dsimp only; rw [smallP_append]
      refine ⟨hflag o (by omega), ?_⟩
      rw [show (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o + 9))).length = 21 by simp [putD, putBit_length]]
      refine sp_loopC (lB := 45) (by simp [cpN_length, putD, putBit_length]) (by omega) ?_
      rw [smallP_append]; refine ⟨⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩, ?_⟩
      rw [cpN_length]; exact hflag _ (by omega)
  | .seq f g, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho; unfold cpFrame; rw [smallP_append, cpFrame_length]
      exact ⟨sp_cpFrame f o (le_of_max_le_left hk) (by omega),
        sp_cpFrame g (o + cpFrameLen f) (le_of_max_le_right hk) (by omega)⟩

theorem sp_rdBase {N : Nat} (fr : Frame) (o : Nat) (hk : frameMaxK fr ≤ N)
    (ho : o + (cpFrameLen fr + 8) ≤ N) : SmallP N (rdBase fr o) :=
  ⟨by simp [SmallF], smallP_append.2 ⟨sp_cpFrame fr (o + 1) hk (by omega), by simp [baseFin, SmallP, SmallF]⟩⟩

theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) := ⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩

theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [wrConstSeq, smallP_append, List.length_cons] at ho ⊢
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

theorem sp_wrNat {N o : Nat} (lenR : Fin numRegs) (ho : o + 51 ≤ N) : SmallP N (wrNat lenR o) := by
  unfold wrNat
  have hbl : ∀ o', (wrConst lenR true o' ++ (.bin .and rT rN rONE :: putBit rC lenR false (o' + 13)) ++
      [RAMInstr.bin .shiftRight rN rN rONE]).length = 25 := fun _ => by simp [wrConst_length, putBit_length]
  rw [smallP_append, smallP_append]
  refine ⟨sp_loopC (lB := 25) (hbl _) (by omega) ?_, by rw [hbl _]; exact sp_wrConst lenR false (by omega),
    by rw [hbl _]; exact sp_wrConst lenR false (by omega)⟩
  simp only [smallP_append]
  exact ⟨⟨sp_wrConst lenR true (by omega), trivial, sp_putBit rC lenR false (by simpa using by omega)⟩,
    by simp [SmallP, SmallF]⟩

theorem sp_wrFix {N k o : Nat} (lenR : Fin numRegs) (hk : k ≤ N) (ho : o + 17 ≤ N) :
    SmallP N (wrFix lenR k o) :=
  ⟨by simp [SmallF]; omega, sp_loopC (lB := 14) (by simp [putBit_length]) (by omega) <|
    smallP_append.2 ⟨⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩, by simp [SmallP, SmallF]⟩⟩

theorem sp_wrBlob {N o : Nat} (lenR : Fin numRegs) (ho : o + 27 ≤ N) : SmallP N (wrBlob lenR o) := by
  unfold wrBlob; simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF], by simp [blobLen, SmallP, SmallF]⟩,
    sp_loopC (lB := 21) (by simp [putBit_length, blobLen]) (by omega) ?_⟩
  simp only [smallP_append]
  exact ⟨⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩, by simp [blobLen, SmallP, SmallF]⟩

mutual
theorem sp_compileDesNode {w N : Nat} (enc : Enc) (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w),
      s.desMaxK ≤ N → ∀ o, o + s.desLen ≤ N → SmallP N ((compileDesNode w enc hw s hW).code o)
  | _, .unit, _, _, _, _ => by simp [compileDesNode, WireSchema.toLay, ndes, ndesUnit, SmallP, SmallF]
  | _, .bool, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBool, WireSchema.desMaxK, WireSchema.desLen,
        smallP_append] at hk ho ⊢; exact ⟨sp_rdFix hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .nat, _, _, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesNat, WireSchema.desLen, smallP_append] at ho ⊢
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF]⟩
  | _, .fixed k, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesFix, WireSchema.desMaxK, WireSchema.desLen,
        smallP_append] at hk ho ⊢; exact ⟨sp_rdFix hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .bytes _, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desMaxK, WireSchema.desLen,
        smallP_append] at hk ho ⊢; exact ⟨sp_rdBase (.listFixed 8) o hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .blob _ fr, _, hk, o, ho => by
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desMaxK, WireSchema.desLen,
        smallP_append] at hk ho ⊢; exact ⟨sp_rdBase fr o hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .prod A B, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (desProdP1 ++ ((compileDesNode w enc hw A hW.1).code (o + 6) ++
        (desProdP2 ++ ((compileDesNode w enc hw B hW.2).code (o + 6 + (compileDesNode w enc hw A hW.1).len + 1) ++
          desRestoreR))))
      simp only [smallP_append, hlA]
      exact ⟨by simp [desProdP1, SmallP, SmallF], sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hk) _ (by omega),
        by simp [desProdP2, SmallP, SmallF], sp_compileDesNode enc hw B hW.2 (le_of_max_le_right hk) _ (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .opt A, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesOptCode (compileDesNode w enc hw A hW) o); unfold ndesOptCode; rw [smallP_append]
      exact ⟨sp_rdFix (le_of_max_le_left hk) (by omega), sp_iteC (lE := 5 + (A.desLen + 2)) (lT := 1)
        (by simp [desOptArmP, desRestoreR, (compileDesNode w enc hw A hW).code_length, hlA]; omega)
        rfl (by omega) (by simp only [smallP_append]; exact ⟨by simp [desOptArmP, SmallP, SmallF],
          sp_compileDesNode enc hw A hW (le_of_max_le_right hk) _ (by omega), by simp [desRestoreR, SmallP, SmallF]⟩)
        (by simp [SmallP, SmallF])⟩
  | _, .sum A B, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1; have hlB := compileDesNode_len w enc hw B hW.2
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho; have hkAB := le_of_max_le_right hk
      change SmallP N (ndesSumCode (compileDesNode w enc hw A hW.1) (compileDesNode w enc hw B hW.2) o)
      unfold ndesSumCode; rw [smallP_append]
      refine ⟨sp_rdFix (le_of_max_le_left hk) (by omega),
        sp_iteC (lE := 7 + (B.desLen + 2)) (lT := 7 + (A.desLen + 2))
          (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw B hW.2).code_length, hlB]; omega)
          (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw A hW.1).code_length, hlA]; omega)
          (by omega) ?_ ?_⟩
      · simp only [smallP_append]; exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw B hW.2 (le_of_max_le_right hkAB) _ (by omega), by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]; exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hkAB) _ (by omega), by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .list A, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesListCode (compileDesNode w enc hw A hW) o); unfold ndesListCode
      simp only [smallP_append, SmallP, SmallF, hlA]
      exact ⟨by simp [nlPre, SmallP, SmallF], sp_rdFix (le_of_max_le_left hk) (by omega), by omega,
        by simp [nlB1, SmallP, SmallF], sp_compileDesNode enc hw A hW (le_of_max_le_right hk) _ (by omega),
        by simp [nlB2, SmallP, SmallF], sp_rdFix (le_of_max_le_left hk) (by omega), by omega,
        by simp [nlB2, SmallP, SmallF]⟩
  | _, .tagged T, hW, hk, o, ho => by
      simp only [WireSchema.desMaxK, WireSchema.desLen] at hk ho
      change SmallP N (ndesTagCode (compileTagDesNode w enc hw T hW.2) o); unfold ndesTagCode
      simp only [smallP_append]
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF], sp_compileTagDesNode enc hw T hW.2 hk _ (by omega)⟩

theorem sp_compileTagDesNode {w N : Nat} (enc : Enc) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w),
      T.desMaxK ≤ N → ∀ o, o + T.desLen ≤ N → SmallP N ((compileTagDesNode w enc hw T hW).code o)
  | _, .one A, hW, hk, o, ho => sp_compileDesNode enc hw A hW hk o ho
  | _, .cons A T, hW, hk, o, ho => by
      have hlA := compileDesNode_len w enc hw A hW.1; have hlT := compileTagDesNode_len w enc hw T hW.2
      simp only [TagSchema.desMaxK, TagSchema.desLen] at hk ho
      change SmallP N (ntagConsCode (compileDesNode w enc hw A hW.1) (compileTagDesNode w enc hw T hW.2) o)
      unfold ntagConsCode
      refine sp_iteC (lE := 8 + (T.desLen + 2)) (lT := 7 + (A.desLen + 2))
        (by simp [ntagP, desSumArmP, desRestoreR, (compileTagDesNode w enc hw T hW.2).code_length, hlT]; omega)
        (by simp [desSumArmP, desRestoreR, (compileDesNode w enc hw A hW.1).code_length, hlA]; omega)
        (by omega) ?_ ?_
      · simp only [smallP_append]; exact ⟨by simp [ntagP, desSumArmP, SmallP, SmallF],
          sp_compileTagDesNode enc hw T hW.2 (le_of_max_le_right hk) _ (by omega), by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]; exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_compileDesNode enc hw A hW.1 (le_of_max_le_left hk) _ (by omega), by simp [desRestoreR, SmallP, SmallF]⟩
end

theorem sp_compileDesCode {w N : Nat} (enc : Enc) (hw : 0 < w) (hwN : w ≤ N) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (hk : s.desMaxK ≤ N) (inp off dstR : Fin numRegs)
    (o : Nat) (ho : o + s.desCodeLen ≤ N) : SmallP N (compileDesCode w enc hw s hW inp off dstR o) := by
  unfold compileDesCode nwCode; simp only [smallP_append]
  exact ⟨by simp only [nwP, SmallP, SmallF, and_true, true_and]; omega,
    sp_compileDesNode enc hw s hW hk (o + 8) (by unfold WireSchema.desCodeLen at ho; omega),
    by simp [SmallP, SmallF]⟩

theorem sp_compileDesPhaseCode {w N : Nat} (enc : Enc) (hw : 0 < w) (hwN : w ≤ N) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (hk : s.desMaxK ≤ N) (o : Nat) (ho : o + s.desPhaseLen ≤ N) :
    SmallP N (compileDesPhaseCode w enc hw s hW o) :=
  smallP_append.2 ⟨by simp [phaseDesPrologue, SmallP, SmallF]; omega,
    sp_compileDesCode enc hw hwN s hW hk regC rZ regX (o + 4)
      (by unfold WireSchema.desPhaseLen at ho; unfold WireSchema.desCodeLen; omega)⟩

mutual
theorem compileSerCode_length (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat), (compileSerCode lenR s π o).length = s.serLen π
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ | _, .nat, _, _ | _, .fixed _, _, _ | _, .bytes _, _, _ | _, .blob _ _, _, _ => by
      simp [compileSerCode, WireSchema.serLen, putBit_length, wrNat_length, wrFix_length, wrBlob_length]
  | _, .prod A B, π, o => by
      simp only [compileSerCode, WireSchema.serLen, List.length_append,
        compileSerCode_length lenR A, compileSerCode_length lenR B]
  | _, .opt A, π, o => by
      simp only [compileSerCode, WireSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConst_length, compileSerCode_length lenR A]
  | _, .sum A B, π, o => by
      simp only [compileSerCode, WireSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConst_length, compileSerCode_length lenR A, compileSerCode_length lenR B]; omega
  | _, .list A, π, o => by
      simp only [compileSerCode, WireSchema.serLen, loopC, serListPre, serListB1, serListB2, serListPostR,
        List.length_append, List.length_cons, List.length_nil, wrConst_length, compileSerCode_length lenR A]; omega
  | _, .tagged T, π, o => compileTagSerCode_length lenR T 0 π o

theorem compileTagSerCode_length (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      (compileTagSerCode lenR T idx π o).length = T.serLen idx π
  | _, .one A, idx, π, o => by
      simp only [compileTagSerCode, TagSchema.serLen, List.length_append, wrConstSeq_length,
        compileSerCode_length lenR A]
  | _, .cons A T, idx, π, o => by
      simp only [compileTagSerCode, TagSchema.serLen, iteC, List.length_append, List.length_cons,
        wrConstSeq_length, compileSerCode_length lenR A, compileTagSerCode_length lenR T]; omega
end

mutual
theorem qfree_compileSerCode (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat), QFree (compileSerCode lenR s π o)
  | _, .unit, _, _ => QFree.nil
  | _, .bool, π, _ | _, .nat, π, _ | _, .fixed _, π, _ | _, .bytes _, π, _ | _, .blob _ _, π, _ =>
      (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  | _, .prod A B, π, o =>
      (qfree_compileSerCode lenR A (π ++ [false]) o).append (qfree_compileSerCode lenR B (π ++ [true]) _)
  | _, .opt A, π, _ =>
      (qfree_navCode π).append (qfree_iteC _ _ _ _
        (fun _ => (qfree_wrConst lenR true _).append (qfree_compileSerCode lenR A _ _))
        (fun _ => qfree_wrConst lenR false _))
  | _, .sum A B, π, _ =>
      (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
        (fun _ => (qfree_wrConst lenR true _).append (qfree_compileSerCode lenR B _ _))
        (fun _ => (qfree_wrConst lenR false _).append (qfree_compileSerCode lenR A _ _))))
  | _, .list A, π, _ => by
      unfold compileSerCode loopC
      exact (qfree_navCode π).append ((qfree_lit rfl).append ((QFree.cons rfl (((qfree_lit rfl).append
        ((qfree_wrConst lenR true _).append ((qfree_compileSerCode lenR A [] _).append (qfree_lit rfl)))).append
        (qfree_lit rfl))).append ((qfree_lit rfl).append (qfree_wrConst lenR false _))))
  | _, .tagged T, π, o => qfree_compileTagSerCode lenR T 0 π o

theorem qfree_compileTagSerCode (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      QFree (compileTagSerCode lenR T idx π o)
  | _, .one A, idx, π, o =>
      (qfree_wrConstSeq lenR (BitCodec.encode idx) o).append (qfree_compileSerCode lenR A π _)
  | _, .cons A T, idx, π, _ =>
      (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
        (fun _ => qfree_compileTagSerCode lenR T (idx + 1) (π ++ [true]) _)
        (fun _ => (qfree_wrConstSeq lenR (BitCodec.encode idx) _).append (qfree_compileSerCode lenR A _ _))))
end

mutual
theorem sp_compileSerCode {N : Nat} (lenR : Fin numRegs) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o : Nat),
      s.serMaxK ≤ N → o + s.serLen π ≤ N → SmallP N (compileSerCode lenR s π o)
  | _, .unit, _, _, _, _ => trivial
  | _, .bool, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | _, .nat, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | _, .fixed k, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrFix lenR hk (by omega)⟩
  | _, .bytes _, π, o, _, ho | _, .blob _ _, π, o, _, ho => by
      simp only [compileSerCode, WireSchema.serLen, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | _, .prod A B, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_compileSerCode lenR A (π ++ [false]) o (le_of_max_le_left hk) (by omega),
        sp_compileSerCode lenR B (π ++ [true]) _ (le_of_max_le_right hk) (by omega)⟩
  | _, .opt A, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_navCode N π, sp_iteC (lE := 12 + A.serLen (π ++ [false])) (lT := 12)
        (by simp [wrConst_length, compileSerCode_length]) (wrConst_length lenR false _) (by omega)
        (smallP_append.2 ⟨sp_wrConst lenR true (by omega), sp_compileSerCode lenR A (π ++ [false]) _ hk (by omega)⟩)
        (sp_wrConst lenR false (by omega))⟩
  | _, .sum A B, π, o, hk, ho => by
      simp only [compileSerCode, WireSchema.serMaxK, WireSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_navCode N π, trivial,
        sp_iteC (lE := 12 + B.serLen (π ++ [true])) (lT := 12 + A.serLen (π ++ [true]))
          (by simp [wrConst_length, compileSerCode_length]) (by simp [wrConst_length, compileSerCode_length]) (by omega)
          (smallP_append.2 ⟨sp_wrConst lenR true (by omega), sp_compileSerCode lenR B _ _ (le_of_max_le_right hk) (by omega)⟩)
          (smallP_append.2 ⟨sp_wrConst lenR false (by omega), sp_compileSerCode lenR A _ _ (le_of_max_le_left hk) (by omega)⟩)⟩
  | _, .list A, π, o, hk, ho => by
      simp only [WireSchema.serMaxK, WireSchema.serLen] at hk ho
      have hstk : A.serStk + 3 ≤ N := le_of_max_le_left hk; have hkA : A.serMaxK ≤ N := le_of_max_le_right hk
      unfold compileSerCode; dsimp only; simp only [smallP_append]
      exact ⟨sp_navCode N π, by simp [serListPre, SmallP, SmallF]; omega,
        sp_loopC (lB := A.serLen [] + 26)
          (by simp [serListB1, serListB2, wrConst_length, compileSerCode_length]; omega) (by omega)
          (by simp only [smallP_append]; exact ⟨by simp [serListB1, SmallP, SmallF]; omega,
            sp_wrConst lenR true (by omega), sp_compileSerCode lenR A [] _ hkA (by omega),
            by simp [serListB2, SmallP, SmallF]; omega⟩),
        by simp [serListPostR, SmallP, SmallF]; omega, sp_wrConst lenR false (by omega)⟩
  | _, .tagged T, π, o, hk, ho => sp_compileTagSerCode lenR T 0 π o hk ho

theorem sp_compileTagSerCode {N : Nat} (lenR : Fin numRegs) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o : Nat),
      T.serMaxK ≤ N → o + T.serLen idx π ≤ N → SmallP N (compileTagSerCode lenR T idx π o)
  | _, .one A, idx, π, o, hk, ho => by
      simp only [compileTagSerCode, TagSchema.serMaxK, TagSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_wrConstSeq lenR (BitCodec.encode idx) o (by omega), sp_compileSerCode lenR A π _ hk (by omega)⟩
  | _, .cons A T, idx, π, o, hk, ho => by
      simp only [compileTagSerCode, TagSchema.serMaxK, TagSchema.serLen, smallP_append] at hk ho ⊢
      exact ⟨sp_navCode N π, trivial,
        sp_iteC (lE := T.serLen (idx + 1) (π ++ [true]))
          (lT := 12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]))
          (compileTagSerCode_length lenR T (idx + 1) (π ++ [true]) _)
          (by simp [wrConstSeq_length, compileSerCode_length]) (by omega)
          (sp_compileTagSerCode lenR T (idx + 1) (π ++ [true]) _ (le_of_max_le_right hk) (by omega))
          (smallP_append.2 ⟨sp_wrConstSeq lenR (BitCodec.encode idx) _ (by omega),
            sp_compileSerCode lenR A (π ++ [true]) _ (le_of_max_le_left hk) (by omega)⟩)⟩
end

end Functional

end Computational.Proofs.WordRAM.Compile.CodecSchema.Schema
