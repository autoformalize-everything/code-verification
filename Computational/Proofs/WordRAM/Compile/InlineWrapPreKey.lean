/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline `wrapPreKeyWire` entry (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWrapPreKey

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Ops AtomicPureOp AtomicSort atomicSig atomicPureOps bits hdrT hdrOfV e2eExpectedPreKeyMsg)
open CryptoGames.LibsignalSession (currentVersion versionByte)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open CryptoVerification.E2E (wirePrekey djbKey kyberKey u8Vec ofU8 fitVec PreKeyMessageFields)
open Interface (Repr BlobAt)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open CodeSizeCompile (FinW GenW genW_un)
open CodeSizeDepth (genW_mono_L)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineWordOps (encode_ofU8)
open InlineBytesOps (capK take_capK fits_capK)
open InlineScalarOps (blob_word)
open Templates.BytesOps (enc_len)
open Templates.WrapPreKey (wrapPreKeyFin wrapPreKeyExtra wrapPreKeyFin_length PreKeyLayout VSpec wrapPreKey_detTB)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open AutoCompileMiscInline (singleTbl_OK singleTbl_bnd)
open CompileRegimeInline (unaryProPreTail_both singleTbl_OKT vspec_singleton vspec_cons
  vspec_len_u32 two_pow_add_gt bits_capK_le)

theorem prost_varint_facts : ∀ n : Nat, VSpec n (varint n) ∧ (varint n).length ≤ n / 128 + 2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [varint]; split_ifs with hlt
    · exact ⟨vspec_singleton hlt, by simp⟩
    · obtain ⟨hv, hlen⟩ := ih (n / 128) (Nat.div_lt_self (by omega) (by decide))
      exact ⟨vspec_cons (by omega) (by simp; omega) hv, by simp only [List.length_cons]; omega⟩

theorem prost_varint_len_u32 {n : Nat} (h : n < 2 ^ 32) : (varint n).length ≤ 5 :=
  vspec_len_u32 (prost_varint_facts n).1 h

private theorem u8Vec_toList (K : Nat) (bs : List UInt8) :
    (u8Vec K bs).toList = (ofU8 bs).take K ++ List.replicate (K - (ofU8 bs).length) 0#8 := by
  simp only [u8Vec, fitVec, List.Vector.toList_mk, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le K (ofU8 bs).length)]

private theorem prost_key_lt (f wt : Nat) (h : 8 * f + wt < 128) :
    key f wt = [BitVec.ofNat 8 (8 * f + wt)] := by rw [key, varint, dite_eq_left h]

theorem wrapPreKeyWire_full_eq {ℓ : Nat} {Pt : Type}
    (regIdA : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (inner : List (BitVec 8)) :
    wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes =
      [3#8, 0x44#8] ++ (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++ ((ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++ ((ofU8 hdr.1).take 32 ++ List.replicate (32 - (ofU8 hdr.1).length) 0#8)) ++
      (0x22#8 :: varint inner.length ++ inner) ++ (0x28#8 :: varint regIdA.toNat) ++
      (0x30#8 :: varint hdr.2.2.1.toNat) ++ (0x38#8 :: varint hdr.2.2.2.2.1.toNat) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++
        ((ofU8 hdr.2.2.2.2.2).take 1568 ++ List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8)) := by
  have hcur : versionByte currentVersion = 0x44#8 := by decide
  have hv33 : varint 33 = [0x21#8] := by rw [varint]; decide
  have hv1569 : varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [varint]; simp only [show ¬ 1569 < 128 by decide, ↓reduceDIte]; rw [varint]; decide
  have hu32 : ∀ u : UInt32, (BitVec.ofNat 32 u.toNat).toNat = u.toNat := fun u => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u.toBitVec.isLt
  have hopk : uint32Field 1 (hdr.2.2.2.1.map fun id => BitVec.ofNat 32 id.toNat) =
      (hdr.2.2.2.1.map UInt32.toNat).elim [] (fun u => 0x08#8 :: varint u) := by
    cases hdr.2.2.2.1 with | none => rfl | some id => simp [uint32Field, prost_key_lt 1 0 (by decide)]
  simp only [PreKeyMessageFields.bytes, ProtoPreKeySignalMessage.encode, e2eExpectedPreKeyMsg,
    hdrOfV, wirePrekey, hcur, hopk, bytesField, djbKey, kyberKey, List.length_cons,
    List.Vector.toList_length, Nat.reduceAdd]
  simp only [uint32Field, prost_key_lt 2 2 (by decide), prost_key_lt 3 2 (by decide),
    prost_key_lt 4 2 (by decide), prost_key_lt 5 0 (by decide), prost_key_lt 6 0 (by decide),
    prost_key_lt 7 0 (by decide), prost_key_lt 8 2 (by decide),
    hv33, hv1569, hu32, u8Vec_toList, List.cons_append, List.nil_append, List.append_assoc]

@[expose] def preKeyCap (ℓ : Nat) : Nat := 32 * (2 * (ℓ / 32) + 84)
@[expose] def codeWrapPreKey (w ℓ : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF)

private def wrapPreKeyOut {ℓ : Nat} {Pt : Type} (v : ((atomicPureOps ℓ Pt).dom .wrapPreKeyWire).denote) : List (BitVec 8) :=
  if v.2.2.isEmpty then [] else (wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes).take (preKeyCap ℓ)

private theorem wrapPreKey_full_len_le {ℓ : Nat} {Pt : Type}
    (v : ((atomicPureOps ℓ Pt).dom .wrapPreKeyWire).denote) :
    (wirePrekey :: (e2eExpectedPreKeyMsg v.1 (hdrOfV v.2.1) v.2.2).bytes).length ≤
      v.2.2.length + v.2.2.length / 128 + 1680 := by
  rw [wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2]
  have := (prost_varint_facts v.2.2.length).2; have := prost_varint_len_u32 v.1.isLt
  have := prost_varint_len_u32 (n := v.2.1.2.2.1.toNat) v.2.1.2.2.1.toBitVec.isLt
  have := prost_varint_len_u32 (n := v.2.1.2.2.2.2.1.toNat) v.2.1.2.2.2.2.1.toBitVec.isLt
  have hvo : ((v.2.1.2.2.2.1.map UInt32.toNat).elim ([] : List (BitVec 8)) (fun u => 0x08#8 :: varint u)).length ≤ 6 := by
    cases hOpt : v.2.1.2.2.2.1 with
    | none => simp
    | some id => have := prost_varint_len_u32 (n := id.toNat) id.toBitVec.isLt; simp only [Option.map_some, Option.elim, List.length_cons]; omega
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_replicate]; omega

section Wide
theorem bits_capK_preKey_le (w ℓ : Nat) : bits (capK w (preKeyCap ℓ)) ≤ ℓ / 32 + 12 :=
  bits_capK_le w (preKeyCap ℓ) (ℓ / 32 + 12) (by omega)
    (by have := two_pow_add_gt 64 2688 12 (by decide) (by decide) (ℓ / 32); unfold preKeyCap; omega)
set_option linter.unusedSimpArgs false in
theorem wideSum_wrapPreKeyFin {N w C dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 1060 ≤ N) : wideSum N (wrapPreKeyFin w C dst o) ≤ 2 * bits C + 2 := by widesum_auto
theorem finW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF) 1060 2
      (2 * bits (capK w (preKeyCap ℓ)) + 2) := fun _ dst oF hd ho =>
  ⟨wrapPreKeyFin_length w _ dst oF, wideSum_wrapPreKeyFin hw hN hwN (by omega) ho⟩
theorem genW_wrapPreKey {N w ℓ : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra) (La + (2 * bits (capK w (preKeyCap ℓ)) + 2)) :=
  genW_un hA (finW_wrapPreKey hw hN hwN) le_rfl
end Wide

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _
local notation "AOp" => atomicPureOps ℓ Pt

private theorem extract_layout {w fp hp hb dst : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (hdst : fp + (dst + 1) < hb) (hhb : hb ≤ hp) (v : ((AOp).dom .wrapPreKeyWire).denote)
    (hR : Repr w sE hb hp m0 ((AOp).dom .wrapPreKeyWire) v (m0 (fp + (dst + 1)))) :
    PreKeyLayout w fp hp hb dst m0 v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat
      (v.2.1.2.2.2.1.map UInt32.toNat) (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2 := by
  have pb : ∀ {k : ℕ+} {ptr : Nat} {bs : List UInt8}, Repr w sE hb hp m0 (.base (.pbytes k)) bs ptr →
      BlobAt w m0 hb hp ptr (BitCodec.encode (ofU8 bs)) ∧ Fits w (9 * (ofU8 bs).length + 1) := by
    intro k ptr bs ⟨_, hf, hB⟩; have he : sE (.pbytes k) bs = BitCodec.encode (ofU8 bs) := (encode_ofU8 bs).symm
    rw [he] at hf hB; exact ⟨hB, enc_len (ofU8 bs) ▸ hf⟩
  obtain ⟨-, -, hv, rReg, -, -, hq,
    ⟨-, -, hh0, rIk, -, -, hh1, rEk, -, -, hh2, rSpk, -, -, hh3, rOpk, -, -, hh4, rPq, rKem⟩, ⟨-, fIn, bIn⟩⟩ := hR
  have hw32 : 32 ≤ w := by omega
  obtain ⟨pReg, hrReg⟩ := blob_word (L := 32) (by decide) hw32 rfl rReg
  obtain ⟨pSpk, hrSpk⟩ := blob_word (L := 32) (by decide) hw32 rfl rSpk
  obtain ⟨pPq, hrPq⟩ := blob_word (L := 32) (by decide) hw32 rfl rPq
  obtain ⟨bIk, fIk⟩ := pb rIk; obtain ⟨bEk, fEk⟩ := pb rEk; obtain ⟨bKem, fKem⟩ := pb rKem
  refine ⟨hdst, hhb, hv, hq, hh0, hh1, hh2, hh3, hh4, pReg, hrReg, pSpk, hrSpk, pPq, hrPq,
    ?_, ?_, bIk, fIk, bEk, fEk, bKem, fKem, bIn, enc_len v.2.2 ▸ fIn⟩
  · intro hN; cases hOpt : v.2.1.2.2.2.1 with | none => rwa [hOpt] at rOpk | some _ => simp [hOpt] at hN
  · intro u hS; cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hS
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hS; subst hS; rw [hOpt] at rOpk
      obtain ⟨hc0, _, hc1, rId⟩ := rOpk; obtain ⟨pId, hrId⟩ := blob_word (L := 32) (by decide) hw32 rfl rId
      exact ⟨hc0, hc1, pId, hrId⟩

@[expose] def wrapPreKeyOp (w : Nat) : InlineOp AOp .wrapPreKeyWire where
  code := codeWrapPreKey w ℓ; len := (· + 1060); req := opReq; x v := wrapPreKeyExtra v.2.2.length

private theorem wrapPreKeyOp_both (w B : Nat) (hw : 64 ≤ w) :
    (wrapPreKeyOp ℓ Pt w).OK w sE B ∧ InlineOp.OKT w sE B (wrapPreKeyOp ℓ Pt w) :=
  unaryProPreTail_both (by omega) rfl (fun dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF)
    1060 (wrapPreKeyFin_length w _) (fun v => wrapPreKeyExtra v.2.2.length) wrapPreKeyOut (fun ⟨_, _, _⟩ => rfl)
    (fun v => by
      have := wrapPreKey_full_len_le v
      have : (wrapPreKeyOut v).length ≤ v.2.2.length + v.2.2.length / 128 + 1680 := by
        unfold wrapPreKeyOut; split <;> [simp; (simp only [List.length_take]; omega)]
      unfold wrapPreKeyExtra; omega)
    fun {_} {spec} _ _ {M} _ dst _ oF hb q0 fp hp f0 m0 v hrm hblk _ hdr hbh hfit hR => by
      have hTB := wrapPreKey_detTB (spec := spec) (M := M) (capK w (preKeyCap ℓ)) dst oF hblk fp hp hb m0 q0 f0
        v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
        (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2 varint (varint v.2.2.length)
        (varint v.1.toNat) (varint v.2.1.2.2.1.toNat) (varint v.2.1.2.2.2.2.1.toNat) hw
        (extract_layout ℓ Pt hw (by omega) hbh v hR) fits_capK hfit
        (fun u hu => by
          cases hOpt : v.2.1.2.2.2.1 with
          | none => simp [hOpt] at hu
          | some id =>
            simp only [hOpt, Option.map_some, Option.some.injEq] at hu; subst hu
            exact ⟨(prost_varint_facts id.toNat).1, prost_varint_len_u32 (n := id.toNat) id.toBitVec.isLt⟩)
        (prost_varint_facts v.2.2.length) ⟨(prost_varint_facts _).1, prost_varint_len_u32 v.1.isLt⟩
        ⟨(prost_varint_facts _).1, prost_varint_len_u32 (n := v.2.1.2.2.1.toNat) v.2.1.2.2.1.toBitVec.isLt⟩
        ⟨(prost_varint_facts _).1, prost_varint_len_u32 (n := v.2.1.2.2.2.2.1.toNat) v.2.1.2.2.2.2.1.toBitVec.isLt⟩
      dsimp only at hTB; rw [(wrapPreKeyWire_full_eq v.1 v.2.1 v.2.2).symm] at hTB
      have := wrapPreKey_full_len_le v; rw [take_capK _ (by unfold Fits wrapPreKeyExtra at hfit; omega)] at hTB; exact hTB

theorem wrapPreKeyOp_OK (w B : Nat) (hw : 64 ≤ w) : (wrapPreKeyOp ℓ Pt w).OK w sE B := (wrapPreKeyOp_both ℓ Pt w B hw).1
theorem wrapPreKeyOp_OKT (w B : Nat) (hw : 64 ≤ w) : InlineOp.OKT w sE B (wrapPreKeyOp ℓ Pt w) := (wrapPreKeyOp_both ℓ Pt w B hw).2

@[expose] def atomicWrapPreKeyTbl (w : Nat) : InlineTbl AOp
  | .wrapPreKeyWire => some (wrapPreKeyOp ℓ Pt w) | _ => none

omit [BitCodec Pt] in
private theorem supp (w : Nat) (o : AtomicPureOp) (io : InlineOp AOp o) (h : atomicWrapPreKeyTbl ℓ Pt w o = some io) :
    ∃ heq : o = .wrapPreKeyWire, heq ▸ io = wrapPreKeyOp ℓ Pt w := by
  cases o with | wrapPreKeyWire => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicWrapPreKeyTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicWrapPreKeyTbl ℓ Pt w).OK w sE B :=
  singleTbl_OK (supp ℓ Pt w) (wrapPreKeyOp_OK ℓ Pt w B hw)
theorem atomicWrapPreKeyTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicWrapPreKeyTbl ℓ Pt w) :=
  singleTbl_OKT (supp ℓ Pt w) (wrapPreKeyOp_OKT ℓ Pt w B hw)
omit [BitCodec Pt] in
theorem atomicWrapPreKeyTbl_covers_wrapPreKeyWire (w : Nat) : (atomicWrapPreKeyTbl ℓ Pt w).Covers .wrapPreKeyWire :=
  Option.some_ne_none _
omit [BitCodec Pt] in
theorem atomicWrapPreKeyTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((AOp).dom o).denote → Nat)
    (hs : ∀ o v, (atomicWrapPreKeyTbl ℓ Pt w o).isSome = true → (AOp).ioW o v ≤ s o v) :
    TblBnd (atomicWrapPreKeyTbl ℓ Pt w) (fun o v => 1377 * (AOp).cost o + 1377 * s o v) 7 1060 N (fun o => (AOp).cost o) :=
  singleTbl_bnd (supp ℓ Pt w)
    (fun v => by
      have hs' := hs .wrapPreKeyWire v rfl
      have hio : (v.2.2.length + 31) / 32 + 1 ≤ (AOp).ioW .wrapPreKeyWire v := by
        simp only [Ops.ioW, _root_.ReductionDsl.Ty.io, atomicSig, AtomicSort.io]; omega
      dsimp only [wrapPreKeyOp, wrapPreKeyExtra, atomicPureOps, AtomicPureOp.cost]; omega)
    (fun _ => by dsimp only [wrapPreKeyOp, opReq]; omega) (fun _ => le_rfl)
    (fun ga la ra La hA => genW_mono_L (genW_wrapPreKey hw hN hwN ga la ra La hA)
      (by have := bits_capK_preKey_le w ℓ; dsimp only [atomicPureOps, AtomicPureOp.cost]; omega))

end Table
end Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
