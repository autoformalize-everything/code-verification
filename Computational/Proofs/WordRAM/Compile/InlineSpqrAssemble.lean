/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesAppend -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline `spqrAssembleMsg` entry (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Sig Ty Ops AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop encode_varint)
open Interface (Repr)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineConvOps (castCodBase)
open InlineScalarOps (blob_word)
open Templates.BlobEqW (and_two_pow_sub_one)
open Templates.BytesOps (enc_len)
open Templates.SpqrAssemble (spqrFin spqrExtra spqrFin_length spqr_detTB)
open Templates.WrapPreKey (VSpec)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open AutoCompileMiscInline (singleTbl_OK)
open CompileRegimeInline (unaryProPreTail_both singleTbl_OKT singleTbl_bnd_un vspec_singleton vspec_cons vspec_len_pow)

private theorem or_128_fin : ∀ r : Fin 128, (128 : Nat) ||| r.val = r.val + 128 := by decide

private theorem low7_toNat (a : BitVec 64) : ((a &&& 0x7f#64).truncate 8).toNat = a.toNat % 128 := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0x7f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl, and_two_pow_sub_one]
  have : a.toNat % 2 ^ 7 < 128 := Nat.mod_lt _ (by decide); omega

private theorem encodeVarintLoop_vspec : ∀ (fuel : Nat) (a : BitVec 64), 1 ≤ fuel →
    a.toNat < 128 ^ fuel → VSpec a.toNat (encodeVarintLoop fuel a)
  | 0, _, hf, _ => by omega
  | f + 1, a, _, ha => by
    simp only [encodeVarintLoop]; split
    · rename_i hlt; rw [BitVec.lt_def] at hlt; have hlt' : a.toNat < 128 := by simpa using hlt
      rw [show (a &&& 0x7f#64).truncate 8 = BitVec.ofNat 8 a.toNat from BitVec.eq_of_toNat_eq (by rw [low7_toNat]; simp; omega)]
      exact vspec_singleton hlt'
    · rename_i hge; rw [BitVec.lt_def] at hge; have hge' : 128 ≤ a.toNat := by simpa using hge
      have hsh : (a >>> 7).toNat = a.toNat / 128 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hf1 : 1 ≤ f := by rcases f with _ | _ <;> [simp at ha; skip] <;> omega
      refine vspec_cons hge' (by rw [BitVec.toNat_or, low7_toNat]; exact or_128_fin ⟨a.toNat % 128, Nat.mod_lt _ (by decide)⟩)
        (hsh ▸ encodeVarintLoop_vspec f (a >>> 7) hf1 (by rw [hsh]; rw [Nat.pow_succ] at ha; omega))

private theorem encVL_vspec (a : BitVec 64) :
    VSpec a.toNat (encodeVarintLoop MAX_VARINT_BYTES_LEN a) ∧ (encodeVarintLoop MAX_VARINT_BYTES_LEN a).length ≤ 10 :=
  have h := encodeVarintLoop_vspec 10 a (by decide) (lt_trans a.isLt (by decide))
  ⟨h, vspec_len_pow h (by decide) (lt_trans a.isLt (by decide))⟩

private theorem encVL_u32_vspec (idx : BitVec 32) :
    VSpec idx.toNat (encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)) ∧
    (encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)).length ≤ 10 := by
  have h : (idx.zeroExtend 64).toNat = idx.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans idx.isLt (by decide))]
  rw [← h]; exact encVL_vspec (idx.zeroExtend 64)

section Entry

variable {S : Sig} {O : Ops S}

@[expose] def castB3 {ta : Ty S} {b₁ b₂ b₃ : S.Base} (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃)))
    (v : ta.denote) : S.den b₁ × (S.den b₂ × S.den b₃) := by cases h; exact v

structure SpqrSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  (b₁ b₂ b₃ c : S.Base)
  epOf : S.den b₁ → BitVec 64
  idxOf : S.den b₂ → BitVec 32
  sfxOf : S.den b₃ → List (BitVec 8)
  hdom : O.dom o = .prod (.base b₁) (.prod (.base b₂) (.base b₃))
  hcod : O.cod o = .base c
  enc₁ : ∀ x, enc b₁ x = BitCodec.encode (epOf x)
  enc₂ : ∀ x, enc b₂ x = BitCodec.encode (idxOf x)
  enc₃ : ∀ x, enc b₃ x = BitCodec.encode (sfxOf x)
  eval_eq : ∀ v, let u := castB3 hdom v
    enc c (castCodBase hcod (O.eval o v)) = BitCodec.encode ((1#8 : BitVec 8) ::
      (encodeVarintLoop MAX_VARINT_BYTES_LEN (epOf u.1) ++
       encodeVarintLoop MAX_VARINT_BYTES_LEN ((idxOf u.2.1).zeroExtend 64) ++ (sfxOf u.2.2).take 64))

@[expose] def codeSpqr (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => spqrFin w dst oF)
@[expose] def spqrOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (_sp : SpqrSpec enc o) : InlineOp O o where
  code := codeSpqr w; len := (· + 111); req := opReq; x := fun _ => spqrExtra

private theorem repr_cast_b3 {w hb hp : Nat} {enc : (b : S.Base) → S.den b → List Bool} {m : Nat → Nat}
    {ta : Ty S} {b₁ b₂ b₃ : S.Base} (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp m ta v x ↔ Repr w enc hb hp m (.prod (.base b₁) (.prod (.base b₂) (.base b₃))) (castB3 h v) x := by
  cases h; rfl

private theorem spqrOp_both (w B : Nat) (hw : 64 ≤ w) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : SpqrSpec enc o) : (spqrOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (spqrOp w sp) :=
  unaryProPreTail_both (by omega) sp.hcod (spqrFin w) 111 (spqrFin_length w) (fun _ => spqrExtra)
    (fun v => let u := castB3 sp.hdom v; (1#8 : BitVec 8) :: (encodeVarintLoop MAX_VARINT_BYTES_LEN (sp.epOf u.1) ++
      encodeVarintLoop MAX_VARINT_BYTES_LEN ((sp.idxOf u.2.1).zeroExtend 64) ++ (sp.sfxOf u.2.2).take 64)) sp.eval_eq
    (fun v => by
      set u := castB3 sp.hdom v; have := (encVL_vspec (sp.epOf u.1)).2
      have := (encVL_u32_vspec (sp.idxOf u.2.1)).2; have := List.length_take_le 64 (sp.sfxOf u.2.2)
      simp only [List.length_cons, List.length_append, spqrExtra]; omega)
    fun _ dst _ oF hb q0 fp hp f0 m0 v hrm hblk _ hdr hbh hfit hR => by
      obtain ⟨-, -, hvp, hRepEp, -, -, hv2p, hRepIdx, -, hfSfx, hbSfx⟩ := (repr_cast_b3 sp.hdom v _).mp hR
      set u := castB3 sp.hdom v
      obtain ⟨hEpP, hrEp⟩ := blob_word (by decide) hw (sp.enc₁ u.1) hRepEp
      obtain ⟨hIdxP, hrIdx⟩ := blob_word (by decide) (by omega : 32 ≤ w) (sp.enc₂ u.2.1) hRepIdx
      rw [sp.enc₃ u.2.2, enc_len] at hfSfx; rw [sp.enc₃ u.2.2] at hbSfx
      obtain ⟨⟨h1p, hb1, h10, h1S⟩, h1l⟩ := encVL_vspec (sp.epOf u.1)
      obtain ⟨⟨h2p, hb2, h20, h2S⟩, h2l⟩ := encVL_u32_vspec (sp.idxOf u.2.1)
      exact spqr_detTB dst oF hblk fp hp hb _ _ _ _ _ m0 q0 f0 (sp.epOf u.1) (sp.idxOf u.2.1) _ _
        (sp.sfxOf u.2.2) hw rfl rfl rfl rfl rfl hvp hv2p hEpP hIdxP hrEp hrIdx hbSfx (by omega)
        hbh hfSfx hfit ⟨h1p, h1l⟩ hb1 h10 h1S ⟨h2p, h2l⟩ hb2 h20 h2S

end Entry

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_spqrFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 111 ≤ N) : wideSum N (spqrFin w dst o) ≤ 62 := by have _ := hw; widesum_auto

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _
local notation "AOp" => atomicPureOps ℓ Pt

@[expose] def spqrAssembleMsgSpec : SpqrSpec (O := AOp) sE .spqrAssembleMsg where
  b₁ := .u64; b₂ := .u32; b₃ := .bytes 64; c := .bytes 32; epOf := id; idxOf := id; sfxOf := id
  hdom := rfl; hcod := rfl; enc₁ := fun _ => rfl; enc₂ := fun _ => rfl; enc₃ := fun _ => rfl
  eval_eq := fun ⟨ep, idx, sfx⟩ => by
    show BitCodec.encode ((encode_varint (idx.zeroExtend 64) (encode_varint ep [1#8]) ++ sfx.take 64).take 96) = _
    simp only [encode_varint]; have := (encVL_vspec ep).2; have := (encVL_u32_vspec idx).2; have := List.length_take_le 64 sfx
    rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)]; simp [List.append_assoc, castB3]

@[expose] def atomicSpqrAssembleTbl (w : Nat) : InlineTbl AOp
  | .spqrAssembleMsg => some (spqrOp w (spqrAssembleMsgSpec ℓ Pt)) | _ => none

private theorem supp (w : Nat) (o : AtomicPureOp) (io : InlineOp AOp o) (h : atomicSpqrAssembleTbl ℓ Pt w o = some io) :
    ∃ heq : o = .spqrAssembleMsg, heq ▸ io = spqrOp w (spqrAssembleMsgSpec ℓ Pt) := by
  cases o with | spqrAssembleMsg => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSpqrAssembleTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicSpqrAssembleTbl ℓ Pt w).OK w sE B :=
  singleTbl_OK (supp ℓ Pt w) (spqrOp_both w B hw _).1
theorem atomicSpqrAssembleTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicSpqrAssembleTbl ℓ Pt w) :=
  singleTbl_OKT (supp ℓ Pt w) (spqrOp_both w B hw _).2
theorem atomicSpqrAssembleTbl_covers_spqrAssembleMsg (w : Nat) : (atomicSpqrAssembleTbl ℓ Pt w).Covers .spqrAssembleMsg :=
  Option.some_ne_none _
theorem atomicSpqrAssembleTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((AOp).dom o).denote → Nat) :
    TblBnd (atomicSpqrAssembleTbl ℓ Pt w) (fun o v => 1377 * (AOp).cost o + 1377 * s o v) 7 111 N (fun _ => 62) :=
  singleTbl_bnd_un (supp ℓ Pt w)
    (fun v => by show spqrExtra ≤ 1377 * 6 + 1377 * s .spqrAssembleMsg v; unfold spqrExtra; omega)
    (by omega) le_rfl le_rfl (spqrFin_length w) (fun _ _ hd ho => wideSum_spqrFin hw hN hwN (by omega) ho)

end Table
end Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
