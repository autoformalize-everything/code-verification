/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBeConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline `spqrStateJoin` entry (lane L1c) -/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Ty AtomicPureOp atomicSig atomicPureOps B U32 U64 spqrParamsT spqrVnT
  spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT spqrStatePartsT spqrParamsOfV spqrVnOfV
  spqrDirOfV spqrChainOfV joinSpqrPrev spqrJoinEval)
open _root_.CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB ChainEpochPB ChainPB)
open _root_.CryptoVerification.LibsignalSpqrV1.Proto (encodeVarintAux encodeVarint encodeKey
  encodeUint32Field encodeUint64Field encodeInt32Field encodeBytesField encodeBytesUncond
  encodeMessage encodeOptMessage encodeRepeatedMessage WireType)
open Interface (Repr)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open MacroWord.Nav (fits_mono)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open InlineWordOps (encode_bytes_length)
open InlineConvOps (castCodBase)
open InlineScalarOps (blob_word)
open InlineBeConvOps (toBEBytes4_eq)
open Templates.BytesOps (enc_len)
open Templates.WrapPreKey (VSpec)
open Templates.SpqrStateJoin (leb leb_facts sext32 be4 ParamsData VnData PrevEntry DirData LinkData
  ChainData PartsData encU32Field encI32Field encU64Field encBytesUncond encBytesField encSubMsg
  encParamsRaw encOptParams encVnRaw encOptVn encPrev encDirRaw encOptDir encLinkRaw encLinks
  encChainRaw encOptChain encOptV1 encJoinRaw spqrJoinCap dirExtra linkExtra chExtra vnExtra
  v1Extra spqrJoinExtra U32At U64At BytesAt OptAt ListAt ParamsAt DirAt PartsAt encJoinRaw_len_bound
  spqrJoinFin spqrJoinFin_length spqrJoin_detTB)
open AutoCompileMiscInline (singleTbl_OK)
open CompileRegimeInline (unaryProPreDetTB_both singleTbl_OKT singleTbl_bnd_un vspec_unique
  vspec_singleton vspec_cons finPost_of_join)

local notation "B8" => BitVec 8
local notation "B32" => BitVec 32
local notation "B64" => BitVec 64

public section
@[expose] def paramsDataOf (p : B32 × B32) : ParamsData := (p.1.toNat, p.2.toNat)
@[expose] def vnDataOf (vn : List B8 × B32 × B32 × Option (B32 × B32)) : VnData :=
  (vn.1, vn.2.1.toNat, vn.2.2.1.toNat, vn.2.2.2.map paramsDataOf)
@[expose] def prevEntryDataOf (e : B32 × BitVec 256) : PrevEntry := (e.1.toNat, e.2)
@[expose] def dirDataOf (d : B32 × List B8 × List (B32 × BitVec 256) × List B8) : DirData :=
  (d.1.toNat, d.2.1, d.2.2.1.map prevEntryDataOf, d.2.2.2)
@[expose] def linkDataOf (lk : Option (B32 × List B8 × List (B32 × BitVec 256) × List B8) ×
    Option (B32 × List B8 × List (B32 × BitVec 256) × List B8)) : LinkData :=
  (lk.1.map dirDataOf, lk.2.map dirDataOf)
@[expose] def chainDataOf (ch : B32 × B64 ×
    List (Option (B32 × List B8 × List (B32 × BitVec 256) × List B8) ×
      Option (B32 × List B8 × List (B32 × BitVec 256) × List B8)) ×
    List B8 × B64 × Option (B32 × B32)) : ChainData :=
  (ch.1.toNat, ch.2.1.toNat, ch.2.2.1.map linkDataOf, ch.2.2.2.1, ch.2.2.2.2.1.toNat, ch.2.2.2.2.2.map paramsDataOf)
@[expose] def partsDataOf {ℓ : Nat} {Pt : Type} (v : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : PartsData :=
  (v.1, v.2.1.map vnDataOf, v.2.2.map chainDataOf)
end

section WireBridge

private theorem trunc8_or_0x80 (v : B64) : (v.truncate 8 ||| 0x80#8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (v.toNat % 128 + 128) % 256 = v.toNat % 128 + 128 := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_or, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show 128 % 256 = 128 by decide, hm]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases hi : i < 8
  · interval_cases i <;> (simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; try omega)
  · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt v.toNat (by decide : 256 > 0)) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 128 < 256) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega) hp)]; rfl

private theorem encodeVarintAux_vspec : ∀ (fuel : Nat) (v : B64), v.toNat < 128 ^ (fuel + 1) → VSpec v.toNat (encodeVarintAux fuel v)
  | 0, v, hv => by
    rw [encodeVarintAux, show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
    exact vspec_singleton (by simpa using hv)
  | fuel + 1, v, hv => by
    rw [encodeVarintAux]; by_cases hlt : v.toNat < 128
    · rw [ite_eq_left (BitVec.lt_def.mpr hlt), show v.truncate 8 = BitVec.ofNat 8 v.toNat from BitVec.eq_of_toNat_eq (by simp)]
      exact vspec_singleton hlt
    · rw [ite_eq_right (fun h => hlt (BitVec.lt_def.mp h)), trunc8_or_0x80]
      have hsh : (v >>> 7).toNat = v.toNat / 128 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact vspec_cons (by omega) (by simp; omega) (hsh ▸ encodeVarintAux_vspec fuel (v >>> 7) (by rw [hsh]; rw [Nat.pow_succ'] at hv; omega))

public theorem encodeVarint_eq_leb (v : B64) : encodeVarint v = leb v.toNat :=
  vspec_unique (encodeVarintAux_vspec 10 v (lt_trans v.isLt (by decide))) (leb_facts v.toNat).1

private theorem signExtend_32_64_toNat (v : B32) : (v.signExtend 64).toNat = sext32 v.toNat := by
  have hi : (v.signExtend 64).toInt = v.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have := v.isLt; have := (v.signExtend 64).isLt; simp only [BitVec.toInt] at hi; unfold sext32; split_ifs at hi ⊢ <;> omega

private theorem joinSpqrPrev_eq (entries : List (B32 × BitVec 256)) (tail : List B8) :
    joinSpqrPrev entries tail = encPrev (entries.map prevEntryDataOf) tail := by
  unfold joinSpqrPrev encPrev; rw [List.flatMap_map]; congr 1
  refine List.flatMap_congr fun ⟨idx, _⟩ _ => ?_
  have hb (sh : Nat) : idx.extractLsb' sh 8 = BitVec.ofNat 8 ((idx.toNat / 2 ^ sh) % 256) :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])
  dsimp only [prevEntryDataOf]; rw [toBEBytes4_eq, hb 24, hb 16, hb 8, hb 0]; simp only [be4, Nat.pow_zero, Nat.div_one]; rfl

private theorem bv_ne_zero_beq {n : Nat} {v : BitVec n} (hv : v.toNat ≠ 0) : (v == BitVec.ofNat n 0) = false :=
  beq_eq_false_iff_ne.mpr fun h => hv (by rw [h]; simp)

private theorem encodeKey_eq (k : Nat) (wt : WireType) (tb : B8)
    (h : (((BitVec.ofNat 32 k <<< 3) ||| wt.toU32).zeroExtend 64).toNat = tb.toNat ∧ tb.toNat < 128) :
    encodeKey (BitVec.ofNat 32 k) wt = [tb] := by
  unfold encodeKey; rw [encodeVarint_eq_leb, h.1, vspec_unique (leb_facts tb.toNat).1 (vspec_singleton h.2), BitVec.ofNat_toNat]; rfl

private theorem encodeU32_eq {tag : B32} {tb : B8} (htag : encodeKey tag .varint = [tb]) (v : B32) :
    encodeUint32Field tag v = encU32Field tb v.toNat := by
  unfold encodeUint32Field encU32Field; by_cases hv : v.toNat = 0
  · rw [show v = 0#32 from BitVec.eq_of_toNat_eq hv]; simp
  · have hze : (v.zeroExtend 64).toNat = v.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans v.isLt (by decide))]
    simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, hze]

private theorem encodeU64_eq {tag : B32} {tb : B8} (htag : encodeKey tag .varint = [tb]) (v : B64) :
    encodeUint64Field tag v = encU64Field tb v.toNat := by
  unfold encodeUint64Field encU64Field; by_cases hv : v.toNat = 0
  · rw [show v = 0#64 from BitVec.eq_of_toNat_eq hv]; simp
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb]

private theorem encodeI32_eq {tag : B32} {tb : B8} (htag : encodeKey tag .varint = [tb]) (v : B32) :
    encodeInt32Field tag v = encI32Field tb v.toNat := by
  unfold encodeInt32Field encI32Field; by_cases hv : v.toNat = 0
  · rw [show v = 0#32 from BitVec.eq_of_toNat_eq hv]; simp
  · simp [bv_ne_zero_beq hv, hv, htag, encodeVarint_eq_leb, signExtend_32_64_toNat]

private theorem encodeBytesField_eq {tag : B32} {tb : B8} (htag : encodeKey tag .lengthDelimited = [tb]) (bs : List B8) :
    encodeBytesField tag bs = encBytesField tb bs := by
  unfold encodeBytesField encodeBytesUncond encBytesField encBytesUncond; rw [htag, encodeVarint_eq_leb]; rfl

private theorem encodeMessage_eq {M : Type} (encRaw : M → List B8) {tag : B32} {tb : B8}
    (htag : encodeKey tag .lengthDelimited = [tb]) (m : M) : encodeMessage encRaw tag m = encSubMsg tb (encRaw m) := by
  unfold encodeMessage encSubMsg; dsimp only; rw [htag, encodeVarint_eq_leb]; rfl

private theorem foldr_append_eq_flatMap {α β : Type} (f : α → List β) : ∀ xs : List α, xs.foldr (fun x acc => f x ++ acc) [] = xs.flatMap f
  | [] => rfl | _ :: tl => by simp only [List.foldr_cons, List.flatMap_cons, foldr_append_eq_flatMap f tl]

private theorem encodeOptParams_eq {ℓ : Nat} {Pt : Type} {tag : B32} {tb : B8}
    (htag : encodeKey tag .lengthDelimited = [tb]) (cp? : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) :
    encodeOptMessage ChainParamsPB.encodeRaw tag (cp?.map spqrParamsOfV) = encOptParams tb (cp?.map paramsDataOf) := by
  cases cp? with
  | none => rfl
  | some p => simp only [Option.map_some, encodeOptMessage, encOptParams, encodeMessage_eq _ htag,
      ChainParamsPB.encodeRaw, spqrParamsOfV, paramsDataOf, encParamsRaw,
      encodeU32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)), encodeU32_eq (encodeKey_eq 2 .varint 0x10#8 (by decide))]

private theorem encodeOptDir_eq {ℓ : Nat} {Pt : Type} {tag : B32} {tb : B8}
    (htag : encodeKey tag .lengthDelimited = [tb]) (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    encodeOptMessage EpochDirectionPB.encodeRaw tag (d?.map spqrDirOfV) = encOptDir tb (d?.map dirDataOf) := by
  cases d? with
  | none => rfl
  | some d => simp only [Option.map_some, encodeOptMessage, encOptDir, encodeMessage_eq _ htag,
      EpochDirectionPB.encodeRaw, spqrDirOfV, dirDataOf, encDirRaw,
      encodeU32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)),
      encodeBytesField_eq (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide)),
      encodeBytesField_eq (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)), joinSpqrPrev_eq]

private theorem spqrJoinEval_eq {ℓ : Nat} {Pt : Type} (v : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    spqrJoinEval v = (encJoinRaw (partsDataOf v)).take spqrJoinCap := by
  obtain ⟨v1?, vn?, ch?⟩ := v; unfold spqrJoinEval partsDataOf encJoinRaw spqrJoinCap; dsimp only
  congr 1; congr 1
  · congr 1
    · cases vn? with
      | none => rfl
      | some vn =>
        rw [Option.map_some, Option.map_some]; dsimp only [encodeOptMessage, encOptVn]
        rw [encodeMessage_eq _ (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide))]
        simp only [VersionNegotiationPB.encodeRaw, spqrVnOfV, vnDataOf, encVnRaw,
          encodeBytesField_eq (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide)),
          encodeI32_eq (encodeKey_eq 2 .varint 0x10#8 (by decide)),
          encodeI32_eq (encodeKey_eq 3 .varint 0x18#8 (by decide)),
          encodeOptParams_eq (encodeKey_eq 4 .lengthDelimited 0x22#8 (by decide))]
    · cases ch? with
      | none => rfl
      | some ch =>
        rw [Option.map_some, Option.map_some]; dsimp only [encodeOptMessage, encOptChain]
        rw [encodeMessage_eq _ (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide))]
        simp only [ChainPB.encodeRaw, spqrChainOfV, chainDataOf, encChainRaw,
          encodeI32_eq (encodeKey_eq 1 .varint 0x08#8 (by decide)),
          encodeU64_eq (encodeKey_eq 2 .varint 0x10#8 (by decide)),
          encodeBytesField_eq (encodeKey_eq 4 .lengthDelimited 0x22#8 (by decide)),
          encodeU64_eq (encodeKey_eq 5 .varint 0x28#8 (by decide)),
          encodeOptParams_eq (encodeKey_eq 6 .lengthDelimited 0x32#8 (by decide))]
        congr 2; congr 1; congr 1; congr 1; unfold encodeRepeatedMessage encLinks
        rw [foldr_append_eq_flatMap, List.flatMap_map, List.flatMap_map]
        refine List.flatMap_congr fun ⟨_, _⟩ _ => by
          simp only [encodeMessage_eq _ (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)),
            ChainEpochPB.encodeRaw, linkDataOf, encLinkRaw,
            encodeOptDir_eq (encodeKey_eq 1 .lengthDelimited 0x0a#8 (by decide)),
            encodeOptDir_eq (encodeKey_eq 2 .lengthDelimited 0x12#8 (by decide))]
  · cases v1? with
    | none => rfl
    | some _ => simp only [encOptV1, encodeMessage_eq id (encodeKey_eq 3 .lengthDelimited 0x1a#8 (by decide)), encBytesUncond, id_eq]; rfl

end WireBridge

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _
local notation "AOp" => atomicPureOps ℓ Pt

@[expose] public def codeSpqrStateJoin (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrJoinFin w dst oF)

private theorem u32At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : B32}
    (h : Repr w sE hb hp m0 (U32 (ℓ := ℓ) (Pt := Pt)) v ptr) : U32At hp m0 ptr v.toNat :=
  let ⟨_, hval⟩ := blob_word (L := 32) (by decide) (by omega) rfl h; ⟨by omega, v.isLt, hval.symm⟩

private theorem u64At_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) {v : B64}
    (h : Repr w sE hb hp m0 (U64 (ℓ := ℓ) (Pt := Pt)) v ptr) : U64At hp m0 ptr v.toNat :=
  let ⟨_, hval⟩ := blob_word (L := 64) (by decide) hw rfl h; ⟨by omega, v.isLt, hval.symm⟩

private theorem bytesAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {k : ℕ+} {bs : List B8}
    (h : Repr w sE hb hp m0 (B (ℓ := ℓ) (Pt := Pt) k) bs ptr) : BytesAt w hb hp m0 ptr bs :=
  ⟨h.2.2, encode_bytes_length bs ▸ h.2.1⟩

private theorem optAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {t : Ty (atomicSig ℓ Pt)}
    {α : Type} {f : t.denote → α} {P : Nat → α → Prop} (hP : ∀ x p, Repr w sE hb hp m0 t x p → P p (f x)) :
    ∀ o? : Option t.denote, Repr w sE hb hp m0 (.opt t) o? ptr → OptAt P hp m0 ptr (o?.map f)
  | none, h => h
  | some x, ⟨hpos, _, hlt, hx⟩ => ⟨hpos, by omega, hP x _ hx⟩

private theorem listAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} {t : Ty (atomicSig ℓ Pt)}
    {α : Type} {f : t.denote → α} {P : Nat → α → Prop} (hP : ∀ x p, Repr w sE hb hp m0 t x p → P p (f x))
    (xs : List t.denote) (h : Repr w sE hb hp m0 (.list t) xs ptr) : ListAt P w hp m0 ptr (xs.map f) := by
  obtain ⟨_, _, hhi, hlen, hflen, hcells⟩ := h
  refine ⟨by omega, by simp [hlen], by simpa using hflen, fun k hk => ?_⟩
  simp only [List.length_map] at hk; obtain ⟨_, hc_hi, hrc⟩ := hcells k hk
  exact ⟨by omega, by simp only [List.getElem_map]; exact hP xs[k] _ hrc⟩

private theorem paramsAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (pm : (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) (h : Repr w sE hb hp m0 (spqrParamsT (ℓ := ℓ) (Pt := Pt)) pm ptr) :
    ParamsAt hp m0 ptr (paramsDataOf pm) :=
  let ⟨_, _, hhi, h1, h2⟩ := h; ⟨by omega, u32At_of_repr ℓ Pt hw h1, u32At_of_repr ℓ Pt hw h2⟩

private theorem dirAt_of_repr {w hb hp ptr : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (h : Repr w sE hb hp m0 (spqrDirT (ℓ := ℓ) (Pt := Pt)) d ptr) :
    DirAt w hb hp m0 ptr (dirDataOf d) := by
  obtain ⟨_, _, hp_hi, rCtr, _, _, hp1_hi, rNext, _, _, hp2_hi, rEnt, rTail⟩ := h
  exact ⟨_, _, by omega, by omega, by omega, rfl, rfl, u32At_of_repr ℓ Pt hw rCtr, bytesAt_of_repr ℓ Pt rNext,
    listAt_of_repr ℓ Pt (fun _ _ ⟨_, _, hhi, h1, h2⟩ => ⟨by omega, u32At_of_repr ℓ Pt hw h1, h2.2.2⟩) d.2.2.1 rEnt,
    bytesAt_of_repr ℓ Pt rTail⟩

private theorem extract_partsAt {w fp hp hb dst : Nat} {m0 : Nat → Nat} (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb)
    (hbh : hb ≤ hp) (v : ((AOp).dom .spqrStateJoin).denote) (hR : Repr w sE hb hp m0 ((AOp).dom .spqrStateJoin) v (m0 (fp + (dst + 1)))) :
    PartsAt w fp hp hb dst m0 (partsDataOf v) := by
  obtain ⟨_, _, hp0_hi, rV1, _, _, hp1_hi, rVn, rCh⟩ := hR
  refine ⟨hdst, hbh, _, _, by omega, by omega, rfl, rfl,
    by simpa [partsDataOf] using optAt_of_repr ℓ Pt (f := id) (fun _ _ => bytesAt_of_repr ℓ Pt) v.1 rV1,
    optAt_of_repr ℓ Pt (fun vn _ ⟨_, _, hp_hi, rAuth, _, _, hp1_hi, rDir, _, _, hp2_hi, rMin, rCp⟩ =>
      ⟨_, _, by omega, by omega, by omega, rfl, rfl, bytesAt_of_repr ℓ Pt rAuth,
        u32At_of_repr ℓ Pt hw rDir, u32At_of_repr ℓ Pt hw rMin,
        optAt_of_repr ℓ Pt (fun pm _ => paramsAt_of_repr ℓ Pt hw pm) vn.2.2.2 rCp⟩) v.2.1 rVn,
    optAt_of_repr ℓ Pt (fun ch _ ⟨_, _, hp_hi, rDir, _, _, hp1_hi, rCe, _, _, hp2_hi, rLks, _, _, hp3_hi, rNr, _, _, hp4_hi, rSe, rCp⟩ =>
      ⟨_, _, _, _, by omega, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl,
        u32At_of_repr ℓ Pt hw rDir, u64At_of_repr ℓ Pt hw rCe,
        listAt_of_repr ℓ Pt (fun lk _ ⟨_, _, hhi, h1, h2⟩ =>
          ⟨by omega, optAt_of_repr ℓ Pt (fun d _ => dirAt_of_repr ℓ Pt hw d) lk.1 h1,
            optAt_of_repr ℓ Pt (fun d _ => dirAt_of_repr ℓ Pt hw d) lk.2 h2⟩) ch.2.2.1 rLks,
        bytesAt_of_repr ℓ Pt rNr, u64At_of_repr ℓ Pt hw rSe,
        optAt_of_repr ℓ Pt (fun pm _ => paramsAt_of_repr ℓ Pt hw pm) ch.2.2.2.2.2 rCp⟩) v.2.2 rCh⟩

omit [BitCodec Pt] in
private theorem wideSum_spqrJoinFin {N w dst o : Nat} (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 4221 ≤ N) : wideSum N (spqrJoinFin w dst o) ≤ 40 := by widesum_auto

omit [BitCodec Pt] in
private theorem prevEntries_io_ge : ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
    2000 * es.length ≤ 1377 * (es.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | _ :: tl => by
    have := prevEntries_io_ge tl
    rw [List.length_cons, List.map_cons, List.sum_cons, show (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io _ = 3 from rfl]; omega

omit [BitCodec Pt] in
private theorem optDir_io_ge (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    1277 + (d?.map dirDataOf).elim 100 dirExtra ≤ 1377 * (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? := by
  cases d? with
  | none => change 1277 + 100 ≤ 1377 * 1; omega
  | some d =>
    obtain ⟨_, next, entries, tail⟩ := d; have := prevEntries_io_ge ℓ Pt entries
    change 1277 + (40 * next.length + 2000 * (entries.map prevEntryDataOf).length + 4000) ≤
      1377 * (1 + (1 + 1 + (1 + ((next.length + 31) / 32 + 1) +
        (1 + (1 + (entries.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum) + ((tail.length + 31) / 32 + 1)))))
    rw [List.length_map]; omega

omit [BitCodec Pt] in
private theorem links_io_ge : ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
    1200 * lks.length + ((lks.map linkDataOf).map linkExtra).sum ≤ 1377 * (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum
  | [] => by simp
  | ⟨s?, r?⟩ :: tl => by
    have := links_io_ge tl; have := optDir_io_ge ℓ Pt s?; have := optDir_io_ge ℓ Pt r?
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hlk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) =
        1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? := rfl
    have hle : linkExtra (linkDataOf (s?, r?)) = 1800 + (s?.map dirDataOf).elim 100 dirExtra + (r?.map dirDataOf).elim 100 dirExtra := by
      cases s? <;> cases r? <;> rfl
    rw [hlk, hle]; omega

omit [BitCodec Pt] in
private theorem spqrJoinExtra_le_io (v : ((AOp).dom .spqrStateJoin).denote) :
    spqrJoinExtra (partsDataOf v) ≤ 1377 * 11200 + 1377 * (AOp).ioW .spqrStateJoin v := by
  rcases v with ⟨v1?, vn?, ch?⟩
  have hdom_le : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) ≤ (AOp).ioW .spqrStateJoin (v1?, vn?, ch?) := Nat.le_add_right _ _
  have hv1 : v1Extra v1? ≤ 1000 + 1377 * (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? := by
    cases v1? with | none => simp [v1Extra, Ty.io] | some bs => change 40 * bs.length + 1000 ≤ 1000 + 1377 * (1 + ((bs.length + 31) / 32 + 1)); omega
  have hvn : vnExtra (vn?.map vnDataOf) ≤ 3000 + 1377 * (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? := by
    cases vn? with
    | none => simp [vnExtra, Ty.io]
    | some vn =>
      obtain ⟨auth, _, _, cp?⟩ := vn
      change 40 * auth.length + 3000 ≤ 3000 + 1377 * (1 + (1 + ((auth.length + 31) / 32 + 1) +
        (1 + 1 + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?)))); omega
  have hch : chExtra (ch?.map chainDataOf) ≤ 5000 + 1377 * (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? := by
    cases ch? with
    | none => simp [chExtra, Ty.io]
    | some ch =>
      obtain ⟨_, _, lks, nr, _, cp?⟩ := ch
      have := links_io_ge ℓ Pt lks
      change 40 * nr.length + 1200 * (lks.map linkDataOf).length + ((lks.map linkDataOf).map linkExtra).sum + 5000 ≤
        5000 + 1377 * (1 + (1 + 1 + (1 + 1 + (1 + (1 + (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum) +
          (1 + ((nr.length + 31) / 32 + 1) + (1 + 1 + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io cp?))))))
      rw [List.length_map]; omega
  have hparts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, vn?, ch?) =
      1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
        (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? + (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch?) := rfl
  dsimp only [partsDataOf, spqrJoinExtra]; omega

@[expose] public def spqrStateJoinOp (w : Nat) : InlineOp AOp .spqrStateJoin where
  code := codeSpqrStateJoin w; len := (· + 4221); req := opReq; x v := spqrJoinExtra (partsDataOf v)

private theorem spqrStateJoin_both (w B : Nat) (hw : 64 ≤ w) :
    (spqrStateJoinOp ℓ Pt w).OK w sE B ∧ InlineOp.OKT w sE B (spqrStateJoinOp ℓ Pt w) :=
  unaryProPreDetTB_both (spqrJoinFin w) 4221 (spqrJoinFin_length w) (fun v => spqrJoinExtra (partsDataOf v))
    fun {_} {spec} _ _ {M} _ dst _ oF hb q0 fp hp f0 m0 v hrm hblk _ hdr hbh hfit hR => by
      have L := extract_partsAt ℓ Pt hw (by omega) hbh v hR
      have hlen_bnd := encJoinRaw_len_bound L
      obtain ⟨g, hg⟩ := spqrJoin_detTB (spec := spec) (M := M) dst oF hblk fp hp hb m0 q0 f0 (partsDataOf v) L hw (by omega) hfit
      set out := (encJoinRaw (partsDataOf v)).take spqrJoinCap
      have hout_le : out.length ≤ (encJoinRaw (partsDataOf v)).length := by dsimp only [out]; rw [List.length_take]; omega
      have hev : sE (.bytes 32) (castCodBase (tc := (AOp).cod .spqrStateJoin) (c := .bytes 32) rfl ((AOp).eval .spqrStateJoin v)) =
          BitCodec.encode out := by change BitCodec.encode (spqrJoinEval v) = BitCodec.encode out; rw [spqrJoinEval_eq]
      exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc ⟨hJ, htb⟩ =>
        ⟨finPost_of_join (t := (AOp).cod .spqrStateJoin) (cb := .bytes 32) rfl _
          hev (enc_len out) (by omega) (by omega) (fits_mono hfit (by omega)) hc hJ, htb⟩) le_rfl⟩

@[expose] public def atomicSpqrStateJoinTbl (w : Nat) : InlineTbl AOp
  | .spqrStateJoin => some (spqrStateJoinOp ℓ Pt w) | _ => none

omit [BitCodec Pt] in
private theorem supp (w : Nat) (o : AtomicPureOp) (io : InlineOp AOp o) (h : atomicSpqrStateJoinTbl ℓ Pt w o = some io) :
    ∃ heq : o = .spqrStateJoin, heq ▸ io = spqrStateJoinOp ℓ Pt w := by
  cases o with | spqrStateJoin => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

public theorem atomicSpqrStateJoinTbl_OK (w B : Nat) (hw : 64 ≤ w) : (atomicSpqrStateJoinTbl ℓ Pt w).OK w sE B :=
  singleTbl_OK (supp ℓ Pt w) (spqrStateJoin_both ℓ Pt w B hw).1
public theorem atomicSpqrStateJoinTbl_OKT (w B : Nat) (hw : 64 ≤ w) : InlineTbl.OKT w sE B (atomicSpqrStateJoinTbl ℓ Pt w) :=
  singleTbl_OKT (supp ℓ Pt w) (spqrStateJoin_both ℓ Pt w B hw).2
omit [BitCodec Pt] in
public theorem atomicSpqrStateJoinTbl_covers_spqrStateJoin (w : Nat) : (atomicSpqrStateJoinTbl ℓ Pt w).Covers .spqrStateJoin :=
  Option.some_ne_none _
omit [BitCodec Pt] in
public theorem atomicSpqrStateJoinTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((AOp).dom o).denote → Nat)
    (hs : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true → (AOp).ioW o v ≤ s o v) :
    TblBnd (atomicSpqrStateJoinTbl ℓ Pt w) (fun o v => 1377 * (AOp).cost o + 1377 * s o v) 7 4221 N (fun _ => 40) :=
  singleTbl_bnd_un (supp ℓ Pt w)
    (fun v => by
      have := hs .spqrStateJoin v rfl; have := spqrJoinExtra_le_io ℓ Pt v
      change spqrJoinExtra (partsDataOf v) ≤ 1377 * 11200 + 1377 * s .spqrStateJoin v; omega)
    (by omega) le_rfl le_rfl (spqrJoinFin_length w) (fun _ _ hd ho => wideSum_spqrJoinFin hw hN hwN (by omega) ho)

end Table
end Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
