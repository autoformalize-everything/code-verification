/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsSimBase

/-!
# SessionTouchedSliceFsCodecs — clamped/flat sLayPt deserializers and wireOtccaChalSerCode_serFOKT

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs

open OracleComp OracleSpec
open CryptoVerification.E2E.RAM (WireG)
open SessionPrim (sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  packBits wordsFor)
open _root_.ReductionDsl (B OTCCATag PlainT Sig Ty U64 atomicSig fitBytesN wireOtccaTargetIface
  wireSignalHdrT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open RamLib.Instr (condHolds goto_data)
open RamLib.Spec (BlockAt)
open Compile.ExprCompile (blockAt_cast)
open Compile.Interface (BlobAt ValFitsW numRegs regFp regHp)
open Compile.MacroExtDet (det_straight)
open Compile.MacroWord.LoopV (loopT)
open Compile.MacroWord.Nav (fits_mono navCode navCode_data
  navCode_safe navFrom navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_regs)
open Compile.MacroWord.Ser (iteC iteC_parts sEnc)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.Phase (regC regT regX)
open Compile.Prims (Safe SafeAll exec execs)
open Compile.QueryG (regQ writeWords_below)
open Compile.Templates.Common (block_mono)
open Native.Bits (bitsAt_zero_iff)
open Native.BitsRdBase (wordsFor_mono)
open Native.BitsWr (WrInv fits_of_le_w lenR_ne loopC_parts rdBitN_data
  rdBitN_safe wordsFor_lt wrInv_init)
open Native.Code (blobLen loopC putBit putBit_length rdBit wrConst)
open Native.DesCost (ndesTD)
open Native.DesI (NScratch)
open Native.Layout (layEnc)
open Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Native.PqLay (aEnc)
open Native.SerI (NSerI NSerPre SerKeepN nserPre_after_nav
  nserPre_after_post nserPrefixed nwSerCode wrConstSeq wrConstSeq_length wrPre_goto wrPre_mono)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (adm vector_bv8_length)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode sLayPtDesLen
  sLayPt_layOK sLayPt_layW)
open Native.SessQuerySer (flatSer_time_le flatTimeConst regQ_ge13
  sEnc_eq_aEnc tyFlat)
open Compile.Touched.Basic (BlockTouched InstrTouchedBelow
  InstrsTouchedBelow blockExitsTouched_seq_of_left simple_blockTouched)
open Compile.Touched.MacroWord (DetBT SerFOKT detBT_ite_false
  detBT_ite_true detBT_loopK detBT_point detBT_seq detBT_vac navCode_instrsTouchedBelow
  navCode_isSimpleAll)
open Compile.Touched.Native (DesFOKNT NSerIT ndes_desFOKNT
  nserPrefixed_t nwSer_serFOKT_of rdBit_instrsTouchedBelow_rN wrBit_detBT)
open Compile.Touched.Queries (sessFlatSer_t)
open Fig8ChallCodecs (clampNat)
open FsCodeDefs (copyBitsFromBlob copyBitsFromBlob_length
  wireByte66Step wireByte66Step_length wireBytesVec66SerCode wireBytesVec66SerCode_length
  wireOtccaChalSerCode wireOtccaChalSerLen)
open FsSimBase (flatDesConst nserProd66 sLayPt_desFOKN_flat sLayPt_flat_cost
  wireBytesVec66_det wireOtccaChalNSer wireOtccaChalNSer_bits wireOtccaChalTSer)
open FsWireSurj (wireOtccaSurj)
open SessionTouchedSlices (detBT_straightN)

/-! ## §1. Flat `sLayPt` Deserializer (`DesFOKNT`) and `wireOtccaChalSerCode_serFOKT` -/

section ClampedAndWireCodecs

section SpecCodecs

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Monotone `tD` weakening on `DesFOKNT`. -/
theorem desFOKNT_mono_tD {S : Sig} {w : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD tD' : ℕ → ℕ}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (hle : ∀ bs v, In bs v → tD bs.length ≤ tD' bs.length) :
    DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD' In := by
  refine ⟨fun pre bs v hv => ?_, fun pre bs v hv => ?_⟩
  · obtain ⟨g, hg⟩ := h.1 pre bs v hv
    have hm := hle bs v hv
    exact ⟨g, block_mono hg
      (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fits_mono h7 (by omega)⟩)
      (fun _ _ _ _ _ ⟨r, a, b, m, q, k⟩ => ⟨r, a, b.trans (Nat.add_le_add_left hm _), m, q, k⟩) hm⟩
  · have hm := hle bs v hv
    exact (h.2 pre bs v hv).mono
      (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fits_mono h7 (by omega)⟩)
      (fun _ _ _ => by omega)

/-- **Flat `DesFOKNT` wrapper** around `sLayPtDesCode`: upgrades `FsSimBase.sLayPt_desFOKN_flat`
via `Native.ndes_desFOKNT` (`≤ 66 * bs.length + flatDesConst t + w + 16`). -/
theorem sLayPt_desFOKNT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hfl : tyFlat t = true)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (Keep : Fin numRegs → Prop)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ regX)
    (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      66 * bs.length + flatDesConst t + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX Keep t tD In := by
  refine ⟨sLayPt_desFOKN_flat hw hPt t ha hfl M p o hb Keep hKeep tD In hIn hc, ?_⟩
  exact (ndes_desFOKNT (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
    o hb regC regQ regT regX Keep tD In nwRegs_regC_regQ regX_ne_regHp hKeep
    (fun bs v hv => by
      obtain ⟨hbs, hvf, hbd⟩ := hIn bs v hv
      have hcost := sLayPt_flat_cost (ℓ := ℓ) (Pt := Pt) hw t (adm_noTbl t ha) hfl v
      rw [← hbs] at hcost
      exact ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf, by omega⟩)
    hc).2

end SpecCodecs

private theorem encode_list_cons {α : Type} [BitCodec α] (b : α) (tl : List α) :
    BitCodec.encode (b :: tl) = true :: (BitCodec.encode b ++ BitCodec.encode tl) := by
  simp [BitCodec.encode, _root_.MainSecurity.instBitCodecList.encodeList]

private theorem list_bv8_encode_length (ad : List (BitVec 8)) :
    (BitCodec.encode ad).length = 9 * ad.length + 1 := by
  induction ad with
  | nil => rfl
  | cons b tl ih =>
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, List.length_cons, List.length_append, hb, ih]
      simp only [List.length_cons]; omega

private theorem list_bv8_encode_slice? :
    ∀ (ad : List (BitVec 8)) (j : ℕ) (_hj : j < ad.length) (t : ℕ) (_ht : t < 8),
      (BitCodec.encode ad)[9 * j + 1 + t]? = (BitCodec.encode ad[j])[t]?
  | [], _, hj, _, _ => nomatch hj
  | b :: tl, 0, _, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, show 9 * 0 + 1 + t = t + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]
      rfl
  | b :: tl, j + 1, hj, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      have hj' : j < tl.length := by simp at hj; omega
      rw [encode_list_cons, show 9 * (j + 1) + 1 + t = (8 + (9 * j + 1 + t)) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
      simp only [hb, Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact list_bv8_encode_slice? tl j hj' t ht

private theorem list_bv8_encode_slice (ad : List (BitVec 8)) (j : ℕ) (hj : j < ad.length)
    (t : ℕ) (ht : t < 8) :
    (BitCodec.encode ad)[9 * j + 1 + t]'(by rw [list_bv8_encode_length]; omega) =
      (BitCodec.encode ad[j])[t]'(by rw [encode_bitVec_length]; exact ht) := by
  have h := list_bv8_encode_slice? ad j hj t ht
  rw [List.getElem?_eq_getElem (by rw [list_bv8_encode_length]; omega),
      List.getElem?_eq_getElem (by rw [encode_bitVec_length]; exact ht)] at h
  exact Option.some.inj h

private def fit66Chunk (ad : List (BitVec 8)) (j : ℕ) : List Bool :=
  if h : j < ad.length then BitCodec.encode ad[j] else List.replicate 8 false

private theorem blob_len' {w : ℕ} {lenR : Fin numRegs} {m0 : ℕ → ℕ} {r0 : Fin numRegs → ℕ}
    {acc bs new : List Bool} {hb hp x k : ℕ} {c : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hW : WrInv w lenR m0 r0 acc new k c)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC)
    (hFx : Fits w x) (hN : c.data.regs rN = x + 1) :
    SafeAll w blobLen c ∧ WrInv w lenR m0 r0 acc new k (execs blobLen c) ∧
    (execs blobLen c).data.regs rD = bs.length ∧
    ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
  have hBl3 := hBl.2.2.1
  have hx : c.data.mem x = bs.length := by
    rw [hW.mem, writeWords_below _ _ _ (by omega)]; exact hBl.1
  have hr : ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := fun i hi => by
    simp [blobLen, exec, hi]
  refine ⟨?_, hW.congr h13 (by simp [blobLen, exec]) (fun i _ _ _ h4 _ _ => hr i h4), ?_, hr⟩
  · simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, Nat.add_sub_cancel, and_true]
    exact hFx
  · simp [blobLen, exec, RAMBinOp.eval, hN, hW.pre.one, hx]

section Wire66Helpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "DBT" => DetBT (spec := spec) w M p

/-- Shared helper: straight-line `prep` setting `rT := b` followed by `putBit rC lenR false`,
updating `WrInv` and preserving `(rN, rSB, rI)`. -/
private theorem wrPrepPutBit_detBT {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {m0 : ℕ → ℕ} {r0 : Fin numRegs → ℕ} {acc new : List Bool}
    {rem nVal sbVal sbNext iVal B₀ o lP : ℕ} {b : Bool}
    {prep : List (RAMInstr numRegs)} (hlP : prep.length = lP)
    (hb : BlockAt p o (prep ++ putBit rC lenR false (o + lP)))
    (hCeil : r0 rC + wordsFor w (acc.length + new.length + 1) ≤ B₀)
    (hPrep : ∀ c, WrInv w lenR m0 r0 acc new (rem + 1) c →
      c.data.regs rN = nVal → c.data.regs rSB = sbVal → c.data.regs rI = iVal →
      SafeAll w prep c ∧ InstrsTouchedBelow B₀ prep c ∧
      WrInv w lenR m0 r0 acc new (rem + 1) (execs prep c) ∧
      (execs prep c).data.regs rT = (if b then 1 else 0) ∧
      (execs prep c).data.regs rN = nVal ∧ (execs prep c).data.regs rSB = sbNext ∧
      (execs prep c).data.regs rI = iVal) :
    ∃ g, DBT o (lP + 11)
      (fun c => WrInv w lenR m0 r0 acc new (rem + 1) c ∧
        c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
      g
      (fun _ c' => WrInv w lenR m0 r0 acc (new ++ [b]) rem c' ∧
        c'.data.regs rN = nVal ∧ c'.data.regs rSB = sbNext ∧ c'.data.regs rI = iVal)
      (lP + 11) (fun _ => B₀) := by
  obtain ⟨hbP, hbPut⟩ := blockAt_app hb hlP
  obtain ⟨_, hP⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + lP) hbPut
  have hP' := DetBT.len_eq hP (by simp [putBit_length] : _ = 11)
  have h1 := (detBT_straightN (spec := spec) (w := w) (M := M) (p := p) prep o lP
    (Pre := fun c => WrInv w lenR m0 r0 acc new (rem + 1) c ∧
      c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
    (B := fun _ => B₀) hbP (fun c ⟨hW, hN, hSB, hI⟩ => (hPrep c hW hN hSB hI).1)
    (fun c ⟨hW, hN, hSB, hI⟩ => (hPrep c hW hN hSB hI).2.1) hlP).mono
    (Q' := fun c c' => c' = execs prep c) (fun _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ => le_rfl) le_rfl
  have h12 := detBT_seq h1 hP'
    (fun c _ ⟨hW, hN, hSB, hI⟩ rfl => by
      obtain ⟨-, -, hW1, hT1, -⟩ := hPrep c hW hN hSB hI
      exact ⟨m0, r0, acc, new, rem, b, hW1, hT1⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ ⟨hW, hN, hSB, hI⟩ rfl => by
      obtain ⟨-, -, hW1, -⟩ := hPrep c hW hN hSB hI
      have hrC := hW1.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC, hW1.pre.len, List.length_append]; omega)
  refine ⟨_, h12.mono (fun _ h => h) (fun c _ ⟨hW, hN, hSB, hI⟩ ⟨rfl, hq2⟩ => ?_)
    (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨-, -, hW1, hT1, hN1, hSB1, hI1⟩ := hPrep c hW hN hSB hI
  obtain ⟨hW2, hR2⟩ := hq2 m0 r0 acc new rem b hW1 hT1
  exact ⟨hW2,
    (hR2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN1,
    (hR2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hSB1,
    (hR2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI1⟩

private theorem detBT_wrNil {lenR : Fin numRegs} {m0 : ℕ → ℕ} {r0 : Fin numRegs → ℕ}
    {acc new : List Bool} {rem nVal sbVal iVal B₀ o : ℕ} (hb0 : BlockAt p o []) :
    ∃ g, DBT o 0
      (fun c => WrInv w lenR m0 r0 acc new rem c ∧
        c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
      g
      (fun _ c' => WrInv w lenR m0 r0 acc (new ++ []) rem c' ∧
        c'.data.regs rN = nVal ∧ c'.data.regs rSB = sbVal ∧ c'.data.regs rI = iVal)
      0 (fun _ => B₀) :=
  ⟨id, (detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] o 0
    (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧
      c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
    (B := fun _ => B₀) hb0 (fun _ _ => trivial) (fun _ _ => trivial) rfl).mono
    (fun _ h => h) (fun _ _ ⟨hW, hN, hSB, hI⟩ _ => ⟨by simpa using hW, hN, hSB, hI⟩)
    (fun _ _ _ => le_rfl) le_rfl⟩

/-- `DetBT` for unrolled `copyBitsFromBlob lenR n`. -/
private theorem copyBitsFromBlob_detBT_uniform (hw : 0 < w)
    (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ) (hb hp x : ℕ) (bs : List Bool)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC) (hF : Fits w (x + 595))
    (acc : List Bool) (B₀ : ℕ) :
    ∀ (n oS : ℕ), BlockAt p oS (copyBitsFromBlob lenR n oS) →
      ∀ (sb : ℕ) (_hsb : sb + n ≤ bs.length) (_hsb594 : sb + n ≤ 594)
        (chunk : List Bool) (_hcL : chunk.length = n)
        (_hch : ∀ t (ht : t < n), bs[sb + t]'(by omega) = chunk[t]'(by omega))
        (new : List Bool) (rem iVal : ℕ)
        (_hCeil : r0 rC + wordsFor w (acc.length + new.length + n) ≤ B₀),
        ∃ gN, DBT oS (19 * n)
          (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          gN
          (fun _ c' => WrInv w lenR m0 r0 acc (new ++ chunk) rem c' ∧
            c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sb + n ∧ c'.data.regs rI = iVal)
          (19 * n) (fun _ => B₀)
  | 0, oS, hb0, sb, _, _, [], _, _, new, rem, iVal, _ => by
      simpa using detBT_wrNil (spec := spec) (w := w) (M := M) (p := p) (lenR := lenR)
        (m0 := m0) (r0 := r0) (acc := acc) (new := new) (rem := rem) (nVal := x + 1)
        (sbVal := sb) (iVal := iVal) (B₀ := B₀) hb0
  | 0, _, _, _, _, _, _ :: _, hcL, _, _, _, _, _ => nomatch hcL
  | _ + 1, _, _, _, _, _, [], hcL, _, _, _, _, _ => nomatch hcL
  | m + 1, oS, hbS, sb, hsb, hsb594, b0 :: tl, hcL, hch, new, rem, iVal, hCeil => by
      have htlL : tl.length = m := by simp at hcL; omega
      have hsb0 : sb < bs.length := by omega
      have hb0_eq : bs[sb]'hsb0 = b0 := by simpa using hch 0 (by omega)
      have hbS' : BlockAt p oS ((rdBit rN rSB ++ putBit rC lenR false (oS + 8)) ++
          copyBitsFromBlob lenR m (oS + 19)) := by
        simpa [copyBitsFromBlob, List.append_assoc] using hbS
      obtain ⟨hb1, hbRest⟩ := blockAt_app hbS'
        (by simp [rdBit, putBit_length] : (rdBit rN rSB ++ putBit rC lenR false (oS + 8)).length = 19)
      have hCeil1 : r0 rC + wordsFor w (acc.length + new.length + 1) ≤ B₀ :=
        le_trans (Nat.add_le_add_left (wordsFor_mono (by omega)) _) hCeil
      obtain ⟨g1, h1⟩ := wrPrepPutBit_detBT (spec := spec) (w := w) (M := M) (p := p) h13
        (m0 := m0) (r0 := r0) (acc := acc) (new := new) (b := b0) (rem := m + rem)
        (nVal := x + 1) (sbVal := sb) (sbNext := sb + 1) (iVal := iVal) (B₀ := B₀)
        (rfl : (rdBit rN rSB).length = 8) hb1 hCeil1 (fun c hW hN hSB hI => by
          obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
          have e1 := ((bitsAt_zero_iff hw m0 (x + 1) bs).mpr hBl.2.2.2) sb hsb0
          simp only [Nat.zero_add] at e1
          have hlt := wordsFor_lt hw hsb0
          have hBl3 := hBl.2.2.1
          have hmem : c.data.mem (x + 1 + sb / w) = m0 (x + 1 + sb / w) := by
            rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
          have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit
              (c.data.regs rSB % w) = b0 := by rw [hN, hSB, hmem, e1, hb0_eq]
          exact ⟨rdBitN_safe c hw hW.pre.one hW.pre.wr
              (by rw [hN, hSB]; exact fits_mono hF (by omega)),
            rdBit_instrsTouchedBelow_rN hW.pre.wr (by rw [hN, hSB]; omega),
            hW.congr h13 hM (fun i a b1 _ _ _ d => hR i a b1 d), by rw [hT, e2],
            by rw [hR rN (by decide) (by decide) (by decide), hN], by rw [hSB', hSB],
            by rw [hR rI (by decide) (by decide) (by decide), hI]⟩)
      obtain ⟨gM, hgM⟩ := copyBitsFromBlob_detBT_uniform
        hw lenR h13 m0 r0 hb hp x bs hBl hpC hF acc B₀ m (oS + 19) hbRest (sb + 1)
        (by omega) (by omega) tl htlL
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using hch (t + 1) (by omega))
        (new ++ [b0]) rem iVal
        (by have : acc.length + (new ++ [b0]).length + m = acc.length + new.length + (m + 1) := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [this]; exact hCeil)
      have h1' := h1.mono
        (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
          c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
        (Q' := fun _ c' => WrInv w lenR m0 r0 acc (new ++ [b0]) (m + rem) c' ∧
          c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sb + 1 ∧ c'.data.regs rI = iVal)
        (fun _ ⟨hW, h⟩ => ⟨hW.mono (by omega), h⟩) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
      have hdAll := detBT_seq (DetBT.len_eq h1' (rfl : 8 + 11 = 19)) hgM
        (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hdAll.mono (fun _ h => h)
        (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ =>
          ⟨hWM.new_eq (by simp [List.append_assoc]), hNM, by omega, hIM⟩)
        (fun _ _ _ => le_rfl) (by simp [rdBit]; omega)) (by omega)⟩

/-- `DetBT` for unrolled `wrConstSeq lenR (List.replicate n false)` preserving `(rN, rSB, rI)`. -/
private theorem wrZeroSeq_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ) (acc : List Bool) (nVal B₀ : ℕ) :
    ∀ (n oZ : ℕ), BlockAt p oZ (wrConstSeq lenR (List.replicate n false) oZ) →
      ∀ (new : List Bool) (rem iVal sbVal : ℕ)
        (_hCeilZ : r0 rC + wordsFor w (acc.length + new.length + n) ≤ B₀),
        ∃ gZ, DBT oZ (12 * n)
          (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
            c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
          gZ
          (fun _ c' => WrInv w lenR m0 r0 acc (new ++ List.replicate n false) rem c' ∧
            c'.data.regs rN = nVal ∧ c'.data.regs rSB = sbVal ∧ c'.data.regs rI = iVal)
          (12 * n) (fun _ => B₀)
  | 0, oZ, hb0, new, rem, iVal, sbVal, _ => by
      simpa using detBT_wrNil (spec := spec) (w := w) (M := M) (p := p) (lenR := lenR)
        (m0 := m0) (r0 := r0) (acc := acc) (new := new) (rem := rem) (nVal := nVal)
        (sbVal := sbVal) (iVal := iVal) (B₀ := B₀) hb0
  | m + 1, oZ, hbZ, new, rem, iVal, sbVal, hCeilZ => by
      have hbZ' : BlockAt p oZ (([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)) ++
          wrConstSeq lenR (List.replicate m false) (oZ + 12)) := by
        dsimp only [List.replicate, wrConstSeq, wrConst] at hbZ
        simpa only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.append_assoc] using hbZ
      obtain ⟨hb1, hbRest⟩ := blockAt_app hbZ'
        (by simp [putBit_length] : ([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)).length = 12)
      have hCeil1 : r0 rC + wordsFor w (acc.length + new.length + 1) ≤ B₀ :=
        le_trans (Nat.add_le_add_left (wordsFor_mono (by omega)) _) hCeilZ
      obtain ⟨g1, h1⟩ := wrPrepPutBit_detBT (spec := spec) (w := w) (M := M) (p := p) h13
        (m0 := m0) (r0 := r0) (acc := acc) (new := new) (b := false) (rem := m + rem)
        (nVal := nVal) (sbVal := sbVal) (sbNext := sbVal) (iVal := iVal) (B₀ := B₀)
        (rfl : ([RAMInstr.copy rT rZ]).length = 1) hb1 hCeil1 (fun c hW hN hSB hI =>
          ⟨by simp [SafeAll, Safe], by simp [InstrsTouchedBelow, InstrTouchedBelow],
            WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT (Or.inr (Or.inl rfl))
              (c.data.regs rZ) rfl,
            by simp [exec, RAMData.set, hW.pre.zero], by simp [exec, RAMData.set, hN],
            by simp [exec, RAMData.set, hSB], by simp [exec, RAMData.set, hI]⟩)
      obtain ⟨gM, hgM⟩ := wrZeroSeq_detBT
        lenR h13 m0 r0 acc nVal B₀ m (oZ + 12) hbRest
        (new ++ [false]) rem iVal sbVal
        (by have : acc.length + (new ++ [false]).length + m = acc.length + new.length + (m + 1) := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [this]; exact hCeilZ)
      have h1' := h1.mono
        (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
          c.data.regs rN = nVal ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
        (Q' := fun _ c' => WrInv w lenR m0 r0 acc (new ++ [false]) (m + rem) c' ∧
          c'.data.regs rN = nVal ∧ c'.data.regs rSB = sbVal ∧ c'.data.regs rI = iVal)
        (fun _ ⟨hW, h⟩ => ⟨hW.mono (by omega), h⟩) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
      have hdAll := detBT_seq (DetBT.len_eq h1' (rfl : 1 + 11 = 12)) hgM
        (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hdAll.mono (fun _ h => h)
        (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ =>
          ⟨hWM.new_eq (by rw [List.append_assoc]; rfl), hNM, hSBM, hIM⟩)
        (fun _ _ _ => le_rfl) (by simp; omega)) (by omega)⟩

end Wire66Helpers

private def Wire66InvFS (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ)
    (acc : List Bool) (ad : List (BitVec 8)) (x k : ℕ) (c : RAMCfg numRegs) : Prop :=
  let j := 66 - k
  k ≤ 66 ∧ c.data.regs rI = k ∧ c.data.regs rN = x + 1 ∧
  c.data.regs rSB = 9 * min j ad.length ∧
  WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * k) c

private theorem fit66Prefix_length (ad : List (BitVec 8)) :
    ∀ j, ((List.range j).flatMap (fit66Chunk ad)).length = 8 * j
  | 0 => rfl
  | j + 1 => by
      have hch : (fit66Chunk ad j).length = 8 := by
        unfold fit66Chunk; split_ifs with h
        · exact encode_bitVec_length ad[j]
        · simp
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        fit66Prefix_length ad j, hch]; ring

/-- `BlockTouched` for `wireBytesVec66SerCode π lenR` (`528` bits emitted). -/
private theorem wireBytesVec66_blockTouched {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : ℕ)
    (ad : (B 66).denote) (acc : List Bool) (m : ℕ) (hm : 593 ≤ m)
    (hc : BlockAt p o (wireBytesVec66SerCode π lenR o)) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + 261)
      (NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + 528)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc (rfl : (navCode π).length = (navCode π).length)
  have hrest' : BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] ++
        loopC (.eq rI rZ) (o + (navCode π).length + 4) (wireByte66Step lenR)) := by
    simpa [wireBytesVec66SerCode, List.append_assoc] using hrest
  obtain ⟨hPro, hLoop⟩ := blockAt_app hrest'
    (rfl : ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]).length = 4)
  obtain ⟨hbr, hjmp, hBody⟩ := loopC_parts hLoop
  set oB := (o + (navCode π).length) + 4 + 1
  have h0 : BlockAt p oB ((blobLen ++ [.bin .add rX rSB rONE]) ++
      (iteC (.lt rX rD) (oB + 3)
        (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
        (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1)) ++
       [.bin .sub rI rI rONE])) := by
    simpa [wireByte66Step, oB, List.append_assoc] using hBody
  obtain ⟨hHead, hRest1⟩ := blockAt_app h0
    (rfl : (blobLen ++ [RAMInstr.bin .add rX rSB rONE]).length = 3)
  have hIteLen : (iteC (.lt rX rD) (oB + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1))).length = 251 := by
    simp [iteC, wrConstSeq_length, copyBitsFromBlob_length]
  obtain ⟨hIte, hSubI⟩ := blockAt_app hRest1 hIteLen
  change BlockAt p (oB + 3) (iteC (.lt rX rD) (oB + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1))) at hIte
  obtain ⟨hbrI, hjmpI, hElse, hThen⟩ := iteC_parts (p := p) hIte
  have hELen : (wrConstSeq lenR (List.replicate 8 false) (oB + 3 + 1)).length = 96 := by
    simp [wrConstSeq_length]
  have hTLen : (RAMInstr.bin .add rSB rSB rONE ::
      copyBitsFromBlob lenR 8 (oB + 3 + 96 + 2 + 1)).length = 153 := by
    simp [copyBitsFromBlob_length]
  rw [hELen] at hbrI hjmpI hThen; rw [hTLen] at hjmpI
  obtain ⟨hAddSB, hCopy8⟩ := blockAt_app
    (show BlockAt p (oB + 3 + 96 + 2) ([RAMInstr.bin .add rSB rSB rONE] ++
      copyBitsFromBlob lenR 8 (oB + 3 + 96 + 2 + 1)) from hThen)
    (rfl : ([RAMInstr.bin .add rSB rSB rONE]).length = 1)
  have hRestEx : ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length) 261
      (fun c => NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      g (fun _ _ => True) 13337
      (fun c => c.data.regs rC + wordsFor w (acc.length + 528)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hNP0, hX0⟩ => ?_)
    have hNP : NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc 593 c0 := hNP0.mono hm
    set m0 := c0.data.mem; set r0 := c0.data.regs; set x := c0.data.regs rX
    set B₀ := r0 rC + wordsFor w (acc.length + 528) with hB₀
    have hx_eq : x = r0 rX := rfl
    have hrC0 : c0.data.regs rC = r0 rC := rfl
    obtain ⟨_, _, hBl0⟩ := hNP.repr; rw [← hX0] at hBl0
    have hae : aEnc ℓ Pt (.bytes 66) ad = BitCodec.encode ad := rfl; rw [hae] at hBl0
    have hpC : H ≤ r0 rC := hNP.hpLeC
    have hEncLen : (BitCodec.encode ad).length = 9 * ad.length + 1 := list_bv8_encode_length ad
    have hwf1 : 1 ≤ wordsFor w (BitCodec.encode ad).length := by
      have hlt := wordsFor_lt hw (show 0 < (BitCodec.encode ad).length by rw [hEncLen]; omega)
      rw [Nat.zero_div] at hlt; omega
    have hF : Fits w (x + 595) :=
      fits_mono hNP.wrPre.fit (by have := hBl0.2.2.1; omega)
    have hBodyBT : ∀ k, ∃ gBk, DetBT (spec := spec) w M p oB (wireByte66Step lenR oB).length
        (Wire66InvFS w lenR m0 r0 acc ad x (k + 1)) gBk
        (fun _ c' => Wire66InvFS w lenR m0 r0 acc ad x k c') 200 (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ 66
      swap
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p)
          oB (wireByte66Step lenR oB).length 200 id (fun _ _ => False) (fun _ => B₀)).mono
          (fun _ h => hk h.1) (fun _ _ h _ => (hk h.1).elim) (fun _ _ h => (hk h.1).elim) le_rfl⟩
      set j := 66 - (k + 1)
      have hj66 : 66 - k = j + 1 := by omega
      have hPreLen : ((List.range j).flatMap (fit66Chunk ad)).length = 8 * j := fit66Prefix_length ad j
      let MidPre : RAMCfg numRegs → Prop := fun c2 =>
        WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 + 8 * k) c2 ∧
        c2.data.regs rI = k + 1 ∧ c2.data.regs rN = x + 1 ∧
        c2.data.regs rSB = 9 * min j ad.length ∧
        c2.data.regs rD = 9 * ad.length + 1 ∧ c2.data.regs rX = 9 * min j ad.length + 1
      let MidPost : RAMCfg numRegs → Prop := fun c3 =>
        WrInv w lenR m0 r0 acc ((List.range (j + 1)).flatMap (fit66Chunk ad)) (8 * k) c3 ∧
        c3.data.regs rI = k + 1 ∧ c3.data.regs rN = x + 1 ∧
        c3.data.regs rSB = 9 * min (j + 1) ad.length
      have hHeadStep : ∀ c, Wire66InvFS w lenR m0 r0 acc ad x (k + 1) c →
          SafeAll w (blobLen ++ [.bin .add rX rSB rONE]) c ∧
          InstrsTouchedBelow B₀ (blobLen ++ [.bin .add rX rSB rONE]) c ∧
          MidPre (execs (blobLen ++ [.bin .add rX rSB rONE]) c) := by
        intro c ⟨_, hI, hN, hSB, hW⟩
        have hbl := blob_len' h13 hW (hx_eq ▸ hBl0) hpC (fits_mono hF (by omega)) (hx_eq ▸ hN)
        have hSB1 : (execs blobLen c).data.regs rSB = 9 * min j ad.length := by
          rw [hbl.2.2.2 rSB (by decide), hSB]
        have hONE1 : (execs blobLen c).data.regs rONE = 1 := hbl.2.1.pre.one
        have hle : 9 * min j ad.length + 1 ≤ 586 := by have := Nat.min_le_left j ad.length; omega
        have hfX : Fits w ((execs blobLen c).data.regs rSB + (execs blobLen c).data.regs rONE) := by
          rw [hSB1, hONE1]; exact fits_mono hF (by omega)
        have hxH : x < H := by have := hBl0.2.2.1; omega
        have htch : InstrsTouchedBelow B₀ (blobLen ++ [.bin .add rX rSB rONE]) c := by
          simp +decide [blobLen, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hN, hW.pre.one, hB₀]; omega
        have hW2 : WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 + 8 * k)
            (execs [.bin .add rX rSB rONE] (execs blobLen c)) :=
          (WrInv.set h13 hbl.2.1 rX (Or.inl rfl) _ rfl).mono (by omega)
        have hex : execs (blobLen ++ [.bin .add rX rSB rONE]) c =
            execs [.bin .add rX rSB rONE] (execs blobLen c) := by simp [blobLen, execs]
        refine ⟨?_, htch, ?_⟩
        · have hsf := hbl.1; simp only [blobLen, SafeAll, Safe] at hsf ⊢
          exact ⟨hsf.1, hsf.2.1, by simpa [blobLen, execs, Safe, RAMBinOp.eval] using hfX, trivial⟩
        · rw [hex]
          exact ⟨hW2, by simp [exec, RAMData.set, hbl.2.2.2 rI (by decide), hI],
            by simp [exec, RAMData.set, hbl.2.2.2 rN (by decide), hN],
            by simp [exec, RAMData.set, hSB1],
            by simp [exec, RAMData.set, hbl.2.2.1, hEncLen],
            by simp [exec, RAMData.set, RAMBinOp.eval, hSB1, hONE1]⟩
      have hHead12 := (detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        (blobLen ++ [.bin .add rX rSB rONE]) oB 3
        (Pre := Wire66InvFS w lenR m0 r0 acc ad x (k + 1)) (B := fun _ => B₀) hHead
        (fun c hc' => (hHeadStep c hc').1) (fun c hc' => (hHeadStep c hc').2.1) rfl).mono
        (Q' := fun _ c2 => MidPre c2) (fun _ h => h) (fun c _ hc' _ => (hHeadStep c hc').2.2)
        (fun _ _ _ => le_rfl) le_rfl
      have hBranch : ∃ gIte, DetBT (spec := spec) w M p (oB + 3) 251 MidPre gIte
          (fun _ c3 => MidPost c3) 160 (fun _ => B₀) := by
        by_cases hja : j < ad.length
        · have hmin0 : min j ad.length = j := Nat.min_eq_left (by omega)
          have hmin1 : min (j + 1) ad.length = j + 1 := Nat.min_eq_left (by omega)
          have hch_eq : fit66Chunk ad j = BitCodec.encode ad[j] := by simp [fit66Chunk, hja]
          have hAddSB' := (detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
            [RAMInstr.bin .add rSB rSB rONE] (oB + 3 + 96 + 2) 1 (Pre := MidPre) (B := fun _ => B₀)
            hAddSB
            (fun d ⟨hW, _, _, hSB, _, _⟩ => by
              have hfSB : Fits w (d.data.regs rSB + d.data.regs rONE) := by
                rw [hSB, hmin0, hW.pre.one]; exact fits_mono hF (by omega)
              simp [SafeAll, Safe, RAMBinOp.eval, hfSB])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl).mono
            (Q' := fun d d' => d' = execs [RAMInstr.bin .add rSB rSB rONE] d) (fun _ h => h)
            (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
          obtain ⟨_, hgC⟩ := copyBitsFromBlob_detBT_uniform (spec := spec) (M := M) (p := p)
            hw lenR h13 m0 r0 hb H x (BitCodec.encode ad) (hx_eq ▸ hBl0) hpC (hx_eq ▸ hF) acc B₀ 8
            (oB + 3 + 96 + 2 + 1) hCopy8 (9 * j + 1) (by rw [hEncLen]; omega) (by omega)
            (BitCodec.encode ad[j]) (encode_bitVec_length ad[j])
            (fun t ht => list_bv8_encode_slice ad j hja t ht)
            ((List.range j).flatMap (fit66Chunk ad)) (8 * k) (k + 1)
            (by rw [hPreLen]; simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
          have hThenD := DetBT.len_eq (detBT_seq hAddSB' hgC
            (fun d _ ⟨hW, hI, hN, hSB, _, _⟩ hd' => hd' ▸
              ⟨WrInv.set (c' := execs [RAMInstr.bin .add rSB rSB rONE] d) h13 hW rSB
                 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _ rfl,
               by simp [exec, RAMData.set, hN, hx_eq],
               by simp [exec, RAMData.set, RAMBinOp.eval, hSB, hmin0, hW.pre.one],
               by simp [exec, RAMData.set, hI]⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by omega : 1 + 19 * 8 = 153)
          have hIteT := DetBT.len_eq (detBT_ite_true (.lt rX rD) (le := 96) (Pre := MidPre)
            (B := fun _ => B₀) hbrI hjmpI hThenD
            (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0]; omega)
            (fun d _ ⟨hW, hI, hN, hSB, hD, hX⟩ =>
              ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hI, hN, hSB, hD, hX⟩)
            (fun _ _ _ => le_rfl)) (by omega : 96 + 2 + 153 = 251)
          refine ⟨_, hIteT.mono (fun _ h => h) (fun _ _ _ ⟨_, hWC, hNC, hSBC, hIC⟩ => ?_)
            (fun _ _ _ => le_rfl) (by omega)⟩
          exact ⟨hWC.new_eq (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            hch_eq]), hIC, by simpa [hx_eq] using hNC, by rw [hmin1]; omega⟩
        · have hmin0 : min j ad.length = ad.length := Nat.min_eq_right (by omega)
          have hmin1 : min (j + 1) ad.length = ad.length := Nat.min_eq_right (by omega)
          have hch_eq : fit66Chunk ad j = List.replicate 8 false := by simp [fit66Chunk, hja]
          obtain ⟨_, hgZ0⟩ := wrZeroSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13
            m0 r0 acc (x + 1) B₀ 8 (oB + 3 + 1) hElse ((List.range j).flatMap (fit66Chunk ad))
            (8 * k) (k + 1) (9 * ad.length)
            (by rw [hPreLen]; simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
          have hIteF := DetBT.len_eq (detBT_ite_false (.lt rX rD) (lt := 153) (Pre := MidPre)
            (B := fun _ => B₀) hbrI hjmpI (DetBT.len_eq hgZ0 (by decide : 12 * 8 = 96))
            (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0])
            (fun d _ ⟨hW, hI, hN, hSB, _, _⟩ =>
              ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hN, by simpa [hmin0] using hSB, hI⟩)
            (fun _ _ _ => le_rfl)) (by omega : 96 + 2 + 153 = 251)
          refine ⟨_, hIteF.mono (fun _ h => h) (fun _ _ _ ⟨hWC, hNC, hSBC, hIC⟩ => ?_)
            (fun _ _ _ => le_rfl) (by omega)⟩
          exact ⟨(WrInv.mk (wrPre_goto _ hWC.pre) hWC.mem hWC.frame).new_eq
              (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hch_eq]),
            by simpa [goto_data] using hIC, by simpa [goto_data] using hNC,
            by simpa [goto_data, hmin1] using hSBC⟩
      obtain ⟨_, hBranch'⟩ := hBranch
      have hSubI' : BlockAt p (oB + 3 + 251) [RAMInstr.bin .sub rI rI rONE] :=
        blockAt_cast _ hSubI (by simp [blobLen])
      have hSubD := (detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .sub rI rI rONE] (oB + 3 + 251) 1 (Pre := MidPost) (B := fun _ => B₀) hSubI'
        (fun c3 ⟨hW, hI, _, _⟩ => by
          have hfI : Fits w k := fits_mono hF (by omega)
          simp [SafeAll, Safe, RAMBinOp.eval, hI, hW.pre.one, hfI])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl).mono
        (Q' := fun c3 c4 => c4 = execs [RAMInstr.bin .sub rI rI rONE] c3) (fun _ h => h)
        (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
      have h12 := detBT_seq hHead12 hBranch' (fun _ _ _ h => h)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h123 := detBT_seq (DetBT.len_eq h12 (rfl : 3 + 251 = 254)) hSubD
        (fun _ _ _ ⟨_, hM⟩ => hM) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine ⟨_, DetBT.len_eq (h123.mono (fun _ h => h)
        (fun _ _ _ ⟨⟨_, hW3, hI3, hN3, hSB3⟩, rfl⟩ => ?_) (fun _ _ _ => le_rfl) (by omega))
        (by simp [wireByte66Step_length])⟩
      exact ⟨by omega,
        by simp only [execs, exec, RAMData.set, Function.update_self, RAMBinOp.eval, hI3, hW3.pre.one]; omega,
        by simp only [execs, exec, RAMData.set]; rw [Function.update_of_ne (by decide)]; exact hN3,
        by simp only [execs, exec, RAMData.set]; rw [Function.update_of_ne (by decide), hj66]; exact hSB3,
        by rw [hj66]; exact WrInv.set h13 hW3 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩
    obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 200)
      (.eq rI rZ) (Wire66InvFS w lenR m0 r0 acc ad x) (fun c => c.data.regs rI) B₀ hbr hjmp
      (fun _ _ pc' ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, h4, ⟨wrPre_goto pc' h5.pre, h5.mem, h5.frame⟩⟩)
      (fun _ _ ⟨_, hI0, _, _, h5⟩ => by simp [condHolds, hI0, h5.pre.zero])
      (fun _ _ _ ⟨_, hIS, _, _, h5⟩ => by simp [condHolds, hIS, h5.pre.zero])
      (fun _ _ h => h.2.1) hBodyBT 66
    have hA := (detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]
      (o + (navCode π).length) 4 (Pre := fun c => c = c0) (B := fun _ => B₀) hPro
      (fun c ec => by
        subst c
        have hf66 : Fits w 66 := fits_mono hNP.wrPre.fit (by omega)
        have hf0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
        have hfx1 : Fits w (c0.data.regs rX + 1) := fits_mono hF (by omega)
        simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one, hfx1, hf0, hf66])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl).mono
      (Q' := fun _ c' => c' = execs
        [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] c0)
      (fun _ e => e) (fun d _ ed _ => by subst d; rfl) (fun _ _ _ => le_rfl) le_rfl
    have hAL := detBT_seq hA hL
      (fun d _ ed _ => by
        subst d
        exact ⟨le_rfl, by simp [exec, RAMData.set],
          by simp [exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one, x],
          by simp [exec, RAMData.set],
          (wrInv_init (wrPre_mono hNP.wrPre (by omega : 8 * 66 ≤ 593))).congr h13
            (by simp [exec, RAMData.set]) (fun i _ _ h3 _ h5 h6 => by
              simp [exec, RAMData.set, h3, h5, h6])⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hlt66 : loopT (fun _ => 200) 66 = 13333 := by decide
    exact ⟨_, DetBT.len_eq (hAL.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by rw [hlt66])) (by rw [wireByte66Step_length])⟩
  obtain ⟨_, hRestEx'⟩ := hRestEx
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m) (Q' := fun _ _ => True)
    (fun _ hc' => navCode_safe w H hc'.fitsH π _ hc'.wrPre.one (hc'.root ▸ hc'.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + 528)) hnav
    (navCode_isSimpleAll π)
    (fun _ _ hc' => navCode_instrsTouchedBelow π hc'.wrPre.one (hc'.root ▸ hc'.navIn)
      (le_trans hc'.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hRestEx'.toBlockExitsTouched
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc' _ ⟨e1, _⟩ => by
      subst e1
      have hd := navCode_data π c hc'.wrPre.one
      exact ⟨nserPre_after_nav h13 hc', by simp [hd]⟩)).toBlockTouched

/-- `NSerIT` for `FsSimBase.nserProd66`. -/
private theorem nserProd66_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {u : Ty (atomicSig ℓ Pt)}
    (S2 : NSerI w sEnc lenR u [true]) (hS2 : NSerIT S2)
    (hB65 : ∀ y : u.denote, 65 ≤ (S2.bits y).length) :
    NSerIT (nserProd66 hw h13 S2 hB65) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wireBytesVec66SerCode_length [false] lenR o)
  have hlen66 : (BitCodec.encode (fitBytesN 66 v.1)).length = 528 :=
    vector_bv8_length (fitBytesN 66 v.1)
  have h65 := hB65 v.2
  obtain ⟨_, h1_det⟩ := wireBytesVec66_det (ℓ := ℓ) (Pt := Pt) (spec := spec) hw h13
    [false] M p o hb H R v.1 acc hb1
  have h1 := DetBT.of_detB_blockTouched h1_det
    (wireBytesVec66_blockTouched (ℓ := ℓ) (Pt := Pt) (spec := spec) hw h13 [false] M p
      o hb H R v.1 acc 593 le_rfl hb1)
  rw [← sEnc_eq_aEnc] at h1
  have h1' := h1.mono
    (Pre' := NSerPre w sEnc lenR hb H R (.prod (B 66) u) v [] acc
      (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w
      (acc.length + (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, _, hr1, _⟩ := hc'.repr
      exact ⟨wrPre_mono hc'.wrPre (by simp only [List.length_append, hlen66]; omega),
        hc'.root, hc'.hpLeC, navIn_append _ _ _ ([] : List Bool) false hc'.navIn (by simp; omega),
        by simpa [navFrom] using hr1⟩)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append, hlen66]; omega)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hS2.detBT (spec := spec) M p
    (o + ((navCode ([false] : List Bool)).length + 261)) hb H R v.2
    (acc ++ BitCodec.encode (fitBytesN 66 v.1)) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, _, _, hr2⟩ := hc'.repr
      have hlen : (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length =
          (BitCodec.encode (fitBytesN 66 v.1)).length + (S2.bits v.2).length := List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ ([] : List Bool) true hc'.navIn (by simp; omega))
        (by simpa [navFrom] using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; omega)) _)).toBlockTouched

/-- `NSerIT` for `FsSimBase.wireOtccaChalNSer`. -/
private theorem wireOtccaChalNSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    (g₀ : OTCCATag) : NSerIT (wireOtccaChalNSer ℓ Pt hw g₀) := by
  cases g₀ <;>
    exact nserPrefixed_t regQ_ge13 _
      (nserProd66_t hw regQ_ge13 _ (sessFlatSer_t regQ_ge13 _ _ [true]) _)

/-- **Closed `SerFOKT` for `wireOtccaChalSerCode`** within `48 * qLen + 2 ^ 15` steps! -/
theorem wireOtccaChalSerCode_serFOKT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (g₀ : OTCCATag) (o hb : ℕ) (hc : BlockAt p o (wireOtccaChalSerCode ℓ Pt w g₀ o)) :
    SerFOKT (spec := spec) w M (aEnc ℓ Pt) p o (wireOtccaChalSerLen ℓ Pt w g₀) hb regX regC regQ
      (SerKeepN regQ) ((wireOtccaTargetIface ℓ Pt).dom g₀) (wireOtccaChalTSer ℓ w Pt g₀)
      (fun n ws x =>
        ws = packBits w (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length) := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  have hcode : nwSerCode (wireOtccaChalNSer ℓ Pt hw g₀) regX o = wireOtccaChalSerCode ℓ Pt w g₀ o := by
    cases g₀ <;>
      (dsimp only [nwSerCode, wireOtccaChalNSer, wireOtccaChalSerCode, nserPrefixed, nserProd66]
       simp only [List.append_assoc, Nat.add_assoc, List.length_cons, List.length_nil, hnav])
  have hlen : 5 + (wireOtccaChalNSer ℓ Pt hw g₀).len + 5 = wireOtccaChalSerLen ℓ Pt w g₀ := by
    cases g₀ <;>
      (dsimp only [wireOtccaChalNSer, wireOtccaChalSerLen, nserPrefixed, nserProd66]
       rw [hnav]; simp only [List.length_cons, List.length_nil]; omega)
  rw [← hcode] at hc; rw [← hlen, ← sEnc_eq_aEnc]
  refine nwSer_serFOKT_of (spec := spec) hw regQ_ge13 (wireOtccaChalNSer ℓ Pt hw g₀)
    (wireOtccaChalNSer_t hw g₀) M p o hb regX (fun _ h => h) ?_
    (fun x => by rw [wireOtccaChalNSer_bits]; exact ⟨rfl, rfl⟩) hc
  intro x; cases g₀ <;> rcases x with ⟨ad, rest⟩
  · have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod wireSignalHdrT PlainT) rfl [true] rest
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod wireSignalHdrT PlainT) [true] ≤ 4096 := by
      dsimp only [flatTimeConst, wireSignalHdrT, PlainT, ReductionDsl.PK, ReductionDsl.U32]; decide
    dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
    simp only [List.length_cons, List.length_nil, hnav] at htl ⊢; omega
  · have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod (B 32) U64) rfl [true] rest
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod (B 32) U64) [true] ≤ 4096 := by
      dsimp only [flatTimeConst, B, U64]; decide
    dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
    simp only [List.length_cons, List.length_nil, hnav] at htl ⊢; omega

end ClampedAndWireCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
