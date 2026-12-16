/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsPhaseCodec

/-!
# SessionTouchedSliceFsPhase — TSerIT, Fs CodecCode DesOKT/SerNatOKPT, and concrete phase closers

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase

open SessionTouchedSliceFsExt (keep_fp_st_ok)
open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E.RAM (FsPubG)
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  packBits wordsFor writeWords)
open _root_.ReductionDsl (BV256 Iface Sig TwoStageCostedReduction Ty atomicFsOps atomicSig
  fsaeadRatchetCodec slotOtccaCodec)
open RamLib.Instr (condHolds)
open RamLib.Spec (BlockAt)
open Compile.Codec (SerFPre desPrologue)
open Compile.CompCompile (ExtCodeC)
open Compile.CompileCodec (CodecCode)
open Compile.ExprCompile (ExtCode)
open Compile.PhaseSim (haltOut)
open Compile.SpecG (WordsAt)
open Compile.Interface (Repr ValFitsW cellPtr numRegs regFp regHp)
open Compile.MacroExtDet (DetB)
open Compile.MacroWord.Nav (NavIn fits_mono navCode navFrom
  navFrom_append navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_regs)
open Compile.MacroWord.Ser (iteC iteC_parts)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.Phase (regC regLen regOut regSt regT regX)
open Compile.Prims (AgreeOn Repr_stable Safe SafeAll exec execs)
open Compile.QueryG (regQ unpackWords_writeWords_packBits
  writeWords_below)
open DslWordCodecProofs (packBits_length)
open Native.BitsRdBase (wordsFor_mono)
open Native.BitsWr (lenR_ne loopC_parts packBits_length_mono
  wrConstOK)
open Native.BitsWrAux (writeWords_self writeWords_writeWords_le)
open Native.Code (loopC loopC_length wrConst wrConst_length)
open Native.DesCost (ndesTD wordsFor_le_self)
open Native.LeafSpec (WrPost WrPre)
open Native.Layout (layEnc)
open Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Native.PqLay (aEnc)
open Native.SerI (NSerI NSerPre SerKeepN nserPre_after_post
  nwSerPost nwSerPost_safe nwSerPre nwSerPre_facts nwSerPre_length nwSerPre_safe
  serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ wrConstSeq_length
  wrPre_after_post wrPre_goto wrPre_mono)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (adm sLay_layEnc)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesLen
  sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst
  regQ_ge13 tyFlat)
open Compile.Touched.Basic (BlockTouched InstrTouchedBelow
  InstrsTouchedBelow)
open Compile.Touched.MacroWord (DesOKT DetBT SerFOKT detBT_ite_false
  detBT_ite_true detBT_point detBT_seq detBT_straight detBT_vac)
open Compile.Touched.Native (DesFOKNT NSerIT
  blockTouched_after_navSer wrConst_blockTouched wrConstSeq_detBT)
open Compile.Touched.NativePhase (SerNatOKPT)
open Compile.Touched.Queries (sessFlatSer_t)
open DynIdBase (dynInTy)
open DynIdsTransducers (dynFsSlotCC dynOneStageGameCodecCode)
open FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsRatchet2StageRC fsRatchetPreBitTSer fsSlotCC nativeRC2)
open FsPhaseCodec (TSerI TWrPost det_keep_reg encodeListBits
  flatNSer fsCrOptTSer fsPubRTSer fsRatchetQL_adm fsRatchetRTSer fsRecvStTSer listTimeSum
  noWriteReg nwTSerCode nwTSer_serFOK nwTSerCode_length ofNSerI oneStageGameCodecCode
  phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length
  phaseDesLen singlePhaseCodecCode slotRTSer tserList tserListPre tserListStep tserOpt
  tserPrefixed tserProd tserUntaggedSum)
open SessionTouchedSlices (desFOKT_of_constZero_desFOKNT
  desOKT_of_desFOKT detBT_loop_sum)
open SpkExtCode (regLen_eq_regQ)

/-! ## §3. `TSerIT`, `serNatOKPT_of_nwTSerCode`, `phaseDesCode_desOKT`, and `Fs` `CodecCode` Closers -/

section FsPhaseCodecsTouched

/-- Touched-address sidecar predicate for a tail-position native serializer `S0 : TSerI w enc lenR t π`. -/
@[expose] def TSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : TSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem TSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : TSerI w enc lenR t π} (hT : TSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length) g
      (TWrPost w lenR acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) :=
  let ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

theorem ofNSerI_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π}
    (hA : NSerIT A) : TSerIT (ofNSerI A) :=
  fun M p o hb H R v acc hc => hA M p o hb H R v acc hc

private theorem keep8_fs {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
      r1 i = r2 i) (i : Fin numRegs)
    (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide) (h3 : i ≠ rI := by decide)
    (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide) (h6 : i ≠ rSB := by decide)
    (h7 : i ≠ rR := by decide) (h8 : i ≠ regQ := by decide) : r1 i = r2 i :=
  h i h1 h2 h3 h4 h5 h6 h7 h8

private theorem keep7_fs {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regQ → r1 i = r2 i)
    (i : Fin numRegs) (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide)
    (h3 : i ≠ rI := by decide) (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide)
    (h6 : i ≠ rSB := by decide) (h7 : i ≠ regQ := by decide) : r1 i = r2 i :=
  h i h1 h2 h3 h4 h5 h6 h7

private theorem wrPost_rC {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc bs : List Bool} {c c' : RAMCfg numRegs} (h : WrPost w lenR acc bs c c') :
    c'.data.regs rC = c.data.regs rC :=
  h.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm

private theorem tserPrefixed_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : TSerI w enc lenR t π} (hA : TSerIT A) :
    TSerIT (tserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => nserPre_after_post h13
      (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [wrPost_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

theorem tserProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : TSerIT B) :
    TSerIT (tserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, _, hr1, _⟩ := hc'.repr
      exact ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
    (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, _, _, hr2⟩ := hc'.repr
      exact nserPre_after_post h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [wrPost_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

theorem tserOpt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : TSerIT A) :
    TSerIT (tserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
      have h0' := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT)) (wrConst_length _ _ _)
      have hI := detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by have : navFrom c.data.mem R π = 0 := hc'.repr; simp [condHolds, hX, this, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav
        (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _ h13 hE1
      have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1)) (wrConst_length _ _ _)).mono
        (Pre' := NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega)) (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBT_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, _, hr⟩ := hc'.repr
          exact nserPre_after_post h13 (show WrPre w lenR acc ([true].length + (A.bits a).length) c
            from hc'.wrPre) hc'.root hc'.hpLeC
            (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [wrPost_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have hI := detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj (DetBT.len_eq h12 hELen.symm)
        (fun c _ ⟨hc', hX⟩ => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
          simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserOpt, Nat.add_comm 1] using
          (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12)
            (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

private theorem tserUntaggedSum_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [true])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : TSerIT A) (hB : TSerIT B) :
    TSerIT (tserUntaggedSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  rw [B.code_length, A.code_length] at hj; rw [B.code_length] at hbr hT
  set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have := hc'.hpLeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c, NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX; have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
      by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
  cases v with
  | inl a =>
      obtain ⟨_, hA0⟩ := hA.detBT (spec := spec) M p _ hb H R a acc hT
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length)) hbr hj hA0
        (fun c _ ⟨hc', hT0⟩ => by
          have : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, this, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.repr
          exact ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserUntaggedSum, mBits] using (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])).toBlockExitsTouched)
  | inr b =>
      obtain ⟨_, hB0⟩ := hB.detBT (spec := spec) M p _ hb H R b acc hE
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length)) hbr hj hB0
        (fun c _ ⟨hc', hT0⟩ => by
          have : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, this, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.repr
          exact ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserUntaggedSum, mBits, B.code_length] using
          (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])).toBlockExitsTouched)

private theorem wrConst_regQ_noWrite_rI_fs (b : Bool) (o : Nat) :
    (wrConst regQ b o).all (noWriteReg rI) = true := by cases b <;> rfl

private theorem cellPtr_step_fs (mem : Nat → Nat) :
    ∀ (k p : Nat), mem (cellPtr mem p k + 1) = cellPtr mem p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_step_fs mem k (mem (p + 1))

private theorem flatMap_encodeList_split {α : Type} (f : α → List Bool) (l : List α) (n : Nat) :
    (l.take n).flatMap (fun x => true :: f x) ++ encodeListBits f (l.drop n) =
      encodeListBits f l := by
  have htd := List.take_append_drop n l
  conv_rhs => rw [← htd]
  clear htd
  induction (l.take n) with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]; rw [ih]

/-- **`tserList A hA_noRI π` meets `TSerIT`** whenever `NSerIT A` holds. -/
theorem tserList_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {A : NSerI w enc regQ t [false]} (hA : NSerIT A)
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool) :
    TSerIT (tserList A hA_noRI π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  obtain ⟨hpre, hrest1⟩ := blockAt_app hrest0 (rfl : tserListPre.length = 3)
  have hloopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)).length =
      (12 + A.len + 3) + 2 := by simp [tserListStep, loopC_length, wrConst_length, A.code_length]; omega
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest1 hloopLen
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts
    (show BlockAt p (o + (navCode π).length + 3)
      (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)) from hloop)
  have hbodyLen : (tserListStep A (o + (navCode π).length + 3 + 1)).length = 12 + A.len + 3 := by
    simp [tserListStep, wrConst_length, A.code_length]; omega
  rw [hbodyLen] at hbr hj
  set oL := o + (navCode π).length + 3
  obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
  obtain ⟨hb2, hb3⟩ := blockAt_app hbr1 (A.code_length (oL + 1 + 12))
  have hP := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    tserListPre (o + (navCode π).length)
    (Pre := fun c => NSerPre w enc regQ hb H R (.list t) l π acc (encodeListBits A.bits l).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length)) hpre
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1
      have hf1 : Fits w (c.data.regs rX + 1) := fits_mono hc'.fitsH (by rw [hX]; omega)
      simp [tserListPre, SafeAll, Safe, exec, RAMBinOp.eval, hc'.wrPre.one, hf1])
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1; have := hc'.hpLeC
      simp [tserListPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        hc'.wrPre.one, hX]; omega)) (rfl : _ = 3)
  let tRest := 1 + listTimeSum A.time l
  have hPt : ∃ gRest, DetBT (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
      (fun d => ∃ p0 : Nat, WrPre w regQ acc (encodeListBits A.bits l).length d ∧
        H ≤ d.data.regs rC ∧ d.data.regs rI = l.length ∧ d.data.regs rR = cellPtr d.data.mem p0 0 ∧
        (∀ k (hk : k < l.length), hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
          Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k))))
      gRest (fun _ _ => True) tRest
      (fun d => d.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length)) := by
    refine detBT_point _ _ _ (fun d0 _ ⟨p0, hW0, hHC0, hI0, hR0, hcells0⟩ => ?_)
    set m0 := d0.data.mem; set r0 := d0.data.regs
    set B₀ := r0 rC + wordsFor w (acc.length + (encodeListBits A.bits l).length) with hB₀
    let preBits : Nat → List Bool := fun k => (l.take (l.length - k)).flatMap (fun x => true :: A.bits x)
    let remBits : Nat → List Bool := fun k => encodeListBits A.bits (l.drop (l.length - k))
    have hSplitBits : ∀ k, preBits k ++ remBits k = encodeListBits A.bits l :=
      fun k => flatMap_encodeList_split A.bits l (l.length - k)
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      k ≤ l.length ∧ WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧ H ≤ r0 rC ∧
      c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) ∧
      c.data.regs rI = k ∧ c.data.regs rR = cellPtr m0 p0 (l.length - k) ∧
      (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
        c.data.regs i = r0 i) ∧
      (∀ j (hj : j < l.length), hb ≤ cellPtr m0 p0 j ∧ cellPtr m0 p0 j + 2 ≤ H ∧
        Repr w enc hb H m0 t (l.get ⟨j, hj⟩) (m0 (cellPtr m0 p0 j)))
    let tBk : Nat → Nat := fun k =>
      if hk : k + 1 ≤ l.length then 16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3 else 19
    have hBodyAll : ∀ k, ∃ gBk,
        DetBT (spec := spec) w M p (oL + 1) (12 + A.len + 3)
          (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) (fun _ => B₀) := by
      intro k; by_cases hkLe : k + 1 ≤ l.length
      · have hk : l.length - (k + 1) < l.length := by omega
        let idx := l.length - (k + 1); let elem := l.get ⟨idx, hk⟩
        let accK := acc ++ preBits (k + 1); let Rcur := cellPtr m0 p0 idx
        have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
          rw [show l.length - k = (l.length - (k + 1)) + 1 by omega, ← List.cons_getElem_drop_succ (h := hk)]; rfl
        have hremLen : (remBits (k + 1)).length = 1 + (A.bits elem).length + (remBits k).length := by
          dsimp only [remBits]; rw [hremDrop, encodeListBits, List.length_cons, List.length_append]; omega
        have hpreStep : preBits k = preBits (k + 1) ++ (true :: A.bits elem) := by
          dsimp only [preBits]
          rw [show l.length - k = idx + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hk,
            Option.toList_some, List.flatMap_append, List.flatMap_singleton]; rfl
        have hAccBound : accK.length + 1 + (A.bits elem).length ≤ acc.length + (encodeListBits A.bits l).length := by
          have hsp := congrArg List.length (hSplitBits (k + 1))
          dsimp only [accK]; rw [List.length_append] at hsp ⊢; omega
        obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true accK (oL + 1) regQ_ge13 hb1
        have h1k := det_keep_reg (reg := rI) hb1 (wrConst_regQ_noWrite_rI_fs true _)
          ((wrConst_length regQ true (oL + 1)).symm ▸ h10)
        rw [wrConst_length] at h1k
        have h1' := (DetBT.of_detB_blockTouched h1k
          (by simpa [wrConst_length] using wrConst_blockTouched regQ regQ_ge13 true accK (oL + 1) hb1)).mono
          (Pre' := Inv (k + 1)) (B' := fun _ => B₀)
          (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1 ∧ c1.data.regs rI = c.data.regs rI)
          (fun _ ⟨_, hW, _⟩ => wrPre_mono hW (by omega)) (fun _ _ hcI hq => ⟨hcI, hq⟩)
          (fun c _ ⟨_, _, _, _, _, _, hfr, _⟩ => by
            rw [keep8_fs hfr rC, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
        obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p (oL + 1 + 12) hb H Rcur elem (accK ++ [true]) hb2
        have hAk := det_keep_reg (reg := rI) hb2 (hA_noRI _) ((A.code_length (oL + 1 + 12)).symm ▸ hA0)
        rw [A.code_length] at hAk
        have hABT := (DetBT.of_detB_blockTouched hAk
          (hA M p (oL + 1 + 12) hb H Rcur elem (accK ++ [true]) hb2)).mono
          (Pre' := fun c1 => NSerPre w enc regQ hb H Rcur t elem [false] (accK ++ [true]) (A.bits elem).length c1 ∧
            c1.data.regs rC = r0 rC)
          (B' := fun _ => B₀)
          (Q' := fun c1 c2 => WrPost w regQ (accK ++ [true]) (A.bits elem) c1 c2 ∧ c2.data.regs rI = c1.data.regs rI)
          (fun _ h => h.1) (fun _ _ _ hq => hq)
          (fun _ _ ⟨_, hrC1⟩ => by rw [hrC1, hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
          le_rfl
        have hStep1 : ∀ c c1, Inv (k + 1) c → WrPost w regQ accK [true] c c1 →
            WrPre w regQ (accK ++ [true]) ((A.bits elem).length + (remBits k).length) c1 ∧
            c1.data.regs rC = r0 rC ∧ c1.data.regs rR = Rcur ∧
            c1.data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
          rintro c c1 ⟨_, hW, _, hm0, _, hRk, hfr, _⟩ hq1
          have hrC0 := keep8_fs hfr rC
          refine ⟨wrPre_after_post regQ_ge13 (show WrPre w regQ accK (([true]).length + ((A.bits elem).length + (remBits k).length)) c by
              simpa [accK, hremLen, Nat.add_assoc] using hW) hq1,
            (wrPost_rC regQ_ge13 hq1).trans hrC0, (keep7_fs hq1.2.2 rR).trans hRk, ?_⟩
          rw [hq1.2.1, hm0, hrC0]
          exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
        have h12 := detBT_seq h1' hABT
          (fun c _ _ ⟨hI, hq1, _⟩ => by
            obtain ⟨hW1, hrC1, hrR1, hm1⟩ := hStep1 c (g1 c) hI hq1
            obtain ⟨_, _, hHC, _, _, _, _, hcells⟩ := hI
            have hag1 : AgreeOn hb H m0 (g1 c).data.mem := fun a _ ha => by
              rw [hm1, writeWords_below _ _ _ (by omega)]
            obtain ⟨_, hcpH, hRelem⟩ := hcells idx hk
            refine ⟨⟨wrPre_mono hW1 (by omega), hrR1, by rw [hrC1]; exact hHC,
              by simp [NavIn, Rcur]; omega, ?_⟩, hrC1⟩
            simp only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              show (g1 c).data.mem Rcur = m0 Rcur by rw [hm1, writeWords_below _ _ _ (by omega)]]
            exact Repr_stable w enc hag1 t elem _ hRelem)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h3 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] ((oL + 1) + (12 + A.len))
          (Pre := fun c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rR + 2 ≤ H ∧ Fits w H ∧
            1 ≤ c2.data.regs rI ∧ Fits w (c2.data.regs rI))
          (B := fun _ => B₀) (by rw [← Nat.add_assoc (oL + 1) 12 A.len]; exact hb3)
          (fun c2 ⟨h1o, hRH, hfH, hI1, hfI⟩ => by
            have hfR1 : Fits w (c2.data.regs rR + 1) := fits_mono hfH (by omega)
            have hfSub : Fits w (c2.data.regs rI - 1) := fits_mono hfI (by omega)
            simp [SafeAll, Safe, exec, RAMBinOp.eval, h1o, hfR1, hfSub])
          (fun c2 ⟨h1o, hRH, _, _, _⟩ => by
            simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1o, hB₀]; omega)) (rfl : _ = 3)
        have h123 := detBT_seq h12 h3
          (fun c _ _ ⟨⟨hI, hq1, hI1⟩, hq2, hI2⟩ => by
            obtain ⟨hW1, hrC1, hrR1, _⟩ := hStep1 c (g1 c) hI hq1
            obtain ⟨_, hW, hHC, _, hIk, _, hfr, hcells⟩ := hI
            have hW2 := wrPre_after_post regQ_ge13 hW1 hq2
            have hrR2 : (gA (g1 c)).data.regs rR = Rcur := (keep7_fs hq2.2.2 rR).trans hrR1
            have hrI2 : (gA (g1 c)).data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
            have hrC0 := keep8_fs hfr rC
            have hll : l.length ≤ (acc ++ encodeListBits A.bits l).length := by
              rw [← hSplitBits (k + 1), List.length_append, List.length_append]
              have h1l : (l.take idx).length ≤ (preBits (k + 1)).length := by
                dsimp only [preBits]; clear *-
                induction (l.take idx) with | nil => simp | cons _ _ ih => simp [List.flatMap_cons]; omega
              have h2l : (l.drop idx).length ≤ (remBits (k + 1)).length := by
                dsimp only [remBits]; clear *-
                induction (l.drop idx) with | nil => simp [encodeListBits] | cons _ _ ih => simp [encodeListBits]; omega
              have hsum : (l.take idx).length + (l.drop idx).length = l.length := by
                rw [← List.length_append, List.take_append_drop]
              omega
            have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length = (acc ++ encodeListBits A.bits l).length := by
              rw [← List.length_append, List.append_assoc, hSplitBits (k + 1)]
            exact ⟨hW2.one, hrR2 ▸ (hcells idx hk).2.1, fits_mono hW.fit (by omega),
              by rw [hrI2]; omega, hrI2 ▸ fits_mono hW.fit (by omega)⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, (DetBT.len_eq (len' := 12 + A.len + 3) h123 (by omega)).mono (fun _ h => h)
          (fun c _ _ ⟨⟨⟨hI, hq1, hI1⟩, hq2, hI2⟩, _⟩ => ?_) (fun _ _ _ => le_rfl)
          (by dsimp only [elem, idx, List.length_cons, List.length_nil]; simp only [tBk, hkLe, ↓reduceDIte]; omega)⟩
        obtain ⟨hW1, hrC1, hrR1, hm1⟩ := hStep1 c (g1 c) hI hq1
        obtain ⟨_, hW, hHC, _, hIk, _, hfr, hcells⟩ := hI
        set c2 := gA (g1 c)
        set c3 := execs [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] c2
        have heqA : (accK ++ [true]) ++ A.bits elem = acc ++ preBits k := by
          dsimp only [accK]; rw [hpreStep]; simp [List.append_assoc]
        have hW2' : WrPre w regQ (acc ++ preBits k) (remBits k).length c2 := heqA ▸ wrPre_after_post regQ_ge13 hW1 hq2
        have hW3 : WrPre w regQ (acc ++ preBits k) (remBits k).length c3 :=
          ⟨hW2'.wpos, by simp [c3, execs, exec, RAMData.set, rD, rR, rI, rONE, hW2'.one],
            by simp [c3, execs, exec, RAMData.set, rD, rR, rI, rZ, hW2'.zero],
            by simp [c3, execs, exec, RAMData.set, rD, rR, rI, rWR, hW2'.wr],
            by simpa [c3, execs, exec, RAMData.set, Function.update_apply, rD, rR, rI, rC] using hW2'.words,
            by simpa [c3, execs, exec, RAMData.set, Function.update_apply, show regQ ≠ rI by decide,
              show regQ ≠ rR by decide, show regQ ≠ rD by decide] using hW2'.len,
            by simpa [c3, execs, exec, RAMData.set, Function.update_apply, rD, rR, rI, rC] using hW2'.fit⟩
        have hm2 : c2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) := by
          rw [hq2.2.1, hrC1, hm1, heqA]
          exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by rw [← heqA]; simp))
        have hrR2 : c2.data.regs rR = Rcur := (keep7_fs hq2.2.2 rR).trans hrR1
        have hm2_next : c2.data.mem (Rcur + 1) = m0 (Rcur + 1) := by
          have := (hcells idx hk).2.1; rw [hm2, writeWords_below _ _ _ (by omega)]
        refine ⟨by omega, hW3, hHC, by simpa [c3, execs, exec, RAMData.set] using hm2,
          by have hI2' : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
             simp [c3, execs, exec, RAMData.set, RAMBinOp.eval, rD, rR, rI, hI2', hW2'.one],
          by rw [show l.length - k = idx + 1 by omega, ← cellPtr_step_fs m0 idx p0]
             simp [c3, execs, exec, RAMData.set, RAMBinOp.eval, rD, rR, rI, hrR2, hW2'.one, hm2_next, Rcur],
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
            have : c3.data.regs i = c2.data.regs i := by simp [c3, execs, exec, RAMData.set, i3, i4, i7]
            rw [this, hq2.2.2 i i1 i2 i3 i4 i5 i6 i8, hq1.2.2 i i1 i2 i3 i4 i5 i6 i8,
              hfr i i1 i2 i3 i4 i5 i6 i7 i8], hcells⟩
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) (12 + A.len + 3)
          (tBk k) id (fun _ _ => False) (fun _ => B₀)).mono
          (fun _ h => hkLe h.1) (fun _ _ _ h => h.elim) (fun _ _ h => (hkLe h.1).elim) le_rfl⟩
    choose gBk hgBk using hBodyAll
    have hLoopBT := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ) Inv B₀ hbr hj
      (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, wrPre_goto _ h2, h3, h4, h5, h6, h7, h8⟩)
      (fun _ _ ⟨_, hW, _, _, hI0', _⟩ => by simp [condHolds, hI0', hW.zero])
      (fun _ _ _ ⟨_, hW, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero]) hgBk l.length
    obtain ⟨_, hFin0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
      (acc ++ preBits 0) (oL + ((12 + A.len + 3) + 2)) regQ_ge13 hfin
    have hFinBT := (DetBT.len_eq (DetBT.of_detB_blockTouched hFin0
      (wrConst_blockTouched regQ regQ_ge13 false (acc ++ preBits 0) _ hfin)) (wrConst_length _ _ _)).mono
      (Pre' := Inv 0) (B' := fun _ => B₀)
      (fun _ ⟨_, hW, _⟩ => by simpa [remBits, encodeListBits] using hW) (fun _ _ _ hq => hq)
      (fun c _ ⟨_, _, _, _, _, _, hfr, _⟩ => by
        have hsp := congrArg List.length (hSplitBits 0)
        simp only [List.length_append, remBits, Nat.sub_zero, List.drop_length, encodeListBits,
          List.length_cons, List.length_nil] at hsp
        rw [keep8_fs hfr rC, hB₀]
        exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append]; omega)) _) le_rfl
    have hTimeLe : OuterDFNativeKitSpqr.loopTSum tBk l.length + 16 ≤ tRest := by
      suffices ∀ k (hk : k ≤ l.length),
          OuterDFNativeKitSpqr.loopTSum tBk k + 16 ≤ 1 + listTimeSum A.time (l.drop (l.length - k)) by
        simpa [tRest] using this l.length le_rfl
      intro k hk; induction k with
      | zero => simp [OuterDFNativeKitSpqr.loopTSum, listTimeSum]
      | succ k ih =>
          have ih' := ih (by omega)
          have hdrop : l.drop (l.length - (k + 1)) = l.get ⟨l.length - (k + 1), by omega⟩ :: l.drop (l.length - k) := by
            rw [show l.length - k = (l.length - (k + 1)) + 1 by omega, ← List.cons_getElem_drop_succ (h := by omega)]; rfl
          rw [OuterDFNativeKitSpqr.loopTSum,
            show tBk k = 16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3 by simp only [tBk, hk, ↓reduceDIte], hdrop]
          simp only [listTimeSum]; omega
    exact ⟨_, (detBT_seq hLoopBT hFinBT (fun _ _ _ h0 => h0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono
      (fun d ed => by
        subst ed
        exact ⟨le_rfl, by simpa [preBits, remBits] using hW0, hHC0,
          by simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
             exact (writeWords_self hW0.words).symm,
          hI0, by simpa [Nat.sub_self] using hR0, fun _ _ _ _ _ _ _ _ _ => rfl, hcells0⟩)
      (fun _ _ _ _ _ => trivial) (fun d _ ed => by subst ed; exact le_rfl) hTimeLe⟩
  obtain ⟨_, hRestBT⟩ := hPt
  have hPR := detBT_seq hP hRestBT
    (fun c _ ⟨hc', hX⟩ _ => by
      obtain ⟨_, _, _, hlenM, _, hcells⟩ := hc'.repr; set hdr := navFrom c.data.mem R π
      obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.wrPre
      exact ⟨c.data.mem (hdr + 1),
        ⟨hw0, by simpa [tserListPre, exec, rI, rD, rR, rONE] using ho0,
          by simpa [tserListPre, exec, rI, rD, rR, rZ] using hz0,
          by simpa [tserListPre, exec, rI, rD, rR, rWR] using hwr0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hwd0,
          by simpa [tserListPre, exec, rI, rD, rR, regQ] using hl0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hf0⟩,
        by simpa [tserListPre, exec] using hc'.hpLeC, by simp [tserListPre, exec, hX, hdr, hlenM],
        by simp [tserListPre, exec, RAMBinOp.eval, hc'.wrPre.one, hX, hdr, cellPtr],
        by simpa [tserListPre, exec] using hcells⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [tserListPre, exec])
  exact blockTouched_after_navSer regQ_ge13 hnav (DetBT.len_eq hPR (by omega)).toBlockExitsTouched

private theorem nwTSer_serFOKT {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : TSerI w enc lenR t []) (hS0 : TSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) (hc : BlockAt p o (nwTSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) := by
  refine ⟨nwTSer_serFOK (spec := spec) hw h13 S0 M p o hb src hc, fun v => ?_⟩
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP : ∃ g, DetBT (spec := spec) w M p o (5 + S0.len + 5)
      (SerFPre w enc hb src regC (5 + S0.time v + 5) t v) g (fun _ _ => True)
      (5 + S0.time v + 5) (fun c => c.data.regs regC + (5 + S0.time v + 5)) := by
    refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
    set B₀ := c0.data.regs regC + (5 + S0.time v + 5) with hB₀
    have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o
      (Pre := fun c => c = c0) (B := fun _ => B₀) hbP (fun _ _ => nwSerPre_safe hw src lenR _)
      (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])
    set d0 := execs (nwSerPre w src lenR) c0
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
    have rHp1 : d0.data.regs regHp = c0.data.regs regHp :=
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have rC1 : d0.data.regs rC = c0.data.regs regC :=
      ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have hbt := S0.bits_le_time v; have hwf := wordsFor_le_self w (S0.bits v).length
    obtain ⟨_, hM0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb (d0.data.regs regHp) (d0.data.regs rR) v [] hbS
    have hW0 : WordsAt d0.data.mem (d0.data.regs rC) (packBits w []) := fun _ hk => by
      have h0 : wordsFor w 0 = 0 := by simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
      simp [h0] at hk'
    have hM := hM0.mono (Pre' := fun c => c = d0) (B' := fun _ => B₀)
      (fun c ec => by
        subst c
        exact ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1,
          by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩, rfl,
          by rw [rHp1, rC1]; exact hpre.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre.1⟩)
      (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [rC1, List.length_nil, Nat.zero_add, hB₀]; omega) le_rfl
    have h12 := detBT_seq hD1 hM (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _
      (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (B := fun _ => B₀) hbE (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
      (fun _ _ => by simp [nwSerPost, InstrsTouchedBelow, InstrTouchedBelow])
    have h123 := detBT_seq h12 hE
      (fun c _ ec ⟨_, hq1⟩ => by
        subst c
        exact ⟨(hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm).trans rWR1,
          by rw [(hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm).trans rC1, hq1.1]
             exact fits_mono hpre.2.2 (by simp; omega)⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (h123.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by simp [nwSerPre, nwSerPost])) (by simp [nwSerPre, nwSerPost])⟩
  exact hP.choose_spec.toBlockTouched

/-- **`nwTSerCode S0 regX o` (`hS0 : TSerIT S0`) meets `SerNatOKPT`!** -/
theorem serNatOKPT_of_nwTSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSerI w enc regQ t []) (hS0 : TSerIT S0)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwTSerCode S0 regX o)) :
    SerNatOKPT (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOKT := nwTSer_serFOKT (spec := spec) hw regQ_ge13 S0 hS0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨g, hg⟩ := hFOKT.1 v; have := htS v hvP
    refine ⟨g, hg.mono ?_ ?_ (by dsimp only; omega)⟩
    · rintro c ⟨hpc, hR, -, hC, -, _, hFit, -⟩
      exact ⟨hpc, hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
    · rintro c c' ⟨_, -, hOut, hC, -, _, hFit, -⟩ ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
      have hKOut := hK regOut serKeepN_regOut_regQ
      subst hws; dsimp only at hwlen; rw [packBits_length hw (S0.bits v)] at hwlen
      have hlen' : c'.data.regs regLen = (S0.bits v).length := by rwa [regLen_eq_regQ]
      refine ⟨hpc', ⟨?_, by rw [hKOut, hOut, hlen']; exact fits_mono hFit (by omega),
        by rw [hlen']; omega, hHp, hK regFp serKeepN_regFp_regQ, hK regSt serKeepN_regSt_regQ,
        fun a ha => by rw [hmem, hC, writeWords_below c.data.mem _ _ ha]⟩, hKOut⟩
      simp only [haltOut]; rw [hmem, hKOut, hOut, hC, hlen']
      exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp) (S0.bits v)
  · have := htS v hvP
    exact (hFOKT.2 v).mono
      (fun _ _ ⟨hR, _, hC, _, _, hFit, _⟩ => ⟨hR, by omega, fits_mono hFit (by dsimp only; omega)⟩)
      (fun _ _ ⟨_, _, hC, _, _, _, _⟩ => by dsimp only; rw [hC]; omega)

theorem flatNSer_nserIT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    NSerIT (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π) :=
  sessFlatSer_t (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π

theorem fsRecvStTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserProd_t regQ_ge13 (flatNSer_nserIT w BV256 rfl _)
    (tserProd_t regQ_ge13 (flatNSer_nserIT w .nat rfl _)
      (tserList_t (flatNSer_nserIT w (.prod .nat BV256) rfl [false]) _ _))

private theorem fsCrOptTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserOpt_t regQ_ge13 (tserProd_t regQ_ge13 (flatNSer_nserIT w _ rfl _) (fsRecvStTSer_t w _))

private theorem slotRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) :
    TSerIT (slotRTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (ofNSerI_t (flatNSer_nserIT w _ rfl _))

theorem fsPubRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
      (tserUntaggedSum_t regQ_ge13 (fsCrOptTSer_t w _) (ofNSerI_t (flatNSer_nserIT w _ rfl _))))

private theorem fsRatchetRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) :
    TSerIT (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
    (tserUntaggedSum_t regQ_ge13 (ofNSerI_t (flatNSer_nserIT w _ rfl _))
      (tserUntaggedSum_t regQ_ge13 (fsCrOptTSer_t w _) (ofNSerI_t (flatNSer_nserIT w _ rfl _))))

private theorem fsRatchetPreBitTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) :
    TSerIT (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tserUntaggedSum_t regQ_ge13
    (tserPrefixed_t regQ_ge13 [false] (fsRatchetRTSer_t w [true]))
    (tserPrefixed_t regQ_ge13 [true] (ofNSerI_t (flatNSer_nserIT w .unit rfl [true])))

/-- **Closed `DesOKT` for `phaseDesCode` on any `adm` type `t`**. -/
theorem phaseDesCode_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (3 + T) t In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) (sLayPtDesLen w hw t (adm_noTbl t ha))
      hb regC regQ regT regX (· = regSt) t (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w) In :=
    Compile.Touched.Native.ndes_desFOKNT'
      (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p (o + 4) hb
      regC regQ regT regX (· = regSt) In nwRegs_regC_regQ regX_ne_regHp
      (fun i hi => keep_fp_st_ok i (Or.inr hi))
      (fun bs v hv => ⟨(hIn bs v hv).1, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, (hIn bs v hv).2.1⟩) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using
    desOKT_of_desFOKT (spec := spec) (T := 3 + T) hpro hF0 rfl (by omega)
      (fun bs v hv => by have := (hIn bs v hv).2.2; omega)

section FsSlotAndRatchet

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem flatUnit_serNatOKPT {tS : ℕ} (hw : 0 < w)
    (htS : 20 ≤ tS) (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) regX o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len + 5) HB Hmax tS .unit
      (fun _ => True) Extra (fun bs _ => bs = []) := by
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M)
    (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl []))
    (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax) (tS := tS)
    (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤ tS
      rw [show (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] from rfl] at ht
      simp only [List.length_nil] at ht; omega) hc
  have hbits : ∀ u : Unit, (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [ofNSerI, flatNSer, hbits] using h

private theorem flatBool_serNatOKPT {tS : ℕ} (hw : 0 < w)
    (htS : 142 ≤ tS) (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])) regX o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len + 5) HB Hmax tS .bool
      (fun _ => True) Extra (fun bs b => bs = BitCodec.encode b) := by
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M)
    (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []))
    (ofNSerI_t (flatNSer_nserIT w .bool rfl [])) (HB := HB) (Hmax := Hmax) (tS := tS)
    (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).time v + 5) ≤ tS
      rw [show ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length = 1 by cases v <;> rfl] at ht
      simp only [navCode, Compile.MacroWord.Nav.navSteps,
        List.flatMap_nil, List.length_cons, List.length_nil] at ht; omega) hc
  have hbits : ∀ b : Bool, (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).bits b = BitCodec.encode b :=
    fun b => by cases b <;> rfl
  simpa [ofNSerI, hbits] using h

variable [Zero Pt]

theorem fsSlotCC_desOKT_bool {n q : ℕ} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧
      4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsOtherTD ℓ n)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).desLen .bool) hb
      (fsSlotCC ℓ Pt w hw n q).tD .bool In := by
  have hT3 : 3 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  simpa [fsSlotCC, oneStageGameCodecCode, show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by omega] using
    phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .bool rfl M p o hb
      (fsOtherTD ℓ n - 3) In (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]),
        trivial, by have := (hIn bs b hb').2; omega⟩) hc

theorem dynFsSlotCC_desOKT_rIn {n q : ℕ} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ)
    (In : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) v ∧
      ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) v ∧
      4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) w bs.length ≤ fsOtherTD ℓ n)
    (hc : BlockAt p o ((dynFsSlotCC ℓ Pt w hw n q).des (dynInTy .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsSlotCC ℓ Pt w hw n q).desLen (dynInTy .unit)) hb
      (dynFsSlotCC ℓ Pt w hw n q).tD (dynInTy .unit) In := by
  have hT3 : 3 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  simpa [dynFsSlotCC, dynOneStageGameCodecCode, dynInTy,
    show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by omega] using
    phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt (dynInTy .unit) rfl M p o hb
      (fsOtherTD ℓ n - 3) In (fun bs v hv => ⟨(hIn bs v hv).1, (hIn bs v hv).2.1,
        by have := (hIn bs v hv).2.2; omega⟩) hc

theorem fsSlotCC_serNatOKPT_unit {n q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).serLen .unit) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) :=
  flatUnit_serNatOKPT hw (by dsimp only [fsSlotCC, oneStageGameCodecCode, fsOtherTS]; omega) M p o HB Hmax hc

theorem fsSlotCC_serNatOKPT_bool {n q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).serLen .bool) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS .bool (fun _ => True) Extra
      (fun bs b => bs = BitCodec.encode b) :=
  flatBool_serNatOKPT hw (by dsimp only [fsSlotCC, oneStageGameCodecCode, fsOtherTS]; omega) M p o HB Hmax hc

theorem fsSlotCC_serNatOKPT_R {n q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ)
    {P : (slotOtccaCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).ser (slotOtccaCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsSlotCC ℓ Pt w hw n q).serLen (slotOtccaCodec ℓ Pt).R) HB Hmax
      (fsSlotCC ℓ Pt w hw n q).tS (slotOtccaCodec ℓ Pt).R P Extra
      (fun bs v => bs = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (slotRTSer w) (slotRTSer_t w) htS hc

end FsSlotAndRatchet

/-! ### Per-Phase `CodecCode` Decomposition & Closed `DesOKT` + `SerNatOKPT` for `fsRatchet2StageRC` -/

@[expose] def fsRatchetCCI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) :
    CodecCode (atomicSig ℓ Pt) :=
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn) (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5) (nwTSerCode_length sUnit regX) (2 ^ 20) (2 ^ 16)

@[expose] def fsRatchetCCP (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  singlePhaseCodecCode (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sPre regX) (5 + sPre.len + 5) (nwTSerCode_length sPre regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : CodecCode (atomicSig ℓ Pt) :=
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial) (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5) (nwTSerCode_length sUnit regX) (2 ^ 20) (2 ^ 16)

@[expose] def fsRatchetCCR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  singlePhaseCodecCode (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial) (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (nwTSerCode sR regX) (5 + sR.len + 5) (nwTSerCode_length sR regX) (2 ^ 20) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCO (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  singlePhaseCodecCode (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sR regX) (5 + sR.len + 5) (nwTSerCode_length sR regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)

@[expose] def fsRatchetCCF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : CodecCode (atomicSig ℓ Pt) :=
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  singlePhaseCodecCode (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (nwTSerCode sBool regX) (5 + sBool.len + 5) (nwTSerCode_length sBool regX) (2 ^ 20) (2 ^ 16)

theorem fsRatchet2StageRC_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    fsRatchet2StageRC rIn hrIn w hw n q E EC R =
      nativeRC2 E EC R (fsRatchetCCI ℓ Pt rIn hrIn w hw) (fsRatchetCCP ℓ Pt w hw n q)
        (fsRatchetCCC ℓ Pt w hw) (fsRatchetCCR ℓ Pt w hw q) (fsRatchetCCO ℓ Pt w hw n q)
        (fsRatchetCCF ℓ Pt w hw) (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
        (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) := rfl

section FsRatchetOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem fsRatchetCCI_serNatOKPT (hw : 0 < w) (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCI ℓ Pt rIn hrIn w hw).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCI ℓ Pt rIn hrIn w hw).serLen .unit) HB Hmax
      (fsRatchetCCI ℓ Pt rIn hrIn w hw).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) :=
  flatUnit_serNatOKPT hw (by dsimp only [fsRatchetCCI, singlePhaseCodecCode]; decide) M p o HB Hmax hc

theorem fsRatchetCCP_serNatOKPT {n q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ)
    {P : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote → Prop}
    {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsRatchetCCP ℓ Pt w hw n q).ser (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCP ℓ Pt w hw n q).serLen (.sum (fsaeadRatchetCodec ℓ Pt).R .unit)) HB Hmax
      (fsRatchetCCP ℓ Pt w hw n q).tS (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) P Extra
      (fun bs v => bs = (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetPreBitTSer w) (fsRatchetPreBitTSer_t w) htS hc

private theorem singlePhase20_desOKT (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (t : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt t = true) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧ 4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (2 ^ 20) t In :=
  (show 3 + (2 ^ 20 - 3) = 2 ^ 20 by decide) ▸
    phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt t ha M p o hb (2 ^ 20 - 3) In
      (fun bs v hv => let ⟨h1, h2, h3⟩ := hIn bs v hv; ⟨h1, h2, by omega⟩) hc

theorem fsRatchetCCC_desOKT (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧
      4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCC ℓ Pt w hw).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCC ℓ Pt w hw).desLen .bool) hb
      (fsRatchetCCC ℓ Pt w hw).tD .bool In :=
  singlePhase20_desOKT hw hPt M p o hb .bool rfl In
    (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]),
      trivial, (hIn bs b hb').2⟩) hc

theorem fsRatchetCCC_serNatOKPT (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCC ℓ Pt w hw).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCC ℓ Pt w hw).serLen .unit) HB Hmax
      (fsRatchetCCC ℓ Pt w hw).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) :=
  flatUnit_serNatOKPT hw (by dsimp only [fsRatchetCCC, singlePhaseCodecCode]; decide) M p o HB Hmax hc

theorem fsRatchetCCR_desOKT {q : ℕ} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → Unit → Prop)
    (hIn : ∀ bs u, In bs u → bs = [] ∧
      4 + ndesTD (sLayPt ℓ Pt .unit trivial) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCR ℓ Pt w hw q).des .unit o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCR ℓ Pt w hw q).desLen .unit) hb
      (fsRatchetCCR ℓ Pt w hw q).tD .unit In :=
  singlePhase20_desOKT hw hPt M p o hb .unit rfl In
    (fun bs u hu => ⟨(hIn bs u hu).1.trans (by cases u; rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl),
      trivial, (hIn bs u hu).2⟩) hc

theorem fsRatchetCCR_serNatOKPT {q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ)
    {P : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsRatchetCCR ℓ Pt w hw q).ser (fsaeadRatchetCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCR ℓ Pt w hw q).serLen (fsaeadRatchetCodec ℓ Pt).R) HB Hmax
      (fsRatchetCCR ℓ Pt w hw q).tS (fsaeadRatchetCodec ℓ Pt).R P Extra
      (fun bs v => bs = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetRTSer w []) (fsRatchetRTSer_t w []) htS hc

theorem fsRatchetCCO_serNatOKPT {n q : ℕ} (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ)
    {P : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q)
    (hc : BlockAt p o ((fsRatchetCCO ℓ Pt w hw n q).ser (fsaeadRatchetCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCO ℓ Pt w hw n q).serLen (fsaeadRatchetCodec ℓ Pt).R) HB Hmax
      (fsRatchetCCO ℓ Pt w hw n q).tS (fsaeadRatchetCodec ℓ Pt).R P Extra
      (fun bs v => bs = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsRatchetRTSer w []) (fsRatchetRTSer_t w []) htS hc

theorem fsRatchetCCF_desOKT (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → (Bool × Unit) → Prop)
    (hIn : ∀ bs bu, In bs bu → bs = BitCodec.encode bu.1 ∧
      4 + ndesTD (sLayPt ℓ Pt (.prod .bool .unit) ⟨trivial, trivial⟩) w bs.length ≤ 2 ^ 20)
    (hc : BlockAt p o ((fsRatchetCCF ℓ Pt w hw).des (.prod .bool .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCF ℓ Pt w hw).desLen (.prod .bool .unit)) hb
      (fsRatchetCCF ℓ Pt w hw).tD (.prod .bool .unit) In :=
  singlePhase20_desOKT hw hPt M p o hb (.prod .bool .unit) rfl In
    (fun bs ⟨b, _⟩ hbu => by
      obtain ⟨hbs, hT⟩ := hIn bs (b, ()) hbu
      exact ⟨by rw [hbs, sLayPt_layEnc_eq_sLay, sLay_layEnc]; cases b <;> rfl, ⟨trivial, trivial⟩, hT⟩) hc

theorem fsRatchetCCF_serNatOKPT (hw : 0 < w)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((fsRatchetCCF ℓ Pt w hw).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCF ℓ Pt w hw).serLen .bool) HB Hmax
      (fsRatchetCCF ℓ Pt w hw).tS .bool (fun _ => True) Extra
      (fun bs b => bs = BitCodec.encode b) :=
  flatBool_serNatOKPT hw (by dsimp only [fsRatchetCCF, singlePhaseCodecCode]; decide) M p o HB Hmax hc

end FsRatchetOK

end FsPhaseCodecsTouched

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
