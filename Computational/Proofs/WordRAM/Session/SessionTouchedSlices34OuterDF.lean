/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI

/-!
# SessionTouchedSlices34OuterDF — Slice s4 OuterDF phase codecs and 3-phase closers

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt)
open _root_.ReductionDsl (B CostedReduction Env GhostStT Iface Sig Ty atomicFig8Ops atomicSig
  e2eSessionCodec fig8SmCodecDF recvResultDec recvResultT smQT smQenc smRT)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open RamLib.Instr (condHolds goto goto_data)
open RamLib.Spec (BlockAt)
open Compile.CodeSizeDepth (RedOps)
open Compile.Codec (desPrologue)
open Compile.CompCompile (CompXB compReq)
open Compile.CompileCodec (CodecCode)
open Compile.ExtAssembleC (QueryCode)
open Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regFp
  regHp wireEval wireSpec)
open Compile.MacroExtDet (DetB det_of)
open Compile.MacroWord.Nav (fits_mono rC rD rI rN rONE rR rSB rT rWR
  rX rZ set_mem set_regs)
open Compile.MacroWord.Ser (DetB.len_eq iteC iteC_parts)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.Phase (Hmax InvN LayoutOK regC regOut regSt regX)
open Compile.PhaseSim (haltOut)
open Compile.Prims (Safe SafeAll exec execs)
open Compile.QueryG (regQ unpackWords_writeWords_packBits
  writeWords_below)
open Compile.ReSamp (reSampI reSampR)
open Compile.Spec (compFitsW)
open Compile.Templates.Common (block_mono)
open DslWordCodecProofs (packBits_length)
open Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Native.Bits (bitsAt_append)
open Native.BitsRd (rdFixOK)
open Native.Code (rdFix_length)
open Native.Des (TagW ntag)
open Native.DesI (NDesPre fixBits_one_one fixBits_one_zero
  rdPre_prefix)
open Native.DesTag (TagLay.depth idx_le_depth)
open Native.Layout (TagLay TagOK fixBits layEnc tagPay)
open Native.LeafSpec (RdPost RdPre)
open Native.PqLay (aEnc)
open Native.PqPhaseLaySer (regLen_ge13)
open Native.SerI (nwSerCode nwSerCode_length serKeepN_regFp_regQ
  serKeepN_regOut_regQ serKeepN_regSt_regQ)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (adm)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode_length
  sLayPtDesLen)
open Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst sEnc_eq_aEnc tyFlat tyFlat_noTbl)
open Compile.Touched.Basic (BlockTouched InstrTouchedBelow
  InstrsTouchedBelow isSimpleAll simple_blockTouched)
open Compile.Touched.MacroWord (DesOKT DetBT detBT_ite_false
  detBT_ite_true detBT_point detBT_seq detBT_straight)
open Compile.Touched.Native (NTagIT ntag_t nwSer_serFOKT
  rdFix_blockTouched)
open Compile.Touched.NativePhase (SerNatOKPT)
open Compile.Touched.Queries (sessFlatSer_t)
open Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open DynIdsTransducers (dynFig8SmDFCodecCode)
open Fig8Compile (SessRedParams compileFig8Adv fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Fig8ExtCode (fig8UnliftedOpB mkSessRedParams
  sessBaseExtCodeC sessFlatTag sessPureExtCode)
open Fig8PhaseCodecs (Fig8DFRMatch assoc6Val
  assoc6Val_fig8SmDFQLOfQ assocSumCode_length assocSumVal fig8SmDFCodecCode fig8SmDFQDesCode
  fig8SmDFQDesLen fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc
  fig8SmDFR_decR_eq_rdec fig8SmRSerCode fig8SmRSerLen fig8SmRTSer fig8SmSer fig8SmSerLen
  natLeavesFit_fig8SmDFQLOfQ phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen sumL6
  sumR6 valFitsW_of_natLeavesFit_and_len)
open Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Fig8TightCodecs (fig8SmDFQL_layConst65_le ndesTD65
  tyNoList)
open LinkSlices (sessQueryMaxF8)
open NatFieldsFit (natFieldsFit)
open OuterDFNativeKitPhase (LeftTagPost boolPhaseDesCode
  boolPhaseDesLen heapSumIdx heapSumIdxLen heapSumIdx_length heapSumIdx_ok leftTagBits
  ndesLeftTagCode ndesLeftTagLen rdLeftTag rdLeftTagLen rdLeftTag_length rdLeftTag_ok smQTagLay
  smQTagLay_depth smRTFitsTS smRTFlatConst smRTSerCode smRTSerLen smRT_arm0_encode
  smRT_arm1_encode smRT_arm2_encode)
open SessionTouchedSlices (RAMPhaseRawHaltsAt
  desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT)
open SessionTouchedSlices34Fig8 (Fig8CCEq Fig8InitDesSpec Fig8PhasesHaltStepBody
  fig8SmRSerCode_serNatOKPT_outBound fig8Sm_phases_haltStep_of_ext_gen phaseDesCode_bool_desOKT
  sLayPt_desFOKNT_st65 spk_assocSumVal_eq)
open SpkExtCode (SerNatPost SerNatPre nativeRC
  regLen_eq_regQ sLayPtPhaseDesLen)
open WireTransport (WireIso)

section SliceS4OuterDFPhaseCodecs

/-! ### 1. `rdLeftTag_blockTouched` → `ndesLeftTag_blockTouched` -/

private theorem keep6_rd {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → r1 i = r2 i)
    (i : Fin numRegs) (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide)
    (h3 : i ≠ rI := by decide) (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide)
    (h6 : i ≠ rSB := by decide) : r1 i = r2 i :=
  h i h1 h2 h3 h4 h5 h6

private theorem keep5_pre {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → r1 i = r2 i)
    (i : Fin numRegs) (h1 : i ≠ rZ := by decide) (h2 : i ≠ rONE := by decide)
    (h3 : i ≠ rI := by decide) (h4 : i ≠ rT := by decide) (h5 : i ≠ rD := by decide) :
    r1 i = r2 i :=
  h i h1 h2 h3 h4 h5

private theorem rdLeftTag_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ (K idx o : ℕ), K < 2 ^ w → idx ≤ K → BlockAt p o (rdLeftTag K o) →
      BlockTouched (spec := spec) w M p o (rdLeftTagLen K) (RdPre w (leftTagBits K idx))
        (fun c => c.data.regs rC + (c.data.regs rSB + (leftTagBits K idx).length) / w + 1)
  | 0, idx, o, _, hidx, hc => by
      have : idx = 0 := by omega
      subst this
      exact simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] hc rfl
        (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  | K + 1, idx, o, hK, hidx, hc => by
      have hw1 : 1 ≤ w := by
        by_contra hnw
        have hw0 : w = 0 := by omega
        subst hw0; simp at hK
      obtain ⟨hFix, hIte⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ([RAMInstr.const rD (K + 1)] : List (RAMInstr numRegs)).length = 1 := rfl
      have hTl : (rdLeftTag K (o + 16 + 1 + 2)).length = rdLeftTagLen K := rdLeftTag_length K _
      simp only [hEl, hTl] at hbr hj hT
      by_cases heq : idx = K + 1
      · subst heq
        have hbits : leftTagBits (K + 1) (K + 1) = fixBits 1 1 := by simp [leftTagBits, fixBits_one_one]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 1 o hw1 (by decide) hFix
        have hFT := DetBT.of_detB_blockTouched hF0
          (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1 1 o hw1 (by decide) hFix)
        rw [rdFix_length, ← hbits] at hFT
        have hF := hFT.mono (Q' := fun c c' => RdPre w (leftTagBits (K + 1) (K + 1)) c ∧
          RdPost (leftTagBits (K + 1) (K + 1)) 1 c c')
          (B' := fun c => c.data.regs rC + (c.data.regs rSB + (leftTagBits (K + 1) (K + 1)).length) / w + 1)
          (fun _ h => h) (fun _ _ h hq => ⟨h, hq⟩)
          (fun _ _ _ => by rw [hbits]) le_rfl
        have hEb := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rD (K + 1)] _
          (Pre := fun _ => True) (B := fun _ => 0) hE
          (fun _ _ => by simp [SafeAll, Safe, show Fits w (K + 1) from hK])
          (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
        have hBranch := detBT_ite_false (.eq rN rZ) (lt := rdLeftTagLen K)
          (Pre := fun c1 => c1.data.regs rN = 1 ∧ c1.data.regs rZ = 0) (B := fun _ => 0) hbr hj hEb
          (fun _ _ ⟨hN1, hZ0⟩ => by simp [condHolds, hN1, hZ0]) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
        exact (DetBT.len_eq (len' := rdLeftTagLen (K + 1)) (detBT_seq hF hBranch
          (fun _ _ hpre ⟨_, hq⟩ => ⟨hq.1, (keep6_rd hq.2.2.2 rZ).trans hpre.zero⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _))
          (by simp [rdLeftTagLen])).toBlockTouched
      · have hidxK : idx ≤ K := by omega
        have hbits : leftTagBits (K + 1) idx = fixBits 1 0 ++ leftTagBits K idx := by
          simp [leftTagBits, heq, fixBits_one_zero]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 0 o hw1 (by decide) hFix
        have hFT := DetBT.of_detB_blockTouched hF0
          (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1 0 o hw1 (by decide) hFix)
        rw [rdFix_length] at hFT
        have hF := hFT.mono (Pre' := RdPre w (leftTagBits (K + 1) idx))
          (Q' := fun c c' => RdPre w (leftTagBits (K + 1) idx) c ∧ RdPost (fixBits 1 0) 0 c c')
          (B' := fun c => c.data.regs rC + (c.data.regs rSB + (leftTagBits (K + 1) idx).length) / w + 1)
          (fun _ h => by
            have h' : RdPre w (fixBits 1 0 ++ leftTagBits K idx) _ := hbits ▸ h
            exact ⟨h'.wpos, h'.one, h'.zero, h'.wr, (bitsAt_append.mp h'.bits).1,
              fits_mono h'.fit (by simp only [List.length_append]; omega)⟩)
          (fun _ _ h hq => ⟨h, hq⟩)
          (fun c _ _ => by
            have := Nat.div_le_div_right (c := w) (by rw [hbits, List.length_append]; omega :
              c.data.regs rSB + (fixBits 1 0).length ≤ c.data.regs rSB + (leftTagBits (K + 1) idx).length)
            omega) le_rfl
        obtain ⟨gK, hK0⟩ := rdLeftTag_ok (spec := spec) (w := w) M p K idx (o + 16 + 1 + 2)
          (lt_of_le_of_lt (Nat.le_succ K) hK) hidxK hT
        have hKT := DetBT.of_detB_blockTouched hK0 (rdLeftTag_blockTouched (spec := spec) M p K idx
          (o + 16 + 1 + 2) (lt_of_le_of_lt (Nat.le_succ K) hK) hidxK hT)
        have hBranch := detBT_ite_true (.eq rN rZ) (le := 1)
          (Pre := fun c1 => c1.data.regs rN = 0 ∧ c1.data.regs rZ = 0 ∧ RdPre w (leftTagBits K idx) c1)
          (B := fun c1 => c1.data.regs rC + (c1.data.regs rSB + (leftTagBits K idx).length) / w + 1)
          hbr hj hKT (fun _ _ ⟨hN0, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
          (fun _ _ ⟨_, _, hP⟩ => ⟨hP.wpos, hP.one, hP.zero, hP.wr, hP.bits, hP.fit⟩) (fun _ _ _ => le_rfl)
        exact (DetBT.len_eq (detBT_seq hF hBranch
          (fun c _ hpre ⟨_, hN0, hSB, hM, hR⟩ => by
            have h1 := keep6_rd hR rONE; have hz := keep6_rd hR rZ
            have hwr := keep6_rd hR rWR; have hC := keep6_rd hR rC
            have hpre' : RdPre w (fixBits 1 0 ++ leftTagBits K idx) c := hbits ▸ hpre
            have hf := hpre'.fit; simp only [List.length_append] at hf
            exact ⟨hN0, hz.trans hpre.zero, ⟨hpre.wpos, h1.trans hpre.one, hz.trans hpre.zero,
              hwr.trans hpre.wr, by rw [hM, hC, hSB]; exact (bitsAt_append.mp hpre'.bits).2,
              by rw [hC, hSB]; exact fits_mono hf (by omega)⟩⟩)
          (fun _ _ _ => le_rfl)
          (fun c _ _ ⟨_, _, hSB, _, hR⟩ => by
            rw [keep6_rd hR rC, hSB, hbits, List.length_append, show c.data.regs rSB +
              (fixBits 1 0).length + (leftTagBits K idx).length =
              c.data.regs rSB + ((fixBits 1 0).length + (leftTagBits K idx).length) by omega]))
          (by simp [rdLeftTagLen])).toBlockTouched

/-- **`ndesLeftTagCode` meets `BlockTouched`** strictly below `c.data.regs regHp + (ntag ...).alloc v`. -/
theorem ndesLeftTag_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (enc : (b : S.Base) → S.den b → List Bool)
    (M : RAMMacros) (p : RAMProgram numRegs)
    {t : Ty S} (T : TagLay t) (hT : TagW w T) (hdep : TagLay.depth T < 2 ^ w)
    (o : ℕ) (v : t.denote) (hl : TagOK enc T v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (ndesLeftTagCode enc hw T hT o)) :
    let B := ntag w enc hw T hT
    let bs := leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v
    BlockTouched (spec := spec) w M p o (ndesLeftTagLen enc hw T hT)
      (NDesPre w bs (B.alloc v)) (fun c => c.data.regs regHp + B.alloc v) := by
  set B := ntag w enc hw T hT; set pfx := leftTagBits (TagLay.depth T) (T.idx v)
  obtain ⟨hRd, hBc⟩ := blockAt_app hc (rdLeftTag_length (TagLay.depth T) o)
  have hBt : NTagIT B := ntag_t w enc hw T hT
  obtain ⟨_, hBd⟩ := hBt.detBT (spec := spec) M p (o + rdLeftTagLen (TagLay.depth T)) v hl hv hBc
  have hidxLe := idx_le_depth T v; have hidxFits : Fits w (T.idx v) := lt_of_le_of_lt hidxLe hdep
  obtain ⟨_, hL0⟩ := rdLeftTag_ok (spec := spec) (w := w) M p (TagLay.depth T) (T.idx v) o hdep hidxLe hRd
  have hL := (DetBT.of_detB_blockTouched hL0
    (rdLeftTag_blockTouched (spec := spec) M p (TagLay.depth T) (T.idx v) o hdep hidxLe hRd)).mono
    (Pre' := NDesPre w (pfx ++ tagPay enc T v) (B.alloc v))
    (Q' := fun c c' => NDesPre w (pfx ++ tagPay enc T v) (B.alloc v) c ∧ LeftTagPost pfx (T.idx v) c c')
    (B' := fun c => c.data.regs regHp + B.alloc v)
    (fun _ h => rdPre_prefix h) (fun _ _ h hq => ⟨h, hq⟩)
    (fun c _ h => by
      have := h.sR; have := h.Rhp
      have := Nat.div_le_div_right (c := w) (by dsimp only [pfx]; simp :
        c.data.regs rSB + (leftTagBits (TagLay.depth T) (T.idx v)).length ≤
          c.data.regs rSB + (pfx ++ tagPay enc T v).length)
      omega) le_rfl
  exact (detBT_seq hL hBd
    (fun c _ _ ⟨⟨hw0, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩, r2D, r2SB, m2, r2o⟩ => by
      simp only [List.length_append] at hsR hfitS hfitH
      refine ⟨⟨hw0, by rw [r2o rONE (by decide)]; exact h1, by rw [r2o rZ (by decide)]; exact hz,
        by rw [r2o rWR (by decide)]; exact hwr, by rw [m2, r2o rC (by decide), r2SB]; exact (bitsAt_append.mp hbits).2,
        by rw [r2o rC (by decide), r2SB, r2o rR (by decide), show c.data.regs rSB + pfx.length +
          (tagPay enc T v).length = c.data.regs rSB + (pfx.length + (tagPay enc T v).length) by omega]; exact hsR,
        by rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp,
        by rw [r2o rC (by decide), r2SB]; exact fits_mono hfitS (by omega),
        by rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega)⟩, r2D, hidxFits⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, _, _, _, r2o⟩ => by rw [r2o regHp (by decide)])).toBlockTouched

/-! ### 2. Tight `fig8SmDFCodecCode_step_desOKT65` & `boolPhaseDesOKT` -/

private theorem assoc6Val_eq_s34 {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

/-- **Tight `67`-slope `DesOKT` for `(fig8SmCodecDF ℓ Pt).Q` on `fig8SmDFCodecCode`.** -/
theorem fig8SmDFCodecCode_step_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2124 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodecDF ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodecDF ℓ Pt).Q) hb tD
      (fig8SmCodecDF ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t) := by
  let ha := fig8SmDFQL_adm (ℓ := ℓ) (Pt := Pt)
  let lD := sLayPtDesLen w hw (fig8SmDFQL ℓ Pt) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw (fig8SmDFQL ℓ Pt) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0
    (sLayPt_desFOKNT_st65 (spec := spec) hw hPt (fig8SmDFQL ℓ Pt) ha rfl M p (o + 4) hb hdes)
    (by decide)
  let In0 : List Bool → (fig8SmDFQL ℓ Pt).denote → Prop := fun bs v =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fig8SmDFQL ℓ Pt) (adm_noTbl _ ha)) v ∧
    ValFitsW w (aEnc ℓ Pt) (fig8SmDFQL ℓ Pt) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ ⟨v0, h0, he⟩ => ⟨v0, h0, (spk_assocSumVal_eq v0).trans he⟩)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ ⟨v1, h1, he⟩ => ⟨v1, h1, (spk_assocSumVal_eq v1).trans he⟩)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3
    (fun _ _ ⟨v2, h2, he⟩ => ⟨v2, h2, (spk_assocSumVal_eq v2).trans he⟩)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104)
    (In' := fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t)
    (by omega) (by omega) hF3 ha4 (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, _⟩ := hQ t hqt
      have hlay := (fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      refine ⟨assocSumVal (assocSumVal (assocSumVal (fig8SmDFQLOfQ t))),
        ⟨assocSumVal (assocSumVal (fig8SmDFQLOfQ t)),
          ⟨assocSumVal (fig8SmDFQLOfQ t), ⟨fig8SmDFQLOfQ t,
            ⟨hbs.trans hlay, valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ ha)
              (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf) (by rwa [← hlay])⟩,
            rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [spk_assocSumVal_eq, assoc6Val_eq_s34, hvR, assoc6Val_fig8SmDFQLOfQ])
  simpa only [fig8SmDFCodecCode, Fig8PhaseCodecs.fig8SmDFDesLen, fig8SmDFQDesLen,
      phaseDesAssoc6Len, show 3 + (1 + lD + 104) = 4 + lD + 104 by omega] using
    desOKT_of_desFOKT (spec := spec) (T := tD) hpro hF4 rfl htD3 (fun bs _ ⟨t, hqt, hbs, _⟩ => by
      have hC := fig8SmDFQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      obtain ⟨_, _, htBound⟩ := hQ t hqt
      dsimp only [ndesTD65]; rw [hbs]; omega)

theorem boolPhaseDesOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (hT : w + 72 ≤ T)
    (hc : BlockAt p o (boolPhaseDesCode ℓ Pt w hw o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (boolPhaseDesLen ℓ Pt w hw) HB T .bool
      (fun bs b => bs = [b]) := by
  have hLen : boolPhaseDesLen ℓ Pt w hw = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial := by
    simp [boolPhaseDesLen, sLayPtPhaseDesLen, phaseDesLen]; omega
  rw [hLen]
  exact phaseDesCode_bool_desOKT (spec := spec) hw hPt M p o HB T hT hc

/-! ### 3. `heapSumIdx_blockTouched` → `smRT_serNatOKPT` & `smRT_serNatOKPT_zero` -/

private theorem heapSumIdx_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ {t : Ty S} (T : TagLay t) (hb hp : ℕ) (v : t.denote) (o : ℕ),
      Fits w hp → TagLay.depth T < 2 ^ w → BlockAt p o (heapSumIdx (TagLay.depth T) o) →
      BlockTouched (spec := spec) w M p o (heapSumIdxLen (TagLay.depth T))
        (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
          Repr w enc hb hp c.data.mem t v (c.data.regs rI)) (fun _ => hp)
  | _, .one _, _, _, _, o, _, _, hc =>
      simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] hc rfl
        (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  | .sum t₁ t₂, .cons L T', hb, hp, v, o, hfHp, hdep, hc => by
      obtain ⟨hLd, hIte⟩ := blockAt_app
        (b₁ := [.load rT rI])
        (b₂ := iteC (.eq rT rZ) (o + 1)
          (fun o' => [.bin .add rI rI rONE, .load rI rI] ++
            (heapSumIdx (TagLay.depth T') (o' + 2) ++ [.bin .add rD rD rONE]))
          (fun _ => [.copy rD rZ])) hc (rfl : ([RAMInstr.load rT rI]).length = 1)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ∀ o', ([RAMInstr.bin .add rI rI rONE, .load rI rI] ++
          (heapSumIdx (TagLay.depth T') o' ++ [RAMInstr.bin .add rD rD rONE])).length =
          2 + (heapSumIdxLen (TagLay.depth T') + 1) := fun _ => by
        simp [heapSumIdx_length]; omega
      have hTl : ([RAMInstr.copy rD rZ] : List (RAMInstr numRegs)).length = 1 := rfl
      simp only [hEl, hTl] at hbr hj hT
      have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.load rT rI] o
        (Pre := fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
          Repr w enc hb hp c.data.mem (.sum t₁ t₂) v (c.data.regs rI))
        (B := fun _ => hp) hLd (fun _ _ => by simp [SafeAll, Safe]) (fun c ⟨_, _, hR⟩ => by
          have hlt : c.data.regs rI < hp := by cases v <;> (have := hR.2.2.1; omega)
          simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt)) (rfl : _ = 1)
      cases v with
      | inl a =>
          have hTb := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.copy rD rZ] (o + 1 + (2 + (heapSumIdxLen (TagLay.depth T') + 1)) + 2)
            (Pre := fun _ => True) (B := fun _ => hp) hT
            (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
          have hBr := detBT_ite_true (.eq rT rZ) (Pre := fun c1 => c1.data.regs rT = 0 ∧ c1.data.regs rZ = 0)
            (B := fun _ => hp) hbr hj hTb (fun _ _ ⟨hT0, hZ0⟩ => by simp [condHolds, hT0, hZ0])
            (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
          exact (DetBT.len_eq (detBT_seq hLoad hBr (fun _ _ ⟨_, hz, _, _, _, hm0, _⟩ rfl =>
            ⟨by simp [execs, exec, set_regs, hm0], by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz]⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
            (by simp [TagLay.depth, heapSumIdxLen])).toBlockTouched
      | inr b =>
          obtain ⟨hStep, hRest⟩ := blockAt_app (b₁ := [.bin .add rI rI rONE, .load rI rI]) hE
            (rfl : ([RAMInstr.bin .add rI rI rONE, .load rI rI]).length = 2)
          obtain ⟨hMid, hInc⟩ := blockAt_app hRest (heapSumIdx_length (TagLay.depth T') _)
          obtain ⟨_, hM0⟩ := heapSumIdx_ok (spec := spec) enc M p T' hb hp b _ hfHp
            (by simp only [TagLay.depth] at hdep; omega) hMid
          have hM := DetBT.of_detB_blockTouched hM0 (heapSumIdx_blockTouched (spec := spec) enc M p T'
            hb hp b _ hfHp (by simp only [TagLay.depth] at hdep; omega) hMid)
          have hStepB := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rI rI rONE, .load rI rI] (o + 1 + 1)
            (Pre := fun c1 => c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rI + 2 ≤ hp ∧
              Repr w enc hb hp c1.data.mem t₂ b (c1.data.mem (c1.data.regs rI + 1)))
            (B := fun _ => hp) hStep
            (fun c1 ⟨h1, _, hle, _⟩ => by
              have hf1 : Fits w (c1.data.regs rI + 1) := fits_mono hfHp (by omega)
              simp [SafeAll, Safe, RAMBinOp.eval, h1, hf1])
            (fun c1 ⟨h1, _, hle, _⟩ => by
              have hlt1 : c1.data.regs rI + 1 < hp := by omega
              simpa [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1] using hlt1))
            (rfl : _ = 2)).mono (Q' := fun _ c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rZ = 0 ∧
              Repr w enc hb hp c2.data.mem t₂ b (c2.data.regs rI)) (t' := 2) (fun _ h => h)
            (fun _ _ ⟨h1, hz, _, hRb⟩ _ =>
              ⟨by simp [execs, exec, set_regs, show rONE ≠ rI by decide, h1],
               by simp [execs, exec, set_regs, show rZ ≠ rI by decide, hz],
               by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hRb⟩)
            (fun _ _ _ => le_rfl) (by decide)
          have hIncB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rD rD rONE] (o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T')))
            (Pre := fun c3 => c3.data.regs rONE = 1 ∧ c3.data.regs rD = T'.idx b) (B := fun _ => hp)
            ((show o + 1 + 1 + 2 + heapSumIdxLen (TagLay.depth T') =
              o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T')) by omega) ▸ hInc)
            (fun _ ⟨h1, hD⟩ => by
              have hle : T'.idx b + 1 ≤ TagLay.depth (TagLay.cons L T') := by
                have := idx_le_depth T' b; simp only [TagLay.depth]; omega
              have hf1 : Fits w (T'.idx b + 1) := fits_mono hdep hle
              simp [SafeAll, Safe, RAMBinOp.eval, h1, hD, hf1])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
          have hSM := detBT_seq hStepB hM (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have hSMI := detBT_seq hSM hIncB (fun _ _ _ ⟨⟨h1', _, _⟩, hD, _, hR⟩ =>
            ⟨(hR rONE (by decide) (by decide) (by decide)).trans h1', hD⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have hBr := detBT_ite_false (.eq rT rZ) (lt := 1)
            (Pre := fun c1 => c1.data.regs rT = 1 ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧
              c1.data.regs rI + 2 ≤ hp ∧ Repr w enc hb hp c1.data.mem t₂ b (c1.data.mem (c1.data.regs rI + 1)))
            (B := fun _ => hp) hbr hj (DetBT.len_eq hSMI (by omega))
            (fun _ _ ⟨hT1, _, hZ0, _, _⟩ => by simp [condHolds, hT1, hZ0])
            (fun _ _ ⟨_, h1, hz, hle, hRb⟩ => ⟨h1, hz, hle, hRb⟩) (fun _ _ _ => le_rfl)
          exact (DetBT.len_eq (detBT_seq hLoad hBr (fun _ _ ⟨h1, hz, _, _, hle, hm1, hRb⟩ rfl =>
            ⟨by simp [execs, exec, set_regs, hm1], by simp [execs, exec, set_regs, show rONE ≠ rT by decide, h1],
             by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz],
             by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hle,
             by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hRb⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
            (by simp [TagLay.depth, heapSumIdxLen])).toBlockTouched

private theorem arm_proj_serNat_BT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (proj : List (RAMInstr numRegs)) (t_arm : Ty (atomicSig ℓ Pt)) (hf : tyFlat t_arm = true)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (v_arm : t_arm.denote)
    (o HB Hmax tS tArm : ℕ)
    (hpt : 2 * (5 + (48 * ((t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm).length +
      flatTimeConst t_arm []) + 5) ≤ tArm)
    (hArmLe : proj.length + tArm / 2 ≤ tS / 2)
    (hSafe : ∀ c, SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c →
      SafeAll w proj c ∧ InstrsTouchedBelow (c.data.regs regHp) proj c ∧
      Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem t_arm v_arm ((execs proj c).data.regs regX) ∧
      (execs proj c).data.mem = c.data.mem ∧ (∀ i, i ≠ regX → (execs proj c).data.regs i = c.data.regs i))
    (hc : BlockAt p o (proj ++ nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [])
      regX (o + proj.length))) :
    ∃ g, DetBT (spec := spec) w M p o
      (proj.length + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).len + 5))
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1)) g
      (fun c c' => SerNatPost w (tS / 2)
        (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v c c' ∧
        c'.data.regs regOut = c.data.regs regOut)
      (proj.length + tArm / 2) (fun c => c.data.regs regHp + tS) := by
  obtain ⟨hP, hS⟩ := blockAt_app hc rfl
  let S_arm := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S_arm
    (sessFlatSer_t regLen_ge13 t_arm hf []) M p (o + proj.length) HB regX hS
  obtain ⟨gS, hgS⟩ := hFOKT.1 v_arm
  have ht0 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [] v_arm
  rw [flatSer_bits regLen_ge13 t_arm hf [] v_arm] at ht0
  have htB : 5 + S_arm.time v_arm + 5 ≤ tArm / 2 := by dsimp only [S_arm]; omega
  have htB_tS : 2 * (5 + S_arm.time v_arm + 5) ≤ tS := by omega
  have hS_detB : DetB (spec := spec) w M p (o + proj.length) (5 + S_arm.len + 5)
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS t_arm v_arm (fun _ => True)) gS
      (fun d d' => SerNatPost w (tS / 2)
        (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v d d' ∧
        d'.data.regs regOut = d.data.regs regOut) (tArm / 2) := by
    refine det_of (hgS.mono ?_ ?_ htB)
    · rintro d ⟨hpc, hR, -, hC, -, _, hFit, -⟩
      exact ⟨hpc, by rw [sEnc_eq_aEnc ℓ Pt]; exact hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
    · rintro d d' ⟨_, -, hOut, hC, -, _, hFit, -⟩ ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
      have hKOut := hK regOut (regLen_eq_regQ ▸ serKeepN_regOut_regQ)
      have hKFp := hK regFp (regLen_eq_regQ ▸ serKeepN_regFp_regQ)
      have hKSt := hK regSt (regLen_eq_regQ ▸ serKeepN_regSt_regQ)
      subst hws; dsimp only at hwlen; rw [packBits_length hw (S_arm.bits v_arm)] at hwlen
      refine ⟨hpc', ⟨?_, by rw [hKOut, hOut, hlen]; exact fits_mono hFit (by omega), by rw [hlen]; omega,
        hHp, hKFp, hKSt, fun a ha => by rw [hmem, hC, writeWords_below d.data.mem _ _ ha]⟩, hKOut⟩
      simp only [haltOut]
      rw [hmem, hKOut, hOut, hC, hlen, unpackWords_writeWords_packBits hw d.data.mem (d.data.regs regHp),
        flatSer_bits regLen_ge13 t_arm hf [] v_arm]
  have hSdet := DetBT.of_detB_blockTouched hS_detB ((hFOKT.2 v_arm).mono
    (Pre' := SerNatPre w (aEnc ℓ Pt) HB Hmax tS t_arm v_arm (fun _ => True))
    (B' := fun d => d.data.regs regHp + tS)
    (fun _ _ ⟨hR, _, hC, _, _, hFit, _⟩ => ⟨by rw [sEnc_eq_aEnc ℓ Pt]; exact hR, by omega,
      fits_mono hFit (by dsimp only; omega)⟩)
    (fun _ _ ⟨_, _, hC, _, _, _, _⟩ => by dsimp only; rw [hC]; omega))
  have hPdet := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) proj o
    (Pre := SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1))
    (B := fun c => c.data.regs regHp + tS) hP (fun c hc' => (hSafe c hc').1)
    (fun c hc' => InstrsTouchedBelow.mono (hSafe c hc').2.1 (Nat.le_add_right _ _))).mono
    (Q' := fun c c' => SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c ∧
      Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem t_arm v_arm (c'.data.regs regX) ∧
      c'.data.mem = c.data.mem ∧ (∀ i, i ≠ regX → c'.data.regs i = c.data.regs i))
    (fun _ h => h)
    (fun c _ hc' _ => let ⟨_, _, hR, hm, hr⟩ := hSafe c hc'; ⟨hc', by rw [hr regHp (by decide), hm]; exact hR, hm, hr⟩)
    (fun _ _ _ => le_rfl) le_rfl
  have hSeq := detBT_seq hPdet hSdet
    (fun _ _ _ ⟨⟨_, hOut, hC, hHB, hHm, hFit, _⟩, hR, _, hr⟩ =>
      ⟨hR, by rw [hr regOut (by decide), hr regHp (by decide)]; exact hOut,
       by rw [hr regC (by decide), hr regHp (by decide)]; exact hC,
       by rw [hr regHp (by decide)]; exact hHB, by rw [hr regHp (by decide)]; exact hHm, hFit, trivial⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, _, _, hr⟩ => by rw [hr regHp (by decide)])
  refine ⟨_, hSeq.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) le_rfl⟩
  rintro _ _ _ ⟨⟨_, _, hm1, hr1⟩, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hOutEq⟩
  exact ⟨⟨h1, h2, h3, h4.trans (hr1 regHp (by decide)), h5.trans (hr1 regFp (by decide)),
    h6.trans (hr1 regSt (by decide)), fun a ha => by rw [h7 a (by rw [hr1 regHp (by decide)]; exact ha), hm1]⟩,
    hOutEq.trans (hr1 regOut (by decide))⟩

private theorem smRT_serNatOKPT_gen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB_ser HB_q Hmax tS : ℕ) (hFB : FB + 1 < HB_q) (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) HB_ser Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (smRTFitsTS ℓ Pt tS q)
      (fun c => HB_q ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) := by
  have hw0 : 0 < w := by omega
  have hf4 : Fits w 4 := lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  have hMain : ∀ v, smRTFitsTS ℓ Pt tS q v →
      ∃ g, DetBT (spec := spec) w M p o (smRTSerLen ℓ Pt w)
        (SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
          (fun c => HB_q ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
            (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))) g
        (fun c c' => SerNatPost w (tS / 2)
          (fun bs _ => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
            ((e2eSessionCodec ℓ Pt).rdec q v)) v c c' ∧ c'.data.regs regOut = c.data.regs regOut)
        (tS / 2) (fun c => c.data.regs regHp + tS) := by
    intro v hvT
    have hPreLen : ([RAMInstr.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] ++
        (heapSumIdx 4 (o + 4) ++ [RAMInstr.const rI 2, .const rT 4])).length = 35 := by
      simp [heapSumIdx_length 4, heapSumIdxLen]
    obtain ⟨hPreBlk, hOuter⟩ := blockAt_app hc hPreLen
    obtain ⟨hInit4, hMidRest⟩ := blockAt_app (b₁ := [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI]) hPreBlk rfl
    obtain ⟨hHeapIdx, hEnd2⟩ := blockAt_app hMidRest (heapSumIdx_length 4 (o + 4))
    let PreQ := SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
      (fun c => HB_q ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
    have hPreDet : ∃ gPre, DetBT (spec := spec) w M p o 35 PreQ gPre
        (fun c c1 => PreQ c ∧ c1.data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
          c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧ c1.data.regs rONE = 1 ∧ c1.data.mem = c.data.mem ∧
          (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → c1.data.regs i = c.data.regs i))
        31 (fun c => c.data.regs regHp + tS) := by
      refine detBT_point _ _ _ (fun c0 _ hc0 => ?_)
      have ⟨_, _, _, _, _, hFit0, hHBq0, hRq0⟩ := hc0
      have hfHp0 : Fits w (c0.data.regs regHp) := fits_mono hFit0 (by omega)
      have hfFB1 : Fits w (FB + 1) := fits_mono hfHp0 (by omega)
      have hf0 : Fits w 0 := Nat.two_pow_pos w; have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have hf2 : Fits w 2 := fits_mono hf4 (by omega)
      have hI4 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] o
        (Pre := fun c => c = c0) (B := fun _ => c0.data.regs regHp + tS) hInit4
        (fun c e => by subst c; simp [SafeAll, Safe, hf0, hf1, hfFB1])
        (fun c e => by subst c; have hlt : FB + 1 < c0.data.regs regHp + tS := by omega
                       simpa [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs] using hlt))
        (rfl : _ = 4)).mono (Q' := fun c _ => c = c0) (t' := 4)
        (fun _ e => e) (fun _ _ e _ => e) (fun _ _ _ => le_rfl) (by simp)
      obtain ⟨_, hH0⟩ := heapSumIdx_ok (spec := spec) (aEnc ℓ Pt) M p (smQTagLay ℓ Pt)
        HB_q (c0.data.regs regHp) (smQenc (ℓ := ℓ) (Pt := Pt) q) (o + 4) hfHp0
        (by rw [smQTagLay_depth]; exact hf4) hHeapIdx
      have hHT := DetBT.of_detB_blockTouched hH0 (heapSumIdx_blockTouched (spec := spec) (aEnc ℓ Pt) M p
        (smQTagLay ℓ Pt) HB_q (c0.data.regs regHp) (smQenc (ℓ := ℓ) (Pt := Pt) q) (o + 4) hfHp0
        (by rw [smQTagLay_depth]; exact hf4) hHeapIdx)
      rw [smQTagLay_depth] at hHT
      have hH := hHT.mono (Q' := fun d d' => d'.data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
        d'.data.mem = d.data.mem ∧ ∀ i, i ≠ rI → i ≠ rT → i ≠ rD → d'.data.regs i = d.data.regs i)
        (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => Nat.le_add_right (c0.data.regs regHp) tS) le_rfl
      have hE2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rI 2, .const rT 4] (o + 4 + 29) (Pre := fun _ => True) (B := fun _ => c0.data.regs regHp + tS) hEnd2
        (fun _ _ => by simp [SafeAll, Safe, hf2, hf4]) (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]))
        (rfl : _ = 2)).mono (Q' := fun _ _ => True) (t' := 2) (fun _ h => h) (fun _ _ _ _ => trivial)
        (fun _ _ _ => le_rfl) (by decide)
      have hIH := detBT_seq hI4 hH (fun _ _ _ e => by subst e; exact ⟨by simp [execs, exec, set_regs],
        by simp [execs, exec, set_regs], by simpa [execs, exec, set_regs] using hRq0⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hIHE := detBT_seq hIH hE2 (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine ⟨_, DetBT.len_eq (hIHE.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by omega)) (by simp [heapSumIdxLen])⟩
      rintro _ _ ec ⟨⟨_, hDH, hmH, hrH⟩, -⟩ -
      refine ⟨ec.symm ▸ hc0, by simpa [execs, exec, set_regs, show rD ≠ rI by decide, show rD ≠ rT by decide] using hDH,
        by simp [execs, exec, set_regs], by simp [execs, exec, set_regs],
        by have h1 := hrH rONE (by decide) (by decide) (by decide)
           simp [execs, exec, set_regs, show rONE ≠ rI by decide, show rONE ≠ rT by decide] at h1 ⊢; exact h1,
        by simpa [execs, exec] using hmH, fun i hz h1 hi ht hd => by
          have h := hrH i hi ht hd; simp [execs, exec, set_regs, hz, h1, hi, ht] at h ⊢; exact h⟩
    obtain ⟨gPre, hPre⟩ := hPreDet
    set S0 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []
    set S1 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []
    set S2 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []
    set l0 := 1 + (5 + S0.len + 5); set l1 := 3 + (5 + S1.len + 5); set l2 := 4 + (5 + S2.len + 5)
    obtain ⟨hbr1, hj1, hInner, hArm0⟩ := iteC_parts (p := p) hOuter
    have hInnerLen : (iteC (.lt rD rT) (o + 35 + 1)
        (fun o2 => [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE, .load regX regX] ++
          nwSerCode S2 regX (o2 + 4))
        (fun o2 => [.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
          nwSerCode S1 regX (o2 + 3))).length = l2 + 2 + l1 := by simp [iteC, nwSerCode_length, l1, l2]; omega
    have hArm0Len : ([RAMInstr.load regX regX] ++ nwSerCode S0 regX (o + 35 + (l2 + 2 + l1) + 2 + 1)).length = l0 := by
      simp [nwSerCode_length, l0]; omega
    simp only [hInnerLen, hArm0Len] at hbr1 hj1 hArm0
    obtain ⟨hbr2, hj2, hArm2, hArm1⟩ := iteC_parts (p := p) hInner
    have hArm2Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
        .load regX regX] ++ nwSerCode S2 regX (o + 35 + 1 + 1 + 4)).length = l2 := by
      simp [nwSerCode_length, l2]; omega
    have hArm1Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
        nwSerCode S1 regX (o + 35 + 1 + l2 + 2 + 3)).length = l1 := by simp [nwSerCode_length, l1]; omega
    simp only [hArm2Len, hArm1Len] at hbr2 hj2 hArm1
    have hMidPre : ∀ c, PreQ c →
        (PreQ c ∧ (gPre c).data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
          (gPre c).data.regs rI = 2 ∧ (gPre c).data.regs rT = 4 ∧ (gPre c).data.regs rONE = 1 ∧
          (gPre c).data.mem = c.data.mem ∧
          (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i)) →
        SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) (gPre c) := by
      intro c _ ⟨⟨hR, hOut, hC, hHB, hHm, hFit, _⟩, _, _, _, h1, hm, hr⟩
      have hHp := keep5_pre hr regHp; have hX := keep5_pre hr regX
      have hO := keep5_pre hr regOut; have hC' := keep5_pre hr regC
      exact ⟨by rwa [hHp, hm, hX], by rwa [hO, hHp], by rwa [hC', hHp], by rwa [hHp], by rwa [hHp], hFit, h1⟩
    have hPostTransfer : ∀ {Out : List Bool → (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
        {c d c' d' : RAMCfg numRegs},
        (SerNatPost w (tS / 2) Out v d d' ∧ d'.data.regs regOut = d.data.regs regOut) →
        d.data.mem = c.data.mem →
        (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → d.data.regs i = c.data.regs i) →
        d'.data = c'.data →
        (SerNatPost w (tS / 2) Out v c c' ∧ c'.data.regs regOut = c.data.regs regOut) := by
      intro Out c d c' d' ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, oOut⟩ hm hr hd'
      have hHp := keep5_pre hr regHp
      refine ⟨⟨by simpa [haltOut, hd'] using o1, by simpa [hd'] using o2, by simpa [hd'] using o3,
        by rw [← hd']; exact o4.trans hHp, by rw [← hd']; exact o5.trans (keep5_pre hr regFp),
        by rw [← hd']; exact o6.trans (keep5_pre hr regSt),
        fun a ha => by rw [← hd']; exact (o7 a (hHp ▸ ha)).trans (congrFun hm a)⟩,
        by rw [← hd']; exact oOut.trans (keep5_pre hr regOut)⟩
    let QRes := fun c c' => SerNatPost w (tS / 2)
      (fun bs _ => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) v c c' ∧ c'.data.regs regOut = c.data.regs regOut
    have hFinish {Pmid : RAMCfg numRegs → Prop} {Qmid : RAMCfg numRegs → RAMCfg numRegs → Prop}
        {tBr : ℕ} {gBr : RAMCfg numRegs → RAMCfg numRegs}
        (hBr : DetBT (spec := spec) w M p (o + 35) ((l2 + 2 + l1) + 2 + l0)
          Pmid gBr Qmid tBr (fun c1 => c1.data.regs regHp + tS))
        (hLink : ∀ c, PreQ c →
          (PreQ c ∧ (gPre c).data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
            (gPre c).data.regs rI = 2 ∧ (gPre c).data.regs rT = 4 ∧ (gPre c).data.regs rONE = 1 ∧
            (gPre c).data.mem = c.data.mem ∧
            (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i)) →
          Pmid (gPre c))
        (hPost : ∀ c, (gPre c).data.mem = c.data.mem →
          (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i) →
          Qmid (gPre c) (gBr (gPre c)) → QRes c (gBr (gPre c)))
        (ht : 31 + tBr ≤ tS / 2) :
        ∃ g, DetBT (spec := spec) w M p o (smRTSerLen ℓ Pt w) PreQ g QRes (tS / 2)
          (fun c => c.data.regs regHp + tS) := by
      have hAll := detBT_seq hPre hBr (fun c _ hP hq => hLink c hP hq) (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by rw [keep5_pre hq.2.2.2.2.2.2 regHp])
      exact ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) (fun c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hP⟩ => hPost c hm hr hP)
        (fun _ _ _ => le_rfl) ht⟩
    have htS128 : 128 ≤ tS := by unfold smRTFitsTS at hvT; omega
    have hArm0_go (hidx : (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) < 2)
        (hLen : 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ tS)
        (hOutEq : (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v) =
          BitCodec.encode v.1) :
        ∃ g, DetBT (spec := spec) w M p o (smRTSerLen ℓ Pt w) PreQ g QRes (tS / 2)
          (fun c => c.data.regs regHp + tS) := by
      have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) [] ≤ smRTFlatConst ℓ Pt := le_max_left _ _
      have htArm : 2 * (5 + (48 * (((Ty.opt (B 32 : Ty (atomicSig ℓ Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.1).length + flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm0_encode]; omega
      obtain ⟨_, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0 [.load regX regX] (.opt (B 32)) rfl
        v v.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, hR1, _⟩, _⟩ := hc'; have hlt : c.data.regs regX < c.data.regs regHp := by omega
          exact ⟨by simp [SafeAll, Safe], by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt,
            by simpa [execs, exec, set_regs] using hR1, rfl, fun _ hi => by simp [execs, exec, set_regs, hi]⟩) hArm0
      have hBr := detBT_ite_true (.lt rD rI) (le := l2 + 2 + l1)
        (Pre := fun c1 => c1.data.regs rD < 2 ∧ c1.data.regs rI = 2 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS) hbr1 hj1 hA
        (fun _ _ ⟨hD, hI, _⟩ => by simp [condHolds, hD, hI]) (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      exact hFinish hBr (fun c _ hq => ⟨hq.2.1 ▸ hidx, hq.2.2.1, hMidPre c hq.1 hq⟩)
        (fun c hm hr hPost => by
          rw [smRT_arm0_encode, ← hOutEq] at hPost
          exact hPostTransfer hPost (by simpa [goto_data] using hm)
            (fun i h1 h2 h3 h4 h5 => by simpa [goto_data] using hr i h1 h2 h3 h4 h5) rfl)
        (by simp; omega)
    have hArm1_go (hidx : 2 ≤ (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
          (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) < 4)
        (hLen : 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length + smRTFlatConst ℓ Pt) ≤ tS)
        (hOutEq : (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v) =
          BitCodec.encode (v.2.1.map recvResultDec)) :
        ∃ g, DetBT (spec := spec) w M p o (smRTSerLen ℓ Pt w) PreQ g QRes (tS / 2)
          (fun c => c.data.regs regHp + tS) := by
      have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤
          smRTFlatConst ℓ Pt := (le_max_left _ _).trans (le_max_right _ _)
      have htArm : 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.2.1).length + flatTimeConst (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm1_encode]; omega
      obtain ⟨_, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0
        [.bin .add regX regX rONE, .load regX regX, .load regX regX] (.opt recvResultT) rfl
        v v.2.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, _, _, _, hp2Le, hR21, _⟩, _, _, _, _, hFit, h1⟩ := hc'
          have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
          have hlt1 : c.data.regs regX + 1 < c.data.regs regHp := by omega
          have hlt2 : c.data.mem (c.data.regs regX + 1) < c.data.regs regHp := by omega
          exact ⟨by simp [SafeAll, Safe, RAMBinOp.eval, h1, hfX1],
            by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1, hlt1, hlt2],
            by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hR21, rfl,
            fun _ hi => by simp [execs, exec, set_regs, hi]⟩) hArm1
      have hBr2 := detBT_ite_true (.lt rD rT) (le := l2)
        (Pre := fun c2 => c2.data.regs rD < 4 ∧ c2.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c2)
        (B := fun c2 => c2.data.regs regHp + tS) hbr2 hj2 hA
        (fun _ _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4]) (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hBr1 := detBT_ite_false (.lt rD rI) (lt := l0)
        (Pre := fun c1 => 2 ≤ c1.data.regs rD ∧ c1.data.regs rD < 4 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS) hbr1 hj1 hBr2
        (fun _ _ ⟨hD2, _, hI, _, _⟩ => by simp [condHolds, hI]; omega)
        (fun _ _ ⟨_, hD4, _, hT4, hP⟩ => ⟨hD4, hT4, hP⟩) (fun _ _ _ => le_rfl)
      exact hFinish hBr1
        (fun c _ hq => ⟨hq.2.1 ▸ hidx.1, hq.2.1 ▸ hidx.2, hq.2.2.1, hq.2.2.2.1, hMidPre c hq.1 hq⟩)
        (fun c hm hr hPost => by
          rw [smRT_arm1_encode, ← hOutEq] at hPost
          exact hPostTransfer hPost (by simpa [goto_data] using hm)
            (fun i h1 h2 h3 h4 h5 => by simpa [goto_data] using hr i h1 h2 h3 h4 h5)
            (by simp [goto_data]))
        (by simp; omega)
    rcases q with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | p_cr)
    · exact hArm0_go (by change 0 < 2; decide) (by unfold smRTFitsTS at hvT; exact hvT) rfl
    · exact hArm0_go (by change 1 < 2; decide) (by unfold smRTFitsTS at hvT; exact hvT) rfl
    · exact hArm1_go ⟨by change 2 ≤ 2; decide, by change 2 < 4; decide⟩ (by unfold smRTFitsTS at hvT; exact hvT) rfl
    · exact hArm1_go ⟨by change 2 ≤ 3; decide, by change 3 < 4; decide⟩ (by unfold smRTFitsTS at hvT; exact hvT) rfl
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤
          smRTFlatConst ℓ Pt := (le_max_right _ _).trans (le_max_right _ _)
      have htArm : 2 * (5 + (48 * (((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.2.2).length + flatTimeConst (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm2_encode]; unfold smRTFitsTS at hvT
        have hmap : (e2eSessionCodec ℓ Pt).rdec (.inr p_cr) v = v.2.2 := by rcases v with ⟨_, _, _ | _⟩ <;> rfl
        rw [hmap] at hvT
        change 2 * (64 + 48 * (BitCodec.encode v.2.2).length + smRTFlatConst ℓ Pt) ≤ tS at hvT; omega
      obtain ⟨_, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0
        [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE, .load regX regX]
        (.opt GhostStT) rfl v v.2.2 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, _, _, _, hp2Le, _, hR22⟩, _, _, _, _, hFit, h1⟩ := hc'
          have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
          have hfP2 : Fits w (c.data.mem (c.data.regs regX + 1) + 1) := fits_mono hFit (by omega)
          have hlt1 : c.data.regs regX + 1 < c.data.regs regHp := by omega
          have hlt2 : c.data.mem (c.data.regs regX + 1) + 1 < c.data.regs regHp := by omega
          have hne1 : rONE ≠ regX := by decide
          exact ⟨by simp [SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1, hfX1, hfP2],
            by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1, hlt1, hlt2],
            by simpa [execs, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1] using hR22,
            by simp [execs, exec, set_mem], fun _ hi => by simp [execs, exec, set_regs, hi]⟩) hArm2
      have hBr2 := detBT_ite_false (.lt rD rT) (lt := l1)
        (Pre := fun c2 => c2.data.regs rD = 4 ∧ c2.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c2)
        (B := fun c2 => c2.data.regs regHp + tS) hbr2 hj2 hA
        (fun _ _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4]) (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hBr1 := detBT_ite_false (.lt rD rI) (lt := l0)
        (Pre := fun c1 => c1.data.regs rD = 4 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS) hbr1 hj1 hBr2
        (fun _ _ ⟨hD, hI, _, _⟩ => by simp [condHolds, hD, hI]) (fun _ _ ⟨hD, _, hT4, hP⟩ => ⟨hD, hT4, hP⟩)
        (fun _ _ _ => le_rfl)
      exact hFinish hBr1 (fun c _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hMidPre c hq.1 hq⟩)
        (fun c hm hr hPost => by
          rw [smRT_arm2_encode,
            show BitCodec.encode v.2.2 = (OracleRangeCodec.codec (G := SessG ℓ) (.inr p_cr)).encode
              ((e2eSessionCodec ℓ Pt).rdec (.inr p_cr) v) from by rcases v with ⟨_, _, _ | _⟩ <;> rfl] at hPost
          exact hPostTransfer hPost (by simpa [goto_data] using hm)
            (fun i h1 h2 h3 h4 h5 => by simpa [goto_data] using hr i h1 h2 h3 h4 h5)
            (by simp [goto_data]))
        (by simp; omega)
  exact ⟨tS / 2, tS / 2, by omega, fun v hvT =>
    let ⟨g, hg⟩ := hMain v hvT
    ⟨g, block_mono hg.toDetB (fun _ _ h => h) (fun _ _ _ _ _ ⟨_, hq⟩ => hq) le_rfl⟩,
    fun v hvT => (hMain v hvT).choose_spec.toBlockTouched⟩

/-- **Closed `SerNatOKPT` for `smRTSerCode` at heap base `HB`** (`smRTFitsTS ℓ Pt tS q`). -/
theorem smRT_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS : ℕ) (hFB : FB + 1 < HB) (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (smRTFitsTS ℓ Pt tS q)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) := by
  obtain ⟨tS', hw', hsum, h1, h2⟩ := smRT_serNatOKPT_gen (spec := spec) (M := M) hw3 FB o HB HB Hmax tS hFB q hc
  exact ⟨tS', hw', hsum,
    fun v hv => let ⟨g, hg⟩ := h1 v hv
      ⟨g, block_mono hg (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ =>
        ⟨hR, hOut, hC, hHB, hHm, hFit, hHB, hRq⟩) (fun _ _ _ _ _ hq => hq) le_rfl⟩,
    fun v hv => (h2 v hv).mono
      (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ => ⟨hR, hOut, hC, hHB, hHm, hFit, hHB, hRq⟩)
      (fun _ _ _ => le_rfl)⟩

/-- **Closed `SerNatOKPT` for `smRTSerCode` at serializer base `0`** (`nativeRC_handle_touched_lt` form). -/
theorem smRT_serNatOKPT_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS : ℕ) (hFB : FB + 1 < HB) (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) 0 Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (smRTFitsTS ℓ Pt tS q)
      (fun c => HB ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) :=
  smRT_serNatOKPT_gen (spec := spec) (M := M) hw3 FB o 0 HB Hmax tS hFB q hc

/-! ### 4. Concrete Slice `s4` (`OuterDF`) 3-Phase Closers -/

theorem outerDFSlice_phases_haltStep_of_ext {ℓ w n qep q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : Fig8CCEq (tD := tD) (tS := tS) (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc
      (fig8SmCodecDF ℓ Pt).Q
      (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))
      (fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : fig8StepTS ℓ w n qep ≤ tS)
    (hHB512 : 513 ≤ HB) (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ q + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    Fig8PhasesHaltStepBody (q := q) (tD := tD) (FB := FB) (HB := HB) (dst := dst)
      (xI := xI) (xS := xS) (xF := xF) (Δ := Δ) (B := B) (bankSize := bankSize) (W_chal := W_chal)
      hWin hI cc qc R₀ x Q_in
      (fun t r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r) := by
  let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact fig8Sm_phases_haltStep_of_ext_gen (G := Fig8DFG Pt ℓ) (gc := fig8SmCodecDF ℓ Pt)
    hWin hPt hI cc (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0)
    (fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) hccEq hrIn qc R₀ hOps x Q_in
    (fun t ht => (hQin t ht).2) hQMaxFit htD htS_min hHB512 hHBq hB hBank hWH
    (fun t r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
    (fun p hblkDS => fig8SmDFCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      p 0 HB cc.tD cc.tS Q_in (fun t' ht' => by
        obtain ⟨hnf', hl'⟩ := hQin t' ht'
        refine ⟨hnf', fits_mono hQMaxFit hl', ?_⟩
        rw [hccEq.1]; dsimp only [fig8StepTD] at htD; have := Nat.mul_le_mul_left 67 hl'; omega)
      (by rw [hccEq.1]; dsimp only [fig8StepTD] at htD; omega) hblkDS)
    (fun t hb0 P_pre p o hblkSS => by
      have hserR : cc.ser (fig8SmCodecDF ℓ Pt).R = fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w := by
        rw [hccEq.2.2.2.2.2.2.1]; rfl
      have hserLenR : cc.serLen (fig8SmCodecDF ℓ Pt).R = fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w := by
        rw [hccEq.2.2.2.2.2.2.2]; rfl
      rw [hserR] at hblkSS; rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (hccEq.2.1 ▸ htS) hblkSS)
    (fun t r hr => fig8SmDFR_decR_eq_rdec hLaw w t r hr.1)

theorem dynFig8SmDFCodecCode_ccEq {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    Fig8CCEq (tD := tD) (tS := tS) hw0 (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS)
      (fig8SmCodecDF ℓ Pt).Q (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0)
      (fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SliceS4OuterDFPhaseCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF
