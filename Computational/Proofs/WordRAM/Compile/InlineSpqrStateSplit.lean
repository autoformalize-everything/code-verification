/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Macro-free `.spqrStateSplit` entry (`InlineSpqrStateSplit`, lane L1) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Ty Ops AtomicPureOp AtomicSort atomicSig atomicPureOps spqrStatePartsT)
open CryptoVerification.E2E (Bytes)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Repr BlobAt)
open Compose (FinPost)
open ExprCompile (Gen codeUn)
open CodeSizeCompile (smallP_append wideSum_of_smallP FinW GenW genW_un)
open CodeSizeDepth (genW_mono_L)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open Templates.BytesOps (enc_len)
open Templates.SpqrAssemble (DetTB detTAt_intro detTAt_step_detTB detTAt_step_detTB_end)
open Templates.SpqrSplitTypes (FlatPqState spqrMDecode)
open Templates.SpqrSplitPure (spqrMDecode_none_iff spqrMDecode_some)
open Templates.SpqrStateParse (rHpBase spqrV1ListCost spqrParseBlock spqrParseBlock_length
  sp_spqrParseBlock)
open Templates.SpqrStateParseLoopDet (spqrParseTimeBound50 spqrParseBlock_detTB)
open Templates.SpqrStateSplitOut (spqrOutBound spqrSplitOutLen spqrSplitOut spqrSplitOut_length
  sp_spqrSplitOut spqrSplitOut_none_detTB spqrSplitOut_some_detTB)
open AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)
open CompileRegimeInline (unaryDetTB_both singleTbl_OKT)

@[expose] def spqrStateSplitFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  spqrParseBlock w dst oF ++ spqrSplitOut rHpBase w dst (oF + 1573)

@[simp] theorem spqrStateSplitFin_length (w dst oF : Nat) :
    (spqrStateSplitFin w dst oF).length = 4144 := by simp [spqrStateSplitFin, spqrSplitOutLen]

@[expose] def spqrStateSplitX (bs : Bytes) : Nat := 50 * bs.length + 14100000

private theorem finW_spqrStateSplit {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => spqrStateSplitFin w dst oF) 4144 2 0 := fun _ dst oF hd ho =>
  ⟨spqrStateSplitFin_length w dst oF, Nat.le_of_eq (wideSum_of_smallP (by omega)
    (smallP_append.mpr ⟨sp_spqrParseBlock hwN (by omega) (by omega),
      sp_spqrSplitOut rHpBase (Nat.le_trans hw hwN) hwN (by omega)
        (by unfold spqrSplitOutLen; omega)⟩))⟩

private theorem spqrStateSplitFin_detTB {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : Bytes) (hb dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrStateSplitFin w dst oF)) :
    DetTB (spec := spec) w M p oF 4144
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + spqrStateSplitX bs)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp)
          c.data.mem (.base (.bytes 32)) bs (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧
        FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.opt spqrStatePartsT)
          hb dst (spqrStateSplitX bs) ((atomicPureOps ℓ Pt).eval .spqrStateSplit bs) c c')
      (spqrStateSplitX bs) (fun c => c.data.regs regHp + spqrStateSplitX bs) := by
  have hbOut : BlockAt p (oF + 1573) (spqrSplitOut rHpBase w dst (oF + 1573)) :=
    blk_r 1573 hblk (spqrParseBlock_length w dst oF)
  refine detTAt_intro fun c0 ⟨⟨hdr, _, hbh, hfit⟩, _, hfBs0, hBlob⟩ => ?_
  have hfBs : Fits w (9 * bs.length + 1) := enc_len bs ▸ hfBs0
  set q0 := c0.queries; set fp := c0.data.regs regFp; set hp := c0.data.regs regHp
  set m0 := c0.data.mem; set x := m0 (fp + (dst + 1)); set B0 := hp + spqrStateSplitX bs
  have hfDst : Fits w (fp + dst) := fits_mono hfit (by dsimp only [B0]; unfold spqrStateSplitX; omega)
  have dP := spqrParseBlock_detTB (spec := spec) (M := M) (fp := fp) (q0 := q0)
    dst oF hblk.left hw (by omega) hBlob (fits_mono hfit (by dsimp only [B0]; unfold spqrStateSplitX; omega))
  refine detTAt_step_detTB dP
    ⟨rfl, rfl, rfl, by show m0 (fp + dst + 1) = x; rw [Nat.add_assoc], fun _ _ => rfl⟩
    (by dsimp only [B0]; unfold spqrStateSplitX; omega)
    (fun c1 ⟨hrb, hq1, hfp1, hlow1, hlo1, hhi1, hmdec⟩ => ?_)
    rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; omega)
  set hpDyn := c1.data.regs regHp
  rcases hdec : spqrMDecode bs with _ | st <;> rw [hdec] at hmdec
  · have heval : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = none :=
      (spqrMDecode_none_iff bs ℓ Pt).mp hdec
    have dN := spqrSplitOut_none_detTB (spec := spec) (M := M) ℓ Pt rHpBase dst (oF + 1573)
      hb fp hpDyn q0 B0 c1.data.mem hw hbOut (by omega) hfDst
      (by dsimp only [B0]; unfold spqrStateSplitX; omega)
    rw [show spqrSplitOutLen = 2571 from rfl] at dN
    exact detTAt_step_detTB_end dN ⟨hq1, hfp1, rfl, hmdec, fun _ _ _ => rfl⟩ le_rfl
      (fun _ ⟨hq2, hfp2, hhp2, hlow2, hR2⟩ =>
        ⟨hq2, hfp2, by omega, by rw [hhp2]; unfold spqrStateSplitX; omega,
         fun a ha hne => (hlow2 a (by omega) hne).trans (hlow1 a ha), by rwa [heval]⟩)
      rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; omega)
  · obtain ⟨hstV, heval_all⟩ := spqrMDecode_some hdec
    have heval : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = some (st.toParts bs) := heval_all ℓ Pt
    have hlc : spqrV1ListCost st ≤ 18 * bs.length := by
      have := hstV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have := hstV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      unfold spqrV1ListCost; omega
    have hout_eq : spqrOutBound st = spqrV1ListCost st + 14000000 := rfl
    have hleB : hpDyn + spqrOutBound st ≤ B0 := by
      dsimp only [B0]; unfold spqrStateSplitX; omega
    have dS := spqrSplitOut_some_detTB (spec := spec) (M := M) ℓ Pt rHpBase dst (oF + 1573)
      hb fp hp hpDyn x q0 B0 m0 bs st hw hbOut hlo1 (by omega) hbh hBlob hstV hfBs hfDst
      (fits_mono hfit hleB) hleB
    rw [show spqrSplitOutLen = 2571 from rfl] at dS
    exact detTAt_step_detTB_end dS ⟨hq1, hfp1, rfl, hmdec.1, hrb, fun a ha _ => hlow1 a ha, hmdec.2⟩
      le_rfl (fun _ ⟨hq2, hfp2, hlo2, hhi2, hlow2, hR2⟩ =>
        ⟨hq2, hfp2, by omega, by unfold spqrStateSplitX; omega, hlow2, by rwa [heval]⟩)
      rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; rw [hdec]; dsimp only; omega)

@[expose] def codeSpqrStateSplit (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrStateSplitFin w dst oF)

variable (ℓ : Nat) (Pt : Type)

@[expose] def spqrStateSplitOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit where
  code := codeSpqrStateSplit w; len := (· + 4144); req := opReq; x := spqrStateSplitX

private theorem spqrStateSplitOp_both [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (spqrStateSplitOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B ∧
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateSplitOp ℓ Pt w) :=
  unaryDetTB_both (spqrStateSplitFin w) 4144 (spqrStateSplitFin_length w) spqrStateSplitX
    fun _ dst room oF hb bs hrm hblk => spqrStateSplitFin_detTB ℓ Pt bs hb dst room oF hrm hw hblk

theorem spqrStateSplitOp_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (spqrStateSplitOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  (spqrStateSplitOp_both ℓ Pt w B hw).1

theorem spqrStateSplitOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateSplitOp ℓ Pt w) :=
  (spqrStateSplitOp_both ℓ Pt w B hw).2

theorem spqrStateSplitOp_req_le (w ra : Nat) : (spqrStateSplitOp ℓ Pt w).req ra ≤ ra + 7 := by
  show max 2 (ra + 1) ≤ ra + 7; omega

theorem spqrStateSplitOp_len_le (w la : Nat) :
    (spqrStateSplitOp ℓ Pt w).len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit := by
  show la + 4144 ≤ la + 8192 + _; omega

theorem spqrStateSplitOp_genW_193 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (ga : Gen) (la ra La : Nat) (hA : GenW (2 ^ 193) ga la ra La) :
    GenW (2 ^ 193) ((spqrStateSplitOp ℓ Pt w).code ga la) ((spqrStateSplitOp ℓ Pt w).len la)
      ((spqrStateSplitOp ℓ Pt w).req ra)
      ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La) :=
  genW_mono_L (genW_un hA (finW_spqrStateSplit hw (hw192.trans (by decide))) le_rfl) (by omega)

@[expose] def atomicSpqrStateSplitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some (spqrStateSplitOp ℓ Pt w)
  | _ => none

private theorem atomicSpqrStateSplitTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicSpqrStateSplitTbl ℓ Pt w o = some io) :
    ∃ heq : o = .spqrStateSplit, heq ▸ io = spqrStateSplitOp ℓ Pt w := by
  cases o with | spqrStateSplit => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSpqrStateSplitTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrStateSplitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrStateSplitTbl_supp ℓ Pt w) (spqrStateSplitOp_OK ℓ Pt w B hw)

theorem atomicSpqrStateSplitTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrStateSplitTbl ℓ Pt w) :=
  singleTbl_OKT (atomicSpqrStateSplitTbl_supp ℓ Pt w) (spqrStateSplitOp_OKT ℓ Pt w B hw)

theorem atomicSpqrStateSplitTbl_covers_spqrStateSplit (w : Nat) :
    (atomicSpqrStateSplitTbl ℓ Pt w).Covers AtomicPureOp.spqrStateSplit := Option.some_ne_none _

theorem atomicSpqrStateSplitTbl_bnd0 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrStateSplit v ≤ s .spqrStateSplit v) :
    TblBnd (atomicSpqrStateSplitTbl ℓ Pt w)
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * s o v) 7 4221 N (fun _ => 0) :=
  singleTbl_bnd (atomicSpqrStateSplitTbl_supp ℓ Pt w)
    (fun v => by
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .spqrStateSplit v := by
        unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; omega
      have := hs v; show spqrStateSplitX v ≤ 1600 * 11200 + 1600 * s .spqrStateSplit v
      unfold spqrStateSplitX; omega)
    (spqrStateSplitOp_req_le ℓ Pt w) (fun _ => by show _ + 4144 ≤ _ + 4221; omega)
    (fun _ _ _ _ hA => genW_mono_L (genW_un hA (finW_spqrStateSplit hw hwN) le_rfl) (by omega))

end Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
