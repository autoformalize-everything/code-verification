/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Native.DesCost

/-!
# Exact-Bit Native Serializer for `.dhSecretsResp` (`hndlKeyIndRSer`) and `kemInLay`

Untrusted, proof-side only (`std3` axioms only). Extends `PqPhaseLaySer` / `PqPhaseCodec`
additively with `wrBlob_ok_keep_rI`, variable-time `loop_spec_var`/`det_loop_var`,
`HSerPre`/`HSerI` & `hserListBase`, unconditional 11-arm `hndlKeyIndRSer`/`hndlHandlePC`/
`hndlSerHalt_spec`, and `kemInLay` for `KemIndCca`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram natToBits packBits writeWords wordsFor)
open _root_.ReductionDsl (AtomicSort PB Sig Ty bundleT dhSecretsT drKeyT hdrT keyIndRT
  pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery KeyIndResponse Setup)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecKeyIndResponse)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_pairLoad sp_serPre)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost SerFPre)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode)
open Computational.Proofs.WordRAM.Compile.Interface (BlobAt Repr ValFitsW cellPtr numRegs regFp
  regHp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append det_ite_false
  det_ite_true det_loop det_of det_seq det_straight det_vac loopG loopModel_det noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn fits_mono navCode navCode_data
  navCode_length_le navCode_safe navFrom navFrom_append navIn_append navSteps rC rD rI rN rONE rR
  rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit qfree_navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (SerHaltPost blockSpec_choose pairLoadCode regLen
  regOut regSt regT regX serPreCode serPreCode_exec serPreCode_safe stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (NSerNoQHM PhaseCodeNoQHM noQHM_idxFlatArm
  noQHM_ndesPhaseCode noQHM_of_all)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (NoQHM noQHM_append noQHM_cons noQHM_nil)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable Safe SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.BitsWr (BlobInv WrInv blobBody blob_len blob_rd
  encodeNat_length lenR_ne loopC_parts packBits_length_mono rdBitN_data take_snoc_getD wrBit_det
  wrConst_det wrInv_init wrPost_of_inv)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords writeWords_self
  writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit wrBlob
  wrBlob_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesI (nscr_ne)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layConst layMaxK layPhaseDesLen
  laySlope ndesPhaseCode ndesPhaseCode_len_eq sp_ndesPhaseCode)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost WrPre)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatSerHaltPre natDesLen natDesLen_eq
  unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoNatListLay idxFlatArm keyIndRSer
  keyIndRSer_bits keyIndRSer_root_len_le keyIndRSer_time_le nserBranch nserConst pbPqLay
  pbPq_layEnc pbPq_layOK regLen_ge13 sp_idxFlatArm tyFlat_bundle tyFlat_drKey tyFlat_hdr
  tyFlat_pb2 valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC sp_navCode sp_wrBlob
  sp_wrConst sp_wrConstSeq)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserPre_after_nav
  nserPre_after_post nwSerPost nwSerPost_facts nwSerPost_safe nwSerPre nwSerPre_facts
  nwSerPre_length nwSerPre_safe qfree_wrConstSeq wrConstSeq wrConstSeq_length wrConstSeq_ok
  wrPost_after_nav wrPost_data wrPost_trans wrPre_mono)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter loopModel loopModel_succ)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data goto_pc spec_branch)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_assoc obind_congr obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec CodeSpec)

private theorem ne_lenR {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {k : Fin numRegs}
    (hk : k.val < 13) : k ≠ lenR :=
  (lenR_ne h13 hk).symm

private theorem wrPost_reg {w : Nat} {lenR : Fin numRegs} {acc bs : List Bool}
    {c c' : RAMCfg numRegs} (hp : WrPost w lenR acc bs c c') {k : Fin numRegs}
    (h : k ≠ rX ∧ k ≠ rT ∧ k ≠ rI ∧ k ≠ rD ∧ k ≠ rN ∧ k ≠ rSB) (hL : k ≠ lenR) :
    c'.data.regs k = c.data.regs k :=
  hp.2.2 k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hL

private theorem noQHM_navCode (π : List Bool) : NoQHM (navCode π) := by
  have hS : ∀ π', NoQHM (navSteps π') := by
    intro π'; induction π' with
    | nil => exact noQHM_nil
    | cons b bs ih =>
        simp only [navSteps, List.flatMap_cons]
        exact noQHM_append (by cases b <;> exact noQHM_of_all rfl) ih
  exact noQHM_cons rfl (hS π)

private theorem qfree_wrConst_lit (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    QFree (wrConst lenR b o) := by unfold wrConst; cases b <;> exact qfree_lit rfl

private theorem noQHM_wrConst_lit (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    NoQHM (wrConst lenR b o) := by unfold wrConst; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrBlob_lit (lenR : Fin numRegs) (o : Nat) : NoQHM (wrBlob lenR o) := by
  unfold wrBlob; exact noQHM_of_all rfl

/-! ## §1. `wrBlob_ok_keep_rI`: `wrBlob` Preserves `rI` -/

section WrBlobKeepRI

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private def BlobInvI (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc bs : List Bool) (hb hp x j : Nat) (c : RAMCfg numRegs) : Prop :=
  BlobInv w lenR m0 r0 acc bs hb hp x j c ∧ c.data.regs rI = r0 rI

private theorem blobBody_det_keep_rI (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc bs : List Bool) (hb hp x q : Nat)
    (hbk : BlockAt p q (blobBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (blobBody lenR q).length
      (BlobInvI w lenR m0 r0 acc bs hb hp x (j + 1)) gB
      (fun _ c' => BlobInvI w lenR m0 r0 acc bs hb hp x j c') 21 := by
  obtain ⟨g2, h2⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 8) hbk.left.right
  have h2' := DetB.len_eq h2 (by simp [putBit_length] : (putBit rC lenR false (q + 8)).length = 11)
  have h1 := det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) q hbk.left.left
  have hb3 : BlockAt p (q + 19) blobLen := by
    have := hbk.right
    rwa [show (rdBit rN rSB ++ putBit rC lenR false (q + 8)).length = 19 by simp [putBit_length]] at this
  have h3 := det_straight (spec := spec) (w := w) (M := M) (p := p) blobLen _ hb3
  refine ⟨fun c => execs blobLen (g2 (execs (rdBit rN rSB) c)), fun j => ?_⟩
  have h1' := (DetB.len_eq h1 (rfl : (rdBit rN rSB).length = 8)).mono'
    (Pre' := BlobInvI w lenR m0 r0 acc bs hb hp x (j + 1)) (Q' := fun _ _ => True)
    (fun c hc => (blob_rd h13 hc.1).1) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2' (fun c _ hc _ =>
    let ⟨_, hW, hT, _, _⟩ := blob_rd h13 hc.1; ⟨m0, r0, acc, _, j, _, hW, hT⟩)
  have h123 := det_seq h12 h3 (fun c _ hc hq => by
    have r := blob_rd h13 hc.1; obtain ⟨_, _, _, _, hBl, hpC, hF, _⟩ := hc.1
    have a := hq.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
    exact (blob_len h13 a.1 hBl hpC hF (by
      rw [a.2 rN (by decide) (by decide) (by decide) (ne_lenR h13 (by decide))]; exact r.2.2.2.2)).1)
  refine DetB.len_eq (h123.mono' (fun _ h => h) (fun c _ hc hq => ?_) (by simp [blobLen]))
    (by simp [blobBody, putBit_length, blobLen])
  have r := blob_rd h13 hc.1; obtain ⟨hj, _, _, _, hBl, hpC, hF, hW0⟩ := hc.1
  have a := hq.1.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
  have hR : ∀ k : Fin numRegs, k ≠ rD ∧ k ≠ rX ∧ k ≠ rT ∧ k.val < 13 →
      (g2 (execs (rdBit rN rSB) c)).data.regs k = (execs (rdBit rN rSB) c).data.regs k :=
    fun k h => a.2 k h.1 h.2.1 h.2.2.1 (ne_lenR h13 h.2.2.2)
  have hN' : (g2 (execs (rdBit rN rSB) c)).data.regs rN = x + 1 := by
    rw [hR rN (by decide)]; exact r.2.2.2.2
  have hSB' : (g2 (execs (rdBit rN rSB) c)).data.regs rSB = bs.length - j := by
    rw [hR rSB (by decide)]; exact r.2.2.2.1
  have hI_pb : (g2 (execs (rdBit rN rSB) c)).data.regs rI = r0 rI := by
    rw [hR rI (by decide),
      (rdBitN_data c hW0.pre.one hW0.pre.wr).2.2.2 rI (by decide) (by decide) (by decide), hc.2]
  have l := blob_len h13 a.1 hBl hpC hF hN'
  refine ⟨⟨by omega, by rw [l.2.2.2 rSB (by decide), hSB'], by rw [l.2.2.2 rN (by decide), hN'],
    l.2.2.1, hBl, hpC, hF, l.2.1.new_eq ?_⟩, by rw [l.2.2.2 rI (by decide), hI_pb]⟩
  rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]; congr 1; omega

/-- `wrBlob` meets `WrBlobOK` **and** preserves `rI`. -/
theorem wrBlob_ok_keep_rI (lenR : Fin numRegs) (hb hp x : Nat) (bs acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hbk : BlockAt p o (wrBlob lenR o)) :
    ∃ g, DetB (spec := spec) w M p o (wrBlob lenR o).length
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (fun c c' => WrPost w lenR acc bs c c' ∧ c'.data.regs rI = c.data.regs rI)
      (24 * bs.length + 16) := by
  have hb' : BlockAt p o (([RAMInstr.bin .add rN rN rONE, .const rSB 0] ++ blobLen) ++
      loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hbk
  have hpre : BlockAt p o
      [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE, .load rD rD] := hb'.left
  have hloop : BlockAt p (o + 4) (loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hb'.right
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = a) _ (fun c hc => ⟨hc, rfl⟩) fun ⟨m0, r0⟩ => ?_
  obtain ⟨gB, hB⟩ := blobBody_det_keep_rI (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0
    acc bs hb hp x (o + 4 + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rSB rD)
    (BlobInvI w lenR m0 r0 acc bs hb hp x) hbr hj
    (fun _ _ _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hI⟩ =>
      ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩, hI⟩)
    (fun _ _ ⟨⟨_, hSB, _, hD, _⟩, _⟩ => by simp [condHolds, hSB, hD])
    (fun _ _ _ ⟨⟨hj, hSB, _, hD, _⟩, _⟩ => by simp only [condHolds, hSB, hD]; simp; omega)
    hB bs.length
  have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hpre)
    (rfl : _ = 4)).mono'
    (Pre' := fun c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ _ => True)
    (fun c ⟨⟨hp', hN, _, _, hF⟩, _⟩ => by
      unfold Fits at hF; simp [SafeAll, Safe, exec, RAMBinOp.eval, hN, hp'.one, Fits]; omega)
    (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL (fun c _ ⟨⟨hp', hN, hBl, hpC, hF⟩, hpar⟩ _ => by
    cases hpar
    refine ⟨⟨le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN, hp'.one],
      by simp [exec, RAMBinOp.eval, hN, hp'.one, hBl.1], hBl, hpC, hF,
      ((wrInv_init hp').new_eq (by simp)).congr h13 (by simp [exec])
        (fun _ _ _ _ h4 h5 h6 => by simp [exec, h4, h5, h6])⟩, by simp [exec]⟩)
  exact ⟨_, DetB.len_eq (hAL.mono' (fun _ h => h)
    (fun _ _ _ hq hpar => by cases hpar; exact ⟨wrPost_of_inv (hq.2.1.2.2.2.2.2.2.2.new_eq (by simp)), hq.2.2⟩)
    (by simp only [List.length_cons, List.length_nil]; omega))
    (by simp [wrBlob_length, blobBody, putBit_length, blobLen])⟩

end WrBlobKeepRI

/-! ## §2. Variable-Time Counted Loop & `cellPtr` Step -/

section VarLoop

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
  {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Variable-per-iteration-time counted loop (`loop_spec` with `tB : Nat → Nat`). -/
theorem loop_spec_var {o lb : Nat} {tB : Nat → Nat} (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop)
    {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, BlockSpec (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (fun _ c' => Inv k c') (tB k) fB)
    (K : Nat) :
    BlockSpec (spec := spec) w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c')
      (1 + ∑ k ∈ Finset.range K, (tB k + 2)) (loopModel o (o + lb + 2) fB K) := by
  induction K with
  | zero =>
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c _ ⟨hc, h0⟩ h => by rw [h, hcnd0 c hc h0]; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) (fun c _ ⟨hc, h0⟩ h => ?_) (by simp)).congr_f
      (fun c ⟨hc, h0⟩ => by simp [hcnd0 c hc h0])
    subst h; rw [hcnd0 c hc h0]; exact ⟨by simp; omega, hInv 0 c _ h0⟩
  | succ K ih =>
    have hBJ := jumpAfter (hB K) hj (by simp only [InR]; omega)
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
      (fun _ _ _ ⟨h1, c'', h2, hEq⟩ => by subst hEq; exact ⟨h1, hInv K c'' o h2⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC (fun c _ ⟨hc, hK⟩ h => by
      subst h; rw [hcndS K c hc hK]; exact ⟨by simp, hInv _ c _ hK⟩)).congr_f fun c ⟨hc, hK⟩ => by
        simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModel_succ]
        rw [obind_assoc]; exact obind_congr _ fun _ _ => by simp).mono
      (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, h⟩ => h) (by rw [Finset.sum_range_succ]; omega)

/-- Deterministic variable-time counted loop. -/
theorem det_loop_var {o lb : Nat} {tB : Nat → Nat} (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopG o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (1 + ∑ k ∈ Finset.range K, (tB k + 2)) :=
  det_of ((loop_spec_var (spec := spec) (w := w) (M := M) (p := p) cnd Inv hbr hj hInv hcnd0 hcndS
    (fun k => (hB k).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl) K).congr_f
    fun c _ => loopModel_det o _ gB K c)

end VarLoop

theorem cellPtr_succ_step (mem : Nat → Nat) :
    ∀ (k p : Nat), cellPtr mem p (k + 1) = mem (cellPtr mem p k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_succ_step mem k (mem (p + 1))

/-! ## §3. `HSerPre` / `HSerI` & Exact-Bit `.list (.base b)` Serializer (`hserListBase`) -/

/-- `NSerPre` strengthened with `c.data.regs regOut = c.data.regs rC` (guaranteed at entry to
`hndlSerSuf` by `serPreCode`). -/
@[expose] def HSerPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (hb H R : Nat) (t : Ty S) (v : t.denote) (π acc : List Bool)
    (m : Nat) (c : RAMCfg numRegs) : Prop :=
  NSerPre w enc lenR hb H R t v π acc m c ∧ c.data.regs regOut = c.data.regs rC

/-- Path-based native exact-bit serializer assuming `HSerPre`. -/
structure HSerI {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → Nat
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (HSerPre w enc lenR hb H R t v π acc (bits v).length) g
      (WrPost w lenR acc (bits v)) (time v)

section HSerImpl

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

/-- `NoQHM` predicate on an `HSerI`. -/
@[expose] def HSerNoQHM {t : Ty S} {π : List Bool} (S0 : HSerI w enc lenR t π) : Prop :=
  ∀ o, NoQHM (S0.code o)

/-- Any `NSerI` lifts immediately to an `HSerI`. -/
@[expose] def HSerI.ofNSerI {t : Ty S} {π : List Bool} (A : NSerI w enc lenR t π) :
    HSerI w enc lenR t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {_ spec _ _} M p o hb H R v acc hc :=
    let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ hq => hq) le_rfl⟩

private theorem hserNoQHM_ofNSerI {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π}
    (hA : NSerNoQHM A) : HSerNoQHM (HSerI.ofNSerI A) := hA

theorem regOut_ne_lenR (h14 : 14 ≤ lenR.val) : regOut ≠ lenR := by
  intro h; have := congrArg Fin.val h; dsimp [regOut] at this; omega

private theorem regOut_eq_after_wrPost (h14 : 14 ≤ lenR.val) {acc bs : List Bool}
    {c c₁ : RAMCfg numRegs} (hOut : c.data.regs regOut = c.data.regs rC)
    (hp : WrPost w lenR acc bs c c₁) : c₁.data.regs regOut = c₁.data.regs rC := by
  rw [wrPost_reg hp (by decide) (regOut_ne_lenR h14),
    wrPost_reg hp (by decide) (ne_lenR (by omega) (by decide)), hOut]

private theorem hserPre_after_post (h14 : 14 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hOut : c.data.regs regOut = c.data.regs rC) (hp₁ : WrPost w lenR acc bs₁ c c₁) :
    HSerPre w enc lenR hb H R t v π (acc ++ bs₁) m₂ c₁ :=
  ⟨nserPre_after_post (by omega) hpre hR hHC hnav hrep hp₁, regOut_eq_after_wrPost h14 hOut hp₁⟩

private theorem det_after_navHSer {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h14 : 14 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc new : List Bool}
    {m o L T : Nat} (hnav : BlockAt p o (navCode π)) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => HSerPre w enc lenR hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
      g (WrPost w lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (HSerPre w enc lenR hb H R t v π acc m) (fun c => g (execs (navCode π) c))
      (WrPost w lenR acc new) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := HSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCode_safe w H hc.1.fitsH π c hc.1.wrPre.one (hc.1.root ▸ hc.1.navIn))
    (fun _ _ _ hq => hq) le_rfl
  exact (det_seq hA hrest (fun c _ hc _ => by
    have hn := nserPre_after_nav (by omega) hc.1
    have hd := navCode_data π c hc.1.wrPre.one
    exact ⟨⟨hn.1, by simp [hd, RAMData.set, Function.update, show regOut ≠ rX by decide,
      show rC ≠ rX by decide, hc.2]⟩, hn.2⟩)).mono'
    (fun _ h => h) (fun _ _ hc hq => wrPost_after_nav hc.1.wrPre.one hq.2) le_rfl

/-- Prepend a static bit list `pre` before an `HSerI`. -/
@[expose] def hserPrefixed {t : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val) (pre : List Bool)
    (A : HSerI w enc lenR t π) : HSerI w enc lenR t π where
  code o := wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length)
  len := 12 * pre.length + A.len
  code_length o := by simp [wrConstSeq_length, A.code_length]
  qfree o := (qfree_wrConstSeq lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v
  time v := 16 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; simp [List.length_append]; omega
  ok {_ spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
    obtain ⟨g1, h1⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR (by omega) pre acc o hb1
    obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
    have h12 := det_seq
      (h1.mono' (Pre' := HSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
        (fun c hc' => wrPre_mono hc'.1.wrPre (by simp)) (fun _ _ _ hq => hq) le_rfl)
      h2 (fun _ _ hc' hq1 => hserPre_after_post h14 (List.length_append ▸ hc'.1.wrPre)
        hc'.1.root hc'.1.hpLeC hc'.1.navIn hc'.1.repr hc'.2 hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans (by omega) hc'.1.wrPre.wpos hq1 hq2) le_rfl⟩

private theorem sp_hserPrefixed {N : Nat} {t : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    (pre : List Bool) (A : HSerI w enc lenR t π) (o : Nat)
    (ho : o + (hserPrefixed h14 pre A).len ≤ N)
    (hA : SmallP N (A.code (o + 12 * pre.length))) :
    SmallP N ((hserPrefixed h14 pre A).code o) := by
  simp only [hserPrefixed, smallP_append] at ho ⊢
  exact ⟨sp_wrConstSeq lenR pre o (by omega), hA⟩

private theorem noQHM_hserPrefixed {t : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val) (pre : List Bool)
    {A : HSerI w enc lenR t π} (hA : HSerNoQHM A) : HSerNoQHM (hserPrefixed h14 pre A) := by
  have hseq : ∀ bs o, NoQHM (wrConstSeq lenR bs o) := by
    intro bs; induction bs with
    | nil => intro _; exact noQHM_nil
    | cons b bs ih => intro o; exact noQHM_append (noQHM_wrConst_lit lenR b o) (ih (o + 12))
  exact fun o => noQHM_append (hseq pre o) (hA _)

/-- Product combinator for `HSerI`. -/
@[expose] def hserProd {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    (A : HSerI w enc lenR t (π ++ [false])) (B : HSerI w enc lenR u (π ++ [true])) :
    HSerI w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by have := A.bits_le_time v.1; have := B.bits_le_time v.2; simp; omega
  ok {_ spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq
      (h1.mono' (Pre' := HSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
        (fun _ hc' => let ⟨_, _, hxH, hr1, _⟩ := hc'.1.repr
          ⟨⟨wrPre_mono hc'.1.wrPre (by simp), hc'.1.root, hc'.1.hpLeC,
            navIn_append _ _ _ _ false hc'.1.navIn (by simp; omega),
            by rw [navFrom_append]; simpa using hr1⟩, hc'.2⟩)
        (fun _ _ _ hq => hq) le_rfl)
      h2 (fun _ _ hc' hq1 => let ⟨_, _, hxH, _, hr2⟩ := hc'.1.repr
        hserPre_after_post h14 (List.length_append ▸ hc'.1.wrPre) hc'.1.root hc'.1.hpLeC
          (navIn_append _ _ _ _ true hc'.1.navIn (by simp; omega))
          (by rw [navFrom_append]; simpa using hr2) hc'.2 hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans (by omega) hc'.1.wrPre.wpos hq1 hq2) le_rfl⟩

private theorem sp_hserProd {N : Nat} {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    (A : HSerI w enc lenR t (π ++ [false])) (B : HSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (hserProd h14 A B).len ≤ N) :
    SmallP N ((hserProd h14 A B).code o) := by
  simp only [hserProd, smallP_append] at ho ⊢
  exact ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem noQHM_hserProd {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    {A : HSerI w enc lenR t (π ++ [false])} {B : HSerI w enc lenR u (π ++ [true])}
    (hA : HSerNoQHM A) (hB : HSerNoQHM B) :
    HSerNoQHM (hserProd h14 A B) := fun o => noQHM_append (hA o) (hB _)

/-- Tag-less sum branch dispatcher `hserBranch` (`HSerI` mirror of `PqPhaseLaySer.nserBranch`). -/
@[expose] def hserBranch {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    (A : HSerI w enc lenR t (π ++ [true])) (B : HSerI w enc lenR u (π ++ [true])) :
    HSerI w enc lenR (.sum t u) π where
  code o := navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
    (fun o' => B.code o') (fun o' => A.code o'))
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp [iteC, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => B.qfree _) (fun _ => A.qfree _)))
  bits | .inl a => A.bits a | .inr b => B.bits b
  time | .inl a => (navCode π).length + 3 + A.time a | .inr b => (navCode π).length + 3 + B.time b
  bits_le_time v := by cases v with
    | inl a => have := A.bits_le_time a; dsimp only; omega
    | inr b => have := B.bits_le_time b; dsimp only; omega
  ok {_ spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCode π).length)
        ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    set oI := o + ((navCode π).length + [RAMInstr.load rT rX].length)
    set oE := oI + 1; set oT := oI + (B.code oE).length + 2
    have h13 : 13 ≤ lenR.val := by omega
    let bFun : (Ty.sum t u).denote → List Bool | .inl a => A.bits a | .inr b => B.bits b
    let tFun : (Ty.sum t u).denote → Nat
      | .inl a => (navCode π).length + 3 + A.time a | .inr b => (navCode π).length + 3 + B.time b
    let PreV := fun c => HSerPre w enc lenR hb H R (.sum t u) v π acc (bFun v).length c
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => PreV c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    have hStepPre : ∀ {u' : Ty S} {x' : u'.denote} {m' : Nat} {c : RAMCfg numRegs},
        HSerPre w enc lenR hb H R (.sum t u) v π acc m' c → navFrom c.data.mem R π + 1 < H →
        Repr w enc hb H c.data.mem u' x' (c.data.mem (navFrom c.data.mem R π + 1)) →
        HSerPre w enc lenR hb H R u' x' (π ++ [true]) acc m' c :=
      fun ⟨hc', hOut⟩ hxH hr =>
        ⟨⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
          by rw [navFrom_append]; simpa using hr⟩, hOut⟩
    have finish : ∀ (gI : RAMCfg numRegs → RAMCfg numRegs) (tI : Nat),
        DetB (spec := spec) w M p oI ((B.code oE).length + 2 + (A.code oT).length)
          (fun c => PreV c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          gI (fun c c' => WrPost w lenR acc (bFun v) c c') tI →
        tI ≤ 2 + (tFun v - ((navCode π).length + 3)) →
        ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
          PreV g (WrPost w lenR acc (bFun v)) (tFun v) := by
      intro gI tI hI htI
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      have hLI := det_seq hLoad hI (fun c _ ⟨⟨hc', hOut⟩, hX⟩ _ =>
        ⟨⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
            by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
            by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
            by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
            by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
          by simp [exec, RAMData.set, Function.update, show regOut ≠ rT by decide,
            show rC ≠ rT by decide, hOut]⟩, by simp [exec, hX]⟩)
      have hLI' : DetB (spec := spec) w M p (o + (navCode π).length) (1 + (B.len + 2 + A.len))
          (fun c => PreV c ∧ c.data.regs rX = navFrom c.data.mem R π)
          _ (WrPost w lenR acc (bFun v)) (tFun v - (navCode π).length) :=
        DetB.len_eq (hLI.mono' (fun _ h => h) (fun _ _ _ ⟨_, hl, hm, hr⟩ =>
          ⟨hl, by simpa [exec] using hm, fun i i1 i2 i3 i4 i5 i6 i7 => by
            rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]⟩)
          (by cases v <;> dsimp [tFun] at htI ⊢ <;> omega))
          (by simp [A.code_length, B.code_length])
      exact ⟨_, (det_after_navHSer h14 hnav hLI').mono' (fun _ h => h) (fun _ _ _ q => q)
        (by cases v <;> dsimp [tFun] <;> omega)⟩
    cases v with
    | inl a =>
        obtain ⟨_, h2⟩ := A.ok (spec := spec) M p oT hb H R a acc hT
        have hI := det_ite_true (.eq rT rZ)
          (Pre := fun c => PreV c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
          ((DetB.len_eq h2 (A.code_length oT).symm).mono' (Pre' := PreV)
            (fun _ h => let ⟨_, _, hxH, _, hr⟩ := h.1.repr; hStepPre h hxH hr) (fun _ _ _ q => q) le_rfl)
          (fun _ _ ⟨⟨hc', _⟩, hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
          (fun _ _ ⟨⟨hc', hOut⟩, _⟩ => ⟨hc'.goto_pc _, hOut⟩)
        exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm rfl hq) le_rfl)
          (by dsimp [tFun]; omega)
    | inr b =>
        obtain ⟨_, h2⟩ := B.ok (spec := spec) M p oE hb H R b acc hE
        have hI := det_ite_false (.eq rT rZ)
          (Pre := fun c => PreV c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
          ((DetB.len_eq h2 (B.code_length oE).symm).mono' (Pre' := PreV)
            (fun _ h => let ⟨_, _, hxH, _, hr⟩ := h.1.repr; hStepPre h hxH hr) (fun _ _ _ q => q) le_rfl)
          (fun _ _ ⟨⟨hc', _⟩, hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
          (fun _ _ ⟨⟨hc', hOut⟩, _⟩ => ⟨hc'.goto_pc _, hOut⟩)
        exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm (goto_data _ _) hq) le_rfl)
          (by dsimp [tFun]; omega)

private theorem sp_hserBranch {N : Nat} {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    (A : HSerI w enc lenR t (π ++ [true])) (B : HSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (hserBranch h14 A B).len ≤ N) :
    SmallP N ((hserBranch h14 A B).code o) := by
  dsimp only [hserBranch] at ho ⊢; rw [smallP_append]
  exact ⟨sp_navCode N π, trivial,
    sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
      (hB _ (by omega)) (hA _ (by omega))⟩

private theorem noQHM_hserBranch {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    {A : HSerI w enc lenR t (π ++ [true])} {B : HSerI w enc lenR u (π ++ [true])}
    (hA : HSerNoQHM A) (hB : HSerNoQHM B) :
    HSerNoQHM (hserBranch h14 A B) := fun _ =>
  noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_cons rfl
    (noQHM_append (hB _) (noQHM_cons rfl (hA _)))))

end HSerImpl

/-! ### Exact-bit `.list (.base b)` serializer (`hserListBase`) -/

/-- Exact native bit encoding of a list of base elements (`instBitCodecList`). -/
@[expose] def listBaseBits {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : List (S.den b) → List Bool
  | [] => [false]
  | x :: xs => true :: (enc b x ++ listBaseBits enc b xs)

/-- Cons-prefix bits emitted by the loop before the terminating `[false]` bit. -/
@[expose] def listBasePreBits {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : List (S.den b) → List Bool
  | [] => []
  | x :: xs => true :: (enc b x ++ listBasePreBits enc b xs)

private theorem listBasePreBits_append {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l₁ l₂ : List (S.den b)),
      listBasePreBits enc b (l₁ ++ l₂) = listBasePreBits enc b l₁ ++ listBasePreBits enc b l₂
  | [], _ => rfl
  | x :: xs, l₂ => by simp [listBasePreBits, listBasePreBits_append enc b xs l₂, List.append_assoc]

private theorem listBaseBits_eq_pre_snoc {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l : List (S.den b)),
      listBaseBits enc b l = listBasePreBits enc b l ++ [false]
  | [] => rfl
  | x :: xs => by simp [listBaseBits, listBasePreBits, listBaseBits_eq_pre_snoc enc b xs]

/-- Exact variable-time loop step sum for `listBaseCode`. -/
@[expose] def listBaseLoopTime {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : List (S.den b) → Nat
  | [] => 0
  | x :: xs => (24 * (enc b x).length + 34) + listBaseLoopTime enc b xs

private theorem listBaseLoopTime_append {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l₁ l₂ : List (S.den b)),
      listBaseLoopTime enc b (l₁ ++ l₂) = listBaseLoopTime enc b l₁ + listBaseLoopTime enc b l₂
  | [], _ => by simp [listBaseLoopTime]
  | x :: xs, l₂ => by simp [listBaseLoopTime, listBaseLoopTime_append enc b xs l₂]; omega

private theorem listBaseLoopTime_le_34_bits {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l : List (S.den b)),
      listBaseLoopTime enc b l ≤ 34 * (listBaseBits enc b l).length
  | [] => by simp [listBaseLoopTime, listBaseBits]
  | x :: xs => by
      have ih := listBaseLoopTime_le_34_bits enc b xs
      simp only [listBaseLoopTime, listBaseBits, List.length_cons, List.length_append]; omega

private theorem listBaseBits_le_loopTime {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l : List (S.den b)),
      (listBaseBits enc b l).length ≤ listBaseLoopTime enc b l + 1
  | [] => by simp [listBaseBits, listBaseLoopTime]
  | x :: xs => by
      have ih := listBaseBits_le_loopTime enc b xs
      simp only [listBaseBits, listBaseLoopTime, List.length_cons, List.length_append]; omega

/-- Loop body of `listBaseCode` (length 43). -/
@[expose] def listBaseBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst lenR true o' ++
  ([RAMInstr.load rN regOut] ++
    (wrBlob lenR (o' + 13) ++
      [RAMInstr.bin .add regOut regOut rONE, .load regOut regOut, .bin .sub rI rI rONE]))

theorem listBaseBody_length (lenR : Fin numRegs) (o' : Nat) :
    (listBaseBody lenR o').length = 43 := by
  simp [listBaseBody, wrConst_length, wrBlob_length]

/-- Complete code of `hserListBase` (length `(navCode π).length + 61`). -/
@[expose] def listBaseCode (lenR : Fin numRegs) (π : List Bool) (o : Nat) :
    List (RAMInstr numRegs) :=
  navCode π ++
  ([RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT] ++
    (loopC (.eq rI rZ) (o + (navCode π).length + 3) (listBaseBody lenR) ++
      (wrConst lenR false (o + (navCode π).length + 48) ++
        [RAMInstr.copy regOut rC])))

theorem listBaseCode_length (lenR : Fin numRegs) (π : List Bool) (o : Nat) :
    (listBaseCode lenR π o).length = (navCode π).length + 61 := by
  simp [listBaseCode, listBaseBody_length, wrConst_length]

private def KeepFrame (r0 : Fin numRegs → Nat) (lenR : Fin numRegs) (c : RAMCfg numRegs) : Prop :=
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → i ≠ regOut →
    c.data.regs i = r0 i

private theorem keepFrame_reg {r0 : Fin numRegs → Nat} {lenR : Fin numRegs} {c : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hFr : KeepFrame r0 lenR c) {k : Fin numRegs}
    (h : k ≠ rX ∧ k ≠ rT ∧ k ≠ rI ∧ k ≠ rD ∧ k ≠ rN ∧ k ≠ rSB ∧ k.val < 13 ∧ k ≠ regOut) :
    c.data.regs k = r0 k :=
  hFr k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 (ne_lenR h13 h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2

private def WrConstPost (w : Nat) (lenR : Fin numRegs) (b : Bool) (c c' : RAMCfg numRegs) : Prop :=
  ∀ m0' r0' acc' new' k', WrInv w lenR m0' r0' acc' new' (k' + 1) c →
    WrInv w lenR m0' r0' acc' (new' ++ [b]) k' c' ∧
    ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i

private def ListBaseInv {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (hb H x : Nat)
    (b : S.Base) (l : List (S.den b)) (acc : List Bool) (j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ l.length ∧ c.data.regs rI = j ∧
  c.data.regs regOut = cellPtr m0 (m0 (x + 1)) (l.length - j) ∧ H ≤ r0 rC ∧
  Repr w enc hb H m0 (.list (.base b)) l x ∧
  WrPre w lenR (acc ++ listBasePreBits enc b (l.take (l.length - j)))
    (listBaseBits enc b (l.drop (l.length - j))).length c ∧
  c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ listBasePreBits enc b (l.take (l.length - j)))) ∧
  KeepFrame r0 lenR c

private theorem loadN_facts (c : RAMCfg numRegs) :
    let c' := execs [RAMInstr.load rN regOut] c
    c'.data.mem = c.data.mem ∧ c'.data.regs rN = c.data.mem (c.data.regs regOut) ∧
    ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i :=
  ⟨rfl, by simp [exec, RAMData.set, Function.update], fun _ hi => by simp [exec, RAMData.set, Function.update, hi]⟩

private theorem copyOutC_facts (c : RAMCfg numRegs) :
    let c' := execs [RAMInstr.copy regOut rC] c
    c'.data.mem = c.data.mem ∧ c'.data.regs regOut = c.data.regs rC ∧
    ∀ i, i ≠ regOut → c'.data.regs i = c.data.regs i :=
  ⟨rfl, by simp [exec, RAMData.set, Function.update], fun _ hi => by simp [exec, RAMData.set, Function.update, hi]⟩

private theorem initList3_facts (c : RAMCfg numRegs) :
    let c' := execs [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT] c
    c'.data.mem = c.data.mem ∧ c'.data.regs rI = c.data.mem (c.data.regs rX) ∧
    c'.data.regs regOut = c.data.mem (c.data.regs rX + c.data.regs rONE) ∧
    ∀ i, i ≠ rI → i ≠ rT → i ≠ regOut → c'.data.regs i = c.data.regs i :=
  ⟨rfl, by simp [exec, RAMData.set, Function.update, show rI ≠ rT by decide, show rI ≠ regOut by decide],
   by simp [exec, RAMData.set, Function.update, RAMBinOp.eval, show rX ≠ rI by decide, show rONE ≠ rI by decide],
   fun _ h1 h2 h3 => by simp [exec, RAMData.set, Function.update, h1, h2, h3]⟩

private theorem tail3_facts (c : RAMCfg numRegs) :
    let c' := execs [RAMInstr.bin .add regOut regOut rONE, .load regOut regOut, .bin .sub rI rI rONE] c
    c'.data.mem = c.data.mem ∧ c'.data.regs regOut = c.data.mem (c.data.regs regOut + c.data.regs rONE) ∧
    c'.data.regs rI = c.data.regs rI - c.data.regs rONE ∧
    ∀ i, i ≠ regOut → i ≠ rI → c'.data.regs i = c.data.regs i :=
  ⟨rfl, by simp [exec, RAMData.set, Function.update, RAMBinOp.eval, show regOut ≠ rI by decide],
   by simp [exec, RAMData.set, Function.update, RAMBinOp.eval, show rI ≠ regOut by decide,
     show rONE ≠ regOut by decide],
   fun _ h1 h2 => by simp [exec, RAMData.set, Function.update, h1, h2]⟩

section ListBase

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem listBase_step_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (lenR : Fin numRegs) (h14 : 14 ≤ lenR.val) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (hb H x : Nat) (b : S.Base) (l : List (S.den b)) (acc : List Bool) (q : Nat)
    (hbk : BlockAt p q (listBaseBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q 43
      (ListBaseInv w enc lenR m0 r0 hb H x b l acc (j + 1)) gB
      (fun _ c' => ListBaseInv w enc lenR m0 r0 hb H x b l acc j c')
      (if h : j < l.length then 24 * (enc b l[l.length - 1 - j]).length + 32 else 0) := by
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hb1, hrest1⟩ := blockAt_app hbk (wrConst_length lenR true q)
  obtain ⟨hb2, hrest2⟩ := blockAt_app (b₁ := [RAMInstr.load rN regOut]) hrest1 rfl
  obtain ⟨hb3, hb4⟩ := blockAt_app (b₁ := wrBlob lenR (q + 13))
    (by simpa [Nat.add_assoc] using hrest2) (wrBlob_length lenR _)
  obtain ⟨g1, h1⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 true q hb1
  have h1_len := DetB.len_eq h1 (wrConst_length lenR true q)
  have h2 := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rN regOut] (q + 12) hb2) (rfl : _ = 1)
  have h4 := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .add regOut regOut rONE, .load regOut regOut, .bin .sub rI rI rONE] (q + 40)
    (by simpa [Nat.add_assoc] using hb4)) (rfl : _ = 3)
  have hstep : ∀ j, ∃ gB : RAMCfg numRegs → RAMCfg numRegs,
      DetB (spec := spec) w M p q 43
        (ListBaseInv w enc lenR m0 r0 hb H x b l acc (j + 1)) gB
        (fun _ c' => ListBaseInv w enc lenR m0 r0 hb H x b l acc j c')
        (if h : j < l.length then 24 * (enc b l[l.length - 1 - j]).length + 32 else 0) := fun j => by
    by_cases hj : j < l.length
    · have hklt : l.length - (j + 1) < l.length := by omega
      have hkIdx : l.length - 1 - j = l.length - (j + 1) := by omega
      set k := l.length - (j + 1); set e := l[k]'hklt
      set preK := listBasePreBits enc b (l.take k); set elemPtr := m0 (cellPtr m0 (m0 (x + 1)) k)
      have hPreSucc : listBasePreBits enc b (l.take (k + 1)) = preK ++ (true :: enc b e) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]
        simp only [Option.toList_some, listBasePreBits_append, listBasePreBits, List.append_nil]; rfl
      have hDropLen : (listBaseBits enc b (l.drop k)).length =
          1 + (enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length := by
        rw [List.drop_eq_getElem_cons hklt]; simp [listBaseBits, e]; omega
      have h1' := h1_len.mono'
        (Pre' := ListBaseInv w enc lenR m0 r0 hb H x b l acc (j + 1)) (Q' := WrConstPost w lenR true)
        (fun c hc => ⟨c.data.mem, c.data.regs, acc ++ preK, [],
          (enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length,
          wrInv_init (wrPre_mono (hDropLen ▸ hc.2.2.2.2.2.1) (by omega))⟩) (fun _ _ _ hq => hq) le_rfl
      have h12 := det_seq h1' h2 (fun _ _ _ _ => by simp [SafeAll, Safe])
      obtain ⟨g3, h3⟩ := wrBlob_ok_keep_rI (spec := spec) (w := w) (M := M) (p := p) lenR hb H
        elemPtr (enc b e) (acc ++ preK ++ [true]) (q + 13) h13 (by simpa [Nat.add_assoc] using hb3)
      have h3_len := DetB.len_eq h3 (wrBlob_length lenR (q + 13))
      have hAfter1 : ∀ c (hc : ListBaseInv w enc lenR m0 r0 hb H x b l acc (j + 1) c),
          WrConstPost w lenR true c (g1 c) →
          WrInv w lenR c.data.mem c.data.regs (acc ++ preK) [true]
            ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length) (g1 c) ∧
          (∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → (g1 c).data.regs i = c.data.regs i) ∧
          c.data.regs rC = r0 rC ∧ (g1 c).data.regs rC = r0 rC ∧
          (g1 c).data.regs regOut = cellPtr m0 (m0 (x + 1)) k ∧
          (g1 c).data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preK ++ [true])) := by
        intro c ⟨_, _, hOut, _, _, hPre, hMem, hFr⟩ h1q
        have ha := h1q c.data.mem c.data.regs (acc ++ preK) []
          ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
          (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
        have hC0 : c.data.regs rC = r0 rC := keepFrame_reg h13 hFr (by decide)
        refine ⟨ha.1, ha.2, hC0,
          by rw [ha.2 rC (by decide) (by decide) (by decide) (ne_lenR h13 (by decide)), hC0],
          by rw [ha.2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut], ?_⟩
        have hm := ha.1.mem; rw [hMem, hC0] at hm; rw [hm]
        exact writeWords_writeWords_le _ _ (packBits_length_mono hPre.wpos (by simp [preK, k]))
      have h123 := det_seq h12 h3_len (fun c _ hc hq => by
        have ⟨_, _, _, hHC, hRep, _, _, _⟩ := hc
        obtain ⟨ha1, _, _, hC1, hOut1, hMem1⟩ := hAfter1 c hc hq.1
        have hCell := hRep.2.2.2.2.2 k hklt; have hBl0 : BlobAt w m0 hb H elemPtr (enc b e) := hCell.2.2.2.2
        have hBl1 : BlobAt w (g1 c).data.mem hb H elemPtr (enc b e) :=
          ⟨by rw [hMem1, writeWords_below _ _ _ (by have := hBl0.2.2.1; omega)]; exact hBl0.1,
           hBl0.2.1, hBl0.2.2.1, (Repr_stable (w := w) (enc := enc) (fun a _ ha' => by
             rw [hMem1, writeWords_below _ _ _ (by omega)]) (.base b) e elemPtr hCell.2.2).2.2.2.2.2⟩
        obtain ⟨hLNm, hLNr, hLNo⟩ := loadN_facts (g1 c)
        have hP := wrPre_mono ha1.pre (by omega : (enc b e).length ≤ _)
        have hWrPre1 : WrPre w lenR (acc ++ preK ++ [true]) (enc b e).length (execs [RAMInstr.load rN regOut] (g1 c)) :=
          ⟨hP.wpos, by rw [hLNo rONE (by decide), hP.one], by rw [hLNo rZ (by decide), hP.zero],
           by rw [hLNo rWR (by decide), hP.wr], by rw [hLNm, hLNo rC (by decide)]; exact hP.words,
           by rw [hLNo lenR (lenR_ne h13 (by decide)), hP.len],
           by rw [hLNo rC (by decide)]; exact hP.fit⟩
        have hF := hWrPre1.fit; rw [hLNo rC (by decide), hC1] at hF
        exact ⟨hWrPre1, by rw [hLNr, hOut1, hMem1, writeWords_below _ _ _ (by have := hCell.2.1; omega)],
          hLNm.symm ▸ hBl1, by rw [hLNo rC (by decide), hC1]; exact hHC,
          fits_mono hF (by have := hBl0.2.2.1; omega)⟩)
      have hAfter3 : ∀ c (hc : ListBaseInv w enc lenR m0 r0 hb H x b l acc (j + 1) c)
          (h1q : WrConstPost w lenR true c (g1 c)),
          let c2 := execs [RAMInstr.load rN regOut] (g1 c)
          WrPost w lenR (acc ++ preK ++ [true]) (enc b e) c2 (g3 c2) ∧ (g3 c2).data.regs rI = c2.data.regs rI →
          let c3 := g3 c2
          KeepFrame r0 lenR c3 ∧ c3.data.regs rONE = 1 ∧ c3.data.regs rZ = 0 ∧
          c3.data.regs rWR = w ∧ c3.data.regs regOut = cellPtr m0 (m0 (x + 1)) k ∧
          c3.data.regs rI = j + 1 ∧
          c3.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ listBasePreBits enc b (l.take (k + 1)))) := by
        intro c hc h1q c2 ⟨h3p, h3I⟩
        have ⟨_, hI, hOut, _, _, hPre, _, hFr⟩ := hc
        obtain ⟨_, ha2, _, hC1, _, hMem1⟩ := hAfter1 c hc h1q
        obtain ⟨hLNm, _, hLNo⟩ := loadN_facts (g1 c)
        have h3_fr : KeepFrame r0 lenR (g3 c2) := fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
          rw [h3p.2.2 i i1 i2 i3 i4 i5 i6 i7, hLNo i i5, ha2 i i4 i1 i2 i7, hFr i i1 i2 i3 i4 i5 i6 i7 i8]
        have hEqC : ∀ r : Fin numRegs,
            r ≠ rX ∧ r ≠ rT ∧ r ≠ rI ∧ r ≠ rD ∧ r ≠ rN ∧ r ≠ rSB ∧ r.val < 13 ∧ r ≠ regOut →
            (g3 c2).data.regs r = c.data.regs r :=
          fun _ h => by rw [keepFrame_reg h13 h3_fr h, ← keepFrame_reg h13 hFr h]
        refine ⟨h3_fr, by rw [hEqC rONE (by decide), hPre.one], by rw [hEqC rZ (by decide), hPre.zero],
          by rw [hEqC rWR (by decide), hPre.wr],
          by rw [wrPost_reg h3p (by decide) (regOut_ne_lenR h14), hLNo regOut (by decide),
            ha2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut],
          by rw [h3I, hLNo rI (by decide), ha2 rI (by decide) (by decide) (by decide) (ne_lenR h13 (by decide)), hI], ?_⟩
        have hm3 := h3p.2.1; rw [hLNm, hLNo rC (by decide), hC1, hMem1] at hm3
        rw [hm3, hPreSucc, show (acc ++ preK ++ [true]) ++ enc b e = acc ++ (preK ++ (true :: enc b e)) by simp [List.append_assoc]]
        exact writeWords_writeWords_le _ _ (packBits_length_mono hPre.wpos (by simp))
      have h1234 := det_seq h123 h4 (fun c _ hc hq => by
        have ⟨_, _, _, _, hRep, hPre, _, hFr⟩ := hc
        obtain ⟨_, h3_one, _, _, h3_out, h3_I, _⟩ := hAfter3 c hc hq.1.1 hq.2
        have hC0 : c.data.regs rC = r0 rC := keepFrame_reg h13 hFr (by decide)
        have hCell := hRep.2.2.2.2.2 k hklt
        simp only [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
          show rI ≠ regOut by decide, show rONE ≠ regOut by decide, ↓reduceDIte, and_true, true_and]
        exact ⟨by rw [h3_out, h3_one]; exact fits_mono hPre.fit (by rw [hC0]; have := hCell.2.1; omega),
          by rw [h3_I, h3_one]; exact fits_mono hRep.2.2.2.2.1 (by omega)⟩)
      refine ⟨_, DetB.len_eq (h1234.mono' (fun _ h => h) (fun c _ hc hq => ?_) ?_) (by decide)⟩
      · have ⟨hjLe, _, _, hHC, hRep, hPre, _, hFr⟩ := hc
        obtain ⟨h3_fr, h3_one, h3_zero, h3_wr, h3_out, h3_I, h3_mem⟩ := hAfter3 c hc hq.1.1.1 hq.1.2
        obtain ⟨hTm, hTout, hTI, hTo⟩ := tail3_facts (g3 (execs [RAMInstr.load rN regOut] (g1 c)))
        have hC0 : c.data.regs rC = r0 rC := keepFrame_reg h13 hFr (by decide)
        have h3_C : (g3 (execs [RAMInstr.load rN regOut] (g1 c))).data.regs rC = r0 rC :=
          keepFrame_reg h13 h3_fr (by decide)
        have hCell := hRep.2.2.2.2.2 k hklt
        unfold ListBaseInv; rw [show l.length - j = k + 1 by omega]
        refine ⟨by omega, by rw [hTI, h3_I, h3_one]; omega,
          by rw [hTout, h3_out, h3_one, h3_mem, writeWords_below _ _ _ (by have := hCell.2.1; omega), cellPtr_succ_step],
          hHC, hRep,
          ⟨hPre.wpos, by rw [hTo rONE (by decide) (by decide), h3_one],
           by rw [hTo rZ (by decide) (by decide), h3_zero], by rw [hTo rWR (by decide) (by decide), h3_wr],
           by rw [hTm, h3_mem, hTo rC (by decide) (by decide), h3_C]; exact wordsAt_writeWords _ _ _,
           by rw [hTo lenR (regOut_ne_lenR h14).symm (lenR_ne h13 (by decide)), hq.1.2.1.1, hPreSucc]
              simp only [List.length_append, List.length_cons, List.length_nil]; omega,
           by rw [hTo rC (by decide) (by decide), h3_C, hPreSucc]
              have hf := hPre.fit; rw [hC0, hDropLen] at hf
              exact fits_mono hf (by simp only [List.length_append, List.length_cons, preK, k]; omega)⟩,
          hTm.symm ▸ h3_mem,
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [hTo i i8 i3, h3_fr i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      · simp only [hj, ↓reduceDIte, hkIdx, List.length_cons, List.length_nil]
        change 12 + 1 + (24 * (enc b e).length + 16) + 3 ≤ 24 * (enc b e).length + 32; omega
    · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) q 43 0 id (fun _ _ => False)).mono'
        (fun _ hc => absurd hc.1 (by omega)) (fun _ _ hc _ => absurd hc.1 (by omega)) (by simp [hj])⟩
  exact ⟨fun c => Classical.choose (hstep (c.data.regs rI - 1)) c,
    fun j => (Classical.choose_spec (hstep j)).congr_g fun c _ hc => by rw [hc.2.1]⟩

end ListBase

private theorem sum_listBase_tB {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) (l : List (S.den b)) :
    ∑ k ∈ Finset.range l.length,
      ((if h : k < l.length then 24 * (enc b l[l.length - 1 - k]).length + 32 else 0) + 2) =
      listBaseLoopTime enc b l := by
  induction l using List.reverseRecOn with
  | nil => simp [listBaseLoopTime]
  | append_singleton xs a ih =>
      have hlen : (xs ++ [a]).length = xs.length + 1 := by simp
      have hsum : ∑ k ∈ Finset.range (xs ++ [a]).length,
          ((if h : k < (xs ++ [a]).length then
              24 * (enc b ((xs ++ [a])[(xs ++ [a]).length - 1 - k])).length + 32 else 0) + 2) =
          ∑ k ∈ Finset.range (xs.length + 1),
            ((if h : k < xs.length + 1 then
                24 * (enc b ((xs ++ [a])[xs.length - k]'(by omega))).length + 32 else 0) + 2) :=
        Finset.sum_congr (by simp) fun k hk => by
          have hkl : k < xs.length + 1 := Finset.mem_range.1 hk
          have hkl' : k < (xs ++ [a]).length := by omega
          simp only [hkl, hkl', ↓reduceDIte]
          rw [show (xs ++ [a])[(xs ++ [a]).length - 1 - k]'_ = (xs ++ [a])[xs.length - k]'(by omega) by congr 1; omega]
      rw [hsum, Finset.sum_range_succ', listBaseLoopTime_append]
      simp only [Nat.sub_zero, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_append_right (le_refl xs.length),
        Nat.sub_self, List.getElem_singleton, listBaseLoopTime, Nat.add_zero]
      have hcongr : ∑ k ∈ Finset.range xs.length,
          ((if h : k + 1 < xs.length + 1 then
              24 * (enc b ((xs ++ [a])[xs.length - (k + 1)]'(by omega))).length + 32 else 0) + 2) =
          ∑ k ∈ Finset.range xs.length,
            ((if h : k < xs.length then 24 * (enc b xs[xs.length - 1 - k]).length + 32 else 0) + 2) :=
        Finset.sum_congr rfl fun k hk => by
          have hkl : k < xs.length := Finset.mem_range.1 hk
          have hkl1 : k + 1 < xs.length + 1 := by omega
          simp only [hkl, hkl1, ↓reduceDIte]
          rw [show (xs ++ [a])[xs.length - (k + 1)]'(by omega) = xs[xs.length - 1 - k]'(by omega) by
            rw [List.getElem_append_left (by omega)]; congr 1; omega]
      rw [hcongr, ih]

/-- **Exact-bit native serializer for `.list (.base b)`** (`hserListBase`). -/
@[expose] def hserListBase {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    HSerI w enc lenR (.list (.base b)) π where
  code := listBaseCode lenR π
  len := (navCode π).length + 61
  code_length := listBaseCode_length lenR π
  qfree o := by
    unfold listBaseCode
    refine (qfree_navCode π).append ((qfree_lit rfl).append (QFree.append ?_
      ((qfree_wrConst_lit lenR false _).append (qfree_lit rfl))))
    unfold loopC listBaseBody wrBlob
    exact QFree.cons rfl (((qfree_wrConst_lit lenR true _).append
      ((qfree_lit rfl).append ((qfree_lit rfl).append (qfree_lit rfl)))).append (qfree_lit rfl))
  bits := listBaseBits enc b
  time l := (navCode π).length + 17 + listBaseLoopTime enc b l
  bits_le_time l := by have := listBaseBits_le_loopTime enc b l; omega
  ok {_ spec _ _} M p o hb H R l acc hc := by
    have h13 : 13 ≤ lenR.val := by omega
    have hLoopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (listBaseBody lenR)).length = 45 := by
      simp [loopC, listBaseBody_length]
    obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
    obtain ⟨hInit, hrest1⟩ := blockAt_app
      (b₁ := [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT]) hrest0 rfl
    obtain ⟨hLoopB, hrest2⟩ := blockAt_app
      (b₁ := loopC (.eq rI rZ) (o + (navCode π).length + 3) (listBaseBody lenR))
      (by simpa [Nat.add_assoc] using hrest1) hLoopLen
    obtain ⟨hEnd0, hRestCopy⟩ := blockAt_app
      (b₁ := wrConst lenR false (o + (navCode π).length + 48))
      (by simpa [Nat.add_assoc] using hrest2) (wrConst_length lenR false _)
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hLoopB
    obtain ⟨gRest, hRest⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCode π).length) (len := 61) (t := 17 + listBaseLoopTime enc b l)
      (fun c => HSerPre w enc lenR hb H R (.list (.base b)) l π acc (listBaseBits enc b l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => (c.data.mem, c.data.regs))
      (fun a c => (HSerPre w enc lenR hb H R (.list (.base b)) l π acc (listBaseBits enc b l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π) ∧ (c.data.mem, c.data.regs) = a)
      (WrPost w lenR acc (listBaseBits enc b l)) (fun _ h => ⟨h, rfl⟩) fun ⟨m0, r0⟩ => by
        set x := navFrom m0 R π
        have hIBlk := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
          [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT] _ hInit) (rfl : _ = 3)).mono'
          (Pre' := fun c => (HSerPre w enc lenR hb H R (.list (.base b)) l π acc
            (listBaseBits enc b l).length c ∧ c.data.regs rX = navFrom c.data.mem R π) ∧
            (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ _ => True)
          (fun c ⟨⟨⟨hc', _⟩, hX⟩, _⟩ => by
            obtain ⟨_, _, hxH, _⟩ := hc'.repr
            simp only [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
              show rX ≠ rI by decide, show rONE ≠ rI by decide, ↓reduceDIte, hX, hc'.wrPre.one, and_true, true_and]
            exact fits_mono hc'.fitsH (by omega)) (fun _ _ _ q => q) le_rfl
        obtain ⟨gB, hB⟩ := listBase_step_det (spec := spec) (w := w) (M := M) (p := p)
          lenR h14 m0 r0 hb H x b l acc (o + (navCode π).length + 3 + 1) (by simpa [Nat.add_assoc] using hbody)
        have hLoop := det_loop_var (spec := spec) (w := w) (M := M) (p := p)
          (o := o + (navCode π).length + 3) (lb := 43) (.eq rI rZ)
          (ListBaseInv w enc lenR m0 r0 hb H x b l acc)
          (by rw [← Nat.add_assoc] at hbr; simpa [listBaseBody_length] using hbr)
          (by rw [← Nat.add_assoc] at hj; simpa [listBaseBody_length] using hj)
          (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            ⟨h.2.2.2.2.2.1.wpos, h.2.2.2.2.2.1.one, h.2.2.2.2.2.1.zero, h.2.2.2.2.2.1.wr,
             h.2.2.2.2.2.1.words, h.2.2.2.2.2.1.len, h.2.2.2.2.2.1.fit⟩,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
          (fun _ _ h => by simp [condHolds, h.2.1, h.2.2.2.2.2.1.zero])
          (fun _ _ _ h => by simp [condHolds, h.2.1, h.2.2.2.2.2.1.zero]) hB l.length
        have hIL := det_seq hIBlk hLoop (fun c _ ⟨⟨⟨hc', _⟩, hX⟩, hpar⟩ _ => by
          cases hpar; obtain ⟨hIm, hIrI, hIout, hIo⟩ := initList3_facts c
          refine ⟨le_rfl, by rw [hIrI, hX, hc'.repr.2.2.2.1],
            by simp only [Nat.sub_self]; rw [hIout, hX, hc'.wrPre.one]; rfl, hc'.hpLeC, hc'.repr, ?_, ?_,
            fun i _ i2 i3 _ _ _ _ i8 => hIo i i3 i2 i8⟩
          · simp only [Nat.sub_self, List.take_zero, List.drop_zero, listBasePreBits, List.append_nil]
            exact ⟨hc'.wrPre.wpos, by rw [hIo rONE (by decide) (by decide) (by decide), hc'.wrPre.one],
              by rw [hIo rZ (by decide) (by decide) (by decide), hc'.wrPre.zero],
              by rw [hIo rWR (by decide) (by decide) (by decide), hc'.wrPre.wr],
              by rw [hIm, hIo rC (by decide) (by decide) (by decide)]; exact hc'.wrPre.words,
              by rw [hIo lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (regOut_ne_lenR h14).symm, hc'.wrPre.len],
              by rw [hIo rC (by decide) (by decide) (by decide)]; exact hc'.wrPre.fit⟩
          · simp only [Nat.sub_self, List.take_zero, listBasePreBits, List.append_nil]
            rw [hIm]; exact (writeWords_self hc'.wrPre.words).symm)
        obtain ⟨gF, hF⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
          (o + (navCode π).length + 48) (by simpa [Nat.add_assoc] using hEnd0)
        have hF' := (DetB.len_eq hF (wrConst_length lenR false _)).mono'
          (Pre' := ListBaseInv w enc lenR m0 r0 hb H x b l acc 0) (Q' := WrConstPost w lenR false)
          (fun c hc => ⟨c.data.mem, c.data.regs, acc ++ listBasePreBits enc b l, [], 0,
            wrInv_init (by simpa [listBaseBits] using hc.2.2.2.2.2.1)⟩) (fun _ _ _ hq => hq) le_rfl
        have hILF := det_seq (DetB.len_eq hIL (show 3 + (43 + 2) = 48 by decide)) hF' (fun _ _ _ hq => hq.2)
        have hCp := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
          [RAMInstr.copy regOut rC] (o + (navCode π).length + 60) (by simpa [Nat.add_assoc] using hRestCopy))
          (rfl : _ = 1)
        have hAll := det_seq (DetB.len_eq hILF (show 48 + 12 = 60 by decide)) hCp (fun _ _ _ _ => by simp [SafeAll, Safe])
        refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) (fun c _ ⟨⟨hc1, _⟩, hpar⟩ hq _ => ?_) ?_) (by decide)⟩
        · cases hpar; obtain ⟨⟨-, h0⟩, hFpost⟩ := hq.1
          have hP0 := h0.2.2.2.2.2.1; simp only [Nat.sub_zero, List.take_length, List.drop_length, listBaseBits, List.length_singleton] at hP0
          have hMem0 := h0.2.2.2.2.2.2.1; simp only [Nat.sub_zero, List.take_length] at hMem0
          have hFr0 := h0.2.2.2.2.2.2.2
          let cL := loopG (o + (navCode π).length + 3) (o + (navCode π).length + 3 + 43 + 2) gB
            l.length (execs [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT] c)
          have hC0 : cL.data.regs rC = c.data.regs rC := keepFrame_reg h13 hFr0 (by decide)
          have hFA := hFpost _ _ (acc ++ listBasePreBits enc b l) [] 0 (wrInv_init hP0)
          have hCF : (gF cL).data.regs rC = c.data.regs rC := by
            rw [hFA.2 rC (by decide) (by decide) (by decide) (ne_lenR h13 (by decide)), hC0]
          have hBitsEq : acc ++ listBaseBits enc b l = (acc ++ listBasePreBits enc b l) ++ [false] := by
            rw [listBaseBits_eq_pre_snoc, List.append_assoc]
          obtain ⟨hCm, hCout, hCo⟩ := copyOutC_facts (gF cL)
          refine ⟨by rw [hCo lenR (regOut_ne_lenR h14).symm, hFA.1.pre.len, hBitsEq]; rfl, ?_, ?_⟩
          · have hm := hFA.1.mem; rw [hMem0, hC0] at hm
            rw [hCm, hBitsEq]; exact hm.trans (writeWords_writeWords_le _ _ (packBits_length_mono hP0.wpos (by simp)))
          · intro i i1 i2 i3 i4 i5 i6 i7
            by_cases hiOut : i = regOut
            · subst hiOut; rw [hCout, hCF, hc1.2]
            · rw [hCo i hiOut, hFA.2 i i4 i1 i2 i7, hFr0 i i1 i2 i3 i4 i5 i6 i7 hiOut]
        · rw [sum_listBase_tB enc b l]; simp only [List.length_cons, List.length_nil]; omega
    exact ⟨_, (det_after_navHSer h14 hnav hRest).mono' (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

private theorem sp_hserListBase {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) (b : S.Base) (π : List Bool) (o : Nat)
    (ho : o + (hserListBase (w := w) (enc := enc) h14 b π).len ≤ N) :
    SmallP N ((hserListBase (w := w) (enc := enc) h14 b π).code o) := by
  dsimp only [hserListBase, listBaseCode] at ho ⊢; simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [SmallP, SmallF],
    sp_loopC (lB := 43) (listBaseBody_length lenR _) (by omega) ?_,
    sp_wrConst lenR false (by omega), by simp [SmallP, SmallF]⟩
  unfold listBaseBody; simp only [smallP_append]
  exact ⟨sp_wrConst lenR true (by omega), by simp [SmallP, SmallF],
    sp_wrBlob lenR (by omega), by simp [SmallP, SmallF]⟩

private theorem noQHM_hserListBase {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    HSerNoQHM (hserListBase (w := w) (enc := enc) h14 b π) := fun _ => by
  dsimp only [hserListBase, listBaseCode]
  refine noQHM_append (noQHM_navCode π) (noQHM_append (noQHM_of_all rfl)
    (noQHM_append ?_ (noQHM_append (noQHM_wrConst_lit lenR false _) (noQHM_of_all rfl))))
  unfold loopC listBaseBody
  exact noQHM_cons rfl (noQHM_append (noQHM_append (noQHM_wrConst_lit lenR true _)
    (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_wrBlob_lit lenR _) (noQHM_of_all rfl))))
    (noQHM_of_all rfl))

/-! ## §4. Unconditional Exact-Bit `hndlKeyIndRSer` (All 11 Arms Including `.dhSecretsResp`) -/

theorem regLen_ge14 : 14 ≤ regLen.val := by decide

private abbrev dhPath (π : List Bool) : List Bool :=
  π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]

private theorem listBaseBits_pb32 (l : List Bytes) :
    listBaseBits (sEnc (S := pqAtomicSig)) (AtomicSort.pbytes (32 : ℕ+)) l = BitCodec.encode l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      change true :: (BitCodec.encode x ++ listBaseBits (sEnc (S := pqAtomicSig))
        (AtomicSort.pbytes (32 : ℕ+)) xs) = true :: (BitCodec.encode x ++ BitCodec.encode xs)
      rw [ih]

/-- Exact-bit serializer for constructor 9 (`.dhSecretsResp`) of `keyIndRT`. -/
@[expose] def dhSecretsSer (w : Nat) (π : List Bool) :
    HSerI w (sEnc (S := pqAtomicSig)) regLen (dhSecretsT (ℓ := 0) (Pt := Empty)) π :=
  let pb (π' : List Bool) :=
    hserListBase (S := pqAtomicSig) (w := w) (enc := sEnc) regLen_ge14 (AtomicSort.pbytes (32 : ℕ+)) π'
  hserPrefixed regLen_ge14 (BitCodec.encode (9 : Nat))
    (hserProd regLen_ge14 (pb _)
      (hserProd regLen_ge14 (pb _) (hserProd regLen_ge14 (pb _) (pb _))))

private theorem dhSecretsSer_bits (w : Nat) (π : List Bool)
    (v : (dhSecretsT (ℓ := 0) (Pt := Empty)).denote) :
    (dhSecretsSer w π).bits v =
      BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  rcases v with ⟨a, b, c, d⟩; delta instBitCodecKeyIndResponse
  dsimp only [dhSecretsSer, hserPrefixed, hserProd, hserListBase]
  rw [listBaseBits_pb32, listBaseBits_pb32, listBaseBits_pb32, listBaseBits_pb32]
  simp [SignalPqxdh.NativeCodecs.enc, List.append_assoc]

private theorem nav_add_le {π : List Bool} {k a b : Nat}
    (h : k + (2 * π.length + 4) + a ≤ b) : k + ((navCode π).length + 3 + a) ≤ b := by
  have := navCode_length_le π; omega

private theorem dhNav4_le (π : List Bool) :
    (navCode (π ++ [false])).length + (navCode (π ++ [true] ++ [false])).length +
    (navCode (π ++ [true] ++ [true] ++ [false])).length +
    (navCode (π ++ [true] ++ [true] ++ [true])).length ≤ 8 * π.length + 24 := by
  have h1 := navCode_length_le (π ++ [false])
  have h2 := navCode_length_le (π ++ [true] ++ [false])
  have h3 := navCode_length_le (π ++ [true] ++ [true] ++ [false])
  have h4 := navCode_length_le (π ++ [true] ++ [true] ++ [true])
  simp only [List.length_append, List.length_singleton] at h1 h2 h3 h4; omega

private theorem dhSecretsSer_time_le (w : Nat) (π : List Bool)
    (v : (dhSecretsT (ℓ := 0) (Pt := Empty)).denote) :
    (dhSecretsSer w π).time v ≤ 34 * ((dhSecretsSer w π).bits v).length + (8 * π.length + 100) := by
  rcases v with ⟨a, b, c, d⟩
  have ha := listBaseLoopTime_le_34_bits (sEnc (S := pqAtomicSig)) (AtomicSort.pbytes (32 : ℕ+)) a
  have hb := listBaseLoopTime_le_34_bits (sEnc (S := pqAtomicSig)) (AtomicSort.pbytes (32 : ℕ+)) b
  have hc := listBaseLoopTime_le_34_bits (sEnc (S := pqAtomicSig)) (AtomicSort.pbytes (32 : ℕ+)) c
  have hd := listBaseLoopTime_le_34_bits (sEnc (S := pqAtomicSig)) (AtomicSort.pbytes (32 : ℕ+)) d
  have hn := dhNav4_le π
  dsimp only [dhSecretsSer, hserPrefixed, hserProd, hserListBase]
  simp only [List.length_append]; omega

private theorem dhSecretsSer_len_le (w : Nat) (π : List Bool) :
    (dhSecretsSer w π).len ≤ 8 * π.length + 400 := by
  have hn := dhNav4_le π
  have h9 : (BitCodec.encode (9 : Nat)).length ≤ 10 := by
    rw [encodeNat_length]; have : (natToBits 9).length = 4 := by simp [natToBits]
    omega
  dsimp only [dhSecretsSer, hserPrefixed, hserProd, hserListBase]; omega

private theorem sp_dhSecretsSer {w N : Nat} (π : List Bool) (o : Nat)
    (ho : o + (dhSecretsSer w π).len ≤ N) : SmallP N ((dhSecretsSer w π).code o) := by
  unfold dhSecretsSer at ho ⊢; dsimp only at ho ⊢
  refine sp_hserPrefixed regLen_ge14 _ _ o ho ?_
  refine sp_hserProd regLen_ge14 _ _ (sp_hserListBase regLen_ge14 _ _) (fun o1 ho1 => ?_) _
    (by dsimp [hserPrefixed] at ho ⊢; omega)
  exact sp_hserProd regLen_ge14 _ _ (sp_hserListBase regLen_ge14 _ _)
    (sp_hserProd regLen_ge14 _ _ (sp_hserListBase regLen_ge14 _ _) (sp_hserListBase regLen_ge14 _ _)) o1 ho1

private theorem noQHM_dhSecretsSer (w : Nat) (π : List Bool) : HSerNoQHM (dhSecretsSer w π) :=
  noQHM_hserPrefixed regLen_ge14 _
    (noQHM_hserProd regLen_ge14 (noQHM_hserListBase (S := pqAtomicSig) regLen_ge14 _ _)
      (noQHM_hserProd regLen_ge14 (noQHM_hserListBase (S := pqAtomicSig) regLen_ge14 _ _)
        (noQHM_hserProd regLen_ge14 (noQHM_hserListBase (S := pqAtomicSig) regLen_ge14 _ _)
          (noQHM_hserListBase (S := pqAtomicSig) regLen_ge14 _ _))))

/-- **Unconditional exact-bit native serializer for `keyIndRT = (pqKeyIndCodec S).R`** handling ALL
11 constructors including `.dhSecretsResp` (`idx = 9`). -/
@[expose] def hndlKeyIndRSer (w : Nat) (π : List Bool := []) :
    HSerI w (sEnc (S := pqAtomicSig)) regLen (keyIndRT (ℓ := 0) (Pt := Empty)) π :=
  hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 0 .unit trivial))
    (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2))
      (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 2 (PB 32) trivial))
        (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2))
          (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 4 (bundleT (ℓ := 0) (Pt := Empty)) tyFlat_bundle))
            (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 5 (hdrT (ℓ := 0) (Pt := Empty)) tyFlat_hdr))
              (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 6 (.prod (drKeyT (ℓ := 0) (Pt := Empty))
                  (hdrT (ℓ := 0) (Pt := Empty))) ⟨tyFlat_drKey, tyFlat_hdr⟩))
                (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 7 .unit trivial))
                  (hserBranch regLen_ge14 (HSerI.ofNSerI (idxFlatArm w 8 (drKeyT (ℓ := 0) (Pt := Empty)) tyFlat_drKey))
                    (hserBranch regLen_ge14 (dhSecretsSer w _)
                      (HSerI.ofNSerI (idxFlatArm w 10 (PB 32) trivial)))))))))))

/-- **Exact bit equality for `hndlKeyIndRSer` on ALL `v : keyIndRT.denote`** (zero `NoDhSecretsKeyInd`!). -/
theorem hndlKeyIndRSer_bits (w : Nat) (π : List Bool) {S : Setup} (q : KeyIndQuery S)
    (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) :
    (hndlKeyIndRSer w π).bits v = BitCodec.encode ((pqKeyIndCodec S).rdec q v) := by
  have hEq : ∀ (v' : (keyIndRT (ℓ := 0) (Pt := Empty)).denote),
      (∀ v9, v' ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v9)))))))))) →
      (hndlKeyIndRSer w π).bits v' = (keyIndRSer w π).bits v' := by
    intro v' hv'; rcases v' with _ | _ | _ | _ | _ | _ | _ | _ | _ | v9 | _
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd rfl (hv' v9)
    all_goals rfl
  rcases v with v | v | v | v | v | v | v | v | v | v9 | v
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact dhSecretsSer_bits w _ v9
  all_goals rw [hEq _ (by simp)]; apply keyIndRSer_bits w π q; trivial

/-- **Linear step bound for `hndlKeyIndRSer` on ALL `v`:**
`time v ≤ 34 * |encode (rdec q v)| + 4500` (whenever `π.length ≤ 2`). -/
theorem hndlKeyIndRSer_time_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : KeyIndQuery S) (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) :
    (hndlKeyIndRSer w π).time v ≤
      34 * (BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length + 4500 := by
  have hEq : ∀ (v' : (keyIndRT (ℓ := 0) (Pt := Empty)).denote),
      (∀ v9, v' ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v9)))))))))) →
      (hndlKeyIndRSer w π).time v' = (keyIndRSer w π).time v' := by
    intro v' hv'; rcases v' with _ | _ | _ | _ | _ | _ | _ | _ | _ | v9 | _
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd rfl (hv' v9)
    all_goals rfl
  rcases v with v | v | v | v | v | v | v | v | v | v9 | v
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [← hndlKeyIndRSer_bits w π q]
    dsimp only [hndlKeyIndRSer, hserBranch]
    rw [← Nat.zero_add ((navCode π).length + 3 + _)]
    repeat (apply nav_add_le)
    have hdh := dhSecretsSer_time_le w (dhPath π) v9
    simp only [dhPath, List.length_append, List.length_singleton] at hdh ⊢; omega
  all_goals
    rw [hEq _ (by simp)]
    apply Nat.le_trans
    · apply keyIndRSer_time_le w hπ q; trivial
    · omega

theorem hndlKeyIndRSer_root_len_le (w : Nat) : (hndlKeyIndRSer w []).len ≤ 4000 := by
  have hBase := keyIndRSer_root_len_le w
  have hDh := dhSecretsSer_len_le w (dhPath [])
  have hDhLen : (dhPath []).length = 10 := rfl; rw [hDhLen] at hDh
  have hDiff : (hndlKeyIndRSer w []).len +
      (nserConst (w := w) (enc := sEnc) regLen_ge13 (dhSecretsT (ℓ := 0) (Pt := Empty))
        (BitCodec.encode (0 : Nat)) (dhPath [])).len =
      (keyIndRSer w []).len + (dhSecretsSer w (dhPath [])).len := by
    dsimp only [hndlKeyIndRSer, keyIndRSer, hserBranch, nserBranch, HSerI.ofNSerI, dhPath]; omega
  omega

theorem sp_hndlKeyIndRSer {w N : Nat} (π : List Bool) (o : Nat)
    (ho : o + (hndlKeyIndRSer w π).len ≤ N) :
    SmallP N ((hndlKeyIndRSer w π).code o) := by
  revert o ho; unfold hndlKeyIndRSer
  repeat (first
    | refine sp_hserBranch regLen_ge14 _ _ ?_ ?_
    | exact sp_idxFlatArm (w := w) (N := N) _ _ _
    | exact sp_dhSecretsSer (w := w) (N := N) _)

theorem noQHM_hndlKeyIndRSer (w : Nat) (π : List Bool := []) : HSerNoQHM (hndlKeyIndRSer w π) := by
  unfold hndlKeyIndRSer
  repeat (first
    | refine noQHM_hserBranch regLen_ge14 ?_ ?_
    | exact hserNoQHM_ofNSerI (noQHM_idxFlatArm _ _ _ _ _)
    | exact noQHM_dhSecretsSer _ _)

/-! ## §5. `hndlSerSuf`, `hndlHandlePC`, `hndlSerHalt_spec`, & Size/WideSum Bounds -/

section SerSuf

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

/-- Wrapped serializer block around a root `HSerI` (same layout as `SerI.nwSerCode`). -/
@[expose] def hwSerCode {t : Ty S} (S0 : HSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwSerPre w src lenR ++ (S0.code (o + 5) ++ nwSerPost lenR)

@[simp] theorem hwSerCode_length {t : Ty S} (S0 : HSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    (hwSerCode S0 src o).length = 5 + S0.len + 5 := by
  simp [hwSerCode, nwSerPre, nwSerPost, S0.code_length]; omega

private theorem qfree_hwSerCode {t : Ty S} (S0 : HSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    QFree (hwSerCode S0 src o) :=
  (qfree_lit rfl).append ((S0.qfree (o + 5)).append (qfree_lit rfl))

private theorem sp_hwSerCode {N : Nat} {t : Ty S} (S0 : HSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N) (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (hwSerCode S0 src o) := by
  unfold hwSerCode; simp only [smallP_append]
  exact ⟨by simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega, hS,
    by simp [nwSerPost, SmallP, SmallF]⟩

private theorem noQHM_hwSerCode {t : Ty S} {S0 : HSerI w enc lenR t []} (hS : HSerNoQHM S0)
    (src : Fin numRegs) (o : Nat) : NoQHM (hwSerCode S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hS _) (noQHM_of_all rfl))

/-- Exact-bit phase serializer suffix for an `HSerI` (`serPreCode ++ hwSerCode S0 regX (o + 2)`). -/
@[expose] def hndlSerSuf {t : Ty S} (S0 : HSerI w enc regLen t []) (o : Nat) :
    List (RAMInstr numRegs) :=
  serPreCode ++ hwSerCode S0 regX (o + 2)

@[simp] theorem hndlSerSuf_length {t : Ty S} (S0 : HSerI w enc regLen t []) (o : Nat) :
    (hndlSerSuf S0 o).length = 12 + S0.len := by
  simp only [hndlSerSuf, List.length_append, serPreCode, hwSerCode_length, List.length_cons,
    List.length_nil]; omega

private theorem sp_hndlSerSuf {N : Nat} {t : Ty S} (S0 : HSerI w enc regLen t []) (o : Nat)
    (h1 : 1 ≤ N) (hwN : w ≤ N) (ho : o + (12 + S0.len) ≤ N) (hS : SmallP N (S0.code (o + 7))) :
    SmallP N (hndlSerSuf S0 o) := by
  unfold hndlSerSuf; rw [smallP_append]
  exact ⟨sp_serPre, sp_hwSerCode S0 regX (o + 2) h1 hwN (by omega) (by simpa [Nat.add_assoc] using hS)⟩

private theorem noQHM_hndlSerSuf {t : Ty S} {S0 : HSerI w enc regLen t []} (hS : HSerNoQHM S0) (o : Nat) :
    NoQHM (hndlSerSuf S0 o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_hwSerCode hS _ _)

theorem hwSer_block_spec (hw : 0 < w) (h14 : 14 ≤ lenR.val)
    {t : Ty S} (S0 : HSerI w enc lenR t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) (v : t.denote) (hc : BlockAt p o (hwSerCode S0 src o)) :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p o (5 + S0.len + 5)
      (fun c => SerFPre w enc hb src rC (5 + S0.time v + 5) t v c ∧
        c.data.regs regOut = c.data.regs rC)
      (fun c c' => SerFPost rC lenR (SerKeepN lenR) (5 + S0.time v + 5)
        (fun n ws v' => ws = packBits w (S0.bits v') ∧ n = (S0.bits v').length) v c c')
      (5 + S0.time v + 5) (fun c => pure (some (g c))) := by
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP : DetB (spec := spec) w M p o 5
      (fun c => SerFPre w enc hb src rC (5 + S0.time v + 5) t v c ∧ c.data.regs regOut = c.data.regs rC)
      (execs (nwSerPre w src lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o hbP).mono'
      (fun c _ => nwSerPre_safe hw src lenR c) (fun _ _ _ _ => trivial) le_rfl
  obtain ⟨gMid, hMid⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + 5) (len := S0.len) (t := S0.time v)
    (fun d => HSerPre w enc lenR hb (d.data.regs regHp) (d.data.regs rR) t v [] [] (S0.bits v).length d)
    (fun d => (d.data.regs regHp, d.data.regs rR))
    (fun hr d => HSerPre w enc lenR hb hr.1 hr.2 t v [] [] (S0.bits v).length d ∧
      (d.data.regs regHp, d.data.regs rR) = hr)
    (WrPost w lenR [] (S0.bits v)) (fun _ h => ⟨h, rfl⟩) fun hr =>
      let ⟨g, hg⟩ := S0.ok (spec := spec) M p (o + 5) hb hr.1 hr.2 v [] hbS
      ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩
  have hbt := S0.bits_le_time v
  have h1 := det_seq hP hMid (fun c _ ⟨hpre, hOut⟩ _ => by
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rHp1 := ro1 regHp (by decide) (by decide) (by decide) (by decide) (ne_lenR h13 (by decide))
    have rC1 := ro1 rC (by decide) (by decide) (by decide) (by decide) (ne_lenR h13 (by decide))
    have rOut1 := ro1 regOut (by decide) (by decide) (by decide) (by decide) (regOut_ne_lenR h14)
    have hW0 : WordsAt (execs (nwSerPre w src lenR) c).data.mem
        ((execs (nwSerPre w src lenR) c).data.regs rC) (packBits w []) := fun _ hk => by
      have h0 : wordsFor w 0 = 0 := by simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk; simp [h0] at hk'
    exact ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
      rfl, by rw [rHp1, rC1]; exact hpre.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre.1⟩,
      by rw [rOut1, rC1, hOut]⟩)
  have hE : DetB (spec := spec) w M p (o + (5 + S0.len)) 5
      (fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (execs (nwSerPost lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _ hbE).mono'
      (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit) (fun _ _ _ _ => trivial) le_rfl
  have hMidRegs : ∀ c (hq1 : WrPost w lenR [] (S0.bits v) (execs (nwSerPre w src lenR) c)
      (gMid (execs (nwSerPre w src lenR) c))),
      (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs rC ∧
      (gMid (execs (nwSerPre w src lenR) c)).data.regs rWR = w ∧
      (gMid (execs (nwSerPre w src lenR) c)).data.regs rC = c.data.regs rC := fun c hq1 => by
    obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rC1 := ro1 rC (by decide) (by decide) (by decide) (by decide) (ne_lenR h13 (by decide))
    exact ⟨rC1, by rw [wrPost_reg hq1 (by decide) (ne_lenR h13 (by decide)), rWR1],
      by rw [wrPost_reg hq1 (by decide) (ne_lenR h13 (by decide)), rC1]⟩
  have h2 := det_seq h1 hE (fun c _ ⟨hpre, _⟩ ⟨_, hq1⟩ => by
    obtain ⟨_, rWR2, rC2⟩ := hMidRegs c hq1
    exact ⟨rWR2, by rw [rC2, hq1.1]; exact fits_mono hpre.2.2 (by simp; omega)⟩)
  have hNQ := noQ_of_block hc (qfree_hwSerCode S0 src o); rw [hwSerCode_length] at hNQ
  refine ⟨_, h2.mono (fun _ h => h) (fun c _ ⟨hpc, ⟨hpre, hOut⟩⟩ ⟨hpc', hEq, ⟨_, hq1⟩, _⟩ => ?_) le_rfl⟩
  subst hEq; refine ⟨hpc', ?_⟩
  set d := execs (nwSerPre w src lenR) c; set e := gMid d
  obtain ⟨m1, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  obtain ⟨rC1, rWR2, rC2⟩ := hMidRegs c hq1
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 e rWR2
  have hpLen := packBits_length hw (S0.bits v); have hwfLe := wordsFor_le_self w (S0.bits v).length
  refine ⟨packBits w (S0.bits v),
    ⟨rfl, by rw [ro3 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)),
      hq1.1, List.nil_append]⟩,
    by omega, by rw [m3, hq1.2.1, List.nil_append, m1, rC1],
    by change (execs (nwSerPost lenR) e).data.regs rC = c.data.regs rC + (packBits w (S0.bits v)).length
       rw [rC3, rC2, hq1.1, List.nil_append, hpLen],
    by rw [ro3 regHp (by decide) (by decide) (by decide),
         wrPost_reg hq1 (by decide) (ne_lenR h13 (by decide)),
         ro1 regHp (by decide) (by decide) (by decide) (by decide) (ne_lenR h13 (by decide))],
    DetB.queries h2 hNQ hpc ⟨hpre, hOut⟩, fun i ⟨hs, hR, hC, h1, hZ, hW, hL⟩ => ?_⟩
  obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
  rw [ro3 i hi' ht hC, hq1.2.2 i hx ht hi' hd hn hsb hL, ro1 i hR h1 hZ hW hL]

/-- **Exact-bit serialize-and-halt block spec for `HSerI` (`hndlSerHalt_spec`)**. -/
theorem hndlSerHalt_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o HB Hm tS : Nat) {St : Ty S} (S0 : HSerI w enc regLen St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (hndlSerSuf S0 o)) :
    ∃ (tSH' hw' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 2 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (hndlSerSuf S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPre w enc HB Hm tS St v c →
          SerHaltPost w hw' Out v c c') tSH'
        (fun c => pure (some (gH c))) := by
  have hserB : BlockAt p (o + 2) (hwSerCode S0 regX (o + 2)) :=
    blockAt_cons_right hblk (by simp [serPreCode])
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + (5 + S0.len + 5))
        (fun c => ∃ vp : { v : St.denote // Pser v }, NatSerHaltPre w enc HB Hm tS St vp.1 c)
        (fun c c' => ∀ vp : { v : St.denote // Pser v },
          NatSerHaltPre w enc HB Hm tS St vp.1 c → SerHaltPost w tS Out vp.1 c c') (2 + tS)
        (fun c => pure (some (g c))) :=
    blockSpec_choose (V := { v : St.denote // Pser v }) fun ⟨v, hvP⟩ => by
      obtain ⟨gS, hS⟩ := hwSer_block_spec (spec := spec) hw regLen_ge14 S0 M p (o + 2) HB regX v hserB
      have htv := htS v hvP
      have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq
        (block_mono (straight_spec (spec := spec) w M p serPreCode o hblk.left)
          (Pre' := NatSerHaltPre w enc HB Hm tS St v)
          (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl)
        (block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) htv)
        (by rintro c - ⟨hr, -, hH, hF⟩ - -
            obtain ⟨e1, e2, e3, -, -, e6, e7⟩ := serPreCode_exec c
            have e2' : (execs serPreCode c).data.regs rC = c.data.regs regHp := e2
            exact ⟨⟨by rw [e3, e6, e7]; exact hr, by rw [e2', e3],
              by rw [e2']; exact fits_mono hF (by omega)⟩, by rw [e1, e2']⟩)
      refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
      rintro c c'' - ⟨-, -, hH, hF⟩ - ⟨-, rfl, ws, ⟨rfl, hlenR⟩, hwsL, hm, -, hHp, -, hKeep⟩
      obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreCode_exec c
      have e2' : (execs serPreCode c).data.regs rC = c.data.regs regHp := e2
      have hFp := hKeep regFp (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
      have hOutR := hKeep regOut (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
      have hSt := hKeep regSt (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
      have hwf := (packBits_length hw (S0.bits v)).symm
      exact ⟨by simp only [haltOut]; rw [hlenR, hOutR, e1, hm, e2', e7, unpackWords_writeWords_packBits hw]; exact hOut v hvP,
        by rw [hOutR, e1, hlenR, hwf]; exact fits_mono hF (by omega),
        by rw [hHp, e3], by rw [hFp, e4], by rw [hSt, e5],
        fun a ha => by rw [hm, e2', e7]; simp only [writeWords]; split_ifs with h <;> [omega; rfl],
        by rw [hlenR, hwf]; omega⟩
  refine ⟨2 + tS, tS, g, by omega, ?_⟩
  rw [hndlSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩)
    (fun _ _ _ _ _ hp v hvP hSH => hp ⟨v, hvP⟩ hSH) le_rfl

/-- HNDL `handle` phase code using `hndlSerSuf` (`dst := 3`, `offs := [0, 1]`). -/
@[expose] def hndlHandlePC (hw : 0 < w) (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (SR : HSerI w enc regLen Rt []) (dst : Nat := 3) : PhaseCode where
  pre := ndesPhaseCode w enc hw LQ hLQ 0 ++ stStoreCode FB
  suf := pairLoadCode dst ++ hndlSerSuf SR (natDesLen enc hw LQ hLQ + 5 + lB + 7)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 7 + (2 + 2 * tS)
  xMax := xMax

theorem hndlHandlePC_size_wide {N₀ : Nat} (hw : 0 < w) (hN : 15 ≤ N₀) (hwN : w ≤ N₀)
    (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ N₀) (SR : HSerI w enc regLen Rt [])
    {dst : Nat} (hdst : dst ≤ N₀) (hSR : ∀ o, o + SR.len ≤ N₀ → SmallP N₀ (SR.code o))
    (hend : layPhaseDesLen LQ + 5 + lB + 7 + (12 + SR.len) ≤ N₀) :
    let pc := hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst
    pc.pre.length + pc.suf.length = layPhaseDesLen LQ + SR.len + 24 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = wideBits N₀ (.const regFp FB) ∧
    ∀ k ∈ pc.offs, k ≤ 2 := by
  have hdes := sp_ndesPhaseCode enc hw hwN LQ hLQ hnQ hkQ 0 (by omega)
  have hsuf : SmallP N₀ (pairLoadCode dst ++ hndlSerSuf SR (natDesLen enc hw LQ hLQ + 5 + lB + 7)) := by
    rw [smallP_append]
    exact ⟨sp_pairLoad hdst (by omega), sp_hndlSerSuf SR _ (by omega) hwN
      (by rw [natDesLen_eq enc hw LQ hLQ hnQ]; omega) (hSR _ (by rw [natDesLen_eq enc hw LQ hLQ hnQ]; omega))⟩
  have hstW : wideSum N₀ (stStoreCode FB) = wideBits N₀ (.const regFp FB) := by
    have ht : SmallP N₀ ([.store regFp regSt, .const regT 1, .bin .add regT regFp regT,
        .store regT regX] : List (RAMInstr numRegs)) := by simp only [SmallP, SmallF, true_and, and_true]; omega
    change wideSum N₀ (.const regFp FB :: _) = _
    rw [wideSum_cons, wideSum_of_smallP hN ht, Nat.add_zero]
  refine ⟨by simp only [hndlHandlePC, List.length_append, ndesPhaseCode_len_eq enc hw LQ hLQ hnQ,
      stStoreCode, pairLoadCode, hndlSerSuf_length, List.length_cons, List.length_nil]; omega,
    by unfold hndlHandlePC; dsimp only
       rw [wideSum_of_smallP hN hsuf, Nat.add_zero, wideSum_append, wideSum_of_smallP hN hdes, zero_add, hstW],
    by simp [hndlHandlePC]⟩

theorem noQHM_hndlHandlePC (hw : 0 < w) (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) {SR : HSerI w enc regLen Rt []} (hSR : HSerNoQHM SR)
    (dst : Nat := 3) :
    PhaseCodeNoQHM (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LQ hLQ 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_hndlSerSuf hSR _)⟩

end SerSuf

/-! ## §6. Native Input Layout `kemInLay` for `KemIndCca` Challenge Triples -/

/-- Native input layout for `(pk, ctStar, ssStar) : Bytes × Bytes × Bytes` (`KemIndCca`). -/
@[expose] def kemInLay : Lay (S := pqAtomicSig) (.prod (PB 1568) (.prod (PB 1568) (PB 32))) :=
  .prod (pbPqLay 1568) (.prod (pbPqLay 1568) (pbPqLay 32))

@[simp] theorem kemInLay_layEnc (x : Bytes × Bytes × Bytes) :
    layEnc (sEnc (S := pqAtomicSig)) kemInLay x = BitCodec.encode x := by
  simp only [kemInLay, layEnc, pbPq_layEnc]; rfl

theorem kemInLay_layOK (x : Bytes × Bytes × Bytes) :
    LayOK (sEnc (S := pqAtomicSig)) kemInLay x := by
  simp only [kemInLay, LayOK]; exact ⟨pbPq_layOK 1568 x.1, pbPq_layOK 1568 x.2.1, pbPq_layOK 32 x.2.2⟩

theorem kemInLay_noList : NoListLay kemInLay = true := rfl
theorem kemInLay_noNatList : NoNatListLay kemInLay = true := rfl
theorem kemInLay_laySlope : laySlope kemInLay = 65 := rfl
theorem kemInLay_layConst : layConst kemInLay = 465 := rfl
theorem kemInLay_layMaxK : layMaxK kemInLay = 8 := rfl
theorem kemInLay_phaseDesLen : layPhaseDesLen kemInLay = 262 := rfl

theorem layW_kemIn {w : Nat} (_hw : 8 ≤ w) : LayW w kemInLay := ⟨trivial, trivial, trivial⟩

theorem kemIn_valFitsW_of_fits {w : Nat} (x : Bytes × Bytes × Bytes)
    (hf : Fits w (BitCodec.encode x).length) :
    ValFitsW w (sEnc (S := pqAtomicSig)) (.prod (PB 1568) (.prod (PB 1568) (PB 32))) x := by
  rw [← kemInLay_layEnc x] at hf
  exact valFitsW_of_noNatList _ kemInLay kemInLay_noNatList x hf

end Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer
