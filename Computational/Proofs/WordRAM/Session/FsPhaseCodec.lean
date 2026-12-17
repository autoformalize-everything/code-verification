/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import sLayPt, ptBitsOf, sLayPtDesCode, and aEnc appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import SerOKP and CodecCode appear in public signatures
import Computational.Proofs.WordRAM.Session.FsWireSurj

/-!
# Native Phase `CodecCode` (`DesOK`, `SerOK`, `SerOKP`) for Session FS Games (`FsPhaseCodec`, SC2)

**Not trusted.** Provides concrete native `BitCodec` phase deserializers (`phaseDesCode`,
`assocSumCode`, `phaseDesAssoc6Code`) and tail-position root-mutating serializers (`TSerI`,
`tserList`, `tserUntaggedSum`, `nwTSerCode`) for all Session FS reductions.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMProgram
  packBits wordBits wordsFor writeWords)
open ReductionDsl (BV256 PlainT Sig SigCodec Ty atomicSig fig8HdrT fig8PubAdT fig8PubAdV
  fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT fsaeadPubCodec fsaeadRatchetCodec
  lctOfV lctT lctV lpubOfV lpubT lpubV slotAdT slotAdV slotOtccaCodec wireSaltCtOfV wireSaltCtT
  wireSaltCtV)
open CryptoVerification.E2E.RAM (FsG FsPubG SlotG)

namespace Computational.Proofs.WordRAM.Session.FsPhaseCodec

open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin
  obind_pure_some runIn runIn_eq_ite runInK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec CodeSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data goto_pc spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (Repr ValFitsW cellPtr numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK fits_mono regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre SerFOK SerFPre
  desPrologue)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Safe SafeAll exec
  execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Common renaming det_seq → det_seq_block
open Computational.Proofs.WordRAM.Compile.QueryG (regQ writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append DetB.queries
  det_ite_false det_ite_true det_of det_seq det_straight det_vac noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn navCode navCode_data navCode_safe
  navFrom navFrom_append navIn_append navSteps rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit qfree_navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length wordBits_length)
open Computational.Proofs.WordRAM.Native.Code (loopC loopC_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndes_desFOKN' wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost WrPre)
open Computational.Proofs.WordRAM.Native.BitsWrAux (writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_of_le_w fits_one lenR_ne loopC_parts
  packBits_length_mono wrConstOK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserBase nserBool nserNat
  nserOpt nserProd nserSum nserPre_after_nav nserPre_after_post nwSerPost nwSerPost_facts
  nwSerPost_length nwSerPost_safe nwSerPre nwSerPre_facts nwSerPre_length nwSerPre_safe
  qfree_wrConst qfree_wrConstSeq wrConstSeq wrConstSeq_length wrConstSeq_ok wrPost_data
  wrPost_trans wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_fsRr_layEnc
  sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_opt_map_layEnc sLay_wireSaltCt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (bitCodec_fig8PubAd bitCodec_lct
  bitCodec_lpub bitCodec_slotAd bitCodec_wireSaltCt flatSer flatSer_bits regQ_ge13 tyFlat
  tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV lctOfV_lctV
  slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)

/-! ## 1. Register-write non-interference (`noWriteReg`) and `det_loop_sum` -/

section NoWriteAndLoop

/-- Syntactic check that `instr` never writes register `reg`. -/
@[expose] def noWriteReg {r : Nat} (reg : Fin r) : RAMInstr r → Bool
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ | .rand d _ => d != reg
  | .store _ _ | .jump _ | .branch _ _ | .halt _ _ => true
  | .query _ _ d1 d2 | .macro _ _ _ d1 d2 => (d1 != reg) && (d2 != reg)

private theorem ramStep_reg_eq_of_noWrite {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {c c' : RAMCfg r}
    {reg : Fin r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hnw : noWriteReg reg instr = true)
    (hs : MainSecurity.RAMStep.next c' ∈ support (MainSecurity.ramStep (spec := spec) w M p c)) :
    c'.data.regs reg = c.data.regs reg := by
  unfold MainSecurity.ramStep at hs; rw [hp] at hs
  cases instr with
  | const _ _ | bin _ _ _ _ =>
      simp only [noWriteReg, bne_iff_ne] at hnw; dsimp only at hs
      split_ifs at hs <;> simp_all [RAMData.set, Ne.symm hnw]
  | copy _ _ | load _ _ =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      simp_all [RAMData.set, Ne.symm hnw]
  | store _ _ | jump _ | branch _ _ =>
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs; rfl
  | rand _ _ =>
      simp only [noWriteReg, bne_iff_ne] at hnw; dsimp only at hs
      obtain ⟨_, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hs
      split_ifs at hv <;> simp_all [RAMData.set, Ne.symm hnw]
  | query _ _ _ _ =>
      simp only [noWriteReg, Bool.and_eq_true, bne_iff_ne] at hnw; dsimp only at hs
      split_ifs at hs
      · split at hs
        · simp at hs
        · obtain ⟨_, -, hans⟩ := (mem_support_bind_iff _ _ _).1 hs
          split_ifs at hans <;> simp_all [Ne.symm hnw.2]
      · simp at hs
  | «macro» _ _ _ _ _ =>
      simp only [noWriteReg, Bool.and_eq_true, bne_iff_ne] at hnw; dsimp only at hs
      split_ifs at hs
      · obtain ⟨ob, -, hob⟩ := (mem_support_bind_iff _ _ _).1 hs
        rcases ob with _ | _
        · simp at hob
        · dsimp only at hob; split_ifs at hob <;> simp_all [Ne.symm hnw.2]
      · simp at hs
  | halt _ _ => dsimp only at hs; split_ifs at hs <;> simp at hs

/-- Any region run over a `BlockAt p o blk` whose instructions satisfy `noWriteReg reg` leaves
`regs reg` unchanged. -/
theorem runIn_reg_eq_of_noWrite {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o T : Nat} {blk : List (RAMInstr r)}
    {reg : Fin r} (hblk : BlockAt p o blk) (hnw : blk.all (noWriteReg reg) = true) :
    ∀ (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) T c) →
        c'.data.regs reg = c.data.regs reg := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'; rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hcont⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
          dsimp only [runInK] at hcont
          split_ifs at hcont with hlt
          · have hk : c.pc - o < blk.length := by omega
            have hp : p[c.pc]? = some (blk[c.pc - o]'hk) := by
              simpa [show o + (c.pc - o) = c.pc by omega, List.getElem?_eq_getElem hk] using
                hblk (c.pc - o) hk
            have hi := List.all_eq_true.1 hnw _ (List.getElem_mem hk)
            have hs0 := (mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs).1
            exact (ih (T - c₁.time) (by omega) c₁ rfl c' hcont).trans
              (ramStep_reg_eq_of_noWrite hp hi hs0)
          · simp at hcont
      | halt _ _ | fault => simp [runInK] at hcont
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'; rfl

/-- Upgrade a `DetB` contract with `c'.data.regs reg = c.data.regs reg` when `blk` never writes
`reg`. -/
theorem det_keep_reg {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o t : Nat} {blk : List (RAMInstr r)}
    {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop}
    {reg : Fin r} (hblk : BlockAt p o blk) (hnw : blk.all (noWriteReg reg) = true)
    (hd : DetB (spec := spec) w M p o blk.length Pre g Q t) :
    DetB (spec := spec) w M p o blk.length Pre g
      (fun c c' => Q c c' ∧ c'.data.regs reg = c.data.regs reg) t := by
  refine det_of ⟨hd.run, fun c hpre c' hc' => ?_⟩
  obtain ⟨⟨h1, rfl, hq⟩, ht⟩ := hd.post c hpre c' hc'
  have hsup : some (g c) ∈ support (runIn (spec := spec) w M p o (o + blk.length) (c.time + t) c) := by
    rw [hd.run c hpre (c.time + t) le_rfl]; simp
  exact ⟨⟨h1, hq, runIn_reg_eq_of_noWrite hblk hnw c (g c) hsup⟩, ht⟩

/-- Deterministic exit configuration of `K` counted loop iterations with per-step body `gB k`. -/
@[expose] def loopGSum {r : Nat} (o e : Nat) (gB : Nat → RAMCfg r → RAMCfg r) :
    Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopGSum o e gB k (goto (gB k (goto c (o + 1))) o)

/-- Additive time bound of `K` counted loop iterations where step `k + 1` takes `tB k` steps. -/
@[expose] def loopTSum (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (tB k + 2) + loopTSum tB k

/-- Model of a counted loop with per-iteration body model `fB k`. -/
@[expose] def loopModelSum {ι : Type} {spec : OracleSpec ι} {r : Nat} (o e : Nat)
    (fB : Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))
  | 0, c => pure (some (goto c e))
  | k + 1, c =>
      Computational.Proofs.WordRAM.RamLib.Run.obind (fB k (goto c (o + 1)))
        (fun c' => loopModelSum o e fB k (goto c' o))

private theorem loopModelSum_det {ι : Type} {spec : OracleSpec ι} {r : Nat} (o e : Nat)
    (gB : Nat → RAMCfg r → RAMCfg r) :
    ∀ (K : Nat) (c : RAMCfg r),
      loopModelSum (spec := spec) o e (fun k c => pure (some (gB k c))) K c =
        pure (some (loopGSum o e gB K c))
  | 0, _ => rfl
  | k + 1, _ => by simp only [loopModelSum, obind_pure_some, loopGSum]; exact loopModelSum_det o e gB k _

/-- Variable-time deterministic counted loop (`DetB`). -/
theorem det_loop_sum {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : Nat → RAMCfg r → RAMCfg r} {tB : Nat → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (gB k)
      (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopGSum o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopTSum tB K) := by
  suffices hS : BlockSpec (spec := spec) w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c')
      (loopTSum tB K) (loopModelSum o (o + lb + 2) (fun k c => pure (some (gB k c))) K) from
    det_of (hS.congr_f (fun c _ => loopModelSum_det o (o + lb + 2) gB K c))
  induction K with
  | zero =>
      have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
      have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
        (fun c _ ⟨hc, h0'⟩ h => by rw [h, hcnd0 c hc h0']; simp only [ite_true, goto_pc, InR]; omega)
      refine (h1.mono (fun _ h => h) ?_ (by simp [loopTSum])).congr_f
        (fun c ⟨hc, h0'⟩ => by simp [loopModelSum, hcnd0 c hc h0'])
      rintro c _ ⟨hc, h0'⟩ rfl; rw [hcnd0 c hc h0']; exact ⟨by simp; omega, hInv 0 c _ h0'⟩
  | succ K ih =>
      have hBJ := jumpAfter ((hB K).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl)
        hj (by simp only [InR]; omega)
      have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
        (fun _ _ _ h => by obtain ⟨h1, c'', h2, rfl⟩ := h; exact ⟨h1, hInv K c'' o h2⟩)
      have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
      refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h)
        (fun _ _ _ ⟨_, _, _, _, h⟩ => h) (by simp only [loopTSum]; omega)
      · rintro c _ ⟨hc, hK⟩ rfl; rw [hcndS K c hc hK]; exact ⟨by simp, hInv _ c _ hK⟩
      · rintro c ⟨hc, hK⟩
        simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModelSum]

end NoWriteAndLoop

/-! ## 2. `flatSer` never writes `rI` -/

section FlatSerNoWriteRI

private theorem navCode_noWrite_rI : ∀ π : List Bool, (navCode π).all (noWriteReg rI) = true
  | [] => rfl
  | false :: π | true :: π => navCode_noWrite_rI π

private theorem wrConst_regQ_noWrite_rI (b : Bool) (o : Nat) :
    (wrConst regQ b o).all (noWriteReg rI) = true := by cases b <;> rfl

private theorem iteC_noWrite_rI (cnd : RAMCond numRegs) (o : Nat) (E T : Nat → List (RAMInstr numRegs))
    (hE : ∀ o', (E o').all (noWriteReg rI) = true) (hT : ∀ o', (T o').all (noWriteReg rI) = true) :
    (iteC cnd o E T).all (noWriteReg rI) = true := by
  simp only [iteC, List.all_cons, List.all_append, noWriteReg, hE, hT, Bool.and_self]

/-- `flatSer` with `lenR = regQ` never writes register `rI` (`r6`). -/
theorem flatSer_noWrite_rI {S : Sig} [SigCodec S] {w : Nat} :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : Nat),
      ((flatSer (w := w) regQ_ge13 t ht π).code o).all (noWriteReg rI) = true
  | .base _, _, π, _ => by rw [flatSer, nserBase, List.all_append, navCode_noWrite_rI]; rfl
  | .unit, _, _, _ => rfl
  | .bool, _, π, _ => by rw [flatSer, nserBool, List.all_append, navCode_noWrite_rI]; rfl
  | .nat, _, π, _ => by rw [flatSer, nserNat, List.all_append, navCode_noWrite_rI]; rfl
  | .opt t, ht, π, _ => by
      rw [flatSer, nserOpt, List.all_append, navCode_noWrite_rI, Bool.true_and]
      exact iteC_noWrite_rI _ _ _ _
        (fun _ => by rw [List.all_append, wrConst_regQ_noWrite_rI, flatSer_noWrite_rI t ht]; rfl)
        (wrConst_regQ_noWrite_rI false)
  | .prod t u, ht, π, _ => by
      rw [flatSer, nserProd, List.all_append, flatSer_noWrite_rI t (Bool.and_eq_true_iff.1 ht).1,
        flatSer_noWrite_rI u (Bool.and_eq_true_iff.1 ht).2]; rfl
  | .sum t u, ht, π, _ => by
      rw [flatSer, nserSum, List.all_append, navCode_noWrite_rI, Bool.true_and, List.all_cons,
        show noWriteReg rI (.load rT rX) = true from rfl, Bool.true_and]
      exact iteC_noWrite_rI _ _ _ _
        (fun _ => by rw [List.all_append, wrConst_regQ_noWrite_rI, flatSer_noWrite_rI u (Bool.and_eq_true_iff.1 ht).2]; rfl)
        (fun _ => by rw [List.all_append, wrConst_regQ_noWrite_rI, flatSer_noWrite_rI t (Bool.and_eq_true_iff.1 ht).1]; rfl)
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

end FlatSerNoWriteRI

/-! ## 3. Zero-offset phase deserializer (`phaseDesCode`) & 6-way sum reassociation (`assocSumCode`) -/

section PhaseDes

private theorem keep_regFp_regSt :
    ∀ i : Fin numRegs, (i = regFp ∨ i = regSt) →
      ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rintro i (rfl | rfl) <;> decide

/-- `sLayPt_desFOKN` preserving both `regFp` and `regSt` (`r1` and `r15`). -/
theorem sLayPt_desFOKN_fpSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (fun i => i = regFp ∨ i = regSt) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  ndes_desFOKN' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (fun i => i = regFp ∨ i = regSt) _ nwRegs_regC_regQ regX_ne_regHp
    keep_regFp_regSt
    (fun _ v ⟨hbs, hvf⟩ => ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc

/-- Convert `DesFOKN` at `off = regQ` into `Codec.DesFOK` by prepending `[.const regQ 0]`. -/
theorem desFOK_of_desFOKN_zero {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (_hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (hc0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKN (spec := spec) w M enc p (o + 1) len hb regC regQ regT regX
      (fun i => i = regFp ∨ i = regSt) t tD In) :
    DesFOK (spec := spec) w M enc p o (1 + len) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t (fun n => 1 + tD n) In := by
  intro bs v hin; obtain ⟨g, hg⟩ := hN [] bs v hin
  have h0 : Fits w 0 := Nat.two_pow_pos w
  have hA := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o hc0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (Post' := fun c c' => c' = execs [.const regQ 0] c ∧ DesFPre w hb regC regT (1 + tD bs.length) bs c)
    (fun _ _ _ => by simp [SafeAll, Safe, h0]) (fun _ _ _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq_block hA hg ?_) (fun _ _ h => h) ?_ le_rfl⟩
  · rintro c - - - ⟨-, hT, hW, hpk, h0b, hhb, hF⟩
    have hF' : Fits w (c.data.regs regHp + tD bs.length) := fits_mono (by omega) hF
    exact ⟨by simp [exec, RAMData.set, regQ], by simpa [exec, RAMData.set, regQ, regT] using hT,
      by simpa [exec, RAMData.set, regQ, regC] using hW,
      by simpa [exec, RAMData.set, regQ, regC, regHp] using hpk, h0b,
      by simpa [exec, RAMData.set, regQ, regHp] using hhb,
      by simpa [exec, RAMData.set, regQ, regHp] using hF'⟩
  · rintro c _ - - - ⟨-, rfl, hR, hle, hle', hbelow, hq, hK⟩
    have hle0 : (g (execs [.const regQ 0] c)).data.regs regHp ≤ c.data.regs regHp + tD bs.length := by
      simpa [exec, RAMData.set, regQ, regHp] using hle'
    exact ⟨hR, by simpa [exec, RAMData.set, regQ, regHp] using hle, by dsimp only; omega,
      fun a ha => (hbelow a (by simpa [exec, RAMData.set, regQ, regHp] using ha)).trans rfl,
      by simpa [exec] using hq, fun i hi => by rw [hK i hi]; rcases hi with rfl | rfl <;> rfl⟩

/-- Phase deserializer block (`desPrologue ++ [.const regQ 0] ++ sLayPtDesCode`). -/
@[expose] def phaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++ sLayPtDesCode w hw t h (o + 4))

@[expose] def phaseDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : Nat :=
  4 + sLayPtDesLen w hw t h

theorem phaseDesCode_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o).length =
      phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw t h := by
  simp [phaseDesCode, phaseDesLen, desPrologue, sLayPtDesCode_length]; omega

/-- Closed `Phase.DesOK` for `phaseDesCode` on any `adm` type `t`. -/
theorem phaseDesCode_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (3 + T) t
      In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hF0 := desFOK_of_desFOKN_zero (spec := spec) hw h0
    (sLayPt_desFOKN_fpSt (spec := spec) hw hPt t ha M p (o + 4) hb hdes)
  have hF : DesFOK (spec := spec) w M (aEnc ℓ Pt) p (o + 3)
      (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t
      (fun n => 1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w n) In :=
    fun bs v hv => hF0 bs v ⟨(hIn bs v hv).1, (hIn bs v hv).2.1⟩
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using
    DesFOK.toDesOK (spec := spec) hpro hF (Or.inr rfl) (fun bs v hv => (hIn bs v hv).2.2)

/-- Right-reassociate `(α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)`. -/
@[expose] def assocSumVal {α β γ : Type} : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

/-- In-heap pointer reassociator converting `Repr (.sum (.sum A B) C) v` in `regX` into
`Repr (.sum A (.sum B C)) (assocSumVal v)` in `regX` (allocating `≤ 4` words at `regHp`). -/
@[expose] def assocSumInrArm : List (RAMInstr numRegs) :=
  [.store regHp rONE, .bin .add rD regHp rONE, .store rD regX, .copy regX regHp,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlInrArm : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load rN rD, .store regHp rZ, .bin .add rD regHp rONE, .store rD rN,
   .bin .add rT rD rONE, .store rT rONE, .bin .add rD rT rONE, .store rD regHp, .copy regX rT,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlArm (o' : Nat) : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load regX rD, .load rT regX] ++
    iteC (.eq rT rZ) (o' + 3) (fun _ => assocSumInlInrArm) (fun _ => [])

@[expose] def assocSumCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .load rT regX] ++
    iteC (.eq rT rZ) (o + 3) (fun _ => assocSumInrArm) assocSumInlArm

theorem assocSumCode_length (o : Nat) : (assocSumCode o).length = 26 := by
  simp [assocSumCode, assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC]

private theorem assocSum_det {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} (o hb : Nat) (A B C : Ty S) (v : ((A.sum B).sum C).denote)
    (hc : BlockAt p o (assocSumCode o)) :
    ∃ g, DetB (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      g
      (fun c c' =>
        Repr w enc hb (c'.data.regs regHp) c'.data.mem (.sum A (.sum B C)) (assocSumVal v)
          (c'.data.regs regX) ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + 4 ∧
        (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
        c'.queries = c.queries ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regSt = c.data.regs regSt)
      26 := by
  let pre3 : List (RAMInstr numRegs) := [.const rONE 1, .const rZ 0, .load rT regX]
  let load3 : List (RAMInstr numRegs) := [.bin .add rD regX rONE, .load regX rD, .load rT regX]
  have hpreLen : pre3.length = 3 := rfl
  have hloadLen : load3.length = 3 := rfl
  obtain ⟨hpre, hite⟩ := blockAt_app hc hpreLen
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have h1fit : Fits w 1 := fits_one hw
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v (c.data.regs regX) ∧
    0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4)
  have hP := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) pre3 o hpre)
    (rfl : pre3.length = 3)).mono' (Pre' := Pre0) (Q' := fun c c' => c' = execs pre3 c) (t' := 3)
    (fun _ _ => by simp [pre3, SafeAll, Safe, h1fit, h0fit]) (fun _ _ _ _ => rfl) le_rfl
  have hNQ := noQ_of_block hc (qfree_lit rfl : QFree (assocSumCode o))
  rw [assocSumCode_length] at hNQ
  rcases v with vab | vc
  · have hELen : assocSumInrArm.length = 5 := rfl; rw [hELen] at hT
    obtain ⟨hIpre, hIite⟩ := blockAt_app hT hloadLen
    obtain ⟨hIbr, hIj, hIE, hIT⟩ := iteC_parts hIite
    have hI1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) load3 _ hIpre)
      (rfl : load3.length = 3)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl vab) (d.data.regs regX) ∧
        Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs load3 d) (t' := 3)
      (fun d ⟨h1, _, hR, hF⟩ => by
        have hxH := hR.2.2.1; have hf1 : Fits w (d.data.regs regX + 1) := fits_mono (by omega) hF
        simp only [regX] at hf1; simp [load3, SafeAll, Safe, RAMBinOp.eval, regX, rONE, h1, hf1])
      (fun _ _ _ _ => rfl) le_rfl
    have mkOuter : ∀ {Q2 : RAMCfg numRegs → RAMCfg numRegs → Prop} {g2 t2},
        DetB (spec := spec) w M p (o + 3 + 5 + 2) (assocSumInlArm (o + 3 + 5 + 2)).length
          (fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
            Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl vab) (d.data.regs regX) ∧
            Fits w (d.data.regs regHp + 4)) g2 Q2 t2 → t2 + 6 ≤ 26 →
        DetB (spec := spec) w M p o 26 Pre0
          (fun c => g2 (goto (execs pre3 c) (o + 3 + 5 + 2)))
          (fun c c' => Q2 (goto (execs pre3 c) (o + 3 + 5 + 2)) c') 26 := by
      intro Q2 g2 t2 hInl' ht2
      have hOuter := det_ite_true (.eq rT rZ)
        (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
          Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl vab) (d.data.regs regX) ∧
          Fits w (d.data.regs regHp + 4)) hbr hj hInl'
        (fun d _ ⟨hT0, _, hZ0, _⟩ => by simp [condHolds, hT0, hZ0])
        (fun _ _ ⟨_, h1, hZ, hR, hF⟩ => ⟨h1, hZ, hR, hF⟩)
      exact (DetB.len_eq (len' := 26) (det_seq hP hOuter (fun c _ ⟨hR, _, _, hF⟩ rfl => by
          have htag0 : c.data.mem (c.data.regs regX) = 0 := hR.2.2.2.1; simp only [regX] at htag0
          exact ⟨by simp [pre3, exec, RAMData.set, regX, rONE, rZ, rT, htag0],
            by simp [pre3, exec, RAMData.set, rONE, rZ, rT], by simp [pre3, exec, RAMData.set, rONE, rZ, rT],
            by simpa [pre3, exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR,
            by simpa [pre3, exec, RAMData.set, regHp, rONE, rZ, rT] using hF⟩))
        (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC]; omega)).mono'
        (fun _ h => h) (fun _ _ _ ⟨rfl, hq⟩ => hq) (by omega)
    rcases vab with va | vb
    · have hIT0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hIT)
        (rfl : ([] : List (RAMInstr numRegs)).length = 0)).mono' (Pre' := fun _ => True)
        (Q' := fun c c' => c'.data = c.data) (t' := 0) (fun _ _ => trivial) (fun _ _ _ _ => rfl) le_rfl
      have hI2 := det_ite_true (.eq rT rZ) (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rZ = 0)
        hIbr hIj hIT0 (fun d _ ⟨hT0, hZ0⟩ => by simp [condHolds, hT0, hZ0]) (fun _ _ _ => trivial)
      have hInl := det_seq hI1 hI2 (fun d _ ⟨h1, hZ, hR, _⟩ rfl => by
        have htag : d.data.mem (d.data.mem (d.data.regs regX + 1)) = 0 := hR.2.2.2.2.2.2.2.1
        simp only [regX] at htag
        exact ⟨by simp [load3, exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, htag],
          by simp [load3, exec, RAMData.set, regX, rD, rZ, rT, hZ]⟩)
      have hFull := mkOuter (DetB.len_eq hInl (by simp [assocSumInlArm, assocSumInlInrArm, iteC]; omega)) (by omega)
      refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl).run,
        fun c ⟨hpc, hpre0⟩ c' hc' => ?_⟩⟩
      have hq := DetB.queries hFull hNQ hpc hpre0
      obtain ⟨⟨hpc', rfl, _, hdata⟩, ht⟩ := hFull.post c ⟨hpc, hpre0⟩ c' hc'
      have hsub := hpre0.1.2.2.2.2
      refine ⟨⟨hpc', ?_, by rw [hdata]; simp [pre3, load3, exec, regHp, rONE, rZ, rT, rD, regX],
        by rw [hdata]; simp [pre3, load3, exec, regHp, rONE, rZ, rT, rD, regX],
        fun _ _ => by rw [hdata]; rfl, hq, by rw [hdata]; rfl, by rw [hdata]; rfl⟩, ht⟩
      rw [hdata]; dsimp only [goto_data]
      have hdX : ∀ pc1, (execs load3 (goto (execs pre3 c) pc1)).data.regs regX =
          c.data.mem (c.data.regs regX + 1) := fun _ => by simp [pre3, load3, exec, RAMBinOp.eval, regX, rD, rONE, rZ, rT]
      rw [hdX]; exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩
    · have hIE0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        assocSumInlInrArm _ hIE) (rfl : _ = 11)).mono'
        (Pre' := fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
          0 < d.data.regs regX ∧ d.data.regs regX + 2 ≤ d.data.regs regHp ∧ Fits w (d.data.regs regHp + 4))
        (Q' := fun d d' => d' = execs assocSumInlInrArm d) (t' := 11)
        (fun d ⟨h1, _, _, hxH, hF⟩ => by
          have hfX1 : Fits w (d.data.regs regX + 1) := fits_mono (by omega) hF
          have hfH1 : Fits w (d.data.regs regHp + 1) := fits_mono (by omega) hF
          have hfH2 : Fits w (d.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
          have hfH3 : Fits w (d.data.regs regHp + 1 + 1 + 1) := fits_mono (by omega) hF
          have hfH4 : Fits w (d.data.regs regHp + 1 + 1 + 1 + 1) := fits_mono (by omega) hF
          simp only [regHp, regX] at hfX1 hfH1 hfH2 hfH3 hfH4
          simp [assocSumInlInrArm, SafeAll, Safe, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ,
            rONE, h1, hfX1, hfH1, hfH2, hfH3, hfH4]) (fun _ _ _ _ => rfl) le_rfl
      have hI2 := det_ite_false (.eq rT rZ)
        (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
          0 < d.data.regs regX ∧ d.data.regs regX + 2 ≤ d.data.regs regHp ∧ Fits w (d.data.regs regHp + 4))
        hIbr hIj hIE0 (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0])
        (fun _ _ ⟨_, h1, hZ, hpos, hxH, hF⟩ => ⟨h1, hZ, hpos, hxH, hF⟩)
      have hInl := det_seq hI1 hI2 (fun d _ ⟨h1, hZ, hR, hF⟩ rfl => by
        have hsub := hR.2.2.2.2
        have htag1 : d.data.mem (d.data.mem (d.data.regs regX + 1)) = 1 := hsub.2.2.2.1
        have hpos1 : 0 < d.data.mem (d.data.regs regX + 1) := hsub.1
        simp only [regX] at htag1 hpos1
        exact ⟨by simp [load3, exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, htag1],
          by simp [load3, exec, RAMData.set, regX, rD, rONE, rT, h1],
          by simp [load3, exec, RAMData.set, regX, rD, rZ, rT, hZ],
          by simp [load3, exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, hpos1],
          by simpa [load3, exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE, rT, h1] using hsub.2.2.1,
          by simpa [load3, exec, RAMData.set, regHp, regX, rD, rT] using hF⟩)
      have hFull := mkOuter (DetB.len_eq hInl (by simp [assocSumInlArm, assocSumInlInrArm, iteC]; omega)) (by omega)
      refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl).run,
        fun c ⟨hpc, hpre0⟩ c' hc' => ?_⟩⟩
      have hq := DetB.queries hFull hNQ hpc hpre0
      obtain ⟨⟨hpc', rfl, _⟩, ht⟩ := hFull.post c ⟨hpc, hpre0⟩ c' hc'
      obtain ⟨hR0, h0b, hhb, _⟩ := hpre0
      set hp := c.data.regs regHp; set y := c.data.mem (c.data.regs regX + 1)
      have hy : 0 < y ∧ hb ≤ y ∧ y + 2 ≤ hp ∧ c.data.mem y = 1 ∧
          Repr w enc hb hp c.data.mem B vb (c.data.mem (y + 1)) := hR0.2.2.2.2
      set m1 := Function.update c.data.mem hp 0
      set m2 := Function.update m1 (hp + 1) (c.data.mem (y + 1))
      set m3 := Function.update m2 (hp + 2) 1; set m4 := Function.update m3 (hp + 3) hp
      have hdat : ∀ pc1 pc2 pc3, (goto (execs assocSumInlInrArm (goto (execs load3 (goto (execs pre3 c) pc1)) pc2)) pc3).data.mem = m4 :=
        fun _ _ _ => by simp [pre3, load3, assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp, y, m1, m2, m3, m4, Nat.add_assoc]
      have hHp4 : ∀ pc1 pc2 pc3, (goto (execs assocSumInlInrArm (goto (execs load3 (goto (execs pre3 c) pc1)) pc2)) pc3).data.regs regHp = hp + 4 :=
        fun _ _ _ => by simp [pre3, load3, assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp, Nat.add_assoc]
      have hX2 : ∀ pc1 pc2 pc3, (goto (execs assocSumInlInrArm (goto (execs load3 (goto (execs pre3 c) pc1)) pc2)) pc3).data.regs regX = hp + 2 :=
        fun _ _ _ => by simp [pre3, load3, assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp, Nat.add_assoc]
      have hbelow : ∀ a, a < hp → m4 a = c.data.mem a := fun a ha => by
        simp only [m4, m3, m2, m1]; repeat rw [Function.update_of_ne (by omega)]
      have hRB := Repr_mono w enc m4 (hp' := hp + 4) (by omega) B vb _ (Repr_stable w enc (fun a _ ha => hbelow a ha) B vb _ hy.2.2.2.2)
      refine ⟨⟨hpc', ?_, by rw [hHp4]; omega, by rw [hHp4], fun a ha => by rw [hdat]; exact hbelow a ha, hq, rfl, rfl⟩, ht⟩
      rw [hdat, hHp4, hX2]
      refine ⟨by omega, by omega, by omega, by simp [m4, m3], ?_⟩
      rw [show m4 (hp + 2 + 1) = hp by simp [m4]]
      refine ⟨by omega, hhb, by omega, by
          simp only [m4, m3, m2, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self], ?_⟩
      rw [show m4 (hp + 1) = c.data.mem (y + 1) by simp only [m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]]
      exact hRB
  · have hE0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      assocSumInrArm _ hE) (rfl : _ = 5)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs assocSumInrArm d) (t' := 5)
      (fun d ⟨h1, hF⟩ => by
        have hf1 : Fits w (d.data.regs regHp + 1) := fits_mono (by omega) hF
        have hf2 : Fits w (d.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
        simp only [regHp] at hf1 hf2
        simp [assocSumInrArm, SafeAll, Safe, exec, RAMBinOp.eval, regHp, regX, rD, rONE, h1, hf1, hf2])
      (fun _ _ _ _ => rfl) le_rfl
    have hOuter := det_ite_false (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧ Fits w (d.data.regs regHp + 4))
      hbr hj hE0 (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0]) (fun _ _ ⟨_, h1, _, hF⟩ => ⟨h1, hF⟩)
    have hFull := DetB.len_eq (len' := 26) (det_seq hP hOuter (fun c _ ⟨hR, _, _, hF⟩ rfl => by
        have htag1 : c.data.mem (c.data.regs regX) = 1 := hR.2.2.2.1; simp only [regX] at htag1
        exact ⟨by simp [pre3, exec, RAMData.set, regX, rONE, rZ, rT, htag1],
          by simp [pre3, exec, RAMData.set, rONE, rZ, rT], by simp [pre3, exec, RAMData.set, rONE, rZ, rT],
          by simpa [pre3, exec, RAMData.set, regHp, rONE, rZ, rT] using hF⟩))
      (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC]; omega)
    refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (t' := 26) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)).run,
      fun c ⟨hpc, hpre0⟩ c' hc' => ?_⟩⟩
    have hq := DetB.queries hFull hNQ hpc hpre0
    obtain ⟨⟨hpc', rfl, _⟩, _⟩ := hFull.post c ⟨hpc, hpre0⟩ c' hc'
    obtain ⟨hR0, h0b, hhb, _⟩ := hpre0
    set hp := c.data.regs regHp; set x := c.data.regs regX
    set m1 := Function.update c.data.mem hp 1; set m2 := Function.update m1 (hp + 1) x
    have hdat : ∀ pc1 pc2, (goto (execs assocSumInrArm (goto (execs pre3 c) pc1)) pc2).data.mem = m2 := fun _ _ => by
      simp [pre3, assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp, x, m1, m2]
    have hHp2 : ∀ pc1 pc2, (goto (execs assocSumInrArm (goto (execs pre3 c) pc1)) pc2).data.regs regHp = hp + 2 := fun _ _ => by
      simp [pre3, assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp, Nat.add_assoc]
    have hX0 : ∀ pc1 pc2, (goto (execs assocSumInrArm (goto (execs pre3 c) pc1)) pc2).data.regs regX = hp := fun _ _ => by
      simp [pre3, assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp]
    have hbelow : ∀ a, a < hp → m2 a = c.data.mem a := fun a ha => by
      simp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hRC := Repr_mono w enc m2 (hp' := hp + 2) (by omega) (.sum B C) (.inr vc) x
      (Repr_stable w enc (fun a _ ha => hbelow a ha) (.sum B C) (.inr vc) x
        ⟨hR0.1, hR0.2.1, hR0.2.2.1, hR0.2.2.2.1, hR0.2.2.2.2⟩)
    refine ⟨⟨hpc', ?_, by rw [hHp2]; omega, by rw [hHp2]; omega, fun a ha => by rw [hdat]; exact hbelow a ha, hq, rfl, rfl⟩, by omega⟩
    rw [hdat, hHp2, hX0]
    exact ⟨by omega, hhb, by omega, by simp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_self],
      by simp only [m2]; rw [Function.update_self]; exact hRC⟩

/-- Generalized `desFOK_assocSum` preserving any `keep` subset of `{regFp, regSt}`. -/
theorem desFOK_assocSum_keep {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {keep : Fin numRegs → Prop}
    (hKeep : ∀ i, keep i → i = regFp ∨ i = regSt) {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX keep
      (.sum (.sum A B) C) tD In)
    (hc : BlockAt p (o + len) (assocSumCode (o + len)))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o (len + 26) hb regC regT regX keep
      (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  intro bs v' hv'; obtain ⟨v, hv, rfl⟩ := hIn bs v' hv'
  obtain ⟨_, hg1⟩ := hD bs v hv
  obtain ⟨g2, hg2⟩ := assocSum_det (spec := spec) hw (M := M) (enc := enc) (o + len) hb A B C v hc
  have hg2' : BlockSpec (spec := spec) w M p (o + len) 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      (DesFPost w enc hb regX keep 26 (.sum A (.sum B C)) (assocSumVal v))
      26 (fun c => pure (some (g2 c))) :=
    hg2.mono (fun _ h => h) (fun _ _ _ ⟨hpc, _, hR, h1, h2, hb0, hq, hfp, hst⟩ =>
      ⟨hpc, hR, h1, by omega, hb0, hq, fun i hi => by rcases hKeep i hi with rfl | rfl <;> assumption⟩) le_rfl
  have hg1' := block_mono hg1 (Pre' := DesFPre w hb regC regT (tD bs.length + 26) bs)
    (fun _ _ ⟨hT, hW, hpk, h0b, hhb, hF⟩ => ⟨hT, hW, hpk, h0b, hhb, fits_mono (by omega) hF⟩)
    (fun _ _ _ _ _ h => h) le_rfl
  refine ⟨_, block_mono (det_seq_block hg1' hg2'
      (fun _ _ ⟨_, _, _, h0b, hhb, hF⟩ _ ⟨hR, hle, hle', _, _, _⟩ =>
        ⟨hR, h0b, by omega, fits_mono (by omega) hF⟩))
    (fun _ _ ⟨hT, hW, hpk, h0b, hhb, hF⟩ => ⟨hT, hW, hpk, h0b, hhb, fits_mono (by dsimp only; omega) hF⟩)
    (fun _ _ _ _ _ ⟨⟨_, hle1, hle1', hb1, hq1, hK1⟩, rfl, ⟨hR2, hle2, hle2', hb2, hq2, hK2⟩⟩ =>
      ⟨hR2, by omega, by dsimp only; omega, fun a ha => by rw [hb2 a (by omega), hb1 a ha],
        hq2.trans hq1, fun i hi => (hK2 i hi).trans (hK1 i hi)⟩) le_rfl⟩

/-- Append `assocSumCode` to any `DesFOK` block on `(.sum (.sum A B) C)`. -/
theorem desFOK_assocSum {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p (o + len) (assocSumCode (o + len)))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o (len + 26) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' :=
  desFOK_assocSum_keep hw (fun _ h => h) hD hc hIn

@[expose, reducible] def sumL6 {S : Sig} (Q0 Q1 Q2 Q3 Q4 Q5 : Ty S) : Ty S :=
  .sum (.sum (.sum (.sum (.sum Q0 Q1) Q2) Q3) Q4) Q5

@[expose, reducible] def sumR6 {S : Sig} (Q0 Q1 Q2 Q3 Q4 Q5 : Ty S) : Ty S :=
  .sum Q0 (.sum Q1 (.sum Q2 (.sum Q3 (.sum Q4 Q5))))

@[expose] def assoc6Val {α0 α1 α2 α3 α4 α5 : Type} :
    (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5) → α0 ⊕ (α1 ⊕ (α2 ⊕ (α3 ⊕ (α4 ⊕ α5))))
  | .inl (.inl (.inl (.inl (.inl q0)))) => .inl q0
  | .inl (.inl (.inl (.inl (.inr q1)))) => .inr (.inl q1)
  | .inl (.inl (.inl (.inr q2))) => .inr (.inr (.inl q2))
  | .inl (.inl (.inr q3)) => .inr (.inr (.inr (.inl q3)))
  | .inl (.inr q4) => .inr (.inr (.inr (.inr (.inl q4))))
  | .inr q5 => .inr (.inr (.inr (.inr (.inr q5))))

private theorem assoc6Val_eq {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

/-- Four consecutive root applications of `assocSumCode` (`104` instructions). -/
@[expose] def assoc6Code (o : Nat) : List (RAMInstr numRegs) :=
  assocSumCode o ++ (assocSumCode (o + 26) ++ (assocSumCode (o + 52) ++ assocSumCode (o + 78)))

theorem assoc6Code_length (o : Nat) : (assoc6Code o).length = 104 := by
  simp [assoc6Code, assocSumCode_length]

/-- Phase deserializer block for 6-way right-associated FS queries. -/
@[expose] def phaseDesAssoc6Code {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++
    (sLayPtDesCode w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL (o + 4) ++
      assoc6Code (o + 4 + sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL)))

@[expose] def phaseDesAssoc6Len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) : Nat :=
  4 + sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL + 104

theorem phaseDesAssoc6Code_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) :
    (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 hL o).length =
      phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 hL := by
  simp [phaseDesAssoc6Code, phaseDesAssoc6Len, desPrologue, sLayPtDesCode_length, assoc6Code_length]; omega

private theorem desFOK_assocSum' {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len o' len' hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o len' hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'; exact desFOK_assocSum hw hD hc hIn

/-- Closed `Phase.DesOK` for `phaseDesAssoc6Code`. -/
theorem phaseDesAssoc6Code_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      1 + ndesTD (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) w bs.length + 104 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb (3 + T)
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In := by
  set lD := sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)
  have hproLen : desPrologue.length = 3 := rfl
  have h0Len : ([RAMInstr.const regQ 0]).length = 1 := rfl
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc hproLen
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 h0Len
  rw [show o + 3 + 1 = o + 4 by omega] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw _ (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  have hF0 := desFOK_of_desFOKN_zero (spec := spec) hw h0
    (sLayPt_desFOKN_fpSt (spec := spec) hw hPt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) ha M p (o + 4) hb hdes)
  change DesFOK _ _ _ _ _ (1 + lD) _ _ _ _ _ _ _ _ at hF0
  let In0 := fun bs v =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) v ∧
    ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOK_assocSum' (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1 (fun _ _ h => h)
  have hF2 := desFOK_assocSum' (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2 (fun _ _ h => h)
  have hF3 := desFOK_assocSum' (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3 (fun _ _ h => h)
  have hF4 := desFOK_assocSum' (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by omega) (by omega) hF3 ha4 (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      exact ⟨_, ⟨_, ⟨_, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, by rw [assoc6Val_eq, hEq]⟩)
  have hOut := DesFOK.toDesOK (spec := spec) hpro hF4 (Or.inr rfl)
    (fun bs vR hvR => by obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR; omega)
  rwa [show 3 + (1 + lD + 104) = phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) by
    dsimp [phaseDesAssoc6Len, lD]; omega] at hOut

end PhaseDes

/-! ## 4. Tail-position native serializer (`TSerI`, `tserList`, `tserUntaggedSum`, `nwTSerCode`) -/

section TailSer

/-- Tail-position stream writer postcondition (`rR` may also change on exit). -/
@[expose] def TWrPost (w : Nat) (lenR : Fin numRegs) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
      c'.data.regs i = c.data.regs i

private theorem tWrPost_of_wrPost {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (h : WrPost w lenR acc new c c') : TWrPost w lenR acc new c c' :=
  ⟨h.1, h.2.1, fun i h1 h2 h3 h4 h5 h6 _ h8 => h.2.2 i h1 h2 h3 h4 h5 h6 h8⟩

private theorem tWrPost_data {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c d c' d' : RAMCfg numRegs} (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : TWrPost w lenR acc new d d') : TWrPost w lenR acc new c c' := by
  simp only [TWrPost, hc, hc']; exact h

private theorem tWrPost_after_nav {w : Nat} {lenR : Fin numRegs} {π acc new : List Bool}
    {c c' : RAMCfg numRegs} (h1 : c.data.regs rONE = 1)
    (hp : TWrPost w lenR acc new (execs (navCode π) c) c') : TWrPost w lenR acc new c c' := by
  have hd := navCode_data π c h1; obtain ⟨hl, hm, hr⟩ := hp
  refine ⟨hl, by simpa [hd] using hm, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
  rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [hd, i1]

private theorem tWrPost_reg {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (h : TWrPost w lenR acc new c c') (i : Fin numRegs)
    (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide) (h3 : i ≠ rI := by decide)
    (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide) (h6 : i ≠ rSB := by decide)
    (h7 : i ≠ rR := by decide) (h8 : i ≠ lenR) :
    c'.data.regs i = c.data.regs i := h.2.2 i h1 h2 h3 h4 h5 h6 h7 h8

private theorem wrPost_reg {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (h : WrPost w lenR acc new c c') (i : Fin numRegs)
    (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide) (h3 : i ≠ rI := by decide)
    (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide) (h6 : i ≠ rSB := by decide)
    (h7 : i ≠ lenR := by decide) :
    c'.data.regs i = c.data.regs i := h.2.2 i h1 h2 h3 h4 h5 h6 h7

private theorem tWrPost_trans {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w)
    (hp₁ : TWrPost w lenR acc bs₁ c c₁) (hp₂ : TWrPost w lenR (acc ++ bs₁) bs₂ c₁ c₂) :
    TWrPost w lenR acc (bs₁ ++ bs₂) c c₂ := by
  have hrC := tWrPost_reg hp₁ rC (h8 := (lenR_ne h13 (by decide)).symm)
  refine ⟨by rw [hp₂.1, List.append_assoc], ?_, fun i h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [hp₂.2.2 i h1 h2 h3 h4 h5 h6 h7 h8, hp₁.2.2 i h1 h2 h3 h4 h5 h6 h7 h8]⟩
  rw [hp₂.2.1, hrC, hp₁.2.1, List.append_assoc]
  exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp))

/-- Tail-position native bit-stream serializer (`rR` allowed to change on exit). -/
structure TSerI {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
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
      (NSerPre w enc lenR hb H R t v π acc (bits v).length) g
      (TWrPost w lenR acc (bits v)) (time v)

/-- Every `NSerI` is a `TSerI`. -/
@[expose] def ofNSerI {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : NSerI w enc lenR t π) :
    TSerI w enc lenR t π where
  code := A.code; len := A.len; code_length := A.code_length; qfree := A.qfree
  bits := A.bits; time := A.time; bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq => tWrPost_of_wrPost hq) le_rfl⟩

private theorem det_after_navTSer {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre w enc lenR hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
      g (TWrPost w lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre w enc lenR hb H R t v π acc m) (fun c => g (execs (navCode π) c))
      (TWrPost w lenR acc new) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ hq => hq) le_rfl
  exact (det_seq hA hrest (fun _ _ hc _ => nserPre_after_nav h13 hc)).mono'
    (fun _ h => h) (fun _ _ hc hq => tWrPost_after_nav hc.wrPre.one hq.2) le_rfl

/-- Prepend a static bit prefix `pre` before `A : TSerI`. -/
@[expose] def tserPrefixed {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : TSerI w enc lenR t π) : TSerI w enc lenR t π where
  code o := wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length)
  len := 12 * pre.length + A.len
  code_length o := by simp [wrConstSeq_length, A.code_length]
  qfree o := (qfree_wrConstSeq lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v
  time v := 16 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; simp [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
    obtain ⟨_, h1⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
    obtain ⟨_, h2⟩ := A.ok (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
    have h12 := det_seq
      (h1.mono' (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
        (fun _ hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => hq) le_rfl) h2
      (fun _ _ hc' hq1 => nserPre_after_post h13
        (show WrPre w lenR acc (pre.length + (A.bits v).length) _ by
          simpa [List.length_append] using hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => tWrPost_trans h13 hc'.wrPre.wpos (tWrPost_of_wrPost hq1) hq2) le_rfl⟩

/-- Product where `A : NSerI` (preserving `rR`) precedes `B : TSerI` (at tail position). -/
@[expose] def tserProd {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true])) :
    TSerI w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by have := A.bits_le_time v.1; have := B.bits_le_time v.2; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨_, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    obtain ⟨_, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq
      (h1.mono' (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
        (fun _ hc' => by
          obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
          exact ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
            navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
        (fun _ _ _ hq => hq) le_rfl) h2
      (fun _ _ hc' hq1 => by
        obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
        exact nserPre_after_post h13
          (show WrPre w lenR acc ((A.bits v.1).length + (B.bits v.2).length) _ by
            simpa [List.length_append] using hc'.wrPre) hc'.root hc'.hpLeC
          (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
          (by rw [navFrom_append]; simpa using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => tWrPost_trans h13 hc'.wrPre.wpos (tWrPost_of_wrPost hq1) hq2) le_rfl⟩

/-- `Option t` for `A : TSerI`. -/
@[expose] def tserOpt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false])) : TSerI w enc lenR (.opt t) π where
  code o := navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
    (fun o' => wrConst lenR true o' ++ A.code (o' + 12)) (fun o' => wrConst lenR false o')
  len := (navCode π).length + ((12 + A.len) + 2 + 12)
  code_length _ := by simp [iteC, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (A.qfree _)) (fun _ => qfree_wrConst lenR false _))
  bits | none => [false] | some a => true :: A.bits a
  time | none => (navCode π).length + 18 | some a => (navCode π).length + 18 + A.time a
  bits_le_time | none => by simp | some a => by have := A.bits_le_time a; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
      simp [wrConst_length, A.code_length]
    cases v with
    | none =>
        obtain ⟨_, h0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
        have hI := det_ite_true (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj (DetB.len_eq h0 (wrConst_length _ _ _))
          (fun c _ ⟨hc', hX⟩ => by have hr : navFrom c.data.mem R π = 0 := hc'.repr; simp [condHolds, hX, hr, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        exact ⟨_, det_after_navTSer h13 hnav (DetB.len_eq
          (hI.mono' (Q' := TWrPost w lenR acc [false]) (t' := 18) (fun _ h => h)
            (fun c _ _ hq => tWrPost_of_wrPost (wrPost_data (goto_data c _).symm rfl hq)) (by decide))
          (by simp [wrConst_length, A.code_length]))⟩
    | some a =>
        obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
        obtain ⟨_, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _ h13 hE1
        obtain ⟨_, h2⟩ := A.ok (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
        have h12 := det_seq ((DetB.len_eq h1 (wrConst_length _ _ _)).mono'
            (Pre' := NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
            (fun _ hc' => wrPre_mono hc'.wrPre (by omega)) (fun _ _ _ hq => hq) le_rfl) h2
          (fun c _ hc' hq1 => by
            obtain ⟨_, _, hxH, hr⟩ := hc'.repr
            exact nserPre_after_post h13
              (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.wrPre)
              hc'.root hc'.hpLeC (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
              (by rw [navFrom_append]; simpa using hr) hq1)
        have hI := det_ite_false (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj (DetB.len_eq (h12.mono' (fun _ h => h)
            (fun _ _ hc' ⟨hq1, hq2⟩ => tWrPost_trans h13 hc'.wrPre.wpos (tWrPost_of_wrPost hq1) hq2) le_rfl) hELen.symm)
          (fun c _ ⟨hc', hX⟩ => by have : 0 < navFrom c.data.mem R π := hc'.repr.1; simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        exact ⟨_, (det_after_navTSer h13 hnav (DetB.len_eq
          (hI.mono' (Q' := TWrPost w lenR acc (true :: A.bits a)) (t' := 18 + A.time a) (fun _ h => h)
            (fun c _ _ hq => tWrPost_data (goto_data c _).symm (goto_data _ _) hq) (by omega))
          (by simp [wrConst_length, A.code_length]))).mono'
          (t' := (navCode π).length + 18 + A.time a) (fun _ h => h.mono (by simp; omega))
          (fun _ _ _ hq => hq) (by omega)⟩

/-- **Untagged `.sum t u` (`TSerI`)**: branches on `mem[navFrom mem R π]` without emitting a tag bit. -/
@[expose] def tserUntaggedSum {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true])) :
    TSerI w enc lenR (.sum t u) π where
  code o := navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code)
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp [iteC, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _ B.qfree A.qfree))
  bits | .inl a => A.bits a | .inr b => B.bits b
  time | .inl a => (navCode π).length + 4 + A.time a | .inr b => (navCode π).length + 4 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp only; omega
    | .inr b => by have := B.bits_le_time b; simp only; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code) from hrest) rfl
    rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    rw [B.code_length, A.code_length] at hj; rw [B.code_length] at hbr hT
    set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (t' := 1) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    have mkBranch : ∀ {bitsV : List Bool} {tV : Nat} {gI : RAMCfg numRegs → RAMCfg numRegs},
        DetB (spec := spec) w M p (o + (navCode π).length + 1) (B.len + 2 + A.len)
          (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          gI (TWrPost w lenR acc bitsV) (tV + 3) →
        ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
          (NSerPre w enc lenR hb H R (.sum t u) v π acc mBits) g
          (TWrPost w lenR acc bitsV) ((navCode π).length + 4 + tV) := by
      intro bitsV tV gI hI
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      have hLI := (det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ =>
        ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
          by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
          by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
          by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
          by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩)).mono'
        (Q' := TWrPost w lenR acc bitsV) (t' := 4 + tV) (fun _ h => h)
        (fun _ _ _ ⟨_, hl, hm, hr⟩ => ⟨hl, by simpa [exec] using hm, fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
          rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [exec, i2]⟩) (by omega)
      exact ⟨_, (det_after_navTSer h13 hnav hLI).mono' (t' := (navCode π).length + 4 + tV)
        (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩
    cases v with
    | inl a =>
        obtain ⟨_, hA0⟩ := A.ok (spec := spec) M p _ hb H R a acc hT
        exact mkBranch ((det_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj hA0
          (fun _ _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            exact ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)).mono'
          (fun _ h => h) (fun _ _ _ hq => tWrPost_data (goto_data _ _).symm rfl hq) (by omega))
    | inr b =>
        obtain ⟨_, hB0⟩ := B.ok (spec := spec) M p _ hb H R b acc hE
        exact mkBranch ((det_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj hB0
          (fun _ _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            exact ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)).mono'
          (fun _ h => h) (fun _ _ _ hq => tWrPost_data (goto_data _ _).symm (goto_data _ _) hq) (by omega))

@[expose] def encodeListBits {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (f a ++ encodeListBits f l)

@[expose] def listTimeSum {α : Type} (ft : α → Nat) : List α → Nat
  | [] => 16
  | a :: l => (16 + ft a + 3 + 2) + listTimeSum ft l

private theorem encodeListBits_le_time {α : Type} {f : α → List Bool} {ft : α → Nat}
    (h : ∀ a, (f a).length ≤ ft a) : ∀ l : List α, (encodeListBits f l).length ≤ listTimeSum ft l
  | [] => by simp [encodeListBits, listTimeSum]
  | a :: l => by
      have := h a; have := encodeListBits_le_time h l
      simp only [encodeListBits, listTimeSum, List.length_cons, List.length_append]; omega

@[expose] def tserListPre : List (RAMInstr numRegs) :=
  [.load rI rX, .bin .add rD rX rONE, .load rR rD]

@[expose] def tserListStep {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false]) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst regQ true o' ++ (A.code (o' + 12) ++ [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE])

private theorem cellPtr_succ (m0 : Nat → Nat) : ∀ n q0, cellPtr m0 q0 (n + 1) = m0 (cellPtr m0 q0 n + 1)
  | 0, _ => rfl
  | n + 1, q0 => cellPtr_succ m0 n (m0 (q0 + 1))

private theorem len_le_encodeListBits {α : Type} (f : α → List Bool) :
    ∀ l : List α, l.length ≤ (encodeListBits f l).length
  | [] => by simp [encodeListBits]
  | _ :: l => by have := len_le_encodeListBits f l; simp [encodeListBits]; omega

private theorem wrPre_execs_regs {w m : Nat} {acc : List Bool} {c c' : RAMCfg numRegs}
    (h : WrPre w regQ acc m c) (hm : c'.data.mem = c.data.mem)
    (h1 : c'.data.regs rONE = c.data.regs rONE) (hz : c'.data.regs rZ = c.data.regs rZ)
    (hwr : c'.data.regs rWR = c.data.regs rWR) (hC : c'.data.regs rC = c.data.regs rC)
    (hQ : c'.data.regs regQ = c.data.regs regQ) : WrPre w regQ acc m c' :=
  ⟨h.wpos, h1.trans h.one, hz.trans h.zero, hwr.trans h.wr,
    by rw [hm, hC]; exact h.words, hQ.trans h.len, by rw [hC]; exact h.fit⟩

/-- **Tail-position `.list t` serializer (`TSerI`)** using `rI` countdown and `rR` cons-cell pointer. -/
@[expose] def tserList {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool) :
    TSerI w enc regQ (.list t) π where
  code o := navCode π ++ (tserListPre ++
    (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A) ++
      wrConst regQ false (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))))
  len := (navCode π).length + (3 + ((12 + A.len + 3) + 2 + 12))
  code_length _ := by simp [tserListPre, tserListStep, loopC_length, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append ((qfree_lit rfl).append
    ((QFree.cons rfl (((qfree_wrConst regQ true _).append
      ((A.qfree _).append (qfree_lit rfl))).append (qfree_lit rfl))).append (qfree_wrConst regQ false _)))
  bits l := encodeListBits A.bits l
  time l := (navCode π).length + 4 + listTimeSum A.time l
  bits_le_time l := by have := encodeListBits_le_time A.bits_le_time l; omega
  ok {ι spec _ _} M p o hb H R l acc hc := by
    obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
    have hpreLen : tserListPre.length = 3 := rfl
    obtain ⟨hpre, hrest1⟩ := blockAt_app hrest0 hpreLen
    have hloopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)).length =
        (12 + A.len + 3) + 2 := by simp [tserListStep, loopC_length, wrConst_length, A.code_length]; omega
    obtain ⟨hloop, hfin⟩ := blockAt_app hrest1 hloopLen
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
    have hbodyLen : (tserListStep A (o + (navCode π).length + 3 + 1)).length = 12 + A.len + 3 := by
      simp [tserListStep, wrConst_length, A.code_length]; omega
    rw [hbodyLen] at hbr hj
    set oL := o + (navCode π).length + 3
    obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
    obtain ⟨hb2, hb3⟩ := blockAt_app hbr1 (A.code_length (oL + 1 + 12))
    have hP := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      tserListPre (o + (navCode π).length) hpre) (rfl : _ = 3)).mono'
      (Pre' := fun c => NSerPre w enc regQ hb H R (.list t) l π acc (encodeListBits A.bits l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun c c' => c' = execs tserListPre c) (t' := 3)
      (fun c ⟨hc', hX⟩ => by
        have hxH := hc'.repr.2.2.1; have hf1 : Fits w (c.data.regs rX + 1) := fits_mono (by rw [hX]; omega) hc'.fitsH
        simp [tserListPre, SafeAll, Safe, exec, RAMBinOp.eval, hc'.wrPre.one, hf1])
      (fun _ _ _ _ => rfl) le_rfl
    let step3 : List (RAMInstr numRegs) := [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE]
    have hRest : ∃ gRest, DetB (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
        (fun d => ∃ p0 : Nat, WrPre w regQ acc (encodeListBits A.bits l).length d ∧
          H ≤ d.data.regs rC ∧ d.data.regs rI = l.length ∧ d.data.regs rR = cellPtr d.data.mem p0 0 ∧
          (∀ k (hk : k < l.length), hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
            Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k))))
        gRest (TWrPost w regQ acc (encodeListBits A.bits l)) (1 + listTimeSum A.time l) := by
      refine det_param _ (fun d => (d.data.mem, d.data.regs))
        (fun mr d => (∃ p0 : Nat, WrPre w regQ acc (encodeListBits A.bits l).length d ∧
          H ≤ d.data.regs rC ∧ d.data.regs rI = l.length ∧ d.data.regs rR = cellPtr d.data.mem p0 0 ∧
          (∀ k (hk : k < l.length), hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
            Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k)))) ∧
          (d.data.mem, d.data.regs) = mr) _ (fun _ h => ⟨h, rfl⟩) ?_
      rintro ⟨m0, r0⟩
      let preBits : Nat → List Bool := fun k => (l.take (l.length - k)).flatMap (fun x => true :: A.bits x)
      let remBits : Nat → List Bool := fun k => encodeListBits A.bits (l.drop (l.length - k))
      have hSplitBits : ∀ k, k ≤ l.length → preBits k ++ remBits k = encodeListBits A.bits l := by
        intro k _; dsimp only [preBits, remBits]
        conv_rhs => rw [← List.take_append_drop (l.length - k) l]
        induction (l.take (l.length - k)) with
        | nil => rfl
        | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]; rw [ih]
      let Inv : Nat → RAMCfg numRegs → Prop := fun k c => ∃ p0 : Nat,
        k ≤ l.length ∧ WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧ H ≤ r0 rC ∧
        c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) ∧
        c.data.regs rI = k ∧ c.data.regs rR = cellPtr m0 p0 (l.length - k) ∧
        (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ → c.data.regs i = r0 i) ∧
        (∀ j (hj : j < l.length), hb ≤ cellPtr m0 p0 j ∧ cellPtr m0 p0 j + 2 ≤ H ∧
          Repr w enc hb H m0 t (l.get ⟨j, hj⟩) (m0 (cellPtr m0 p0 j)))
      let tBk : Nat → Nat := fun k =>
        if hk : k + 1 ≤ l.length then 16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3 else 19
      have hBodyAll : ∀ k, ∃ gBk,
          DetB (spec := spec) w M p (oL + 1) (12 + A.len + 3) (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) := by
        intro k; by_cases hkLe : k + 1 ≤ l.length
        · have hk : l.length - (k + 1) < l.length := by omega
          let idx := l.length - (k + 1); let elem := l.get ⟨idx, hk⟩; let accK := acc ++ preBits (k + 1)
          obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true accK (oL + 1) regQ_ge13 hb1
          have h1k := det_keep_reg (reg := rI) hb1 (wrConst_regQ_noWrite_rI true _) (DetB.len_eq h1 (wrConst_length _ _ _).symm)
          rw [wrConst_length] at h1k
          obtain ⟨g2, h2⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
            (o := oL + 1 + 12) (len := A.len) (t := A.time elem)
            (fun c1 => NSerPre w enc regQ hb H (c1.data.regs rR) t elem [false] (accK ++ [true]) (A.bits elem).length c1)
            (fun c1 => c1.data.regs rR)
            (fun Rcur c1 => NSerPre w enc regQ hb H Rcur t elem [false] (accK ++ [true]) (A.bits elem).length c1 ∧ c1.data.regs rR = Rcur)
            (fun c1 c2 => WrPost w regQ (accK ++ [true]) (A.bits elem) c1 c2 ∧ c2.data.regs rI = c1.data.regs rI)
            (fun _ h => ⟨h, rfl⟩)
            (fun Rcur => by
              obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p (oL + 1 + 12) hb H Rcur elem (accK ++ [true]) hb2
              have hAk := det_keep_reg (reg := rI) hb2 (hA_noRI _) (DetB.len_eq hA0 (A.code_length _).symm)
              rw [A.code_length] at hAk; exact ⟨gA, hAk.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
          have h3 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
            step3 ((oL + 1) + (12 + A.len)) (by rw [← Nat.add_assoc (oL + 1) 12 A.len]; exact hb3)) (rfl : _ = 3)).mono'
            (Pre' := fun c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rR + 2 ≤ H ∧ Fits w H ∧ 1 ≤ c2.data.regs rI ∧ Fits w (c2.data.regs rI))
            (Q' := fun c2 c3 => c3 = execs step3 c2) (t' := 3)
            (fun c2 ⟨h1o, hRH, hfH, hI1, hfI⟩ => by
              have hfR1 : Fits w (c2.data.regs rR + 1) := fits_mono (by omega) hfH
              have hfSub : Fits w (c2.data.regs rI - 1) := fits_mono (by omega) hfI
              simp [step3, SafeAll, Safe, exec, RAMBinOp.eval, h1o, hfR1, hfSub]) (fun _ _ _ _ => rfl) le_rfl
          have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
            rw [show l.length - k = idx + 1 by omega, ← List.cons_getElem_drop_succ (h := hk)]; rfl
          have hremLen : (remBits (k + 1)).length = 1 + (A.bits elem).length + (remBits k).length := by
            dsimp only [remBits]; rw [hremDrop, encodeListBits, List.length_cons, List.length_append]; omega
          have hpreStep : preBits k = preBits (k + 1) ++ (true :: A.bits elem) := by
            dsimp only [preBits]; rw [show l.length - k = idx + 1 by omega, List.take_add_one,
              List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append, List.flatMap_singleton]; rfl
          have h12 := det_seq
            (h1k.mono' (Pre' := Inv (k + 1))
              (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1 ∧ c1.data.regs rI = c.data.regs rI)
              (fun _ ⟨_, _, hW, _⟩ => wrPre_mono hW (by omega)) (fun _ _ hcI hq => ⟨hcI, hq⟩) le_rfl) h2
            (fun c _ _ ⟨⟨p0, _, hW, hHC, hm0, _, hRk, hfr, hcells⟩, hq1, _⟩ => by
              have hW1 := wrPre_after_post regQ_ge13 (show WrPre w regQ accK ([true].length + ((A.bits elem).length + (remBits k).length)) c by
                simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
              have hrC0 : c.data.regs rC = r0 rC := hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hrC1 : (g1 c).data.regs rC = r0 rC := (wrPost_reg hq1 rC).trans hrC0
              have hrR1 : (g1 c).data.regs rR = cellPtr m0 p0 idx := (wrPost_reg hq1 rR).trans hRk
              have hm1 : (g1 c).data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
                rw [hq1.2.1, hm0, hrC0]; exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
              have hag1 : AgreeOn hb H m0 (g1 c).data.mem := fun a _ ha => by rw [hm1, writeWords_below _ _ _ (by omega)]
              obtain ⟨_, hcpH, hRelem⟩ := hcells idx hk
              have hm1_cp : (g1 c).data.mem (cellPtr m0 p0 idx) = m0 (cellPtr m0 p0 idx) := by rw [hm1, writeWords_below _ _ _ (by omega)]
              exact ⟨wrPre_mono hW1 (by omega), rfl, by rw [hrC1]; exact hHC, by simp [NavIn, hrR1]; omega,
                by simp only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hrR1, hm1_cp]; exact Repr_stable w enc hag1 t elem _ hRelem⟩)
          have h123 := det_seq h12 h3 (fun c _ _ ⟨⟨⟨p0, _, hW, hHC, _, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩ => by
            have hr1_2 : (g2 (g1 c)).data.regs rONE = 1 := (wrPost_reg hq2 rONE).trans ((wrPost_reg hq1 rONE).trans hW.one)
            have hrR_2 : (g2 (g1 c)).data.regs rR = cellPtr m0 p0 idx := (wrPost_reg hq2 rR).trans ((wrPost_reg hq1 rR).trans hRk)
            have hrC0 : c.data.regs rC = r0 rC := hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hrI_2 : (g2 (g1 c)).data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
            have hll := len_le_encodeListBits A.bits l
            have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length = (acc ++ encodeListBits A.bits l).length := by
              rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe]
            have hfitAll : Fits w (c.data.regs rC + (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length) := hW.fit
            exact ⟨hr1_2, by rw [hrR_2]; exact (hcells idx hk).2.1, fits_mono (by omega) hW.fit,
              by rw [hrI_2]; omega, by rw [hrI_2]; exact fits_mono (by simp only [List.length_append] at heqL hfitAll ⊢; omega) hfitAll⟩)
          refine ⟨_, (DetB.len_eq (len' := 12 + A.len + 3) h123 (by omega)).mono' (fun _ h => h)
            (fun c _ _ ⟨⟨⟨⟨p0, _, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩, _⟩ => ?_)
            (by dsimp only [tBk, elem, idx]; split_ifs; omega)⟩
          have hq12 := wrPost_trans regQ_ge13 hW.wpos hq1 hq2
          have hW2 : WrPre w regQ (acc ++ preBits k) (remBits k).length (g2 (g1 c)) := by
            simpa only [accK, hpreStep, List.append_assoc, List.cons_append, List.nil_append] using
              wrPre_after_post regQ_ge13 (show WrPre w regQ accK (([true] ++ A.bits elem).length + (remBits k).length) c from
                wrPre_mono hW (by simp [hremLen])) hq12
          have hr1_2 : (g2 (g1 c)).data.regs rONE = 1 := (wrPost_reg hq12 rONE).trans hW.one
          have hrR_2 : (g2 (g1 c)).data.regs rR = cellPtr m0 p0 idx := (wrPost_reg hq12 rR).trans hRk
          have hrI_2 : (g2 (g1 c)).data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
          have hrC0 : c.data.regs rC = r0 rC := hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hm2 : (g2 (g1 c)).data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) := by
            rw [hq12.2.1, hm0, hrC0, hpreStep]
            simp only [accK, List.append_assoc, List.cons_append, List.nil_append]
            exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp))
          have hm2_next : (g2 (g1 c)).data.mem (cellPtr m0 p0 idx + 1) = m0 (cellPtr m0 p0 idx + 1) := by
            have := (hcells idx hk).2.1; rw [hm2, writeWords_below _ _ _ (by omega)]
          have hcpStep : cellPtr m0 p0 (l.length - k) = m0 (cellPtr m0 p0 idx + 1) := by
            rw [show l.length - k = idx + 1 by omega]; exact cellPtr_succ m0 idx p0
          refine ⟨p0, by omega, wrPre_execs_regs hW2 rfl (by simp [step3, exec, rD, rR, rI, rONE])
              (by simp [step3, exec, rD, rR, rI, rZ]) (by simp [step3, exec, rD, rR, rI, rWR])
              (by simp [step3, exec, rD, rR, rI, rC]) (by simp [step3, exec, rD, rR, rI, regQ]),
            hHC, by simpa [step3, exec] using hm2,
            by simp [step3, exec, RAMBinOp.eval, hrI_2, hr1_2],
            by simp [step3, exec, RAMBinOp.eval, hrR_2, hr1_2, hm2_next, hcpStep],
            fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
              rw [show (execs step3 (g2 (g1 c))).data.regs i = (g2 (g1 c)).data.regs i by simp [step3, exec, i3, i4, i7],
                hq12.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8], hcells⟩
        · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) (12 + A.len + 3) (tBk k) id (fun _ _ => False)).mono'
            (fun _ ⟨_, hkLe', _⟩ => absurd hkLe' hkLe) (fun _ _ _ h => h.elim) le_rfl⟩
      choose gBk hgBk using hBodyAll
      have hLoop := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := oL) (lb := 12 + A.len + 3)
        (.eq rI rZ) Inv (gB := gBk) (tB := tBk) hbr hj
        (fun _ _ pc' ⟨p0, hk, hW, hHC, hm, hI, hR, hfr, hc0⟩ => ⟨p0, hk, wrPre_goto pc' hW, hHC, hm, hI, hR, hfr, hc0⟩)
        (fun _ _ ⟨_, _, hW, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
        (fun _ _ _ ⟨_, _, hW, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero]) hgBk l.length
      obtain ⟨_, hF⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false (acc ++ preBits 0)
        (oL + ((12 + A.len + 3) + 2)) regQ_ge13 hfin
      have hLF := det_seq hLoop hF (fun _ _ _ ⟨_, _, hW, _⟩ => by
        simpa [remBits, Nat.sub_zero, List.drop_length, encodeListBits] using hW)
      rw [wrConst_length] at hLF
      have hTimeBound : loopTSum tBk l.length + 16 ≤ 1 + listTimeSum A.time l := by
        have hAux : ∀ k, k ≤ l.length → loopTSum tBk k + 16 ≤ 1 + listTimeSum A.time (l.drop (l.length - k)) := by
          intro k hk; induction k with
          | zero => simp [loopTSum, List.drop_length, listTimeSum]
          | succ k ih =>
              have hk' : l.length - (k + 1) < l.length := by omega
              rw [loopTSum, show l.drop (l.length - (k + 1)) = l.get ⟨l.length - (k + 1), hk'⟩ :: l.drop (l.length - k) by
                rw [show l.length - k = l.length - (k + 1) + 1 by omega, ← List.cons_getElem_drop_succ (h := hk')]; rfl,
                listTimeSum, show tBk k = 16 + A.time (l.get ⟨l.length - (k + 1), hk'⟩) + 3 by dsimp [tBk]; split_ifs; rfl]
              have := ih (by omega); omega
        simpa using hAux l.length le_rfl
      refine ⟨_, hLF.mono'
        (fun d ⟨⟨p0, hW, hHC, hIl, hRp, hcells⟩, hmr⟩ => by
          cases hmr
          exact ⟨p0, le_rfl, by simpa [preBits, remBits] using hW, hHC,
            by simpa [preBits] using (writeWords_self hW.words).symm, hIl, by rw [Nat.sub_self]; exact hRp,
            fun _ _ _ _ _ _ _ _ _ => rfl, hcells⟩)
        (fun d _ ⟨_, hmr⟩ ⟨⟨_, _, hW0, _, hmL, _, _, hfrL, _⟩, hqF⟩ _ => ?_) hTimeBound⟩
      cases hmr
      have heqBits : (acc ++ preBits 0) ++ [false] = acc ++ encodeListBits A.bits l := by
        simpa [remBits, Nat.sub_zero, List.drop_length, encodeListBits, List.append_assoc] using
          congrArg (acc ++ ·) (hSplitBits 0 (Nat.zero_le _))
      have hrCL : (loopGSum oL (oL + (12 + A.len + 3) + 2) gBk l.length d).data.regs rC = d.data.regs rC :=
        hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      refine ⟨by rw [hqF.1, heqBits], ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
        rw [hqF.2.2 i i1 i2 i3 i4 i5 i6 i8, hfrL i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      rw [hqF.2.1, hrCL, hmL, heqBits]
      exact writeWords_writeWords_le _ _ (packBits_length_mono hW0.wpos (by rw [← heqBits]; simp))
    obtain ⟨_, hRest0⟩ := hRest
    have hPR := det_seq hP hRest0 (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, hxH, hlenM, _, hcells⟩ := hc'.repr
      exact ⟨c.data.mem (navFrom c.data.mem R π + 1),
        wrPre_execs_regs hc'.wrPre (by simp [tserListPre, exec]) (by simp [tserListPre, exec, rI, rD, rR, rONE])
          (by simp [tserListPre, exec, rI, rD, rR, rZ]) (by simp [tserListPre, exec, rI, rD, rR, rWR])
          (by simp [tserListPre, exec, rI, rD, rR, rC]) (by simp [tserListPre, exec, rI, rD, rR, regQ]),
        by simpa [tserListPre, exec] using hc'.hpLeC, by simp [tserListPre, exec, hX, hlenM],
        by simp [tserListPre, exec, RAMBinOp.eval, hc'.wrPre.one, hX, cellPtr],
        by simpa [tserListPre, exec] using hcells⟩)
    have hPR' := DetB.len_eq (len' := 3 + ((12 + A.len + 3) + 2 + 12))
      (hPR.mono' (Q' := TWrPost w regQ acc (encodeListBits A.bits l)) (fun _ h => h)
        (fun _ _ _ ⟨_, hl, hm, hr⟩ => ⟨hl, by simpa [tserListPre, exec, rI, rD, rR, rC] using hm,
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [tserListPre, exec, i3, i4, i7]⟩)
        le_rfl) (by omega)
    exact ⟨_, (det_after_navTSer regQ_ge13 hnav hPR').mono'
      (t' := (navCode π).length + 4 + listTimeSum A.time l) (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Wrapped `SerFOK` block around a root `TSerI`. -/
@[expose] def nwTSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwSerPre w src lenR ++ (S0.code (o + 5) ++ nwSerPost lenR)

theorem nwTSerCode_length {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    (nwTSerCode S0 src o).length = 5 + S0.len + 5 := by
  simp [nwTSerCode, nwSerPre_length, nwSerPost_length, S0.code_length]; omega

theorem qfree_nwTSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    QFree (nwTSerCode S0 src o) :=
  (qfree_lit rfl).append ((S0.qfree (o + 5)).append (qfree_lit rfl))

/-- **`nwTSerCode S0` meets `Codec.SerFOK`**. -/
theorem nwTSer_serFOK {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : TSerI w enc lenR t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) (hc : BlockAt p o (nwTSerCode S0 src o)) :
    SerFOK (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) := by
  intro v
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP : DetB (spec := spec) w M p o 5 (SerFPre w enc hb src regC (5 + S0.time v + 5) t v)
      (execs (nwSerPre w src lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o hbP).mono'
      (fun c _ => nwSerPre_safe hw src lenR c) (fun _ _ _ _ => trivial) le_rfl
  obtain ⟨gMid, hMid⟩ := det_param (spec := spec) (w := w) (M := M) (p := p) (o := o + 5)
    (len := S0.len) (t := S0.time v)
    (fun d => NSerPre w enc lenR hb (d.data.regs regHp) (d.data.regs rR) t v [] [] (S0.bits v).length d)
    (fun d => (d.data.regs regHp, d.data.regs rR))
    (fun hr d => NSerPre w enc lenR hb hr.1 hr.2 t v [] [] (S0.bits v).length d ∧
      (d.data.regs regHp, d.data.regs rR) = hr)
    (TWrPost w lenR [] (S0.bits v)) (fun _ h => ⟨h, rfl⟩)
    (fun hr => let ⟨g, hg⟩ := S0.ok (spec := spec) M p (o + 5) hb hr.1 hr.2 v [] hbS
      ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
  have hbt := S0.bits_le_time v
  have h1 := det_seq hP hMid (fun c _ hpre _ => by
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rHp1 : (execs (nwSerPre w src lenR) c).data.regs regHp = c.data.regs regHp :=
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
      ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have hW0 : WordsAt (execs (nwSerPre w src lenR) c).data.mem ((execs (nwSerPre w src lenR) c).data.regs rC) (packBits w []) := by
      intro _ hk; have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
      simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)] at hk'
    exact ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1, List.length_nil]; exact fits_mono (by omega) hpre.2.2⟩,
      rfl, by rw [rHp1, rC1]; exact hpre.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre.1⟩)
  have hE : DetB (spec := spec) w M p (o + (5 + S0.len)) 5
      (fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (execs (nwSerPost lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _ hbE).mono'
      (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit) (fun _ _ _ _ => trivial) le_rfl
  have midRegs : ∀ c, TWrPost w lenR [] (S0.bits v) (execs (nwSerPre w src lenR) c) (gMid (execs (nwSerPre w src lenR) c)) →
      (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC ∧
      (gMid (execs (nwSerPre w src lenR) c)).data.regs rWR = w ∧
      (gMid (execs (nwSerPre w src lenR) c)).data.regs rC = c.data.regs regC := by
    intro c hq1
    obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rC1 := ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    exact ⟨rC1, (tWrPost_reg hq1 rWR (h8 := (lenR_ne h13 (by decide)).symm)).trans rWR1,
      (tWrPost_reg hq1 rC (h8 := (lenR_ne h13 (by decide)).symm)).trans rC1⟩
  have h2 := det_seq h1 hE (fun c _ hpre ⟨_, hq1⟩ => by
    obtain ⟨_, rWR2, rC2⟩ := midRegs c hq1
    exact ⟨rWR2, by rw [rC2, hq1.1, List.nil_append]; exact fits_mono (by omega) hpre.2.2⟩)
  have hNQ := noQ_of_block hc (qfree_nwTSerCode S0 src o); rw [nwTSerCode_length] at hNQ
  refine ⟨_, h2.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨hpc, hpre⟩ ⟨hpc', rfl, ⟨⟨-, hq1⟩, -⟩⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  obtain ⟨rC1, rWR2, rC2⟩ := midRegs c hq1
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 (gMid (execs (nwSerPre w src lenR) c)) rWR2
  have hpLen := packBits_length hw (S0.bits v); have hwfLe := wordsFor_le_self w (S0.bits v).length
  refine ⟨hpc', packBits w (S0.bits v), ⟨rfl, by rw [ro3 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hq1.1, List.nil_append]⟩,
    by dsimp only; rw [hpLen]; omega, by rw [m3, hq1.2.1, List.nil_append, m1, rC1],
    by change (execs (nwSerPost lenR) (gMid (execs (nwSerPre w src lenR) c))).data.regs rC = _
       rw [rC3, rC2, hq1.1, List.nil_append, hpLen],
    by rw [ro3 regHp (by decide) (by decide) (by decide), tWrPost_reg hq1 regHp (h8 := (lenR_ne h13 (by decide)).symm),
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm], hq,
    fun i ⟨hs, hR, hC, h1, hZ, hW, hL⟩ => by
      obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
      rw [ro3 i hi' ht hC, hq1.2.2 i hx ht hi' hd hn hsb hR hL, ro1 i hR h1 hZ hW hL]⟩

end TailSer

/-! ## 5. Concrete FS phase serializers, deserializers, and `CodecCode` constructors -/

section ConcreteFsCodecs

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

@[expose, reducible] def fsPubQL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  sumL6 (.prod fig8HdrT (.prod lpubT PlainT))
    (.prod fig8HdrT (.prod (.prod lpubT PlainT) (.prod lpubT PlainT)))
    .unit .unit (.prod fig8HdrT lctT) (.prod fig8HdrT lctT)

@[expose, reducible] def fsRatchetQL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  sumL6 (.prod fig8PubAdT PlainT) (.prod fig8PubAdT (.prod PlainT PlainT))
    .unit .unit (.prod fig8PubAdT lctT) (.prod fig8PubAdT lctT)

omit [BitCodec Pt] [Zero Pt] in theorem fsPubQL_adm : adm ℓ Pt (fsPubQL ℓ Pt) = true := rfl
omit [BitCodec Pt] [Zero Pt] in theorem fsRatchetQL_adm : adm ℓ Pt (fsRatchetQL ℓ Pt) = true := rfl
omit [BitCodec Pt] [Zero Pt] in theorem slotQ_adm : adm ℓ Pt (slotOtccaCodec ℓ Pt).Q = true := rfl

@[expose] def fsPubQLOfQ : (FsG Pt ℓ).Domain → (fsPubQL ℓ Pt).denote
  | .inl (.inl (.inl (.inl (.inl (h, (p, m)))))) => .inl (.inl (.inl (.inl (.inl (h, (lpubV p, m))))))
  | .inl (.inl (.inl (.inl (.inr (h, ((p0, m0), (p1, m1))))))) =>
      .inl (.inl (.inl (.inl (.inr (h, ((lpubV p0, m0), (lpubV p1, m1)))))))
  | .inl (.inl (.inl (.inr ()))) => .inl (.inl (.inl (.inr ())))
  | .inl (.inl (.inr ())) => .inl (.inl (.inr ()))
  | .inl (.inr (h, c)) => .inl (.inr (h, lctV c))
  | .inr (h, c) => .inr (h, lctV c)

omit [BitCodec Pt] [Zero Pt] in
theorem assoc6Val_fsPubQLOfQ (t : (FsG Pt ℓ).Domain) :
    assoc6Val (fsPubQLOfQ t) = (fsaeadPubCodec ℓ Pt).qenc t := by
  rcases t with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> rfl

theorem fsPubQL_layEnc (t : (FsG Pt ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fsPubQL ℓ Pt) (adm_noTbl _ fsPubQL_adm)) (fsPubQLOfQ t) =
      BitCodec.encode t := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have hp : ∀ p, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := fun ⟨_, _, _, _⟩ => by
    simp [ReductionDsl.lpubV, ReductionDsl.lpubOfV]
  have hlpub : ∀ p, ((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec (adm_noTbl _ rfl)).encode (lpubV p) =
      BitCodec.encode p := fun p => by rw [bitCodec_lpub _ (lpubV p), hp p]
  have hlct : ∀ c, ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec (adm_noTbl _ rfl)).encode (lctV c) =
      BitCodec.encode c := fun c => by rw [bitCodec_lct _ (lctV c), lctOfV_lctV]
  rcases t with (((((⟨_, p, _⟩ | ⟨_, ⟨p0, _⟩, ⟨p1, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, c⟩) | ⟨_, c⟩)
  · exact congrArg ([false, false, false, false, false] ++ ·) (congrArg (_ ++ ·) (congrArg (· ++ _) (hlpub p)))
  · exact congrArg ([false, false, false, false, true] ++ ·) (congrArg (_ ++ ·)
      (congrArg₂ (· ++ ·) (congrArg (· ++ _) (hlpub p0)) (congrArg (· ++ _) (hlpub p1))))
  · rfl
  · rfl
  · exact congrArg ([false, true] ++ ·) (congrArg (_ ++ ·) (hlct c))
  · exact congrArg ([true] ++ ·) (congrArg (_ ++ ·) (hlct c))

@[expose] def fsRatchetQLOfQ : (FsPubG Pt ℓ).Domain → (fsRatchetQL ℓ Pt).denote
  | .inl (.inl (.inl (.inl (.inl (a, m))))) => .inl (.inl (.inl (.inl (.inl (fig8PubAdV a, m)))))
  | .inl (.inl (.inl (.inl (.inr (a, (m0, m1)))))) =>
      .inl (.inl (.inl (.inl (.inr (fig8PubAdV a, (m0, m1))))))
  | .inl (.inl (.inl (.inr ()))) => .inl (.inl (.inl (.inr ())))
  | .inl (.inl (.inr ())) => .inl (.inl (.inr ()))
  | .inl (.inr (a, c)) => .inl (.inr (fig8PubAdV a, lctV c))
  | .inr (a, c) => .inr (fig8PubAdV a, lctV c)

omit [BitCodec Pt] [Zero Pt] in
theorem assoc6Val_fsRatchetQLOfQ (t : (FsPubG Pt ℓ).Domain) :
    assoc6Val (fsRatchetQLOfQ t) = (fsaeadRatchetCodec ℓ Pt).qenc t := by
  rcases t with (((((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> rfl

theorem fsRatchetQL_layEnc (t : (FsPubG Pt ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fsRatchetQL ℓ Pt) (adm_noTbl _ fsRatchetQL_adm)) (fsRatchetQLOfQ t) =
      BitCodec.encode t := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have ha : ∀ a, ((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec (adm_noTbl _ rfl)).encode (fig8PubAdV a) =
      BitCodec.encode a := fun a => by rw [bitCodec_fig8PubAd _ (fig8PubAdV a), fig8PubAdOfV_fig8PubAdV]
  have hc : ∀ c, ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec (adm_noTbl _ rfl)).encode (lctV c) =
      BitCodec.encode c := fun c => by rw [bitCodec_lct _ (lctV c), lctOfV_lctV]
  rcases t with (((((⟨a, _⟩ | ⟨a, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · exact congrArg ([false, false, false, false, false] ++ ·) (congrArg (· ++ _) (ha a))
  · exact congrArg ([false, false, false, false, true] ++ ·) (congrArg (· ++ _) (ha a))
  · rfl
  · rfl
  · exact congrArg ([false, true] ++ ·) (congrArg₂ (· ++ ·) (ha a) (hc c))
  · exact congrArg ([true] ++ ·) (congrArg₂ (· ++ ·) (ha a) (hc c))

theorem slotQ_layEnc (t : (SlotG Pt ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm))
      ((slotOtccaCodec ℓ Pt).qenc t) = BitCodec.encode t := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have ha : ∀ a, ((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec (adm_noTbl _ rfl)).encode (slotAdV a) =
      BitCodec.encode a := fun a => by rw [bitCodec_slotAd _ (slotAdV a), slotAdOfV_slotAdV]
  rcases t with ⟨a, _⟩ | ⟨a, c⟩
  · exact congrArg ([false] ++ ·) (congrArg (· ++ _) (ha a))
  · exact congrArg ([true] ++ ·) (congrArg₂ (· ++ ·) (ha a)
      (by rw [bitCodec_wireSaltCt _ (wireSaltCtV c), wireSaltCtOfV_wireSaltCtV]))

@[expose] def flatNSer (w : Nat) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    NSerI w (aEnc ℓ Pt) regQ t π :=
  flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π

omit [Zero Pt] in
theorem flatNSer_bits (w : Nat) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool)
    (v : t.denote) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).bits v =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (tyFlat_noTbl t ht)) v := by
  rw [sLay_layEnc]; exact flatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π v

/-- Tail-position serializer for `fsRecvStT`. -/
@[expose] def fsRecvStTSer (w : Nat) (π : List Bool) :
    TSerI w (aEnc ℓ Pt) regQ (fsRecvStT (ℓ := ℓ) (Pt := Pt)) π :=
  tserProd regQ_ge13 (flatNSer w BV256 (rfl : tyFlat _ = true) (π ++ [false]))
    (tserProd regQ_ge13 (flatNSer w .nat (rfl : tyFlat _ = true) ((π ++ [true]) ++ [false]))
      (tserList (flatNSer w (.prod .nat BV256) (rfl : tyFlat _ = true) [false])
        (flatSer_noWrite_rI (.prod .nat BV256) (rfl : tyFlat _ = true) [false])
        ((π ++ [true]) ++ [true])))

omit [Zero Pt] in
private theorem encodeListBits_pair_nat_bv256 (w : Nat) :
    ∀ sk : List (ℕ × BitVec 256),
      encodeListBits (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).bits sk =
        BitCodec.encode sk
  | [] => rfl
  | _ :: sk => by dsimp only [encodeListBits]; erw [flatNSer_bits, encodeListBits_pair_nat_bv256 w sk, sLay_layEnc]; rfl

omit [Zero Pt] in
theorem fsRecvStTSer_bits (w : Nat) (π : List Bool) (v : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).bits v = BitCodec.encode (fsRecvStOfV v) := by
  rcases v with ⟨_, _, _⟩; dsimp only [fsRecvStTSer, tserProd, tserList]
  erw [flatNSer_bits, flatNSer_bits, encodeListBits_pair_nat_bv256, sLay_layEnc, sLay_layEnc]; rfl

/-- Serializer for `.opt (.prod fsSendStT fsRecvStT)`. -/
@[expose] def fsCrOptTSer (w : Nat) (π : List Bool) :
    TSerI w (aEnc ℓ Pt) regQ (.opt (.prod (fsSendStT (ℓ := ℓ) (Pt := Pt)) fsRecvStT)) π :=
  tserOpt regQ_ge13 (tserProd regQ_ge13
    (flatNSer w fsSendStT (rfl : tyFlat _ = true) ((π ++ [false]) ++ [false]))
    (fsRecvStTSer w ((π ++ [false]) ++ [true])))

omit [Zero Pt] in
theorem fsCrOptTSer_bits (w : Nat) (π : List Bool)
    (v : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).bits v =
      BitCodec.encode (v.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs)) := by
  rcases v with _ | ⟨_, _⟩
  · rfl
  · dsimp only [fsCrOptTSer, tserOpt, tserProd]; erw [flatNSer_bits, fsRecvStTSer_bits, sLay_fsSendSt_layEnc]; rfl

@[expose] def slotRTSer (w : Nat) : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] :=
  tserUntaggedSum regQ_ge13
    (ofNSerI (flatNSer w (.opt wireSaltCtT) (rfl : tyFlat _ = true) [true]))
    (ofNSerI (flatNSer w (.opt PlainT) (rfl : tyFlat _ = true) [true]))

@[expose] def fsPubRTSer (w : Nat) (π : List Bool) :
    TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R π :=
  tserUntaggedSum regQ_ge13
    (ofNSerI (flatNSer w (.opt lctT) (rfl : tyFlat _ = true) (π ++ [true])))
    (tserUntaggedSum regQ_ge13
      (ofNSerI (flatNSer w (.opt fsSendStT) (rfl : tyFlat _ = true) ((π ++ [true]) ++ [true])))
      (tserUntaggedSum regQ_ge13 (fsCrOptTSer w (((π ++ [true]) ++ [true]) ++ [true]))
        (ofNSerI (flatNSer w (.opt (fsRrT (.prod lpubT PlainT))) (rfl : tyFlat _ = true)
          (((π ++ [true]) ++ [true]) ++ [true])))))

@[expose] def fsRatchetRTSer (w : Nat) (π : List Bool) :
    TSerI w (aEnc ℓ Pt) regQ (fsaeadRatchetCodec ℓ Pt).R π :=
  tserUntaggedSum regQ_ge13
    (ofNSerI (flatNSer w (.opt lctT) (rfl : tyFlat _ = true) (π ++ [true])))
    (tserUntaggedSum regQ_ge13
      (ofNSerI (flatNSer w (.opt fsSendStT) (rfl : tyFlat _ = true) ((π ++ [true]) ++ [true])))
      (tserUntaggedSum regQ_ge13 (fsCrOptTSer w (((π ++ [true]) ++ [true]) ++ [true]))
        (ofNSerI (flatNSer w (.opt (fsRrT PlainT)) (rfl : tyFlat _ = true)
          (((π ++ [true]) ++ [true]) ++ [true])))))

omit [BitCodec Pt] [Zero Pt] in
theorem flatMap_wordBits_length (w : Nat) :
    ∀ us : List Nat, (us.flatMap (wordBits w)).length = w * us.length
  | [] => by simp
  | _ :: us => by simp [List.flatMap_cons, wordBits_length, flatMap_wordBits_length w us]; ring

omit [Zero Pt] in
private theorem optMap_flatNSer_bits {α : Type} [BitCodec α] (w : Nat)
    (msgT : Ty (atomicSig ℓ Pt)) (ht : tyFlat (.opt msgT) = true) (π : List Bool)
    (f : msgT.denote → α) (hf : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT (tyFlat_noTbl _ ht)) x = BitCodec.encode (f x))
    (o : Option msgT.denote) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w (.opt msgT) ht π).bits o = BitCodec.encode (o.map f) := by
  erw [flatNSer_bits]; exact sLay_opt_map_layEnc (msgT := msgT) _ f hf o

omit [Zero Pt] in
theorem slotRTSer_bits_inl (w : Nat) (o : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o) = BitCodec.encode (o.map wireSaltCtOfV) :=
  optMap_flatNSer_bits w wireSaltCtT rfl [true] wireSaltCtOfV
    (fun x => sLay_wireSaltCt_layEnc (tyFlat_noTbl wireSaltCtT rfl) x) o

omit [Zero Pt] in
theorem slotRTSer_bits_inr (w : Nat) (o : Option (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o) = BitCodec.encode o := by
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI]; erw [flatNSer_bits]; exact sLay_layEnc (.opt PlainT) _ o

omit [Zero Pt] in
theorem fsPubRTSer_bits_arm0 (w : Nat) (π : List Bool) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl o) = BitCodec.encode (o.map lctOfV) :=
  optMap_flatNSer_bits w lctT rfl _ lctOfV (fun x => sLay_lct_layEnc (tyFlat_noTbl lctT rfl) x) o

omit [Zero Pt] in
theorem fsPubRTSer_bits_arm1 (w : Nat) (π : List Bool) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inl o)) = BitCodec.encode (o.map fsSendStOfV) :=
  optMap_flatNSer_bits w fsSendStT rfl _ fsSendStOfV
    (fun x => sLay_fsSendSt_layEnc (tyFlat_noTbl fsSendStT rfl) x) o

omit [Zero Pt] in
theorem fsPubRTSer_bits_arm2 (w : Nat) (π : List Bool)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inr (.inl o))) =
      BitCodec.encode (o.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs)) :=
  fsCrOptTSer_bits w _ o

omit [Zero Pt] in
theorem fsPubRTSer_bits_arm3 (w : Nat) (π : List Bool)
    (o : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inr (.inr o))) =
      BitCodec.encode (o.map (fsRrDec fun (p, m) => (lpubOfV p, m))) := by
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI]
  exact optMap_flatNSer_bits w (fsRrT (.prod lpubT PlainT)) rfl _ (fsRrDec fun (p, m) => (lpubOfV p, m))
    (fun x => sLay_fsRr_layEnc (tyFlat_noTbl (fsRrT (.prod lpubT PlainT)) rfl)
      (fun (p, m) => (lpubOfV p, m)) (fun (p, _) => by
        erw [sLay_layEnc]; exact congrArg (· ++ _) (bitCodec_lpub (adm_noTbl _ rfl) p)) x) o

omit [Zero Pt] in
theorem fsRatchetRTSer_bits_arm0 (w : Nat) (π : List Bool) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl o) = BitCodec.encode (o.map lctOfV) :=
  fsPubRTSer_bits_arm0 w π o

omit [Zero Pt] in
theorem fsRatchetRTSer_bits_inl_none (w : Nat) (π : List Bool) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl none) = [false] := rfl

omit [Zero Pt] in
theorem fsRatchetRTSer_bits_arm1 (w : Nat) (π : List Bool) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inl o)) = BitCodec.encode (o.map fsSendStOfV) :=
  fsPubRTSer_bits_arm1 w π o

omit [Zero Pt] in
theorem fsRatchetRTSer_bits_arm2 (w : Nat) (π : List Bool)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inr (.inl o))) =
      BitCodec.encode (o.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs)) :=
  fsCrOptTSer_bits w _ o

omit [Zero Pt] in
theorem fsRatchetRTSer_bits_arm3 (w : Nat) (π : List Bool)
    (o : Option (fsRrT (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inr (.inr o))) =
      BitCodec.encode (o.map (fsRrDec id)) :=
  optMap_flatNSer_bits w (fsRrT PlainT) rfl _ (fsRrDec id)
    (fun x => sLay_fsRr_layEnc (tyFlat_noTbl (fsRrT PlainT) rfl) id (fun m => sLay_layEnc PlainT trivial m) x) o

@[expose] def singlePhaseCodecCode {S : Sig}
    (desCode : Nat → List (RAMInstr numRegs)) (desLen : Nat) (hDes : ∀ o, (desCode o).length = desLen)
    (serCode : Nat → List (RAMInstr numRegs)) (serLen : Nat) (hSer : ∀ o, (serCode o).length = serLen)
    (tD tS : Nat) : CodecCode S where
  des _ := desCode; desLen _ := desLen; ser _ := serCode; serLen _ := serLen
  tD := tD; tS := tS; des_length _ := hDes; ser_length _ := hSer

@[expose] def oneStageGameCodecCode (w : Nat) (hw : 0 < w)
    (qDes : Nat → List (RAMInstr numRegs)) (qDesLen : Nat) (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des | .unit => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
      | .bool => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial | _ => qDes
  desLen | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
         | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial | _ => qDesLen
  ser | .unit => nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])) regX
      | .bool => nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])) regX
      | _ => match rSer with | .inl S => nwTSerCode S regX | .inr S => nwTSerCode S regX
  serLen | .unit => 5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) []).len + 5
         | .bool => 5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) []).len + 5
         | _ => match rSer with | .inl S => 5 + S.len + 5 | .inr S => 5 + S.len + 5
  tD := tD; tS := tS
  des_length
    | .unit, o => phaseDesCode_length w hw .unit trivial o
    | .bool, o => phaseDesCode_length w hw .bool trivial o
    | .base _, o | .nat, o | .prod _ _, o | .sum _ _, o | .opt _, o | .list _, o | .tbl _, o => hqD o
  ser_length
    | .unit, o => nwTSerCode_length (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])) regX o
    | .bool, o => nwTSerCode_length (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])) regX o
    | .base _, o | .nat, o | .prod _ _, o | .sum _ _, o | .opt _, o | .list _, o | .tbl _, o => by
        rcases rSer with S | S <;> exact nwTSerCode_length S regX o

end ConcreteFsCodecs

end Computational.Proofs.WordRAM.Session.FsPhaseCodec
