/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedClose  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# SessionTouchedSlicesKSer — shared touched combinators and KSerIT serializers

**Not trusted.** Split sub-module of `SessionTouchedSlices` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot ShortAnsAt natToBits packBits ramRunPhase wordsFor
  writeWords)
open ReductionDsl (Comp Env Iface Ops Sig Ty)

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer

open RamLib.Instr (condHolds goto goto_data)
open RamLib.Spec (BlockAt)
open Compile.Codec (DesFOK DesFPre desPrologue desPrologue_exec)
open Compile.CompileSim (PhaseOKG compQFit)
open Compile.Interface (AnsPred BlobAt Repr cellPtr gsupp numRegs
  regHp wireEval wireSpec)
open Compile.MacroExtDet (det_straight)
open Compile.MacroWord.Nav (NavIn navFrom navFrom_append navIn_append
  rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs)
open Compile.MacroWord.Ser (iteC iteC_parts)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.Phase (DesPre fits_mono regC regSt regT regX)
open Compile.Prims (AgreeOn Repr_stable Safe SafeAll exec execs
  execs_nil straight_spec)
open Compile.QueryG (regQ wordsAt_writeWords writeWords_below)
open Compile.QueryGN (DesFPreN)
open Compile.Templates.Common (block_mono)
open Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  phaseOKG_where_halts_queries shortAnsAt_wireIso_iff supportWhere_wireIso_subset
  touched_card_le_of_lt)
open Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Form1.RestrictSupport (supportWhere)
open Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Native.Bits (and_two_pow_div bitsAt_zero_iff)
open Native.BitsRdBase (wordsFor_mono)
open Native.BitsWr (and_one_bit fits_of_le_w fits_one lenR_ne
  loopC_parts natToBits_eq_nil natToBits_ne packBits_length_mono take_snoc_getD wordsFor_lt)
open Native.BitsWrAux (bit_fits new_word new_word0 tail_word_lt
  wordsFor_succ writeWords_self writeWords_writeWords_le)
open Native.Code (loopC)
open Native.SerI (NSerPre)
open Native.SessQuerySer (tyFlat)
open Compile.Touched.Basic (BlockExitsTouched BlockTouched
  InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_of_det
  blockExitsTouched_seq_of_left instrsTouchedBelow_append isSimple isSimpleAll
  simple_blockExitsTouched simple_blockTouched)
open Compile.Touched.MacroWord (DesFOKT DesOKT DetBT detBT_ite_false
  detBT_ite_true detBT_point detBT_seq detBT_straight detBT_vac)
open Compile.Touched.Native (DesFOKNT NSerIT)
open Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open OuterDFNativeKitSpqr (KKeep KSerI KSerPre KWrInv KWrPost
  KWrPre blobBodyK blobLenK det_loop_sum kFlatSer kKeep0_rI kKeep0_rWR kKeep1_rONE kKeep1_rZ
  kKeep_anti kKeep_rC kKeep_rR kListBits kListBits_eq_flatMap kListLoopT kSerPre_after_post
  kWrInv_init kWrPost_lift kWrPre_after_post kWrPre_goto kWrPre_mono kserBase kserBool kserListGen
  kserListInner kserListOuter kserNat kserOpt kserPrefixed kserProd kserSum kserUnit listBodyK
  listBodyK_length loopGSum loopTSum natBodyK natBodyK_length navCodeK navCodeK_facts navCodeK_safe
  navStepK preK putBitK putBitK_length rdBitK tailK wrBlobK wrBlobK_ok wrConstK wrConstK_inv
  wrConstK_length wrConstK_ok wrConstSeqK wrConstSeqK_length wrConstSeqK_ok wrNatK wrNatK_ok
  zeroArmK)
open SessionTouchedClose (ramPhaseHaltsStepAt_mono_post_sess)
open SpkSessCodec (assocSumCode assocSumInlArm
  assocSumInlInrArm assocSumInrArm assocSumVal desFOK_assocSum)
open WireTransport (WireIso ramRunPhase_transport)

/-! ## §0. Shared Touched Combinators (`detBT_straightN`, `detBT_loop_sum`, `desFOKT_assocSum`) -/

section SharedCombinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem detBT_seq0 {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {o l1 l2 t1 t2 B₀ : ℕ}
    {Pre1 Pre2 : RAMCfg r → Prop} {g1 g2 : RAMCfg r → RAMCfg r}
    {Q1 Q2 : RAMCfg r → RAMCfg r → Prop}
    (h1 : DetBT (spec := spec) w M p o l1 Pre1 g1 Q1 t1 (fun _ => B₀))
    (h2 : DetBT (spec := spec) w M p (o + l1) l2 Pre2 g2 Q2 t2 (fun _ => B₀))
    (hMid : ∀ c, c.pc = o → Pre1 c → Q1 c (g1 c) → Pre2 (g1 c)) :
    DetBT (spec := spec) w M p o (l1 + l2) Pre1 (fun c => g2 (g1 c))
      (fun c c' => Q1 c (g1 c) ∧ Q2 (g1 c) c') (t1 + t2) (fun _ => B₀) :=
  detBT_seq h1 h2 hMid (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

private theorem loopTSum_const (c : ℕ) : ∀ K, loopTSum (fun _ => c) K = (c + 2) * K + 1
  | 0 => rfl
  | K + 1 => by simp only [loopTSum, loopTSum_const c K]; ring

theorem detBT_straightN {r w : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (is : List (RAMInstr r)) (o n : ℕ) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → ℕ} (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hl : is.length = n) :
    DetBT (spec := spec) w M p o n Pre (execs is) (fun _ _ => True) n B :=
  hl ▸ detBT_straight (spec := spec) (w := w) (M := M) (p := p) is o hb hsafe htch

/-- **Variable-time counted loop with constant ceiling `B₀`** (`OuterDFNativeKitSpqr.det_loop_sum`
upgraded to `DetBT`). -/
theorem detBT_loop_sum {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {o lb : ℕ}
    (cnd : RAMCond r) (Inv : ℕ → RAMCfg r → Prop) (B₀ : ℕ)
    {gB : ℕ → RAMCfg r → RAMCfg r} {tB : ℕ → ℕ}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (gB k)
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀))
    (K : ℕ) :
    DetBT (spec := spec) w M p o (lb + 2) (Inv K) (loopGSum o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopTSum tB K) (fun _ => B₀) := by
  have hEx : ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopTSum tB K) (fun _ => B₀) := by
    refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c0 _ hc0 => ?_)
    let InvT : ℕ → RAMCfg r → Prop := fun k c => Inv k c ∧ TouchedBelow B₀ c0 c
    have hL := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := lb)
      cnd InvT (gB := gB) (tB := tB) hbr hj
      (fun k c pc' h => ⟨hInv k c pc' h.1, TouchedBelow.goto_right.2 h.2⟩)
      (fun c hpc h => hcnd0 c hpc h.1) (fun k c hpc h => hcndS k c hpc h.1)
      (fun k => (hB k).mono' (fun _ h => h.1)
        (fun _ _ h ⟨hi, htb⟩ => ⟨hi, h.2.trans htb⟩) le_rfl) K
    exact ⟨_, hL.mono' (fun c e => by subst e; exact ⟨hc0, TouchedBelow.refl B₀ c⟩)
      (fun c _ e ⟨hi0, htb⟩ => by subst e; exact ⟨fun _ => hi0, htb⟩) le_rfl⟩
  exact DetBT.of_detB_blockTouched
    (det_loop_sum cnd Inv hbr hj hInv hcnd0 hcndS (fun k => (hB k).toDetB) K)
    hEx.choose_spec.toBlockTouched

private theorem assocSum_blockExitsTouched {S : Sig} {w : ℕ} (hw : 0 < w) {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} (o hb : ℕ) (A B C : Ty S)
    (v : (Ty.sum (.sum A B) C).denote) (hc : BlockAt p o (assocSumCode o)) :
    BlockExitsTouched (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      (fun c => c.data.regs regHp + 4) := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT regX]).length = 3)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have h1fit : Fits w 1 := fits_one hw
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  suffices hEx : ∃ g, DetBT (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      g (fun _ _ => True) 26 (fun c => c.data.regs regHp + 4) from hEx.choose_spec.toBlockExitsTouched
  refine detBT_point _ _ _ (fun c0 _ ⟨hR0, _, _, hF⟩ => ?_)
  set B₀ := c0.data.regs regHp + 4 with hB₀
  have hxlt0 : c0.data.regs regX < B₀ := by cases v <;> (have := hR0.2.2.1; simp only [hB₀]; omega)
  have hP := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rONE 1, .const rZ 0, .load rT regX] o 3
    (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
    (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
    (fun c ec => by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, ec]; exact hxlt0) rfl
  set d0 := execs [.const rONE 1, .const rZ 0, .load rT regX] c0
  have finishOuter : ∀ {gO tO} {QO : RAMCfg numRegs → RAMCfg numRegs → Prop},
      DetBT (spec := spec) w M p (o + 3)
        (assocSumInrArm.length + 2 + (assocSumInlArm (o + 3 + 5 + 2)).length)
        (fun d => d.data = d0.data) gO QO tO (fun _ => B₀) →
      tO ≤ 23 →
      ∃ g, DetBT (spec := spec) w M p o 26 (fun c => c = c0) g
        (fun c _ => c = c0 → True) 26 (fun _ => B₀) := fun hO htO =>
    ⟨_, DetBT.len_eq ((detBT_seq0 hP hO (fun c _ ec _ => by simp [d0, exec, ec])).mono
      (fun _ e => congrArg RAMCfg.data e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
      (by omega)) (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])⟩
  rcases v with vab | vc
  · rw [show assocSumInrArm.length = 5 from rfl] at hT
    obtain ⟨hIpre, hIite⟩ := blockAt_app hT
      (rfl : ([RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX]).length = 3)
    obtain ⟨hIbr, hIj, hIE, hIT⟩ := iteC_parts hIite
    have hsub := hR0.2.2.2.2; have htag0 : c0.data.mem (c0.data.regs regX) = 0 := hR0.2.2.2.1
    have hx1lt : c0.data.regs regX + 1 < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
    have hylt : c0.data.mem (c0.data.regs regX + 1) < B₀ := by
      cases vab <;> (have := hsub.2.2.1; simp only [hB₀]; omega)
    have hI1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX] _ 3
      (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hIpre
      (fun d ed => by
        have hf1 : Fits w (c0.data.regs regX + 1) := fits_mono (by have := hR0.2.2.1; omega) hF
        simp only [regX] at hf1
        simp [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, ed, d0, regX, rONE, rZ, rT, hf1])
      (fun d ed => by
        simp only [regX] at hx1lt hylt
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, ed, d0,
          regX, rD, rONE, rZ, rT, hx1lt, hylt]) rfl
    set d1 := execs [.bin .add rD regX rONE, .load regX rD, .load rT regX] d0
    have hI2Ex : ∃ g2 t2, t2 ≤ 13 ∧ DetBT (spec := spec) w M p
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length + 5 + 2 +
          [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX].length) (11 + 2 + 0)
        (fun d => d.data = d1.data) g2 (fun _ _ => True) t2 (fun _ => B₀) := by
      rcases vab with va | vb
      · have htagA : c0.data.mem (c0.data.mem (c0.data.regs regX + 1)) = 0 := hsub.2.2.2.1
        have hIT0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] _ 0
          (Pre := fun _ => True) (B := fun _ => B₀) hIT (fun _ _ => trivial) (fun _ _ => trivial) rfl
        exact ⟨_, _, by omega, detBT_ite_true (.eq rT rZ)
          (Pre := fun d => d.data = d1.data) (B := fun _ => B₀) hIbr hIj hIT0
          (fun d _ ed => by
            simp only [regX] at htagA
            simp [condHolds, ed, d1, d0, exec, set_regs, RAMBinOp.eval, regX, rD, rONE, rZ, rT, htagA])
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)⟩
      · have htagB : c0.data.mem (c0.data.mem (c0.data.regs regX + 1)) = 1 := hsub.2.2.2.1
        have hIE0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
          assocSumInlInrArm _ 11 (Pre := fun d => d.data = d1.data) (B := fun _ => B₀) hIE
          (fun d ed => by
            have hfY1 : Fits w (c0.data.mem (c0.data.regs regX + 1) + 1) :=
              fits_mono (by have := hsub.2.2.1; omega) hF
            have hfH1 : Fits w (c0.data.regs regHp + 1) := fits_mono (by omega) hF
            have hfH2 : Fits w (c0.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
            have hfH3 : Fits w (c0.data.regs regHp + 1 + 1 + 1) := fits_mono (by omega) hF
            have hfH4 : Fits w (c0.data.regs regHp + 1 + 1 + 1 + 1) := fits_mono (by omega) hF
            simp only [regHp, regX] at hfY1 hfH1 hfH2 hfH3 hfH4
            simp [assocSumInlInrArm, SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, ed,
              d1, d0, regHp, regX, rD, rN, rT, rZ, rONE, hfY1, hfH1, hfH2, hfH3, hfH4])
          (fun d ed => by
            have hy1lt : c0.data.mem (c0.data.regs regX + 1) + 1 < B₀ := by
              have := hsub.2.2.1; simp only [hB₀]; omega
            simp only [regHp, regX] at hy1lt hB₀
            simp [assocSumInlInrArm, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              set_mem, RAMBinOp.eval, ed, d1, d0, regHp, regX, rD, rN, rT, rZ, rONE, hB₀]; omega) rfl
        exact ⟨_, _, by omega, detBT_ite_false (.eq rT rZ)
          (Pre := fun d => d.data = d1.data) (B := fun _ => B₀) hIbr hIj hIE0
          (fun d _ ed => by
            simp only [regX] at htagB
            simp [condHolds, ed, d1, d0, exec, set_regs, RAMBinOp.eval, regX, rD, rONE, rZ, rT, htagB])
          (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)⟩
    obtain ⟨_, _, ht2, hI2⟩ := hI2Ex
    have hInl' := DetBT.len_eq (len' := (assocSumInlArm (o + 3 + 5 + 2)).length)
      (detBT_seq0 hI1 hI2 (fun d _ ed _ => by simp [d1, exec, ed]))
      (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
    have hOuter := DetBT.len_eq (detBT_ite_true (.eq rT rZ)
      (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hbr hj hInl'
      (fun d _ ed => by
        simp only [regX] at htag0; simp [condHolds, ed, d0, exec, set_regs, regX, rONE, rZ, rT, htag0])
      (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)) rfl
    exact finishOuter hOuter (by omega)
  · have htag1 : c0.data.mem (c0.data.regs regX) = 1 := hR0.2.2.2.1
    have hE0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      assocSumInrArm _ 5 (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hE
      (fun d ed => by
        have hf1 : Fits w (c0.data.regs regHp + 1) := fits_mono (by omega) hF
        have hf2 : Fits w (c0.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
        simp only [regHp] at hf1 hf2
        simp [assocSumInrArm, SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, ed, d0,
          regHp, regX, rD, rONE, rZ, rT, hf1, hf2])
      (fun d ed => by
        simp only [regHp] at hB₀
        simp [assocSumInrArm, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
          RAMBinOp.eval, ed, d0, regHp, regX, rD, rONE, rZ, rT, hB₀]) rfl
    exact finishOuter (DetBT.len_eq (detBT_ite_false (.eq rT rZ)
      (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hbr hj hE0
      (fun d _ ed => by
        simp only [regX] at htag1; simp [condHolds, ed, d0, exec, set_regs, regX, rONE, rZ, rT, htag1])
      (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)) rfl) (by omega)

/-- Append `assocSumCode` to a `DesFOKT` block keeping `regSt`. -/
theorem desFOKT_assocSum {S : Sig} {w : ℕ} (hw : 0 < w) {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len o' len' hb : ℕ}
    {A B C : Ty S} {tD : ℕ → ℕ}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : DesFOKT (spec := spec) w M enc p o len hb regC regT regX (· = regSt)
      (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOKT (spec := spec) w M enc p o len' hb regC regT regX (· = regSt)
      (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'
  refine ⟨desFOK_assocSum hw hD.1 hc hIn, fun bs v' hv' => ?_⟩
  obtain ⟨v, hv, _⟩ := hIn bs v' hv'; obtain ⟨_, hg1⟩ := hD.1 bs v hv
  have hPreM : ∀ c, DesFPre w hb regC regT (tD bs.length + 26) bs c →
      DesFPre w hb regC regT (tD bs.length) bs c :=
    fun _ ⟨h1, h2, h3, h4, h5, hF⟩ => ⟨h1, h2, h3, h4, h5, fits_mono (by omega) hF⟩
  refine (blockExitsTouched_seq_of_left
    (block_mono hg1 (fun _ _ h => hPreM _ h) (fun _ _ _ _ _ h => h) le_rfl)
    ((hD.2 bs v hv).mono (B' := fun c => c.data.regs regHp + (tD bs.length + 26))
      (fun _ _ h => hPreM _ h) (fun _ _ _ => by omega))
    (assocSum_blockExitsTouched (spec := spec) hw (M := M) (enc := enc) (o + len) hb A B C v hc)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, _, _, h0b, hhb, hF⟩ _ ⟨hR, hle, hle', _, _, _⟩ =>
      ⟨⟨hR, h0b, by omega, fits_mono (by omega) hF⟩, by omega⟩)).toBlockTouched

/-- Prepending `[.const regQ 0]` turns a `DesFOKNT` block into `DesFOKT` at `pre = []`. -/
theorem desFOKT_of_constZero_desFOKNT {S : Sig} {w : ℕ} (hw : 0 < w) {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : ℕ}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (h0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKNT (spec := spec) w M enc p (o + 1) len hb regC regQ regT regX Keep t tD In)
    (hKeepQ : ¬ Keep regQ) :
    DesFOKT (spec := spec) w M enc p o (1 + len) hb regC regT regX Keep t
      (fun n => 1 + tD n) In := by
  refine ⟨SpkExtCode.desFOK_of_constZero_desFOKN hw h0 hN.1 hKeepQ, fun bs v hin => ?_⟩
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hS1 := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o h0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (fun _ _ _ => by simp [SafeAll, Safe, hf0]) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 1 (DesFPre w hb regC regT (1 + tD bs.length) bs)
      (fun c => c.data.regs regHp + (1 + tD bs.length)) :=
    simple_blockTouched [.const regQ 0] h0 rfl (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨g2, hg2⟩ := hN.1 [] bs v hin
  have hT2 := blockExitsTouched_of_det hg2 (fun d hpc hd =>
    (hN.2 [] bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩ (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hLen, hW, hInp, h0hb, hhb, hF⟩ _ rfl
  have hHp : (execs [.const regQ 0] c).data.regs regHp = c.data.regs regHp := by
    simp [execs, exec, show regHp ≠ regQ by decide]
  exact ⟨⟨by simp [execs, exec], by simpa [execs, exec, show regT ≠ regQ by decide] using hLen,
    by simpa [execs, exec, show regC ≠ regQ by decide] using hW,
    by simpa [execs, exec, show regC ≠ regQ by decide, show regHp ≠ regQ by decide] using hInp,
    h0hb, by simpa [execs, exec, show regHp ≠ regQ by decide] using hhb,
    fits_mono (by omega) hF⟩, by rw [hHp]; omega⟩

/-- Lift `DesFOKT` after `desPrologue` (`3` instrs) into `DesOKT`. -/
theorem desOKT_of_desFOKT {S : Sig} {w : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB T : ℕ}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (hpro : BlockAt p o desPrologue)
    (hF : DesFOKT (spec := spec) w M enc p (o + 3) len HB regC regT regX Keep t tD In)
    (hst : Keep regSt) (hT3 : 3 ≤ T)
    (hT : ∀ bs v, In bs v → 3 + tD bs.length ≤ T) :
    DesOKT (spec := spec) w M enc p o (3 + len) HB T t In := by
  have hDOK := DesFOK.toDesOK (T := T - 3) hpro hF.1 hst (fun bs v hin => by have := hT bs v hin; omega)
  refine ⟨by simpa [show 3 + (T - 3) = T by omega] using hDOK, fun bs v hin => ?_⟩
  have hTb := hT bs v hin
  have hS1 := block_mono (straight_spec (spec := spec) w M p desPrologue o hpro)
    (Pre' := DesPre w HB T bs) (fun c _ hc => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc.2.2.2.2
      simp +decide [desPrologue, SafeAll, Safe, fits_mono (Nat.zero_le 1) h1, h1])
    (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 3 (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
    simpa [show desPrologue.length = 3 from rfl] using (simple_blockExitsTouched desPrologue hpro rfl
      (fun c _ hc => by
        have h0pos : 0 < c.data.regs regHp + T := by have := hc.2.2.1; have := hc.2.2.2.1; omega
        simp [desPrologue, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
          Function.update, regC, regT]; omega)).toBlockTouched
  obtain ⟨g2, hg2⟩ := hF.1 bs v hin
  have hT2 := blockExitsTouched_of_det hg2 (fun d hpc hd =>
    (hF.2 bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩ (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hm, hpk, h0, hHB, hF'⟩ _ rfl
  obtain ⟨hC, hTr, hHp, -, hmem⟩ := desPrologue_exec c
  refine ⟨⟨by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => ?_, by rw [hC, hHp]; omega, h0,
    by rw [hHp]; exact hHB, by rw [hHp]; exact fits_mono (by omega) hF'⟩, by rw [hHp]; omega⟩
  rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]; simp [List.getElem?_eq_getElem hk]

end SharedCombinators

/-! ## §1. `KSerIT` Primitive & Combinator Touched Proofs -/

private theorem strK {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : ℕ) (M : RAMMacros) {p : RAMProgram numRegs}
    (is : List (RAMInstr numRegs)) (o n : ℕ) {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → ℕ}
    (hb : BlockAt p o is) (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c) (hl : is.length = n := by rfl) :
    DetBT (spec := spec) w M p o n Pre (execs is) (fun _ _ => True) n B :=
  detBT_straightN (spec := spec) (w := w) (M := M) (p := p) is o n hb hsafe htch hl

section KSerTouched

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "DBT" => DetBT (spec := spec) w M p

private theorem preK_safe_local (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) : SafeAll w (preK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hmod : Fits w (c.data.regs lenR % w) := lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
  simp [preK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, fits_of_le_w le_rfl,
    fits_of_le_w (Nat.zero_le w), hmod]

private theorem preK_facts_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) :
    (execs (preK w lenR) c).data.mem = c.data.mem ∧
    (execs (preK w lenR) c).data.regs rX = c.data.regs lenR % w ∧
    (execs (preK w lenR) c).data.regs rD = 0 ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (preK w lenR) c).data.regs i = c.data.regs i :=
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  ⟨by simp [preK, exec], by simp [preK, exec, RAMBinOp.eval, hLX], by simp [preK, exec],
    fun _ a b => by simp [preK, exec, a, b]⟩

private theorem zeroArmK_safe_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hfit : Fits w (c.data.regs rC + c.data.regs lenR)) :
    SafeAll w (zeroArmK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono (by omega) hfit
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono (by omega) hfit
  simp [zeroArmK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, fits_of_le_w le_rfl,
    fits_of_le_w (Nat.zero_le w), hf1, hf2]

private theorem zeroArmK_facts_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hD0 : c.data.regs rD = 0) :
    (execs (zeroArmK w lenR) c).data.mem =
      Function.update c.data.mem (c.data.regs rC + c.data.regs lenR / w) 0 ∧
    (execs (zeroArmK w lenR) c).data.regs rX = 0 ∧
    ∀ i, i ≠ rX → (execs (zeroArmK w lenR) c).data.regs i = c.data.regs i :=
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  ⟨by simp [zeroArmK, exec, RAMBinOp.eval, hLX, hD0, Nat.add_comm],
    by simp [zeroArmK, exec], fun _ hi => by simp [zeroArmK, exec, hi]⟩

private theorem tailK_safe_local (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (b : Bool) (c : RAMCfg numRegs)
    (hT : c.data.regs rT = if b then 1 else 0) (hX : c.data.regs rX < w)
    (hor : Fits w (c.data.mem (c.data.regs rC + c.data.regs lenR / w) |||
      ((if b then 1 else 0) <<< c.data.regs rX)))
    (hfit : Fits w (c.data.regs rC + c.data.regs lenR + 1)) :
    SafeAll w (tailK w lenR) c := by
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono (by omega) hfit
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono (by omega) hfit
  have hf4 : Fits w (c.data.regs lenR + 1) := fits_mono (by omega) hfit
  rw [Nat.add_comm (c.data.regs rC)] at hor
  simp [tailK, SafeAll, Safe, exec, RAMBinOp.eval, hLD, hLX, hLT, hT, fits_of_le_w le_rfl,
    fits_one hw, hf1, hf2, bit_fits b hX, hor, hf4]

private theorem putBitK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : ℕ)
    (hb : BlockAt p o (putBitK w lenR o)) :
    BlockTouched (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0)
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  have hpre : BlockAt p o (preK w lenR) := hb.left
  have hite : BlockAt p (o + 3)
      (iteC (.eq rX rD) (o + 3) (fun _ => []) (fun _ => zeroArmK w lenR)) := hb.right.left
  have htail : BlockAt p (o + 3 + 7) (tailK w lenR) := hb.right.right
  obtain ⟨hbr, hj, hEb, hTb⟩ := iteC_parts hite
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  suffices hP : ∃ g, DetBT (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0)
      g (fun _ _ => True) 19
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) from hP.choose_spec.toBlockTouched
  refine detBT_point _ _ _ (fun c0 _ ⟨m0, r0, acc, new, k, b, hW, hT⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (c0.data.regs lenR + 1) with hB₀
  have hDlt' : (acc ++ new).length / w + c0.data.regs rC < B₀ := by
    simp only [hB₀, hW.pre.len, wordsFor_succ hW.pre.wpos]; omega
  have hA := strK spec w M (preK w lenR) o 3 (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
    (fun c _ => preK_safe_local hW.pre.wpos lenR h13 c)
    (fun _ _ => by simp [preK, InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨m1, rX1, rD1, ro1⟩ := preK_facts_local (w := w) lenR h13 c0
  set c1 := execs (preK w lenR) c0
  have c1C : c1.data.regs rC = c0.data.regs rC := ro1 rC (by decide) (by decide)
  have c1L : c1.data.regs lenR = (acc ++ new).length := (ro1 lenR hLX hLD).trans hW.pre.len
  have c1T : c1.data.regs rT = if b then 1 else 0 := (ro1 rT (by decide) (by decide)).trans hT
  have finishTail : ∀ (mid : RAMCfg numRegs) (gI : RAMCfg numRegs → RAMCfg numRegs) (tI : ℕ),
      tI ≤ 7 → DBT (o + 3) 7 (fun c => c.data = c1.data) gI (fun _ _ => True) tI (fun _ => B₀) →
      (∀ c, c.data = c0.data → (gI (execs (preK w lenR) c)).data = mid.data) →
      mid.data.regs rC = c0.data.regs rC → mid.data.regs lenR = (acc ++ new).length →
      mid.data.regs rT = (if b then 1 else 0) → mid.data.regs rX < w →
      Fits w (mid.data.mem (mid.data.regs rC + mid.data.regs lenR / w) ||| ((if b then 1 else 0) <<< mid.data.regs rX)) →
      ∃ g, DBT o 19 (fun c => c = c0) g (fun c _ => c = c0 → True) 19 (fun _ => B₀) := by
    intro mid gI tI htI hI hmidEq hmidC hmidL hmidT hmidX hmidOr
    have hAI := detBT_seq0 hA hI (fun c _ ec _ => by simp [c1, preK, exec, ec])
    have hC := strK spec w M (tailK w lenR) (o + 3 + 7) 9 (Pre := fun c => c.data = mid.data) (B := fun _ => B₀) htail
      (fun c ec => tailK_safe_local hW.pre.wpos lenR h13 b c (ec ▸ hmidT) (ec ▸ hmidX) (ec ▸ hmidOr)
        (by rw [ec, hmidC, hmidL]; exact fits_mono (by omega) hW.pre.fit))
      (fun c ec => by
        simp only [List.length_append] at hDlt'
        simp [tailK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          ec, hLD, hmidC, hmidL, hDlt'])
    exact ⟨_, DetBT.len_eq ((detBT_seq0 hAI hC (fun c _ ec _ => hmidEq c ec)).mono
      (fun _ e => congrArg RAMCfg.data e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
      (by omega)) (by omega)⟩
  by_cases hd : (acc ++ new).length % w = 0
  · have hZ := strK spec w M (zeroArmK w lenR) _ 5 (Pre := fun c => c.data = c1.data) (B := fun _ => B₀) hTb
      (fun c ec => zeroArmK_safe_local lenR h13 c (by rw [ec, c1C, c1L]; exact fits_mono (by omega) hW.pre.fit))
      (fun c ec => by
        simp only [List.length_append] at hDlt'
        simp [zeroArmK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          ec, hLX, c1C, c1L, hDlt'])
    have hI := DetBT.len_eq (detBT_ite_true (spec := spec) (w := w) (M := M) (p := p)
      (o := o + 3) (le := 0) (lt := 5) (.eq rX rD) (Pre := fun c => c.data = c1.data) (B := fun _ => B₀)
      hbr hj hZ
      (fun c _ ec => by have hd' := hd; simp only [List.length_append] at hd'; simp [condHolds, ec, c1, rX1, rD1, hW.pre.len, hd'])
      (fun _ _ ec => by simpa [goto_data] using ec) (fun _ _ _ => le_rfl)) (rfl : 0 + 2 + 5 = 7)
    obtain ⟨mZ, rXZ, roZ⟩ := zeroArmK_facts_local (w := w) lenR h13 c1 rD1
    set mid := execs (zeroArmK w lenR) c1
    have rCZ : mid.data.regs rC = c0.data.regs rC := by simp [mid, roZ rC (by decide), c1C]
    have rLZ : mid.data.regs lenR = (acc ++ new).length := by simp [mid, roZ lenR hLX, c1L]
    exact finishTail mid _ _ (by omega) hI
      (fun c ec => by
        have hc1_eq : (execs (preK w lenR) c).data = c1.data := by simp [c1, preK, exec, ec]
        simp [mid, zeroArmK, exec, goto_data, hc1_eq])
      rCZ rLZ (by simp [mid, roZ rT (by decide), c1T]) (by simp [mid, rXZ, hW.pre.wpos])
      (by simp only [mid, mZ, rCZ, rLZ, rXZ, c1C, c1L, Function.update_self]
          have hw0 := new_word0 b hd; rw [hd] at hw0; rw [hw0]; exact tail_word_lt hW.pre.wpos (acc ++ new) b)
  · have hE0 := strK spec w M [] _ 0 (Pre := fun _ => True) (B := fun _ => B₀) hEb (fun _ _ => trivial) (fun _ _ => trivial)
    have hI := DetBT.len_eq (detBT_ite_false (spec := spec) (w := w) (M := M) (p := p)
      (o := o + 3) (le := 0) (lt := 5) (.eq rX rD) (Pre := fun c => c.data = c1.data) (B := fun _ => B₀)
      hbr hj hE0
      (fun c _ ec => by have hd' := hd; simp only [List.length_append] at hd'; simp [condHolds, ec, c1, rX1, rD1, hW.pre.len, hd'])
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (rfl : 0 + 2 + 5 = 7)
    have hmidX : c1.data.regs rX = (acc ++ new).length % w := rX1.trans (by rw [hW.pre.len])
    exact finishTail c1 _ _ (by omega) hI
      (fun c ec => by simp [c1, preK, exec, goto_data, execs_nil, ec])
      c1C c1L c1T (by rw [hmidX]; exact Nat.mod_lt _ hW.pre.wpos)
      (by rw [m1, c1C, c1L, hmidX, new_word hW.pre.wpos b hW.pre.words hd]; exact tail_word_lt hW.pre.wpos (acc ++ new) b)

private theorem putBitK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : ℕ)
    (hb : BlockAt p o (putBitK w lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, KWrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 19
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) :=
  let ⟨g, hg⟩ := OuterDFNativeKitSpqr.putBitK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 o hb
  ⟨g, DetBT.of_detB_blockTouched hg (putBitK_blockTouched lenR h13 o hb)⟩

private theorem wrConstK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : ℕ)
    (hc : BlockAt p o (wrConstK w lenR b o)) :
    ∃ g, DBT o 20 (fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
        KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 20
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g0, hg0⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hc
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rT (if b then 1 else 0)] ++ putBitK w lenR (o + 1)) from hc) rfl
  have h1 := strK spec w M [RAMInstr.const rT (if b then 1 else 0)] o 1
    (Pre := fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c)
    (B := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) hc1
    (fun _ ⟨_, _, _, _, _, hW⟩ => by
      cases b <;> simp [SafeAll, Safe, fits_one hW.pre.wpos, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨_, h2⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hc2
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have h12 := detBT_seq h1 h2
    (fun c _ ⟨m0, r0, acc, new, k, hW⟩ _ => ⟨m0, r0, acc, new, k, b,
      hW.congr h13 (by simp [exec]) (fun _ _ h2' _ _ _ => by simp [exec, h2']), by simp [exec]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, hLT])
  exact ⟨g0, DetBT.of_detB_blockTouched hg0 (DetBT.len_eq h12 rfl).toBlockTouched⟩

private theorem wrConstK_detBT_pre (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool)
    (acc : List Bool) (o : ℕ) (hc : BlockAt p o (wrConstK w lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 20 (KWrPre w lenR acc 1) g (KWrPost 0 w lenR acc [b]) 20
      (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) := by
  obtain ⟨g, hok⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 b acc o hc
  obtain ⟨_, hdt⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hc
  exact ⟨g, DetBT.of_detB_blockTouched hok (hdt.toBlockTouched.mono
    (fun c _ hc' => ⟨c.data.mem, c.data.regs, acc, [], 0, kWrInv_init hc'⟩)
    (fun _ _ hc' => by rw [hc'.len]))⟩

private theorem wrConstSeqK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : ℕ), BlockAt p o (wrConstSeqK w lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (20 * bs.length) (KWrPre w lenR acc bs.length) g
        (KWrPost 0 w lenR acc bs) (20 * bs.length) (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length))
  | [], acc, o, hc =>
      let ⟨g0, hg0⟩ := wrConstSeqK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 [] acc o hc
      ⟨g0, DetBT.of_detB_blockTouched hg0 (simple_blockTouched [] hc rfl (fun _ _ _ => trivial))⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨g0, hg0⟩ := wrConstSeqK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 (b :: bs) acc o hc
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstK_length w lenR b o)
      obtain ⟨_, h10⟩ := wrConstK_detBT_pre (spec := spec) (w := w) (M := M) (p := p) lenR h13 b acc o hb1
      have h1 := h10.mono (Pre' := KWrPre w lenR acc (b :: bs).length)
        (B' := (fun c => c.data.regs rC + wordsFor w (acc.length + (b :: bs).length))) (fun _ hc' => kWrPre_mono hc' (by simp))
        (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
      obtain ⟨_, h2⟩ := wrConstSeqK_detBT lenR h13 bs (acc ++ [b]) (o + 20) hb2
      have h12 := detBT_seq h1 h2
        (fun _ _ hc' hq1 => kWrPre_after_post h13
          ((show (b :: bs).length = [b].length + bs.length by simp; omega) ▸ hc') hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by rw [hq1.2.2 rC (kKeep_rC h13)]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      exact ⟨g0, DetBT.of_detB_blockTouched hg0 (DetBT.len_eq h12 (by simp [List.length_cons]; omega)).toBlockTouched⟩

private def KNatInvLocal (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ)
    (r0 : Fin numRegs → ℕ) (acc : List Bool) (n j : ℕ) (c : RAMCfg numRegs) : Prop :=
  ∃ pre : List Bool, pre ++ natToBits (c.data.regs rN) = natToBits n ∧
    (natToBits (c.data.regs rN)).length = j ∧ c.data.regs rN ≤ n ∧ Fits w n ∧
    c.data.regs rSB = 0 ∧ KWrInv w lenR m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * j + 2) c

private theorem wrNatK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (n : ℕ)
    (acc : List Bool) (o : ℕ) (hn : Fits w n) (hc : BlockAt p o (wrNatK w lenR o)) :
    BlockTouched (spec := spec) w M p o 86
      (fun c => KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
  have hfl : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l; induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
  have hlen : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    rw [List.length_append, hfl]; simp
  obtain ⟨hc0, hrest⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rSB 0] ++
      (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR) ++
        (wrConstK w lenR false (o + 46) ++ wrConstK w lenR false (o + 66)))) from hc) rfl
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest (by simp [natBodyK_length] :
    (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR)).length = 45)
  rw [show o + 1 + 45 = o + 46 by omega] at hfin
  obtain ⟨hb1, hb2⟩ := blockAt_app hfin (wrConstK_length w lenR false (o + 46))
  rw [show o + 46 + 20 = o + 66 by omega] at hb2
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop; rw [natBodyK_length] at hbr hj
  suffices hP : ∃ g, DetBT (spec := spec) w M p o 86
      (fun c => KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (fun _ _ => True) (32 * (BitCodec.encode n).length + 40)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) from hP.choose_spec.toBlockTouched
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length) with hB₀
  set m0 := c0.data.mem; set r0 := c0.data.regs; set qb := o + 1 + 1
  obtain ⟨hB1, hBr1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
  obtain ⟨hB2, hBr2⟩ := blockAt_app hBr1 (rfl : ([RAMInstr.const rT 1, .bin .and rT rN rT]).length = 2)
  obtain ⟨hB3, hB4⟩ := blockAt_app (by simpa [Nat.add_assoc] using hBr2 :
    BlockAt p (qb + 22) (putBitK w lenR (qb + 22) ++ [.const rT 1, .bin .shiftRight rN rN rT]))
    (putBitK_length w lenR (qb + 22))
  obtain ⟨gC1, hC1⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true qb hB1
  obtain ⟨gP, hP0⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 22) hB3
  let andC : List (RAMInstr numRegs) := [.const rT 1, .bin .and rT rN rT]
  let shrC : List (RAMInstr numRegs) := [.const rT 1, .bin .shiftRight rN rN rT]
  let gBody : RAMCfg numRegs → RAMCfg numRegs := fun c => execs shrC (gP (execs andC (gC1 c)))
  have hLN : rN ≠ lenR := (lenR_ne h13 (by decide)).symm
  have hLSB : rSB ≠ lenR := (lenR_ne h13 (by decide)).symm
  have hBody : ∀ k, DetBT (spec := spec) w M p qb 43
      (KNatInvLocal w lenR m0 r0 acc n (k + 1)) gBody
      (fun _ c' => KNatInvLocal w lenR m0 r0 acc n k c') 43 (fun _ => B₀) := by
    intro k
    have hC1' := hC1.mono (Pre' := KNatInvLocal w lenR m0 r0 acc n (k + 1))
      (Q' := fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
        KWrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
      (B' := fun _ => B₀)
      (fun _ ⟨pre, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, pre.flatMap fun b => [true, b], 2 * k + 3,
        by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW⟩)
      (fun _ _ _ hq => hq)
      (fun _ _ ⟨pre, hf, hl, _, _, _, hW⟩ => by
        have := congrArg List.length hf; rw [List.length_append, hl] at this
        rw [hW.frame rC (kKeep_rC h13), hW.pre.len, List.length_append, hfl]; simp only [hB₀]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
    have hAnd := strK spec w M andC (qb + 20) 2 (Pre := fun _ => 0 < w) (B := fun _ => B₀) hB2
      (fun d hw0' => by
        have h1 := fits_one hw0'
        have hbit : Fits w (d.data.regs rN &&& 1) := by
          rw [and_one_bit]; split <;> [exact h1; exact fits_of_le_w (Nat.zero_le w)]
        simp only [andC, SafeAll, Safe, exec, set_regs, Function.update_self, RAMBinOp.eval, and_true]
        exact ⟨h1, hbit⟩)
      (fun _ _ => by simp [andC, InstrsTouchedBelow, InstrTouchedBelow])
    have hStep1 : ∀ {c} {pre : List Bool},
        KWrInv w lenR m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * (k + 1) + 2) c →
        c.data.regs rSB = 0 →
        (∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
          KWrInv w lenR m0 r0 acc (new ++ [true]) k (gC1 c) ∧
          ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → (gC1 c).data.regs i = c.data.regs i) →
        let d1 := execs andC (gC1 c)
        KWrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++ [true]) ((2 * k + 2) + 1) d1 ∧
        d1.data.regs rT = (if decide (c.data.regs rN % 2 = 1) then 1 else 0) ∧
        d1.data.regs rN = c.data.regs rN ∧ d1.data.regs rSB = 0 := by
      intro c pre hW hSB hqC1
      obtain ⟨hW1, hr1⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
        (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
      have hN1 : (gC1 c).data.regs rN = c.data.regs rN := hr1 rN (by decide) (by decide) (by decide) hLN
      have hSB1 : (gC1 c).data.regs rSB = 0 := (hr1 rSB (by decide) (by decide) (by decide) hLSB).trans hSB
      exact ⟨hW1.congr h13 (by simp [andC, exec]) (fun _ _ h2' _ _ _ => by simp [andC, exec, h2']),
        by simp [andC, exec, RAMBinOp.eval, hN1]; split <;> omega,
        by simp [andC, exec, hN1], by simp [andC, exec, hSB1]⟩
    have s1 := detBT_seq0 hC1' hAnd (fun _ _ ⟨_, _, _, _, _, _, hW⟩ _ => hW.pre.wpos)
    have s2 := detBT_seq s1 hP0
      (fun _ _ ⟨pre, _, _, _, _, hSB, hW⟩ ⟨hqC1, _⟩ =>
        let ⟨hW1', hT1, _, _⟩ := hStep1 hW hSB hqC1; ⟨m0, r0, acc, _, 2 * k + 2, _, hW1', hT1⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ ⟨pre, hf, hl, _, _, hSB, hW⟩ ⟨hqC1, _⟩ => by
        obtain ⟨hW1', _, _, _⟩ := hStep1 hW hSB hqC1
        have := congrArg List.length hf; rw [List.length_append, hl] at this
        rw [hW1'.frame rC (kKeep_rC h13), hW1'.pre.len, List.length_append, List.length_append,
          List.length_singleton, hfl]; simp only [hB₀]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have hShr := strK spec w M shrC (qb + 22 + 19) 2
      (Pre := fun d2 => 0 < w ∧ d2.data.regs rN ≤ n ∧ Fits w n) (B := fun _ => B₀) hB4
      (fun d2 ⟨hw0', hNle, hfN⟩ => by
        have hsh : Fits w (d2.data.regs rN >>> 1) := by
          rw [Nat.shiftRight_eq_div_pow]; exact fits_mono (le_trans (Nat.div_le_self _ _) hNle) hfN
        simp only [shrC, SafeAll, Safe, exec, set_regs, Function.update_self,
          Function.update_of_ne (by decide : rN ≠ rT), RAMBinOp.eval, and_true]
        exact ⟨fits_one hw0', hsh⟩)
      (fun _ _ => by simp [shrC, InstrsTouchedBelow, InstrTouchedBelow])
    have s3 := detBT_seq0 s2 hShr (fun _ _ ⟨_, _, _, hNle, hfN, hSB, hW⟩ ⟨⟨hqC1, _⟩, hqp⟩ => by
      obtain ⟨hW1', hT1, hN1, _⟩ := hStep1 hW hSB hqC1
      obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ (2 * k + 2) _ hW1' hT1
      exact ⟨hW.pre.wpos, ((hr2 rN (by decide) (by decide) (by decide) hLN).trans hN1) ▸ hNle, hfN⟩)
    refine DetBT.len_eq (s3.mono (fun _ h => h) (fun c _ hc' hq => ?_) (fun _ _ _ => le_rfl) (by omega)) (by omega)
    obtain ⟨pre, hcat, hjL, hNle, hfN, hSB, hW⟩ := hc'
    obtain ⟨hW1', hT1, hN1, hSB1⟩ := hStep1 hW hSB hq.1.1.1
    obtain ⟨hW2, hr2⟩ := hq.1.2 m0 r0 acc _ (2 * k + 2) _ hW1' hT1
    set d2 := gP (execs andC (gC1 c)); set d3 := execs shrC d2
    have hN2 : d2.data.regs rN = c.data.regs rN := (hr2 rN (by decide) (by decide) (by decide) hLN).trans hN1
    have hSB2 : d2.data.regs rSB = 0 := (hr2 rSB (by decide) (by decide) (by decide) hLSB).trans hSB1
    have hneN : c.data.regs rN ≠ 0 := fun h0 => by rw [h0, natToBits_eq_nil.mpr rfl] at hjL; simp at hjL
    have hstep := natToBits_ne hneN
    have hN3 : d3.data.regs rN = c.data.regs rN / 2 := by
      simp [d3, shrC, exec, RAMBinOp.eval, hN2, Nat.shiftRight_eq_div_pow]
    exact ⟨pre ++ [decide (c.data.regs rN % 2 = 1)],
      by rw [hN3, List.append_assoc, List.singleton_append, ← hstep]; exact hcat,
      by rw [hN3]; rw [hstep, List.length_cons] at hjL; omega,
      by rw [hN3]; omega, hfN, by simp [d3, shrC, exec, hSB2],
      (hW2.congr h13 (by simp [d3, shrC, exec]) (fun _ _ h2' _ h4' _ => by simp [d3, shrC, exec, h2', h4'])).new_eq
        (by simp [List.flatMap_append])⟩
  have hL := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 1) (lb := 43)
    (.eq rN rSB) (KNatInvLocal w lenR m0 r0 acc n) B₀ (gB := fun _ => gBody) (tB := fun _ => 43) hbr hj
    (fun _ _ _ ⟨pre, h1', h2', h3', h4', hSB, hW⟩ =>
      ⟨pre, h1', h2', h3', h4', hSB, hW.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, _, hl, _, _, hSB, _⟩ => by
      simp [condHolds, natToBits_eq_nil.mp (List.eq_nil_of_length_eq_zero hl), hSB])
    (fun _ c _ ⟨_, _, hl, _, _, hSB, _⟩ => by
      have h0 : c.data.regs rN ≠ 0 := fun h0 => by rw [h0, natToBits_eq_nil.mpr rfl] at hl; simp at hl
      simp [condHolds, h0, hSB])
    hBody (natToBits n).length
  have hInit := strK spec w M [RAMInstr.const rSB 0] o 1 (Pre := fun c => c = c0) (B := fun _ => B₀) hc0
    (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hIL := detBT_seq0 hInit hL (fun c _ ec _ => by
    subst c; dsimp only [r0] at hN; rw [hlen] at hpre
    exact ⟨[], by simp [exec, set_regs, hN], by simp [exec, set_regs, hN],
      by simp [exec, set_regs, hN], hn, by simp [exec, set_regs],
      (kWrInv_init hpre).congr h13 (by simp [exec]) (fun _ _ _ _ _ h5 => by simp [exec, set_regs, h5])⟩)
  obtain ⟨_, hF1⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 46) hb1
  obtain ⟨_, hF2⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 66) hb2
  have hIL1 := detBT_seq (DetBT.len_eq hIL rfl) hF1
    (fun _ _ _ ⟨_, _, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 1, hW⟩) (fun _ _ _ => le_rfl)
    (fun _ _ _ ⟨_, pre, hf, hl, _, _, _, hW⟩ => by
      have e : pre = natToBits n := by rw [List.eq_nil_of_length_eq_zero hl, List.append_nil] at hf; exact hf
      rw [hW.frame rC (kKeep_rC h13), hW.pre.len, List.length_append, hfl, e]; simp only [hB₀]
      exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
  have hIL2 := detBT_seq (DetBT.len_eq hIL1 rfl) hF2
    (fun _ _ _ ⟨⟨_, _, _, _, _, _, _, hW⟩, hq1⟩ => ⟨m0, r0, acc, _, 0, (hq1 m0 r0 acc _ 1 hW).1⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ ⟨⟨_, pre, hf, hl, _, _, _, hW⟩, hq1⟩ => by
      have a := (hq1 m0 r0 acc _ 1 hW).1
      have e : pre = natToBits n := by rw [List.eq_nil_of_length_eq_zero hl, List.append_nil] at hf; exact hf
      rw [a.frame rC (kKeep_rC h13), a.pre.len, List.length_append, List.length_append, hfl, e, List.length_singleton]
      simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
  exact ⟨_, DetBT.len_eq (hIL2.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => le_rfl) (by rw [loopTSum_const, hlen]; omega)) (by omega)⟩

private theorem rdBitKN_safe_local (hw0 : 0 < w) (c : RAMCfg numRegs)
    (hfit : Fits w (c.data.regs rN + c.data.regs rSB + 1)) :
    SafeAll w (rdBitK w rN rSB) c := by
  have hk : c.data.regs rSB % w < w := Nat.mod_lt _ hw0
  have hpk : 2 ^ (c.data.regs rSB % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hdiv : c.data.regs rSB / w ≤ c.data.regs rSB := Nat.div_le_self _ _
  unfold Fits at hfit
  simp +decide only [rdBitK, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, Fits, ite_true, ite_false, Nat.one_shiftLeft, and_true, true_and]
  exact ⟨Nat.lt_two_pow_self, lt_trans hk Nat.lt_two_pow_self, fits_one hw0, hpk, by omega, by omega,
    lt_of_le_of_lt Nat.and_le_right hpk,
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_right hpk), by omega⟩

private theorem rdBitKN_facts_local (c : RAMCfg numRegs) :
    (execs (rdBitK w rN rSB) c).data.mem = c.data.mem ∧
    (execs (rdBitK w rN rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w)
        then 1 else 0) ∧
    (execs (rdBitK w rN rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rD → i ≠ rSB →
      (execs (rdBitK w rN rSB) c).data.regs i = c.data.regs i :=
  ⟨by simp [rdBitK, exec],
   by simp [rdBitK, exec, RAMBinOp.eval, Nat.add_comm]; rw [← and_two_pow_div, Nat.one_shiftLeft],
   by simp [rdBitK, exec, RAMBinOp.eval], fun _ a b d e => by simp [rdBitK, exec, a, b, d, e]⟩

private def KBlobInvLocal (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ)
    (r0 : Fin numRegs → ℕ) (acc bs : List Bool) (hb hp x j : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  j ≤ bs.length ∧ c.data.regs rSB = bs.length - j ∧ c.data.regs rN = x + 1 ∧
    c.data.regs rD = bs.length ∧ BlobAt w m0 hb hp x bs ∧ hp ≤ r0 rC ∧
    Fits w (x + 1 + bs.length) ∧ KWrInv w lenR m0 r0 acc (bs.take (bs.length - j)) j c

private theorem wrBlobK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hb hp x : ℕ) (bs acc : List Bool) (o : ℕ) (hc : BlockAt p o (wrBlobK w lenR o)) :
    BlockTouched (spec := spec) w M p o 40
      (fun c => KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length))
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  obtain ⟨hpre, hloop⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK).length = 6)
  simp only [blobLenK, List.length_append, List.length_cons, List.length_nil] at hloop
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hblen : (blobBodyK w lenR (o + 6 + 1)).length = 32 := by
    simp [blobBodyK, rdBitK, blobLenK, putBitK_length]
  rw [hblen] at hbr hj
  suffices hP : ∃ g, DetBT (spec := spec) w M p o 40
      (fun c => KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (fun _ _ => True) (48 * bs.length + 16) (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) from hP.choose_spec.toBlockTouched
  refine detBT_point _ _ _ (fun c0 _ ⟨hwp, hN, hBl, hpC, hF⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + bs.length) with hB₀
  set m0 := c0.data.mem; set r0 := c0.data.regs; set qb := o + 6 + 1
  have hxlt : x + 1 + wordsFor w bs.length ≤ hp := hBl.2.2.1
  obtain ⟨hbR, hbRest⟩ := blockAt_app hbody (rfl : (rdBitK w rN rSB).length = 10)
  obtain ⟨hbP, hbL⟩ := blockAt_app hbRest (putBitK_length w lenR (qb + 10))
  obtain ⟨gP, h2⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 10) hbP
  let gB : RAMCfg numRegs → RAMCfg numRegs := fun c => execs blobLenK (gP (execs (rdBitK w rN rSB) c))
  have hLN : rN ≠ lenR := (lenR_ne h13 (by decide)).symm
  have hLSB : rSB ≠ lenR := (lenR_ne h13 (by decide)).symm
  have hBody : ∀ j, DetBT (spec := spec) w M p qb 32
      (KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1)) gB
      (fun _ c' => KBlobInvLocal w lenR m0 r0 acc bs hb hp x j c') 32 (fun _ => B₀) := by
    intro j
    have rdStep : ∀ c, KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1) c →
        SafeAll w (rdBitK w rN rSB) c ∧ InstrsTouchedBelow B₀ (rdBitK w rN rSB) c ∧
        KWrInv w lenR m0 r0 acc (bs.take (bs.length - (j + 1))) (j + 1) (execs (rdBitK w rN rSB) c) ∧
        (execs (rdBitK w rN rSB) c).data.regs rT = (if bs.getD (bs.length - (j + 1)) false then 1 else 0) ∧
        (execs (rdBitK w rN rSB) c).data.regs rSB = bs.length - j ∧
        (execs (rdBitK w rN rSB) c).data.regs rN = x + 1 := by
      intro c ⟨hj1, hSB, hN', _, hBl', _, hF', hW⟩
      have hilt' : bs.length - (j + 1) < bs.length := by omega
      obtain ⟨hM, hT, hSB', hR⟩ := rdBitKN_facts_local (w := w) c
      have hw0' := hW.pre.wpos; have hlt := wordsFor_lt hw0' hilt'
      have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) =
          bs.getD (bs.length - (j + 1)) false := by
        have e1 := ((bitsAt_zero_iff hw0' m0 (x + 1) bs).mpr hBl'.2.2.2) _ hilt'
        simp only [Nat.zero_add] at e1
        have hmem : c.data.mem (x + 1 + (bs.length - (j + 1)) / w) = m0 (x + 1 + (bs.length - (j + 1)) / w) := by
          rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
        rw [hN', hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt']; rfl
      exact ⟨rdBitKN_safe_local hw0' c (by rw [hN', hSB]; exact fits_mono (by omega) hF'),
        by simp [rdBitK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hN', hSB, hB₀]; omega,
        hW.congr h13 hM (fun i a b d _ e => hR i a b d e),
        by rw [hT, e2], by rw [hSB', hSB]; omega,
        by rw [hR rN (by decide) (by decide) (by decide) (by decide), hN']⟩
    have h1 := strK spec w M (rdBitK w rN rSB) qb 10
      (Pre := KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1)) (B := fun _ => B₀) hbR
      (fun c hc' => (rdStep c hc').1) (fun c hc' => (rdStep c hc').2.1)
    have s1 := detBT_seq h1 h2
      (fun c _ hc' _ => let ⟨_, _, hW1, hT1, _, _⟩ := rdStep c hc'; ⟨m0, r0, acc, _, j, _, hW1, hT1⟩)
      (fun _ _ _ => le_rfl)
      (fun c _ hc' _ => by
        have hj1 := hc'.1; obtain ⟨_, _, hW1, _, _, _⟩ := rdStep c hc'
        rw [hW1.frame rC (kKeep_rC h13), hW1.pre.len, List.length_append, List.length_take]
        simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have h3 := strK spec w M blobLenK (qb + 10 + 19) 3
      (Pre := fun d2 => 0 < w ∧ d2.data.regs rN = x + 1 ∧ Fits w (x + 1 + bs.length))
      (B := fun _ => B₀) hbL
      (fun _ ⟨hw0', hN2, hF'⟩ => by
        have hx' : Fits w x := fits_mono (by omega) hF'
        simp [blobLenK, SafeAll, Safe, exec, RAMBinOp.eval, hN2, fits_one hw0', hx'])
      (fun _ ⟨_, hN2, _⟩ => by
        simp [blobLenK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hN2, hB₀]; omega)
    have s2 := detBT_seq0 s1 h3 (fun c _ hc' ⟨_, hqp⟩ => by
      obtain ⟨_, _, hW1, hT1, _, hN1⟩ := rdStep c hc'
      obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ j _ hW1 hT1
      exact ⟨hc'.2.2.2.2.2.2.2.pre.wpos, (hr2 rN (by decide) (by decide) (by decide) hLN).trans hN1, hc'.2.2.2.2.2.2.1⟩)
    refine DetBT.len_eq (s2.mono (fun _ h => h) (fun c _ hc' hq => ?_) (fun _ _ _ => le_rfl) (by omega)) rfl
    have hBl' := hc'.2.2.2.2.1; have hpC' := hc'.2.2.2.2.2.1; have hF' := hc'.2.2.2.2.2.2.1; have hj1 := hc'.1
    obtain ⟨_, _, hW1, hT1, hSB1, hN1⟩ := rdStep c hc'
    obtain ⟨hW2, hr2⟩ := hq.1.2 m0 r0 acc _ j _ hW1 hT1
    set d2 := gP (execs (rdBitK w rN rSB) c); set d3 := execs blobLenK d2
    have hN2 : d2.data.regs rN = x + 1 := (hr2 rN (by decide) (by decide) (by decide) hLN).trans hN1
    have hSB2 : d2.data.regs rSB = bs.length - j := (hr2 rSB (by decide) (by decide) (by decide) hLSB).trans hSB1
    have hxMem : d2.data.mem x = bs.length := by rw [hW2.mem, writeWords_below _ _ _ (by omega)]; exact hBl'.1
    refine ⟨by omega, by simp [d3, blobLenK, exec, hSB2], by simp [d3, blobLenK, exec, hN2],
      by simp [d3, blobLenK, exec, RAMBinOp.eval, hN2, hxMem], hBl', hpC', hF', ?_⟩
    refine (hW2.congr (c' := d3) h13 rfl (fun _ _ _ h3' _ _ => by simp [d3, blobLenK, exec, h3'])).new_eq ?_
    rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]; congr 1; omega
  have hL := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 6) (lb := 32)
    (.eq rSB rD) (KBlobInvLocal w lenR m0 r0 acc bs hb hp x) B₀ (gB := fun _ => gB) (tB := fun _ => 32) hbr hj
    (fun _ _ _ ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ =>
      ⟨h1', h2', h3', h4', h5', h6', h7', h8'.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, hSB, _, hD, _⟩ => by simp [condHolds, hSB, hD])
    (fun _ _ _ ⟨_, hSB, _, hD, _⟩ => by simp only [condHolds, hSB, hD]; simp; omega)
    hBody bs.length
  have hA := strK spec w M ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK) o 6
    (Pre := fun c => c = c0) (B := fun _ => B₀) hpre
    (fun c ec => by
      subst c; dsimp only [r0] at hN
      have hx1 : Fits w (x + 1) := fits_mono (by omega) hF
      have hx0 : Fits w x := fits_mono (by omega) hF
      simp [blobLenK, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hN, fits_one hwp.wpos,
        fits_of_le_w (Nat.zero_le w), hx1, hx0])
    (fun c ec => by
      subst c; dsimp only [r0] at hN
      simp [blobLenK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hN, hB₀]; omega)
  have hAL := detBT_seq0 hA hL (fun c _ ec _ => by
    subst c; dsimp only [r0, m0] at hN hBl
    exact ⟨le_rfl, by simp [blobLenK, exec, set_regs],
      by simp [blobLenK, exec, set_regs, RAMBinOp.eval, hN],
      by simp [blobLenK, exec, set_regs, RAMBinOp.eval, hN, hBl.1], hBl, hpC, hF,
      ((kWrInv_init hwp).new_eq (by simp)).congr h13 (by simp [blobLenK, exec])
        (fun _ _ _ h3' h4' h5' => by simp [blobLenK, exec, set_regs, h3', h4', h5'])⟩)
  exact ⟨_, DetBT.len_eq (hAL.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => le_rfl) (by rw [loopTSum_const]; omega)) (by omega)⟩

private theorem isSimpleAll_append_local {r : ℕ} :
    ∀ (xs ys : List (RAMInstr r)), isSimpleAll (xs ++ ys) = (isSimpleAll xs && isSimpleAll ys)
  | [], _ => by simp [isSimpleAll]
  | x :: xs, ys => by simp [isSimpleAll, isSimpleAll_append_local xs ys, Bool.and_assoc]

private theorem navStepsK_isSimpleAll : ∀ π : List Bool, isSimpleAll (π.flatMap navStepK) = true
  | [] => rfl
  | b :: π => by
      simp only [List.flatMap_cons, isSimpleAll_append_local, navStepsK_isSimpleAll π]
      cases b <;> rfl

private theorem navStepsK_instrsTouchedBelow (H : ℕ) :
    ∀ (π : List Bool) (c : RAMCfg numRegs), NavIn c.data.mem H (c.data.regs rX) π →
      InstrsTouchedBelow H (π.flatMap navStepK) c
  | [], _, _ => trivial
  | false :: π, c, ⟨hlt, hrest⟩ =>
      ⟨by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt,
       navStepsK_instrsTouchedBelow H π (exec (.load rX rX) c) (by simpa [exec] using hrest)⟩
  | true :: π, c, ⟨hlt, hrest⟩ => by
      simp only [List.flatMap_cons, navStepK, instrsTouchedBelow_append]
      exact ⟨by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval]; simpa using hlt,
        navStepsK_instrsTouchedBelow H π (execs [.const rD 1, .bin .add rX rX rD, .load rX rX] c)
          (by simpa [exec, RAMBinOp.eval] using hrest)⟩

end KSerTouched

section KSerCombinatorsTouched

/-- Touched-address sidecar predicate for `KSerI lvl w enc lenR t π`: every newly touched word lies
strictly below `c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)`. -/
@[expose] def KSerIT {S : Sig} {lvl w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (KSerPre w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

theorem KSerIT.detBT {S : Sig} {lvl w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : KSerI lvl w enc lenR t π} (hA : KSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (KSerPre w enc lenR hb H R t v π acc (A.bits v).length) g
      (KWrPost lvl w lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) :=
  let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hA M p o hb H R v acc hc)⟩

variable {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private abbrev kBnd (w : ℕ) (acc : List Bool) (m : ℕ) (c : RAMCfg numRegs) : ℕ :=
  c.data.regs rC + wordsFor w (acc.length + m)

local notation "KPre" => KSerPre w enc lenR
local notation "KBnd(" acc "," m ")" => kBnd w acc m

private theorem blockTouched_after_navK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : ℕ} (hnav : BlockAt p o (navCodeK π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCodeK π).length) L
      (fun c => KPre hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (KBnd(acc, m))) :
    BlockTouched (spec := spec) w M p o ((navCodeK π).length + L)
      (KPre hb H R t v π acc m) (KBnd(acc, m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCodeK π) o hnav).mono'
    (Pre' := KPre hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCodeK_safe hc.wrPre.wpos hc.fitsH π c (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCodeK π)
    (Pre := KPre hb H R t v π acc m) (B := KBnd(acc, m)) hnav
    (by simp [navCodeK, isSimple, navStepsK_isSimpleAll π])
    (fun _ _ hc => InstrsTouchedBelow.mono (B := H)
      ⟨trivial, navStepsK_instrsTouchedBelow H π (exec (.copy rX rR) _) (by simpa [exec] using hc.root ▸ hc.navIn)⟩
      (le_trans hc.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1; obtain ⟨hm, hx, hr⟩ := navCodeK_facts π c
      have hrC := hr rC (by decide) (by decide)
      have hrL := hr lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
      exact ⟨⟨⟨⟨hc.wrPre.wpos, hm ▸ hrC ▸ hc.wrPre.words, hrL.trans hc.wrPre.len,
        hrC ▸ hc.wrPre.fit⟩, (hr rR (by decide) (by decide)).trans hc.root,
        hrC ▸ hc.hpLeC, hm ▸ hc.navIn, hm ▸ hc.repr⟩, by rw [hx, hm, hc.root]⟩, by simp [kBnd, hrC]⟩)).toBlockTouched

private theorem blockTouched_after_navCopyN {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : ℕ} {Mid : RAMCfg numRegs → Prop}
    (hnav : BlockAt p o (navCodeK π)) (hcp : BlockAt p (o + (navCodeK π).length) [.copy rN rX])
    (hB : BlockExitsTouched (spec := spec) w M p (o + (navCodeK π).length + 1) L Mid (KBnd(acc, m)))
    (hLink : ∀ c, KPre hb H R t v π acc m c → c.data.regs rX = navFrom c.data.mem R π →
      Mid (execs [.copy rN rX] c)) :
    BlockTouched (spec := spec) w M p o ((navCodeK π).length + (1 + L))
      (KPre hb H R t v π acc m) (KBnd(acc, m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rN rX] _ hcp).mono'
    (Pre' := fun c => KPre hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [.copy rN rX]
    (Pre := fun c => KPre hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := KBnd(acc, m)) hcp rfl (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  exact blockTouched_after_navK h13 hnav (blockExitsTouched_seq_of_left hSA hTA hB (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hc', hX⟩ _ ⟨e1, _⟩ => by subst e1; exact ⟨hLink c hc' hX, by simp [execs, exec, set_regs]⟩))

private theorem kserConstThen_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {lvl : ℕ} (h13 : 13 ≤ lenR.val) {hb H R : ℕ} {t x : Ty S} {v : t.denote} {π acc : List Bool}
    (dir bit : Bool) (X : KSerI lvl w enc lenR x (π ++ [dir])) (hX : KSerIT X) (xv : x.denote)
    (oArm : ℕ) (hArm : BlockAt p oArm (wrConstK w lenR bit oArm ++ X.code (oArm + 20)))
    (hSub : ∀ c, KPre hb H R t v π acc (1 + (X.bits xv).length) c →
      navFrom c.data.mem R π + (if dir then 2 else 1) ≤ H ∧
      Repr w enc hb H c.data.mem x xv (c.data.mem (navFrom c.data.mem R π + if dir then 1 else 0))) :
    ∃ g, DetBT (spec := spec) w M p oArm (20 + X.len)
      (KPre hb H R t v π acc (1 + (X.bits xv).length)) g
      (fun _ _ => True) (20 + X.time xv) (KBnd(acc, 1 + (X.bits xv).length)) := by
  obtain ⟨h1b, h2b⟩ := blockAt_app hArm (wrConstK_length w lenR bit _)
  obtain ⟨_, h10⟩ := wrConstK_detBT_pre (spec := spec) (w := w) (M := M) (p := p) lenR h13 bit acc _ h1b
  have h1' := h10.mono (Pre' := KPre hb H R t v π acc (1 + (X.bits xv).length))
    (B' := KBnd(acc, 1 + (X.bits xv).length))
    (fun _ hc' => kWrPre_mono hc'.wrPre (by omega)) (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
  obtain ⟨_, h2⟩ := hX.detBT (spec := spec) M p _ hb H R xv (acc ++ [bit]) h2b
  exact ⟨_, (detBT_seq h1' h2
    (fun c _ hc' hq1 => by
      obtain ⟨hxH, hr⟩ := hSub c hc'
      exact kSerPre_after_post h13
        (show KWrPre w lenR acc ([bit].length + (X.bits xv).length) _ from hc'.wrPre)
        hc'.root hc'.hpLeC (navIn_append _ _ _ _ dir hc'.navIn
          (by cases dir <;> (simp only [↓reduceIte, Bool.false_eq_true] at hxH; simp; omega)))
        (by rw [navFrom_append]; cases dir <;> simpa using hr) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [hq1.2.2 rC (kKeep_rC h13)]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).mono
    (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩

theorem KSerIT.liftLvl {l1 l2 : ℕ} (hl : l1 ≤ l2) {t : Ty S} {π : List Bool}
    {A : KSerI l1 w enc lenR t π} (hA : KSerIT A) : KSerIT (A.liftLvl hl) := hA

theorem KSerIT.toNSerI_t {lvl : ℕ} (hl : lvl ≤ 2) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t π} (hA : KSerIT A) :
    NSerIT (A.toNSerI hl h13) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hbA, hbR⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v acc hbA
  have h1' := h1.mono (Pre' := NSerPre w enc lenR hb H R t v π acc (A.bits v).length)
    (B' := KBnd(acc, (A.bits v).length))
    (fun _ hc' => ⟨⟨hc'.wrPre.wpos, hc'.wrPre.words, hc'.wrPre.len, hc'.wrPre.fit⟩,
      hc'.root, hc'.hpLeC, hc'.navIn, hc'.repr⟩)
    (fun _ _ _ hq => kWrPost_lift hl hq) (fun _ _ _ => le_rfl) le_rfl
  have h2 := strK spec w M
    [.const rONE 1, .const rZ 0, .const rWR w] (o + A.len) 3 (Pre := fun _ => 0 < w)
    (B := KBnd(acc, (A.bits v).length)) hbR
    (fun _ hw0' => by simp [SafeAll, Safe, fits_one hw0', fits_of_le_w (Nat.zero_le w), fits_of_le_w le_rfl])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  exact (detBT_seq h1' h2 (fun _ _ hc' _ => hc'.wrPre.wpos) (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by simp [kBnd, hq1.2.2 rC (kKeep_rC h13)])).toBlockTouched

theorem kserPrefixed_t {lvl : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : KSerI lvl w enc lenR t π} (hA : KSerIT A) :
    KSerIT (kserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeqK_length w lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeqK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  have h1' := h1.mono (Pre' := KPre hb H R t v π acc (pre ++ A.bits v).length)
    (B' := KBnd(acc, (pre ++ A.bits v).length))
    (fun _ hc' => kWrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 20 * pre.length) hb H R v (acc ++ pre) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => kSerPre_after_post h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [hq1.2.2 rC (kKeep_rC h13)]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

private theorem kserBool_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (kserBool (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app (show BlockAt p (o + (navCodeK π).length)
    ([RAMInstr.copy rT rX] ++ putBitK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hA := strK spec w M [RAMInstr.copy rT rX] _ 1
    (Pre := fun c => KPre hb H R .bool v π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := KBnd(acc, 1)) hc1 (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨_, hB⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  exact blockTouched_after_navK h13 hnav (DetBT.len_eq (detBT_seq hA hB
    (fun c _ ⟨hc', hX⟩ _ => by
      have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
      exact ⟨c.data.mem, c.data.regs, acc, [], 0, v,
        (kWrInv_init hc'.wrPre).congr h13 (by simp [exec]) (fun _ _ h2 _ _ _ => by simp [exec, h2]),
        by simp [exec, hX, hrep]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ ⟨hc', _⟩ _ => by simp [exec, hLT, hc'.wrPre.len])) (by decide)).toBlockExitsTouched

private theorem kserNat_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (kserNat (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app (show BlockAt p (o + (navCodeK π).length)
    ([RAMInstr.copy rN rX] ++ wrNatK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hTB : BlockExitsTouched (spec := spec) w M p (o + (navCodeK π).length + 1) 86
      (fun d => Fits w (v : ℕ) ∧ KWrPre w lenR acc (BitCodec.encode (v : ℕ)).length d ∧ d.data.regs rN = v)
      (KBnd(acc, (BitCodec.encode (v : ℕ)).length)) := by
    by_cases hfv : Fits w (v : ℕ)
    · obtain ⟨_, hg2⟩ := wrNatK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _ hfv hc2
      exact (DetBT.of_detB_blockTouched hg2
        (wrNatK_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _ hfv hc2)).toBlockExitsTouched.mono
        (fun _ _ h => h.2) (fun _ _ _ => le_rfl)
    · exact fun _ _ _ _ h _ => absurd h.1 hfv
  exact blockTouched_after_navCopyN h13 hnav hc1 hTB (fun c hc' hX => by
    obtain ⟨hval, hfitV⟩ : navFrom c.data.mem R π = v ∧ Fits w (v : ℕ) := hc'.repr
    have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
    exact ⟨hfitV, ⟨hc'.wrPre.wpos, by simpa [execs, exec] using hc'.wrPre.words,
      by simp [execs, exec, set_regs, hneL, hc'.wrPre.len], by simpa [execs, exec] using hc'.wrPre.fit⟩,
      by simp [execs, exec, set_regs, hX, hval]⟩)

private theorem kserBase_t (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    KSerIT (kserBase (S := S) (w := w) (enc := enc) h13 b π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app (show BlockAt p (o + (navCodeK π).length)
    ([RAMInstr.copy rN rX] ++ wrBlobK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hP2 : ∃ g2, DetBT (spec := spec) w M p (o + (navCodeK π).length + 1) 40
      (fun d => ∃ x, KWrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      g2 (fun _ _ => True) (48 * (enc b v).length + 16) (KBnd(acc, (enc b v).length)) := by
    refine detBT_point _ _ _ (fun d0 _ ⟨x, h1, h2, h3, h4, h5⟩ => ?_)
    obtain ⟨g, hg⟩ := wrBlobK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 hb H x (enc b v) acc _ hc2
    exact ⟨g, (DetBT.of_detB_blockTouched hg
      (wrBlobK_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR h13 hb H x (enc b v) acc _ hc2)).mono
      (fun _ ed => ed ▸ ⟨h1, h2, h3, h4, h5⟩) (fun _ _ _ _ _ => trivial) (fun _ _ ed => by rw [ed]) le_rfl⟩
  exact blockTouched_after_navCopyN h13 hnav hc1 hP2.choose_spec.toBlockExitsTouched (fun c hc' hX => by
    let x := navFrom c.data.mem R π
    obtain ⟨_, _, hBl⟩ : 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w c.data.mem hb H x (enc b v) := hc'.repr
    have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
    have hxH : x + 1 ≤ H := by have := hBl.2.2.1; omega
    have hHC := hc'.hpLeC
    exact ⟨x, ⟨hc'.wrPre.wpos, by simpa [execs, exec] using hc'.wrPre.words,
      by simp [execs, exec, set_regs, hneL, hc'.wrPre.len], by simpa [execs, exec] using hc'.wrPre.fit⟩,
      by simp [execs, exec, set_regs, hX, x], by simpa [execs, exec] using hBl, by simpa [execs, exec] using hHC,
      fits_mono (by omega) hc'.wrPre.fit⟩)

theorem kserProd_t {lvl : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSerIT A) (hB : KSerIT B) :
    KSerIT (kserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono (Pre' := KPre hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := KBnd(acc, (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      exact ⟨kWrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
    (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      exact kSerPre_after_post h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [hq1.2.2 rC (kKeep_rC h13)]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

theorem kserOpt_t {lvl : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSerIT A) :
    KSerIT (kserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hZ0, hite⟩ := blockAt_app (show BlockAt p (o + (navCodeK π).length)
    ([RAMInstr.const rD 0] ++ iteC (.eq rX rD) (o + (navCodeK π).length + 1)
      (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20))
      (fun o' => wrConstK w lenR false o')) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : ℕ := match v with | none => 1 | some a => 1 + (A.bits a).length
  have hSetZ := strK spec w M [RAMInstr.const rD 0] _ 1
    (Pre := fun c => KPre hb H R (.opt t) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := KBnd(acc, mBits)) hZ0 (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hSetPre : ∀ c, KPre hb H R (.opt t) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      KPre hb H R (.opt t) v π acc mBits (execs [.const rD 0] c) ∧
      (execs [.const rD 0] c).data.regs rX = navFrom c.data.mem R π ∧
      (execs [.const rD 0] c).data.regs rD = 0 := fun c hc' hX => by
    have hneL : lenR ≠ rD := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX], by simp [exec]⟩
  cases v with
  | none =>
      dsimp only [mBits] at *
      obtain ⟨_, h0⟩ := wrConstK_detBT_pre (spec := spec) (w := w) (M := M) (p := p) lenR h13 false acc _ hT
      have hI := detBT_ite_true (.eq rX rD)
        (Pre := fun c => KPre hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
        (B := KBnd(acc, 1)) hbr hj (DetBT.len_eq h0 (wrConstK_length _ _ _ _).symm)
        (fun _ _ ⟨hc', hX, hD0⟩ => by have hrep : navFrom _ R π = 0 := hc'.repr; simp [condHolds, hX, hD0, hrep])
        (fun _ _ ⟨hc', _⟩ => kWrPre_goto _ hc'.wrPre) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navK h13 hnav (DetBT.len_eq (detBT_seq hSetZ hI
        (fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX) (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec]))
        (by simp [wrConstK_length, A.code_length])).toBlockExitsTouched
  | some a =>
      dsimp only [mBits] at *
      obtain ⟨_, h12⟩ := kserConstThen_detBT (spec := spec) (t := .opt t) (v := some a) h13 false true A hA a _ hE
        (fun _ hc' => ⟨hc'.repr.2.2.1, hc'.repr.2.2.2⟩)
      have hI := detBT_ite_false (.eq rX rD)
        (Pre := fun c => KPre hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
        (B := KBnd(acc, 1 + (A.bits a).length)) hbr hj
        (DetBT.len_eq h12 (by simp [wrConstK_length, A.code_length]))
        (fun _ _ ⟨hc', hX, hD0⟩ => by have hpos : 0 < navFrom _ R π := hc'.repr.1; simp only [condHolds, decide_eq_false_iff_not, hX, hD0]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navK h13 hnav ((DetBT.len_eq (detBT_seq hSetZ hI
        (fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX) (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec]))
        (by simp [wrConstK_length, A.code_length])).toBlockExitsTouched.mono
        (fun _ _ ⟨hc', hX⟩ => ⟨hc'.mono (by simp [kserOpt]; omega), hX⟩)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp [kserOpt]; omega)) _))

private theorem kserSum_t {lvl : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [true])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSerIT A) (hB : KSerIT B) :
    KSerIT (kserSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCodeK π).length)
    ([RAMInstr.load rT rX, .const rD 0] ++ iteC (.eq rT rD) (o + (navCodeK π).length + 2)
      (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
      (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20))) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : ℕ := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
  have hLoad := strK spec w M [RAMInstr.load rT rX, .const rD 0] _ 2
    (Pre := fun c => KPre hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := KBnd(acc, mBits)) hL (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
    (fun c ⟨hc', hX⟩ => by
      have hH : navFrom c.data.mem R π < H := by cases v <;> (have := hc'.repr.2.2.1; omega)
      have := hc'.hpLeC; simp [kBnd, InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)
  have hLoadPre : ∀ c, KPre hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      KPre hb H R (.sum t u) v π acc mBits (execs [.load rT rX, .const rD 0] c) ∧
      (execs [.load rT rX, .const rD 0] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧
      (execs [.load rT rX, .const rD 0] c).data.regs rD = 0 := fun c hc' hX => by
    have hLT : lenR ≠ rT := lenR_ne h13 (by decide); have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hLT, hLD, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX], by simp [exec]⟩
  have hFinish : ∀ {gI tI}, DetBT (spec := spec) w M p (o + (navCodeK π).length + 2)
      ((wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
          B.code (o + (navCodeK π).length + 2 + 1 + 20)).length + 2 +
        (wrConstK w lenR false (o + (navCodeK π).length + 2 +
            (wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
              B.code (o + (navCodeK π).length + 2 + 1 + 20)).length + 2) ++
          A.code (o + (navCodeK π).length + 2 +
            (wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
              B.code (o + (navCodeK π).length + 2 + 1 + 20)).length + 2 + 20)).length)
      (fun c => KPre hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
      gI (fun _ _ => True) tI (KBnd(acc, mBits)) →
      mBits = ((kserSum h13 A B).bits v).length →
      BlockTouched (spec := spec) w M p o (kserSum h13 A B).len
        (KPre hb H R (.sum t u) v π acc ((kserSum h13 A B).bits v).length)
        (KBnd(acc, ((kserSum h13 A B).bits v).length)) :=
    fun hI hm => blockTouched_after_navK h13 hnav ((DetBT.len_eq (detBT_seq hLoad hI
      (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX) (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec]))
      (by simp [wrConstK_length, A.code_length, B.code_length])).toBlockExitsTouched.mono
      (fun _ _ ⟨hc', hX⟩ => ⟨hc'.mono (by omega), hX⟩)
      (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _))
  cases v with
  | inl a =>
      obtain ⟨_, h12⟩ := kserConstThen_detBT (spec := spec) (t := .sum t u) (v := .inl a) h13 true false A hA a _ hT (fun _ hc' => ⟨hc'.repr.2.2.1, hc'.repr.2.2.2.2⟩)
      exact hFinish (detBT_ite_true (.eq rT rD)
        (Pre := fun c => KPre hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
        (B := KBnd(acc, 1 + (A.bits a).length)) hbr hj
        (DetBT.len_eq h12 (by simp [wrConstK_length, A.code_length]))
        (fun _ _ ⟨hc', hT0, hD0⟩ => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, hD0, htag])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp [mBits, kserSum]; omega)
  | inr b =>
      obtain ⟨_, h12⟩ := kserConstThen_detBT (spec := spec) (t := .sum t u) (v := .inr b) h13 true true B hB b _ hE (fun _ hc' => ⟨hc'.repr.2.2.1, hc'.repr.2.2.2.2⟩)
      exact hFinish (detBT_ite_false (.eq rT rD)
        (Pre := fun c => KPre hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
        (B := KBnd(acc, 1 + (B.bits b).length)) hbr hj
        (DetBT.len_eq h12 (by simp [wrConstK_length, B.code_length]))
        (fun _ _ ⟨hc', hT0, hD0⟩ => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, hD0, htag])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp [mBits, kserSum]; omega)

private theorem cellPtr_step_local (mem : ℕ → ℕ) :
    ∀ (k p : ℕ), mem (cellPtr mem p k + 1) = cellPtr mem p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_step_local mem k (mem (p + 1))

private structure KListInv {S : Sig} {w : ℕ} (lvlOut : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (lenR sR sRem : Fin numRegs)
    {t : Ty S} (bits : t.denote → List Bool) (hb H R x : ℕ)
    (m0 : ℕ → ℕ) (r0 : Fin numRegs → ℕ) (acc : List Bool) (l : List t.denote) (j : ℕ)
    (c : RAMCfg numRegs) : Prop where
  hle : j ≤ l.length
  hx0 : 0 < x
  hxhb : hb ≤ x
  hxH : x + 2 ≤ H
  hm0x : m0 x = l.length
  hfL : Fits w l.length
  hHC0 : H ≤ r0 rC
  hr0R : r0 rR = R
  cells : ∀ k (hk : k < l.length),
    hb ≤ cellPtr m0 (m0 (x + 1)) k ∧ cellPtr m0 (m0 (x + 1)) k + 2 ≤ H ∧
    Repr w enc hb H m0 t (l.get ⟨k, hk⟩) (m0 (cellPtr m0 (m0 (x + 1)) k))
  hsR : c.data.regs sR = R
  hsRem : c.data.regs sRem = j
  hSB : c.data.regs rSB = 0
  hRcur : c.data.regs rR = cellPtr m0 (m0 (x + 1)) (l.length - j)
  wr : KWrPre w lenR (acc ++ (l.take (l.length - j)).flatMap fun a => true :: bits a)
    (((l.drop (l.length - j)).flatMap fun a => true :: bits a) ++ [false]).length c
  hmem : c.data.mem = writeWords m0 (r0 rC)
    (packBits w (acc ++ (l.take (l.length - j)).flatMap fun a => true :: bits a))
  frame : ∀ i, KKeep lvlOut lenR i → i ≠ rR → c.data.regs i = r0 i

private theorem kserListGen_t {lvlIn lvlOut : ℕ} (hlvl : lvlIn ≤ lvlOut)
    (sR sRem : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hsR_keep : KKeep lvlIn lenR sR) (hsRem_keep : KKeep lvlIn lenR sRem)
    (hs_ne : sR ≠ sRem)
    (hsR_disj : sR ≠ rR ∧ sR ≠ rC ∧ sR ≠ rX ∧ sR ≠ rT ∧ sR ≠ rD ∧ sR ≠ rN ∧ sR ≠ rSB ∧ sR ≠ lenR)
    (hsRem_disj : sRem ≠ rR ∧ sRem ≠ rC ∧ sRem ≠ rX ∧ sRem ≠ rT ∧ sRem ≠ rD ∧ sRem ≠ rN ∧
      sRem ≠ rSB ∧ sRem ≠ lenR)
    (hOut : ∀ i, KKeep lvlOut lenR i → KKeep lvlIn lenR i ∧ i ≠ sR ∧ i ≠ sRem)
    {t : Ty S} {E : KSerI lvlIn w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListGen hlvl sR sRem h13 hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut E π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  set o1 := o + (navCodeK π).length
  obtain ⟨hsetup, hrest1⟩ := blockAt_app (show BlockAt p o1
    ([.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] ++
      (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E) ++
        (wrConstK w lenR false (o1 + 6 + (E.len + 27)) ++ [.copy rR sR]))) from hrest0) rfl
  simp only [List.length_cons, List.length_nil] at hrest1
  obtain ⟨hloop, hepi⟩ := blockAt_app hrest1 (by simp [listBodyK_length] :
    (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E)).length = E.len + 27)
  obtain ⟨hfalse, hrestR⟩ := blockAt_app hepi (wrConstK_length w lenR false (o1 + 6 + (E.len + 27)))
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop; rw [listBodyK_length] at hbr hj
  have hAfter : ∃ gAfter, DetBT (spec := spec) w M p o1 (E.len + 54)
      (fun c => KSerPre w enc lenR hb H R (.list t) l π acc (kListBits E.bits l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      gAfter (fun _ _ => True) (6 + kListLoopT E.time l + 21)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (kListBits E.bits l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX⟩ => ?_)
    set m0 := c0.data.mem; set r0 := c0.data.regs
    set B₀ := r0 rC + wordsFor w (acc.length + (kListBits E.bits l).length) with hB₀
    let x := navFrom m0 R π
    let doneBits : ℕ → List Bool := fun k => (l.take k).flatMap fun a => true :: E.bits a
    let remBits : ℕ → List Bool := fun k => ((l.drop k).flatMap fun a => true :: E.bits a) ++ [false]
    have hBitsSplit : ∀ k ≤ l.length, doneBits k ++ remBits k = kListBits E.bits l := fun k _ => by
      rw [kListBits_eq_flatMap, ← List.append_assoc, ← List.flatMap_append, List.take_append_drop]
    let LInv := KListInv (w := w) lvlOut enc lenR sR sRem E.bits hb H R x m0 r0 acc l
    set qb := o1 + 6 + 1
    obtain ⟨hbT, hbRest1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
    obtain ⟨hbE, hbAdv⟩ := blockAt_app hbRest1 (E.code_length (qb + 20))
    have hBodyEx : ∀ j, ∃ gBj tBj, (∀ (hj : j < l.length), tBj = E.time l[l.length - (j + 1)] + 25) ∧
        DetBT (spec := spec) w M p qb (E.len + 25) (LInv (j + 1)) gBj (fun _ c' => LInv j c') tBj (fun _ => B₀) := by
      intro j
      by_cases hjlt : j < l.length
      swap
      · exact ⟨id, 0, fun h => absurd h hjlt,
          (detBT_vac (spec := spec) (w := w) (M := M) (p := p) _ (E.len + 25) 0 id
            (fun _ c' => LInv j c') (fun _ => B₀)).mono
            (fun _ hI => absurd (Nat.lt_of_succ_le hI.hle) hjlt)
            (fun _ _ hI _ => absurd (Nat.lt_of_succ_le hI.hle) hjlt)
            (fun _ _ hI => absurd (Nat.lt_of_succ_le hI.hle) hjlt) le_rfl⟩
      have hklt : l.length - (j + 1) < l.length := by omega
      set k := l.length - (j + 1); let elem := l[k]
      obtain ⟨gT0, hT1⟩ := wrConstK_detBT_pre (spec := spec) (w := w) (M := M) (p := p) lenR h13 true (acc ++ doneBits k) qb hbT
      obtain ⟨gE, hE1⟩ := hE.detBT (spec := spec) M p (qb + 20) hb H (cellPtr m0 (m0 (x + 1)) k) elem
        ((acc ++ doneBits k) ++ [true]) hbE
      have hbAdv' : BlockAt p (qb + (20 + E.len))
          [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] :=
        (show qb + 20 + E.len = qb + (20 + E.len) by omega) ▸ hbAdv
      have hRemSplit : remBits k = true :: (E.bits elem ++ remBits (k + 1)) := by
        dsimp only [remBits, elem]; rw [List.drop_eq_getElem_cons (show k < l.length from hklt)]
        simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
      have hDoneNext : doneBits (k + 1) = doneBits k ++ (true :: E.bits elem) := by
        dsimp only [doneBits, elem]
        rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hTotK : (acc ++ doneBits k).length + (remBits k).length = acc.length + (kListBits E.bits l).length := by
        have hb' := congrArg List.length (hBitsSplit k (by omega)); simp only [List.length_append] at hb' ⊢; omega
      have s1 := detBT_seq (hT1.mono (Pre' := LInv (j + 1))
        (Q' := fun c c' => LInv (j + 1) c ∧ KWrPost 0 w lenR (acc ++ doneBits k) [true] c c') (B' := fun _ => B₀)
        (fun _ hI => kWrPre_mono hI.wr (by change 1 ≤ (remBits k).length; rw [hRemSplit]; simp))
        (fun _ _ hI hq => ⟨hI, hq⟩)
        (fun _ _ hI => by
          rw [hI.frame rC (kKeep_rC h13) (by decide)]; simp only [hB₀]
          exact Nat.add_le_add_left (wordsFor_mono (by rw [← hTotK, hRemSplit]; simp)) _) le_rfl) hE1
        (fun c _ _ ⟨hI, hqT⟩ => by
          have hrC0 : c.data.regs rC = r0 rC := hI.frame rC (kKeep_rC h13) (by decide)
          have hrC1 : (gT0 c).data.regs rC = r0 rC := (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
          have hm1 : ∀ a < H, (gT0 c).data.mem a = m0 a := fun a ha => by
            have := hI.hHC0; rw [hqT.2.1, hrC0, hI.hmem, writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
          obtain ⟨_, hcur2, hrepK⟩ := hI.cells k hklt
          refine ⟨kWrPre_after_post h13 (kWrPre_mono hI.wr (by
            change [true].length + (E.bits elem).length ≤ (remBits k).length
            rw [hRemSplit]; simp only [List.length_cons, List.length_append, List.length_nil]; omega)) hqT,
            (hqT.2.2 rR (kKeep_rR h13)).trans hI.hRcur, hrC1 ▸ hI.hHC0, ⟨by simp; omega, trivial⟩, ?_⟩
          change Repr w enc hb H (gT0 c).data.mem t elem ((gT0 c).data.mem (cellPtr m0 (m0 (x + 1)) k))
          rw [hm1 _ (by omega)]
          exact Repr_stable (w := w) (enc := enc) (fun a _ ha => hm1 a ha) t elem _ (by simpa [elem] using hrepK))
        (fun _ _ _ => le_rfl)
        (fun _ _ _ ⟨hI, hqT⟩ => by
          rw [(hqT.2.2 rC (kKeep_rC h13)).trans (hI.frame rC (kKeep_rC h13) (by decide))]; simp only [hB₀]
          exact Nat.add_le_add_left (wordsFor_mono (by rw [← hTotK, hRemSplit]; simp; omega)) _)
      have hAdv := strK spec w M
        [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] (qb + (20 + E.len)) 5
        (Pre := fun d2 => 0 < w ∧ d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k ∧
          d2.data.regs sRem = j + 1 ∧ cellPtr m0 (m0 (x + 1)) k + 2 ≤ H ∧ H ≤ r0 rC ∧
          Fits w (cellPtr m0 (m0 (x + 1)) k + 1) ∧ Fits w j) (B := fun _ => B₀) hbAdv'
        (fun _ ⟨hw0', hrR2, hsRem2, _, _, hcur1, hjF⟩ => by
          simp only [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne hsRem_disj.1, Function.update_of_ne hsRem_disj.2.2.2.2.1,
            Function.update_of_ne (by decide : rR ≠ rD), Function.update_of_ne (by decide : rD ≠ rR),
            hrR2, hsRem2, Nat.add_sub_cancel, fits_one hw0', fits_of_le_w (Nat.zero_le w), hcur1, hjF, and_self])
        (fun _ ⟨_, hrR2, _, hcur2, hHC0, _, _⟩ => by
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hrR2, hB₀]; omega)
      have hStep2 : ∀ {c}, LInv (j + 1) c → KWrPost 0 w lenR (acc ++ doneBits k) [true] c (gT0 c) →
          KWrPost lvlIn w lenR ((acc ++ doneBits k) ++ [true]) (E.bits elem) (gT0 c) (gE (gT0 c)) →
          let d2 := gE (gT0 c)
          d2.data.regs rC = r0 rC ∧ d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k ∧
          d2.data.regs sR = R ∧ d2.data.regs sRem = j + 1 ∧
          d2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by
        intro c hI hqT hqE
        have hrC0 : c.data.regs rC = r0 rC := hI.frame rC (kKeep_rC h13) (by decide)
        have hrC1 : (gT0 c).data.regs rC = r0 rC := (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
        refine ⟨(hqE.2.2 rC (kKeep_rC h13)).trans hrC1,
          (hqE.2.2 rR (kKeep_rR h13)).trans ((hqT.2.2 rR (kKeep_rR h13)).trans hI.hRcur),
          (hqE.2.2 sR hsR_keep).trans ((hqT.2.2 sR (kKeep_anti (Nat.zero_le lvlIn) hsR_keep)).trans hI.hsR),
          (hqE.2.2 sRem hsRem_keep).trans ((hqT.2.2 sRem (kKeep_anti (Nat.zero_le lvlIn) hsRem_keep)).trans hI.hsRem), ?_⟩
        rw [hqE.2.1, hrC1, hqT.2.1, hrC0, hI.hmem]
        have hSub1 : (acc ++ doneBits k).length ≤ ((acc ++ doneBits k) ++ [true]).length := by simp
        have hSub2 : ((acc ++ doneBits k) ++ [true]).length ≤ (((acc ++ doneBits k) ++ [true]) ++ E.bits elem).length := by simp
        rw [writeWords_writeWords_le _ _ (packBits_length_mono hI.wr.wpos hSub2),
          writeWords_writeWords_le _ _ (packBits_length_mono hI.wr.wpos (le_trans hSub1 hSub2))]
        exact congrArg (writeWords m0 (r0 rC) ∘ packBits w) (by rw [hDoneNext]; simp [List.append_assoc])
      have s2 := detBT_seq0 s1 hAdv (fun _ _ _ ⟨⟨hI, hqT⟩, hqE⟩ => by
        obtain ⟨_, hrR2, _, hsRem2, _⟩ := hStep2 hI hqT hqE; obtain ⟨_, hcur2, _⟩ := hI.cells k hklt
        have := hI.frame rC (kKeep_rC h13) (by decide); have := hI.hHC0
        exact ⟨hI.wr.wpos, hrR2, hsRem2, hcur2, hI.hHC0, fits_mono (by omega) hI.wr.fit, fits_mono (by omega) hI.hfL⟩)
      refine ⟨_, E.time elem + 25, fun _ => rfl,
        DetBT.len_eq (s2.mono (fun _ h => h) (fun c _ _ ⟨⟨⟨hI, hqT⟩, hqE⟩, _⟩ => ?_) (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
      obtain ⟨hrC2, hrR2, hsR2, hsRem2, hMem2⟩ := hStep2 hI hqT hqE
      obtain ⟨_, hcur2, _⟩ := hI.cells k hklt; have hrC0 := hI.frame rC (kKeep_rC h13) (by decide)
      set d2 := gE (gT0 c)
      set d3 := execs [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] d2
      have hNextCell : d2.data.mem (cellPtr m0 (m0 (x + 1)) k + 1) = cellPtr m0 (m0 (x + 1)) (k + 1) := by
        have := hI.hHC0; rw [hMem2, writeWords_below _ _ _ (by omega)]; exact cellPtr_step_local m0 k (m0 (x + 1))
      have hk1 : l.length - j = k + 1 := by omega
      refine ⟨by omega, hI.hx0, hI.hxhb, hI.hxH, hI.hm0x, hI.hfL, hI.hHC0, hI.hr0R, hI.cells,
        by simp [d3, exec, set_regs, hsR_disj.2.2.2.2.1, hsR_disj.1, hs_ne, hsR_disj.2.2.2.2.2.2.1, hsR2],
        by simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.2.2.2.2.1, hsRem_disj.1, hsRem_disj.2.2.2.2.2.2.1, hsRem2],
        by simp [d3, exec, set_regs],
        by rw [hk1]; simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.1.symm, hrR2, hNextCell],
        ?_, by rw [hk1]; simpa [d3, exec] using hMem2, fun i hi hiR => ?_⟩
      · rw [hk1]
        have hL3 : d3.data.regs lenR = (acc ++ doneBits (k + 1)).length := by
          have hEq3 : d3.data.regs lenR = d2.data.regs lenR := by
            simp [d3, exec, set_regs, lenR_ne h13 (by decide : rD.val < 13),
              lenR_ne h13 (by decide : rR.val < 13), lenR_ne h13 (by decide : rSB.val < 13),
              hsRem_disj.2.2.2.2.2.2.2.symm]
          rw [hEq3, hqE.1, hDoneNext]; simp [List.append_assoc]
        have hC3 : d3.data.regs rC = r0 rC := by simp [d3, exec, set_regs, hsRem_disj.2.1.symm, hrC2]
        have hM3 : d3.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by simpa [d3, exec] using hMem2
        refine ⟨hI.wr.wpos, by rw [hM3, hC3]; exact wordsAt_writeWords _ _ _, hL3, ?_⟩
        rw [hC3]
        have hSum : (acc ++ doneBits (k + 1)).length + (remBits (k + 1)).length =
            (acc ++ doneBits k).length + (remBits k).length := by rw [hDoneNext, hRemSplit]; simp [List.length_append]; omega
        rw [Nat.add_assoc, hSum, ← Nat.add_assoc, ← hrC0]; exact hI.wr.fit
      · obtain ⟨hiIn, _, hiSRem⟩ := hOut i hi
        have h32 : d3.data.regs i = d2.data.regs i := by simp [d3, exec, hi.2.2.1, hiR, hiSRem, hi.2.2.2.2.1]
        rw [h32, hqE.2.2 i hiIn, hqT.2.2 i (kKeep_anti (Nat.zero_le lvlIn) hiIn), hI.frame i hi hiR]
    choose gBj tBj htBj_lt hBj using hBodyEx
    have hLoop := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p)
      (o := o1 + 6) (lb := E.len + 25) (.eq sRem rSB) LInv B₀ hbr hj
      (fun _ _ pc' hI => { hI with wr := kWrPre_goto pc' hI.wr })
      (fun _ _ hI => by simp [condHolds, hI.hsRem, hI.hSB])
      (fun _ _ _ hI => by simp [condHolds, hI.hsRem, hI.hSB]) hBj l.length
    have hLoopTime : loopTSum tBj l.length = kListLoopT E.time l := by
      have hdrop : ∀ j ≤ l.length, loopTSum tBj j = kListLoopT E.time (l.drop (l.length - j)) := fun j hjle => by
        induction j with
        | zero => simp [loopTSum, kListLoopT]
        | succ j ih =>
            have hd : l.drop (l.length - (j + 1)) = l[l.length - (j + 1)] :: l.drop (l.length - j) := by
              rw [show l.length - j = (l.length - (j + 1)) + 1 by omega]; exact List.drop_eq_getElem_cons (by omega)
            rw [loopTSum, htBj_lt j (Nat.lt_of_succ_le hjle), ih (by omega), hd, kListLoopT]
      simpa using hdrop l.length le_rfl
    have hSet := strK spec w M
      [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0]
      o1 6 (Pre := fun c => c = c0) (B := fun _ => B₀) hsetup
      (fun c ec => by
        subst c; obtain ⟨_, _, hxH, _⟩ := hc0.repr; dsimp only [r0, m0] at hX
        have hx1 : Fits w (navFrom c0.data.mem R π + 1) := fits_mono (by omega) hc0.fitsH
        simp [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm,
          hX, fits_one hc0.wrPre.wpos, fits_of_le_w (Nat.zero_le w), hx1])
      (fun c ec => by
        subst c; obtain ⟨_, _, hxH, _⟩ := hc0.repr; have := hc0.hpLeC; dsimp only [r0, m0] at hX hB₀
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm, hX, hB₀]; omega)
    have hSL := detBT_seq0 hSet hLoop (fun c _ ec _ => by
      subst c; dsimp only [r0, m0] at hX; obtain ⟨hx0, hxhb, hxH, hm0x, hfL, hCells⟩ := hc0.repr
      set cs := execs [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] c0
      have hLC : cs.data.regs lenR = acc.length := by
        simp [cs, exec, set_regs, hsR_disj.2.2.2.2.2.2.2.symm, hsRem_disj.2.2.2.2.2.2.2.symm,
          lenR_ne h13 (by decide : rD.val < 13), lenR_ne h13 (by decide : rX.val < 13),
          lenR_ne h13 (by decide : rR.val < 13), lenR_ne h13 (by decide : rSB.val < 13), hc0.wrPre.len]
      have hCC : cs.data.regs rC = c0.data.regs rC := by simp [cs, exec, set_regs, hsR_disj.2.1.symm, hsRem_disj.2.1.symm]
      refine ⟨le_rfl, hx0, hxhb, hxH, hm0x, hfL, hc0.hpLeC, hc0.root, hCells,
        by simp [cs, exec, set_regs, hs_ne, hsR_disj.2.2.2.2.1, hsR_disj.2.2.1, hsR_disj.1, hsR_disj.2.2.2.2.2.2.1, hc0.root],
        by simp [cs, exec, set_regs, hsRem_disj.2.2.2.2.1, hsRem_disj.2.2.1, hsRem_disj.1, hsRem_disj.2.2.2.2.2.2.1, hsR_disj.2.2.1.symm, hX, hm0x],
        by simp [cs, exec, set_regs],
        by simp [cs, exec, set_regs, RAMBinOp.eval, hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm, hX, cellPtr, x, m0],
        ?_, ?_, fun i hi hiR => by
          obtain ⟨_, hiSR, hiSRem⟩ := hOut i hi
          simp [cs, exec, set_regs, hiSR, hiSRem, hi.2.2.1, hi.1, hiR, hi.2.2.2.2.1, r0]⟩
      · simp only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil, List.drop_zero, ← kListBits_eq_flatMap]
        have hmCS : cs.data.mem = c0.data.mem := by simp [cs, exec]
        exact ⟨hc0.wrPre.wpos, by rw [hmCS, hCC]; exact hc0.wrPre.words, hLC, by rw [hCC]; exact hc0.wrPre.fit⟩
      · simp only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
        simpa [cs, exec] using (writeWords_self hc0.wrPre.words).symm)
    obtain ⟨_, hF⟩ := wrConstK_detBT_pre (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
      (acc ++ doneBits l.length) (o1 + (6 + (E.len + 27))) (by simpa [Nat.add_assoc] using hfalse)
    have hRestR := strK spec w M
      [RAMInstr.copy rR sR] (o1 + ((6 + (E.len + 27)) + 20)) 1 (Pre := fun _ => True) (B := fun _ => B₀)
      (by simpa [Nat.add_assoc] using hrestR) (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
    have hSLF := detBT_seq (DetBT.len_eq hSL (by omega : 6 + (E.len + 25 + 2) = 6 + (E.len + 27))) hF
      (fun _ _ _ ⟨_, hI0⟩ => kWrPre_mono (by simpa only [Nat.sub_zero] using hI0.wr) (by simp))
      (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨_, hI0⟩ => by
        rw [hI0.frame rC (kKeep_rC h13) (by decide)]; simp only [hB₀]
        have hBitsEq : (acc ++ doneBits l.length) ++ [false] = acc ++ kListBits E.bits l := by
          rw [List.append_assoc, kListBits_eq_flatMap]; simp [doneBits]
        exact Nat.add_le_add_left (wordsFor_mono (by
          have hb' := congrArg List.length hBitsEq; simp only [List.length_append, List.length_singleton] at hb' ⊢; omega)) _)
    exact ⟨_, DetBT.len_eq ((detBT_seq0 hSLF hRestR (fun _ _ _ _ => trivial)).mono
      (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by rw [hLoopTime])) (by omega)⟩
  exact blockTouched_after_navK h13 hnav hAfter.choose_spec.toBlockExitsTouched

theorem kserListInner_t (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 0 w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListInner h13 E π) :=
  kserListGen_t (Nat.zero_le 1) rWR rI h13 (kKeep0_rWR h13) (kKeep0_rI h13) (by decide) _ _ _ hE π

theorem kserListOuter_t (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 1 w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListOuter h13 E π) :=
  kserListGen_t (by decide : 1 ≤ 2) rONE rZ h13 (kKeep1_rONE h13) (kKeep1_rZ h13) (by decide) _ _ _ hE π

theorem kFlatSer_t (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool),
      KSerIT (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base b, _, π => kserBase_t h13 b π
  | .unit, _, _ => fun _ _ _ _ _ _ _ _ hc => simple_blockTouched [] hc rfl (fun _ _ _ => trivial)
  | .bool, _, π => kserBool_t h13 π
  | .nat, _, π => kserNat_t h13 π
  | .opt t, h, π => kserOpt_t h13 (kFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      kserProd_t h13 (kFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (kFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      kserSum_t h13 (kFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (kFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

end KSerCombinatorsTouched

/-! ## §2. `RAMPhaseRawHaltsAt` & Multi-Phase Touched Upgraders -/

section RawHaltsUpgraders

section RawSpec
variable {ι : Type} (spec : OracleSpec ι)
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Per-query answer-bounded phase halting along `supportWhere (ShortAnsAt spec ansW)` **without**
the `c.touched.card ≤ S` clause (upgraded to `RAMPhaseHaltsAt` / `RAMPhaseHaltsStepAt` once
`∀ a ∈ c.touched, a < B` and `B ≤ S` are discharged). -/
@[expose] def RAMPhaseRawHaltsAt {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (T Q : ℕ)
    (ansW : spec.Domain → ℕ)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ v ∈ supportWhere (ShortAnsAt spec ansW) (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, v = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ post out ⟨c.data, c.touched⟩

theorem ramPhaseRawHaltsAt_to_ramPhaseHaltsAt {r w T Q B bankSize : ℕ} {M : RAMMacros}
    {ansW : spec.Domain → ℕ} {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hB : B ≤ bankSize) (hRaw : RAMPhaseRawHaltsAt spec w M p T Q ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w M p T snap bs) → ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsAt spec w M p T Q bankSize ansW post snap bs := by
  intro o ho; rw [supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, ht, hq, hp⟩ := hRaw o ho
  exact ⟨out, c, rfl, ht, hq, touched_card_le_of_lt (hTch ho) hB, hp⟩

theorem ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt {r w T Q B bankSize : ℕ}
    {ansW : spec.Domain → ℕ} {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w) (hNE : ShortAnsNonemptyAt spec ansW) (hB : B ≤ bankSize)
    (hRaw : RAMPhaseRawHaltsAt spec w RAMMacros.none p T Q ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) → ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p T Q bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs :=
  ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE hB
    (ramPhaseRawHaltsAt_to_ramPhaseHaltsAt spec hB hRaw hTch) hTch

end RawSpec

theorem ramPhaseRawHaltsAt_wireIso {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso S₀ S') {r w T Q : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {ansW : S'.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseRawHaltsAt S₀ w M p T Q (ansW ∘ e.toQ) post snap bs) :
    RAMPhaseRawHaltsAt S' w M p T Q ansW post snap bs := by
  intro o ho; rw [ramRunPhase_transport e] at ho
  exact h o (supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt S' ansW)
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ ho)

section PhaseOKGUpgraders
variable {S₀ : Sig} {O : Ops S₀} {ι ιW : Type} {T₀ : OracleSpec ι} {I : Iface S₀ T₀}
  {W : OracleSpec ιW} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

theorem ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel) (hQfit : compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, s) (m v) → post out s) :
    RAMPhaseRawHaltsAt W w M p fuel Q ansW post snap bs :=
  ramPhaseRawHaltsAt_wireIso e fun o ho =>
    let ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w M enc Ans Q_dom p fuel snap bs cm ρ m Rel hOK hQfit
        (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
    ⟨out, c, hsome, htime, hq.trans hQ, hPost out ⟨c.data, c.touched⟩ v hvW hvg hrel⟩

theorem ramPhaseRawHaltsAt_of_phaseOKG_wireIso
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, s) (m v) → post out s) :
    RAMPhaseRawHaltsAt W w M p fuel Q ansW post snap bs :=
  ramPhaseRawHaltsAt_wireIso e fun o ho =>
    let ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
      phaseOKG_where_halts_queries w M enc Ans p fuel snap bs cm ρ m Rel hOK
        (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
    ⟨out, c, hsome, htime, hq.trans hQ, hPost out ⟨c.data, c.touched⟩ v hvW hvg hrel⟩

end PhaseOKGUpgraders

theorem nativeRC_phases_haltStep_of_raw_halts {ιW : Type} (W_chal : OracleSpec ιW)
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {w B bankSize qFuel : ℕ} {ansW : W_chal.Domain → ℕ}
    (hw : 0 < w) (hNE : ShortAnsNonemptyAt W_chal ansW) (hB : B ≤ bankSize)
    {pInit pHandle pFinish : RAMProgram numRegs}
    {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
    {St : Type} {Inv : ℕ → RAMSnapshot numRegs → St → Prop}
    {PostInit : List Bool → St → Prop} {Q_in : List Bool → Prop}
    {PostStep : List Bool → List Bool → St → St → Prop}
    {InFin : List Bool → Prop} {PostFin : List Bool → St → List Bool → Prop}
    {bsInit : List Bool}
    (hInitH : RAMPhaseRawHaltsAt W_chal w RAMMacros.none pInit tInit qInit ansW
      (fun out snap => ∃ s, PostInit out s ∧ Inv qFuel snap s) (RAMSnapshot.empty numRegs) bsInit)
    (hInitT : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pInit tInit (RAMSnapshot.empty numRegs) bsInit) →
      ∀ a ∈ c_end.touched, a < B)
    (hStepH : ∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv (n + 1) snap s) {bs : List Bool} (_hq : Q_in bs),
      RAMPhaseRawHaltsAt W_chal w RAMMacros.none pHandle tHandle qHandle ansW
        (fun out snap' => ∃ s', PostStep bs out s s' ∧ Inv n snap' s') snap bs)
    (hStepT : ∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv (n + 1) snap s) (_htch : ∀ a ∈ snap.touched, a < B)
        {bs : List Bool} (_hq : Q_in bs) {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pHandle tHandle snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hFinH : ∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv n snap s) {bs : List Bool} (_hb : InFin bs),
      RAMPhaseRawHaltsAt W_chal w RAMMacros.none pFinish tFinish qFinish ansW
        (fun out _ => PostFin bs s out) snap bs)
    (hFinT : ∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv n snap s) (_htch : ∀ a ∈ snap.touched, a < B)
        {bs : List Bool} (_hb : InFin bs) {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pFinish tFinish snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    let InvT := fun n snap s => Inv n snap s ∧ ∀ a ∈ snap.touched, a < B
    RAMPhaseHaltsStepAt W_chal w pInit tInit qInit bankSize ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap => ∃ s, PostInit out s ∧ InvT qFuel snap s) (RAMSnapshot.empty numRegs) bsInit ∧
    (∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinvT : InvT (n + 1) snap s) {bs : List Bool} (_hq : Q_in bs),
      RAMPhaseHaltsStepAt W_chal w pHandle tHandle qHandle bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT n snap' s') snap bs) ∧
    (∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinvT : InvT n snap s) {bs : List Bool} (_hb : InFin bs),
      RAMPhaseHaltsStepAt W_chal w pFinish tFinish qFinish bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize) (fun out _ => PostFin bs s out) snap bs) :=
  ⟨ramPhaseHaltsStepAt_mono_post_sess W_chal (fun _ _ ⟨⟨s, hp, hi⟩, ht⟩ => ⟨s, hp, hi, ht⟩)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB hInitH hInitT),
   fun {_} hn {_ _} ⟨hinv, htch⟩ {_} hq =>
      ramPhaseHaltsStepAt_mono_post_sess W_chal (fun _ _ ⟨⟨s', hp, hi⟩, ht⟩ => ⟨s', hp, hi, ht⟩)
        (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB (hStepH hn hinv hq) (hStepT hn hinv htch hq)),
   fun {_} hn {_ _} ⟨hinv, htch⟩ {_} hb =>
      ramPhaseHaltsStepAt_mono_post_sess W_chal (fun _ _ ⟨hp, _⟩ => hp)
        (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB (hFinH hn hinv hb) (hFinT hn hinv htch hb))⟩

end RawHaltsUpgraders

end Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
