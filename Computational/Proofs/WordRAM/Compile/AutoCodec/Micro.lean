/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-!
# Composable `DetB` Word-RAM Micro-Template & Continuation WP Engine (`AutoCodec/Micro`)

Untrusted, proof-only, `std3`-axiom-clean foundational engine for `Compile/AutoCodec/**` and
`Compile/Templates/**`, delegating shared frame, syntactic register/store, `SmallP`, and block
combinators to `RamSymExec.{DetBT4,SymExec}` and providing the continuation-style `DetAt` WP engine,
shared BitVec-64 varint helpers, and `micro_simp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries
  execs_cons execs_nil AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight
  det_seq det_ite_true det_ite_false det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)

/-! ## §1. Re-exported `DetBT4` / `SymExec` Frame, Register, `SmallP`, & Block Combinators -/

abbrev fits64 := @RamSymExec.DetBT4.fits64
abbrev ramData_mk_regs := @RamSymExec.DetBT4.ramData_mk_regs
abbrev ramData_mk_mem := @RamSymExec.DetBT4.ramData_mk_mem
abbrev upd_self_eq := @RamSymExec.DetBT4.upd_self_eq
abbrev upd_ne_eq := @RamSymExec.DetBT4.upd_ne_eq
abbrev repr_upd_outside := @RamSymExec.DetBT4.repr_upd_outside
abbrev repr_congr_val := @RamSymExec.DetBT4.repr_congr_val

abbrev writesReg := @RamSymExec.SymExec.writesReg
abbrev isStore := @RamSymExec.SymExec.isStore
abbrev NoStore := @RamSymExec.SymExec.NoStore
abbrev AvoidRegs := @RamSymExec.SymExec.AvoidRegs
abbrev OnlyWrites := @RamSymExec.SymExec.OnlyWrites

/-- `true` iff `is` has no `store` and writes no register in `avoid`. -/
@[expose] def RegOnlyAvoid {r : Nat} (avoid : List (Fin r)) (is : List (RAMInstr r)) : Bool :=
  NoStore is && AvoidRegs avoid is

abbrev exec_noStore := @RamSymExec.SymExec.exec_noStore
abbrev execs_noStore := @RamSymExec.SymExec.execs_noStore
abbrev exec_avoidRegs := @RamSymExec.SymExec.exec_avoidRegs
abbrev execs_avoidRegs := @RamSymExec.SymExec.execs_avoidRegs
abbrev execs_avoidReg := @RamSymExec.SymExec.execs_avoidReg
abbrev exec_onlyWrites := @RamSymExec.SymExec.exec_onlyWrites
abbrev execs_onlyWrites := @RamSymExec.SymExec.execs_onlyWrites

theorem execs_regOnly {r : Nat} (avoid : List (Fin r)) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : RegOnlyAvoid avoid is = true) :
    (execs is c).data.mem = c.data.mem ∧ ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x := by
  simp only [RegOnlyAvoid, Bool.and_eq_true] at h
  exact ⟨execs_noStore is c h.1, execs_avoidRegs avoid is c h.2⟩

abbrev maxField := @RamSymExec.DetBT4.maxField
abbrev maxFields := @RamSymExec.DetBT4.maxFields
abbrev smallF_of_maxField_le := @RamSymExec.DetBT4.smallF_of_maxField_le
abbrev smallP_of_maxFields_le := @RamSymExec.DetBT4.smallP_of_maxFields_le
abbrev smallP_of_maxFields_trans := @RamSymExec.DetBT4.smallP_of_maxFields_trans
abbrev smallP_mono := @RamSymExec.DetBT4.smallP_mono

/-- Relocatable `if cnd then t else e` Word-RAM block placed at offset `o`. -/
@[expose] def iteCode (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  .branch cnd (o + e.length + 2) :: (e ++ (.jump (o + (e.length + 2 + t.length)) :: t))

@[simp] theorem iteCode_length (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    (iteCode cnd e t o).length = e.length + 2 + t.length :=
  RamSymExec.DetBT4.iteBlk_length cnd e t o

theorem blkSplit {p : RAMProgram numRegs} {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  RamSymExec.DetBT4.blockAt_split h ho

theorem loopParts {p : RAMProgram numRegs} (lb : Nat) {cnd : RAMCond numRegs}
    {body : List (RAMInstr numRegs)} {oL : Nat}
    (hb : BlockAt p oL (.branch cnd (oL + lb + 2) :: (body ++ [.jump oL])))
    (hlb : body.length = lb := by simp) :
    p[oL]? = some (.branch cnd (oL + lb + 2)) ∧
    BlockAt p (oL + 1) body ∧
    p[oL + 1 + lb]? = some (.jump oL) := by
  subst hlb; exact RamSymExec.DetBT4.blockAt_whileBlk_parts hb

/-! ## §2. Continuation-Style Weakest-Precondition Engine (`DetAt`) & `DetB` Combinators -/

section DetEngine

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Weakest-precondition continuation judgment for a deterministic Word-RAM block `p[o .. o+L)`
starting from concrete configuration `c` and ending in any configuration satisfying `Post` within
`T` steps. -/
abbrev DetAt (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (o L : Nat)
    (c : RAMCfg numRegs) (Post : RAMCfg numRegs → Prop) (T : Nat) : Prop :=
  ∃ g, DetB (spec := spec) w M p o L (fun s => s = c) g (fun _ c' => Post c') T

theorem detStraightLen (code : List (RAMInstr numRegs)) (o len : Nat)
    (hb : BlockAt p o code) (hlen : code.length = len := by simp) :
    DetB (spec := spec) w M p o len (SafeAll w code) (execs code) (fun _ _ => True) len := by
  subst hlen; exact det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb

theorem detSeqEx {o la lb oB l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p oB lb Mid gB (fun _ c'' => Post c'') tB)
    (ho : o + la = oB := by omega)
    (hl : la + lb = l := by first | rfl | omega)
    (ht : tA + tB ≤ t := by first | exact Nat.le_refl _ | omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t := by
  subst ho; subst hl; obtain ⟨gA, hgA⟩ := hA; obtain ⟨gB, hgB⟩ := hB
  exact ⟨_, (det_seq hgA hgB (fun _ _ _ h => h)).mono' (fun _ h => h) (fun _ _ _ h => h.2) ht⟩

/-- Enter `DetAt` WP mode from any relational `∃ g, DetB w M p o L Pre g Q T` goal. -/
theorem detAt_intro {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, Pre c → DetAt (spec := spec) w M p o L c (Q c) T) :
    ∃ g, DetB (spec := spec) w M p o L Pre g Q T :=
  det_param Pre id (fun c0 s => Pre s ∧ s = c0) Q (fun _ hc => ⟨hc, rfl⟩) fun c0 => by
    by_cases hP : Pre c0
    · obtain ⟨g, hg⟩ := h c0 hP
      exact ⟨g, hg.mono' (fun _ hs => hs.2) (fun _ _ ⟨_, hsc⟩ hq _ => hsc ▸ hq) le_rfl⟩
    · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o L T id
        (fun _ _ => False)).mono' (fun _ ⟨hPs, hsc⟩ => hP (hsc ▸ hPs)) (fun _ _ _ h => h.elim) le_rfl⟩

theorem detAt_mono {o L L' T T' : Nat} {c : RAMCfg numRegs} {Post Post' : RAMCfg numRegs → Prop}
    (h : DetAt (spec := spec) w M p o L c Post T)
    (hPost : ∀ c', Post c' → Post' c')
    (hL : L = L' := by omega) (hT : T ≤ T' := by omega) :
    DetAt (spec := spec) w M p o L' c Post' T' := by
  subst hL; obtain ⟨g, hg⟩ := h
  exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq => hPost _ hq) hT⟩

theorem detAt_reidx {o o' L L' T T' : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (h : DetAt (spec := spec) w M p o' L' c Post T')
    (ho : o = o' := by omega) (hL : L = L' := by omega) (hT : T' ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho; subst hL; exact detAt_mono h (fun _ h => h) rfl hT

/-- Terminal loop-exit step on `DetAt`. -/
theorem detAt_loop_done {o lb L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hcnd : condHolds c cnd = true) (hPost : Post (goto c (o + lb + 2)))
    (hL : lb + 2 = L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; refine ⟨fun s => goto s (o + lb + 2), det_of ?_⟩
  have hB0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun s => s.pc = o ∧ s = c)
    (Post' := fun _ c' => c'.pc = o + (lb + 2) ∧ Post c') (fun _ h => h.1)
    (fun s c' ⟨_, hsc⟩ hc' => by
      subst hsc; simp only [hcnd, ↓reduceIte] at hc'; subst hc'; exact ⟨by simp [goto]; omega, hPost⟩)
    hT
  exact (CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ hB0
    (fun _ _ _ ⟨hpc', _⟩ => by simp only [InR]; omega)).congr_f
    fun s ⟨_, hsc⟩ => by subst hsc; simp [hcnd]

/-- Single-iteration loop unfolding step on `DetAt`. -/
theorem detAt_loop_step {o lb L tB T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + 1 + lb]? = some (.jump o)) (hcnd : condHolds c cnd = false)
    (hBody : DetAt (spec := spec) w M p (o + 1) lb (goto c (o + 1))
      (fun c1 => DetAt (spec := spec) w M p o (lb + 2) (goto c1 o) Post (T - (tB + 2))) tB)
    (hL : lb + 2 = L := by omega) (hT : tB + 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; obtain ⟨gB, hgB⟩ := hBody
  obtain ⟨gR, hgR⟩ := detAt_intro (spec := spec) (w := w) (M := M) (p := p) (o := o)
    (L := lb + 2) (T := T - (tB + 2))
    (Pre := fun s => DetAt (spec := spec) w M p o (lb + 2) s Post (T - (tB + 2)))
    (Q := fun _ c2 => Post c2) (fun _ hs => hs)
  refine ⟨fun s => gR (goto (gB (goto s (o + 1))) o), det_of ?_⟩
  have hBJ := jumpAfter (hgB.mono (fun _ h => h) (fun _ _ _ h => And.intro h.1 h.2.2) le_rfl) hjmp
    (by simp only [InR]; omega)
  have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ
    (hgR.mono (fun _ h => h) (fun _ _ _ h => And.intro h.1 h.2.2) le_rfl)
    (fun _ _ _ h => by obtain ⟨h1, _, h2, rfl⟩ := h; exact ⟨h1, h2⟩)
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun s => s.pc = o ∧ s = c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  exact ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC (by
      rintro s _ ⟨_, rfl⟩ rfl; rw [hcnd]; exact ⟨by simp [goto], rfl⟩)).congr_f (by
      rintro s ⟨_, rfl⟩; simp [hcnd, obind_pure_some])).mono (fun _ h => h)
    (by rintro _ _ _ ⟨_, -, _, -, h⟩; exact h) (by omega)

theorem detAt_rawIte_true {o le lt L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = true)
    (hT : DetAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2)) Post (T - 2))
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; obtain ⟨gT, hgT⟩ := hT
  exact ⟨_, (det_ite_true cnd hbr hj hgT (fun _ _ hs => by rwa [hs]) (fun _ _ hs => by rw [hs])).mono'
    (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

theorem detAt_rawIte_false {o le lt L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = false)
    (hE : DetAt (spec := spec) w M p (o + 1) le (goto c (o + 1))
      (fun c' => Post (goto c' (o + (le + 2 + lt)))) (T - 2))
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; obtain ⟨gE, hgE⟩ := hE
  exact ⟨_, (det_ite_false cnd hbr hj hgE (fun _ _ hs => by rwa [hs]) (fun _ _ hs => by rw [hs])).mono'
    (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

theorem detWhileEx {α : Type} {oL lb : Nat} (cnd : RAMCond numRegs)
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hdone : ∀ a, meas a = 0 → 1 ≤ cost a ∧ ∀ c, c.pc = oL → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = oL → St a c → condHolds c cnd = false) ∧
      ∃ a' tB gB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        DetB (spec := spec) w M p (oL + 1) lb (St a) gB (fun _ c' => St a' c') tB)
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      ∃ g, DetB (spec := spec) w M p oL (lb + 2) (St a0) g (fun _ c' => St a_end c') (cost a0) := by
  suffices hmain : ∀ n (a : α), meas a = n →
      ∃ a_end, meas a_end = 0 ∧
        ∃ g, DetB (spec := spec) w M p oL (lb + 2) (St a) g (fun _ c' => St a_end c') (cost a) from
    hmain (meas a0) a0 rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn
    have hcg : ∀ c, condHolds (goto c oL) cnd = condHolds c cnd := fun c => by cases cnd <;> rfl
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨hc1, hcnd0⟩ := hdone a hn
      exact ⟨a, hn, detAt_intro fun c hc => detAt_loop_done hbr
        ((hcg c).symm.trans (hcnd0 (goto c oL) rfl (hgoto a c oL hc))) (hgoto a c _ hc) rfl hc1⟩
    · obtain ⟨hcndF, a', tB, gB, hlt, hcost, hgB⟩ := hstep a (hn ▸ hpos)
      obtain ⟨a_end, hend0, gR, hgR⟩ := ih (meas a') (hn ▸ hlt) a' rfl
      refine ⟨a_end, hend0, detAt_intro fun c hc => detAt_loop_step (tB := tB) hbr hjmp
        ((hcg c).symm.trans (hcndF (goto c oL) rfl (hgoto a c oL hc))) ?_ rfl (by omega)⟩
      exact ⟨gB, hgB.mono' (fun _ hs => hs ▸ hgoto a c _ hc)
        (fun _ _ _ hq => ⟨gR, hgR.mono' (fun _ hs => hs ▸ hgoto a' _ oL hq)
          (fun _ _ _ h => h) (by omega)⟩) le_rfl⟩

end DetEngine

/-! ## §3. Shared Varint BitVec-64 Accumulation Helpers & `micro_simp` -/

section SharedVarint

private theorem bv64_or_shift {acc b v sh : Nat} (hacc : acc < 2 ^ 64)
    (hbm : (b % 256) &&& 127 = v) (hv : v < 2 ^ 64) (hsh : v <<< sh < 2 ^ 64) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< sh)) =
      BitVec.ofNat 64 (acc ||| (v <<< sh)) ∧
    acc ||| (v <<< sh) < 2 ^ 64 := by
  have hor_lt : acc ||| (v <<< sh) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh
  refine ⟨BitVec.eq_of_toNat_eq ?_, hor_lt⟩
  have h127 : (0x7f#8 : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< sh) % 2 ^ 64) =
    (acc ||| (v <<< sh)) % 2 ^ 64
  rw [hbm, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hsh, Nat.mod_eq_of_lt hor_lt]

theorem bv64_or_chunk {acc b vi : Nat} (hacc : acc < 2 ^ 64) (hvi : vi < 9) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< (vi * 7))) =
      BitVec.ofNat 64 (acc ||| ((b &&& 127) <<< (vi * 7))) ∧
    acc ||| ((b &&& 127) <<< (vi * 7)) < 2 ^ 64 := by
  have hb7 : (b &&& 127) ≤ 127 := Nat.and_le_right
  have hp : 2 ^ (vi * 7) ≤ 2 ^ 56 := by bound_solve
  have hmul : (b &&& 127) * 2 ^ (vi * 7) ≤ 127 * 2 ^ 56 := by bound_solve
  refine bv64_or_shift hacc ?_ (by omega) (by rw [Nat.shiftLeft_eq]; omega)
  rw [show (256 : Nat) = 2 ^ 8 from rfl, show (127 : Nat) = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    ← Nat.mod_mod_of_dvd b (show 2 ^ 7 ∣ 2 ^ 8 by decide)]

theorem bv64_or_tenth {acc b : Nat} (hacc : acc < 2 ^ 64) (hb : b ≤ 1) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< 63)) =
      BitVec.ofNat 64 (acc ||| (b <<< 63)) ∧
    acc ||| (b <<< 63) < 2 ^ 64 := by
  have hmul : b * 2 ^ 63 ≤ 1 * 2 ^ 63 := by bound_solve
  refine bv64_or_shift hacc (by rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide)
    (by omega) (by rw [Nat.shiftLeft_eq]; omega)

end SharedVarint

/-- Straight-line evaluation simplifier usable below `Templates/SpqrAssemble`. -/
macro "micro_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [
    Computational.Proofs.WordRAM.Compile.Prims.SafeAll,
    Computational.Proofs.WordRAM.Compile.Prims.Safe,
    Computational.Proofs.WordRAM.Compile.Prims.execs_cons,
    Computational.Proofs.WordRAM.Compile.Prims.execs_nil,
    Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
    Computational.Proofs.WordRAM.Compile.Prims.exec_queries,
    Computational.Proofs.WordRAM.Compile.Prims.exec,
    Computational.Proofs.WordRAM.RamLib.Instr.goto,
    MainSecurity.RAMBinOp.eval,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem,
    Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.ramData_mk_regs,
    Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4.ramData_mk_mem,
    List.cons_append, List.nil_append,
    Function.update_self, Function.update_apply,
    ite_true, ite_false, true_and, and_true, $args,*])

end Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
