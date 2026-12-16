/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.HndlAssumptions  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Per-Query Answer-Budget Extension of `TransducerLink1` (`Link1At`)

Untrusted, proof-side only (`std3` axioms only). Extends `TransducerLink1`'s single-stage native
Word-RAM linker `Link1Params.prog` from a uniform scalar answer cap `fun _ => P.nAns_A` to a
per-query answer-bit budget `ansA : G.Domain → ℕ` (specifically `hndlKeyIndAnsBudget S b n` on
`keyIndSpec S`):

1. **`FallbackSpecAt` & `toEmptyFallbackSpec` (§1):** per-query fallback contract and `emptySpec`
   transport into `TransducerLink1`'s game-independent syntactic bounds.
2. **`hndlAnsCapFallbackCode` & `hndlAnsCapFallback_spec` (§2):** 21-instruction HNDL tag-dispatch
   fallback (`≤ 19` steps, `≤ 3696 ≤ 4096` bits) clamping to `hndlKeyIndAnsBudget S b n gq`.
3. **Per-query execution, worst-case halting, and honest observational equivalence (§3):**
   `qPost_exec_at`, `prog_halts_at`, and `prog_obs_honest_at`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMData RAMMacros RAMPhaseCanonQueriesAt RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec WireCodec decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase natFieldBits natToBits packBits ramCanonQueriesAt ramInstrBits
  ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux_exec liftPred
  natFieldBits_le_of_lt_pow ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapInertInstr IsRelocPreservedReg
  ModeSpec PhaseRel RAMDataFits ShortAnsNonemptyAt ValidCapTarget activeCapSum activeCapSum_congr
  capReg concatPackToACode concatPackToACode_exec concatPackToACode_length exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_jump exec_load exec_store fR isQueryBoundP_map_iff isQueryBoundP_min isRelocPreservedReg_sys linkRegs
  modeCapTotal modeNumClasses packBits_length regALen regAOut regAPtr regBank regBankSz regCur regOne
  regOutLen regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero relocOff
  relocProg_halts_sim_capQ sysReg sysReg_ne sysReg_ne_fR unpackWords_congr unpackWords_getElem
  unpackWords_length wordsFor_mono writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AllQueriesFitShortAt advDispBasePC
  advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux
  adv_step_classify_at allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux_length
  compileAdvUnit compileHaltStubs_length compileQueryStubsAux_length eqOnAnsAt_pure_left
  eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left le_two_pow_advDispFuel)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params embA1
  embA1_injective embA1_ne_regAbortPtr fR_ne_embA1 fR_ne_regAbortPtr isQueryBoundP_narrowHonest
  isQueryBoundP_simulateQ_restrictAnsAt isRelocPreservedReg_embA1 isRelocPreservedReg_regAbortLen
  isRelocPreservedReg_regAbortPtr np_ramRunHaltsAt_of_phaseSupport ramCanonQueriesAt_at_query_local
  ramCanonQueriesAt_step_det ramCanonQueriesAt_step_rand ramPhaseHaltsStepAt_of_ramExec
  randStep_mem_eq regAbortLen regAbortPtr relocProg_exec_obs_honest restrictHonest specHonest
  supportHonest supportHonest_mono sysReg_ne_embA1 sysReg_ne_regAbortPtr tl2_ramRunHaltsAt_bounds
  tl2_ramRunHaltsAt_iff wordsFor_le_one_of_le)

/-! ## §1. Per-query `FallbackSpecAt` & Zero-Cost `emptySpec` Bridge -/

/-- Per-query `qHandlerPC` fallback contract extending `FallbackSpec`: `nAnsMin` (`= P.nAns_A`) is
the fast-path floor; when `nAnsMin < regOutLen`, `fallbackCode` inspects `mem[stageBase]`,
preserves `(regOutPtr, regOutLen)` verbatim whenever `out_R.length ≤ ansA gq`, and writes a
canonical `ShortAnsAt G ansA` fallback answer into `[dfltBase, dfltBase + dfltWords)` otherwise. -/
structure FallbackSpecAt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} (w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps : ℕ)
    (ansA : G.Domain → ℕ)
    (fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))) : Prop where
  len_eq : ∀ basePC, (fallbackCode basePC).length = fallbackLen
  steps_le : fallbackSteps ≤ 64
  dfltWords_pos : 1 ≤ dfltWords
  ans_ge_min : ∀ gq, nAnsMin ≤ ansA gq
  ans_le_max : ∀ gq, ansA gq ≤ maxAns
  cap_inert :
    ∀ basePC bootDonePC dLen (dPCs : List ℕ),
      bootDonePC ≤ basePC →
      (∀ dPC ∈ dPCs, basePC + fallbackLen ≤ dPC ∨ dPC + dLen ≤ basePC) →
      ∀ instr ∈ fallbackCode basePC, CapInertInstr bootDonePC dLen dPCs instr
  bits_le :
    ∀ basePC,
      w ≤ 192 →
      dfltBase < 2 ^ 192 →
      basePC + fallbackLen < 2 ^ 192 →
      ((fallbackCode basePC).map ramInstrBits).sum ≤ 4096
  exec :
    ∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      {maxTime : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}
      (basePC : ℕ) (_hProg : ProgAt p basePC (fallbackCode basePC))
      (gq : G.Domain) (out_R : List Bool) (decR : (t : G.Domain) → List Bool → G.Range t)
      (_hEncPair : BitCodec.encode gq ++ out_R =
        BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
      (c : RAMCfg (linkRegs r_R (r_A + 1))),
      c.pc = basePC →
      c.data.regs regZero = 0 →
      c.data.regs regOne = 1 →
      c.data.regs regW = w →
      c.data.regs regStage = stageBase →
      nAnsMin < c.data.regs regOutLen →
      unpackWords w c.data.mem stageBase (c.data.regs regALen) = BitCodec.encode gq →
      unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R →
      dfltBase + dfltWords < 2 ^ w →
      c.time + fallbackSteps ≤ maxTime →
      ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : G.Range gq),
        ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c' ∧
        c'.pc = basePC + fallbackLen ∧
        ShortAnsAt G ansA gq ans_eff ∧
        (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
        c'.data.regs regOutLen ≤ ansA gq ∧
        BitCodec.encode gq ++
            unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
          BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q') ∧
        ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧
          c'.data.regs regOutLen = c.data.regs regOutLen) ∨
         (dfltBase ≤ c'.data.regs regOutPtr ∧
          c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + dfltWords)) ∧
        (∀ addr, (addr < dfltBase ∨ dfltBase + dfltWords ≤ addr) →
          c'.data.mem addr = c.data.mem addr) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪
          Finset.Ico dfltBase (dfltBase + dfltWords) ∧
        c'.time ≤ c.time + fallbackSteps ∧
        ∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] :
            List (Fin (linkRegs r_R (r_A + 1)))) →
          c'.data.regs rg = c.data.regs rg

/-- Empty oracle specification used to transport `FallbackSpecAt` into `TransducerLink1`'s
game-independent syntactic theorems. -/
@[expose] def emptySpec : OracleSpec Empty := fun e => Empty.elim e

instance instBitCodecEmpty : BitCodec Empty where
  encode := Empty.elim
  decode _ := none

instance instBitCodecEmptySigma : BitCodec (Σ q : emptySpec.Domain, emptySpec.Range q) where
  encode s := Empty.elim s.1
  decode _ := none

/-- Any `FallbackSpecAt` satisfies `FallbackSpec emptySpec` with identical syntactic metadata. -/
theorem FallbackSpecAt.toEmptyFallbackSpec {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps : ℕ}
    {ansA : G.Domain → ℕ} {fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))}
    (h : FallbackSpecAt G w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps
      ansA fallbackCode) :
    FallbackSpec emptySpec w nAnsMin stageBase dfltBase dfltWords fallbackLen fallbackSteps
      fallbackCode where
  len_eq := h.len_eq
  steps_le := h.steps_le
  dfltWords_pos := h.dfltWords_pos
  cap_inert := h.cap_inert
  bits_le := h.bits_le
  exec _ _ gq := Empty.elim gq

/-! ## §2. 21-Instruction HNDL Per-Query Cap Fallback (`hndlAnsCapFallbackCode`) -/

/-- 21-instruction HNDL per-query answer-budget dispatcher (`fallbackLen = 21`, `≤ 19` steps,
`≤ 3696` bits): inspects the low 10 bits of `mem[stageBase]` and compares `regOutLen` against
`hndlKeyIndAnsBudget S b n gq`, clamping oversize responses to `.noneResp` (`[false, false]`). -/
@[expose] def hndlAnsCapFallbackCode {r_R r_A : ℕ} (w dfltBase maxAns : ℕ) (basePC : ℕ) :
    RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .load regTmp3 regStage,
    .const regTmp1 63,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 13,
    .branch (.eq regTmp2 regTmp1) (basePC + 17),
    .const regTmp1 253,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 53,
    .branch (.eq regTmp2 regTmp1) (basePC + 17),
    .const regTmp1 1023,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 221,
    .branch (.eq regTmp2 regTmp1) (basePC + 19),
    .const regOutPtr dfltBase,
    .store regOutPtr regZero,
    .const regOutLen 2,
    .jump (basePC + 21),
    .const regTmp1 (2 ^ 15),
    .jump (basePC + 20),
    .const regTmp1 (min maxAns (2 ^ w - 1)),
    .branch (.lt regTmp1 regOutLen) (basePC + 13) ]

private theorem nat_and_eq_iff_testBit {x m v k : ℕ} (hm : m < 2 ^ k) (hv : v < 2 ^ k) :
    (x &&& m) = v ↔ ∀ i < k, (x.testBit i && m.testBit i) = v.testBit i := by
  refine ⟨fun h i _ => by rw [← h, Nat.testBit_and], fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · exact h i hi
  · have hP := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hP),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hP), Bool.and_false]

private theorem testBit_mem0_of_unpackWords {w len stageBase : ℕ} {mem : ℕ → ℕ}
    {bs : List Bool} (hw : 10 ≤ w) (hUnp : unpackWords w mem stageBase len = bs)
    {k : ℕ} (hk10 : k < 10) (hkBs : k < bs.length) :
    (mem stageBase).testBit k = bs[k] := by
  have hLen : len = bs.length := by
    have hL := unpackWords_length (w := w) (by omega) mem stageBase len
    rw [hUnp] at hL; exact hL.symm
  have hkLen : k < len := hLen ▸ hkBs
  have hG := unpackWords_getElem (w := w) (by omega) mem stageBase len k hkLen
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero] at hG
  rw [← hG]; congr 1

private theorem mask_eq_of_prefix {w len stageBase : ℕ} {mem : ℕ → ℕ} (hw : 10 ≤ w)
    {bs pfx rest : List Bool} (hUnp : unpackWords w mem stageBase len = bs) (hEq : bs = pfx ++ rest)
    {m v k : ℕ} (hm : m < 2 ^ k) (hv : v < 2 ^ k) (hk10 : k ≤ 10) (hkPfx : k ≤ pfx.length)
    (hOk : (List.range k).all (fun i => (pfx.getD i false && m.testBit i) == v.testBit i) = true) :
    (mem stageBase &&& m) = v := by
  rw [nat_and_eq_iff_testBit hm hv]
  intro i hi
  have h1 := List.all_eq_true.1 hOk i (List.mem_range.2 hi)
  simp only [beq_iff_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < pfx.length), Option.getD_some] at h1
  rw [testBit_mem0_of_unpackWords hw hUnp (by omega) (by rw [hEq, List.length_append]; omega)]
  simpa [hEq, List.getElem_append_left (by omega : i < pfx.length)] using h1

private theorem mask_ne_of_prefix {w len stageBase : ℕ} {mem : ℕ → ℕ} (hw : 10 ≤ w)
    {bs pfx rest : List Bool} (hUnp : unpackWords w mem stageBase len = bs) (hEq : bs = pfx ++ rest)
    {m v : ℕ} (hFail : (List.range (min 10 pfx.length)).any
      (fun i => (pfx.getD i false && m.testBit i) != v.testBit i) = true) :
    (mem stageBase &&& m) ≠ v := by
  obtain ⟨i, hiM, hiF⟩ := List.any_eq_true.1 hFail
  have hi := List.mem_range.1 hiM
  simp only [bne_iff_ne, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < pfx.length), Option.getD_some] at hiF
  intro hEqM; apply hiF
  rw [← hEqM, Nat.testBit_and,
    testBit_mem0_of_unpackWords hw hUnp (by omega) (by rw [hEq, List.length_append]; omega)]
  simp [hEq, List.getElem_append_left (by omega : i < pfx.length)]

private theorem enc_nat_val :
    enc (0 : ℕ) = [false, false] ∧ enc (1 : ℕ) = [true, true, false, false] ∧
    enc (2 : ℕ) = [true, false, true, true, false, false] ∧
    enc (3 : ℕ) = [true, true, true, true, false, false] ∧
    enc (4 : ℕ) = [true, false, true, false, true, true, false, false] ∧
    enc (5 : ℕ) = [true, true, true, false, true, true, false, false] ∧
    enc (6 : ℕ) = [true, false, true, true, true, true, false, false] ∧
    enc (7 : ℕ) = [true, true, true, true, true, true, false, false] ∧
    enc (8 : ℕ) = [true, false, true, false, true, false, true, true, false, false] ∧
    enc (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] ∧
    enc (10 : ℕ) = [true, false, true, true, true, false, true, true, false, false] ∧
    enc (11 : ℕ) = [true, true, true, true, true, false, true, true, false, false] ∧
    enc (12 : ℕ) = [true, false, true, false, true, true, true, true, false, false] ∧
    enc (13 : ℕ) = [true, true, true, false, true, true, true, true, false, false] := by
  have h0 : natToBits 0 = [] := by simp [natToBits]
  have h1 : natToBits 1 = [true] := by simp [natToBits, h0]
  have h2 : natToBits 2 = [false, true] := by simp [natToBits, h1]
  have h3 : natToBits 3 = [true, true] := by simp [natToBits, h1]
  have h4 : natToBits 4 = [false, false, true] := by simp [natToBits, h2]
  have h5 : natToBits 5 = [true, false, true] := by simp [natToBits, h2]
  have h6 : natToBits 6 = [false, true, true] := by simp [natToBits, h3]
  have h7 : natToBits 7 = [true, true, true] := by simp [natToBits, h3]
  have h8 : natToBits 8 = [false, false, false, true] := by simp [natToBits, h4]
  have h9 : natToBits 9 = [true, false, false, true] := by simp [natToBits, h4]
  have h10 : natToBits 10 = [false, true, false, true] := by simp [natToBits, h5]
  have h11 : natToBits 11 = [true, true, false, true] := by simp [natToBits, h5]
  have h12 : natToBits 12 = [false, false, true, true] := by simp [natToBits, h6]
  have h13 : natToBits 13 = [true, false, true, true] := by simp [natToBits, h6]
  repeat' (first | refine ⟨?_, ?_⟩ | simp [enc, BitCodec.encode, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13])

private theorem keyIndQuery_tagMasks {S : Setup} {w len stageBase : ℕ} {mem : ℕ → ℕ}
    (hw : 10 ≤ w) (gq : KeyIndQuery S)
    (hUnp : unpackWords w mem stageBase len = BitCodec.encode gq) :
    let w0 := mem stageBase
    match gq with
    | .genSPK _ _ => (w0 &&& 63) = 13
    | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) = 53
    | .revealDhSecrets => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 ∧ (w0 &&& 1023) = 221
    | _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 ∧ (w0 &&& 1023) ≠ 221 := by
  intro w0
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13⟩ := enc_nat_val
  cases gq <;> simp only [BitCodec.encode, List.append_assoc,
    he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13] at hUnp <;>
    first
    | exact mask_eq_of_prefix hw hUnp rfl (k := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact ⟨mask_ne_of_prefix hw hUnp rfl (by decide),
        mask_eq_of_prefix hw hUnp rfl (k := 8) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | exact ⟨mask_ne_of_prefix hw hUnp (List.append_nil _).symm (by decide),
        mask_ne_of_prefix hw hUnp (List.append_nil _).symm (by decide),
        mask_eq_of_prefix hw hUnp (List.append_nil _).symm (k := 10)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | exact ⟨mask_ne_of_prefix hw hUnp rfl (by decide), mask_ne_of_prefix hw hUnp rfl (by decide),
        mask_ne_of_prefix hw hUnp rfl (by decide)⟩

private theorem unpackWords_zero_two {w dfltBase : ℕ} (hw : 2 ≤ w) (m : ℕ → ℕ) :
    unpackWords w (Function.update m dfltBase 0) dfltBase 2 = [false, false] := by
  refine List.ext_getElem (by rw [unpackWords_length (by omega)]; rfl) fun i hi _ => ?_
  have hi2 : i < 2 := by rw [unpackWords_length (by omega)] at hi; exact hi
  rw [unpackWords_getElem (by omega) _ _ 2 i hi2, Nat.div_eq_of_lt (by omega),
    Nat.add_zero, Function.update_self, Nat.zero_testBit]
  interval_cases i <;> rfl

private theorem hndlAnsCapFallback_bits_le {r_R r_A : ℕ} (w dfltBase maxAns basePC : ℕ)
    (hw192 : w ≤ 192) (hDflt : dfltBase < 2 ^ 192) (hPC192 : basePC + 21 < 2 ^ 192) :
    ((hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase maxAns basePC).map
      ramInstrBits).sum ≤ 4096 := by
  have hR : ∀ k (hk : k < 22), natFieldBits (sysReg (r_R := r_R) (r_A := r_A + 1) k hk).val ≤ 12 :=
    fun k hk => le_trans (natFieldBits_le_of_lt_pow (k := 5) (by simp [sysReg]; omega)) (by decide)
  have hB : ∀ x < 2 ^ 192, natFieldBits x ≤ 386 := fun _ hx => le_trans (natFieldBits_le_of_lt_pow hx) (by decide)
  have hS : ∀ x < 2 ^ 16, natFieldBits x ≤ 34 := fun _ hx => le_trans (natFieldBits_le_of_lt_pow hx) (by decide)
  have hP := fun k (hk : k ≤ 21) => hB (basePC + k) (lt_of_le_of_lt (Nat.add_le_add_left hk basePC) hPC192)
  have hM := hB (min maxAns (2 ^ w - 1)) (lt_of_le_of_lt (Nat.min_le_right _ _)
    (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) (Nat.pow_le_pow_right (by decide) hw192)))
  dsimp only [hndlAnsCapFallbackCode, List.map, List.sum_cons, List.sum_nil, ramInstrBits,
    regZero, regStage, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3]
  linarith [hR 0 (by decide), hR 5 (by decide), hR 14 (by decide), hR 15 (by decide),
    hR 16 (by decide), hR 17 (by decide), hR 18 (by decide), hB dfltBase hDflt, hM,
    hP 13 (by decide), hP 17 (by decide), hP 19 (by decide), hP 20 (by decide), hP 21 (by decide),
    hS 63 (by decide), hS 13 (by decide), hS 253 (by decide), hS 53 (by decide),
    hS 1023 (by decide), hS 221 (by decide), hS 2 (by decide), hS (2 ^ 15) (by decide)]

/-- Full `FallbackSpecAt` certificate for `hndlAnsCapFallbackCode` against
`hndlKeyIndAnsBudget S b n` (`64 ≤ w`, `hndlKeyIndAnsBound S b n < 2 ^ w`). -/
theorem hndlAnsCapFallback_spec (S : Setup) (b : QueryBudget) {r_R r_A : ℕ}
    (w n stageBase dfltBase : ℕ) (hw : 64 ≤ w)
    (hMaxFit : hndlKeyIndAnsBound S b n < 2 ^ w) :
    FallbackSpecAt (r_R := r_R) (r_A := r_A) (keyIndSpec S) w (2 ^ 10)
      (hndlKeyIndAnsBound S b n) stageBase dfltBase 1 21 19
      (hndlKeyIndAnsBudget S b n)
      (hndlAnsCapFallbackCode w dfltBase (hndlKeyIndAnsBound S b n)) where
  len_eq _ := rfl
  steps_le := by decide
  dfltWords_pos := le_rfl
  ans_ge_min gq := by cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  ans_le_max gq := by cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  cap_inert basePC bootDonePC dLen dPCs hBoot hDisj instr hMem := by
    have hV : ∀ k ≤ 21, ValidCapTarget bootDonePC dLen dPCs (basePC + k) := fun k hk =>
      ⟨by omega, fun dPC hd hIn => by rcases hDisj dPC hd with h | h <;> omega⟩
    simp only [hndlAnsCapFallbackCode, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | exact hV _ (by decide)
  bits_le basePC hw192 hDflt hPC192 :=
    hndlAnsCapFallback_bits_le w dfltBase (hndlKeyIndAnsBound S b n) basePC hw192 hDflt hPC192
  exec {ιW W _ _ maxTime p} basePC hProg gq out_R decR hEncPair c hpc hZ _ _ hStg hOver
      hStgUnp hOutUnp hDfltFit hTime := by
    let Cfg := RAMCfg (linkRegs r_R (r_A + 1))
    let E : Cfg → _ := ramExec (spec := W) w p maxTime
    let bud := hndlKeyIndAnsBudget S b n gq
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hMinEq : min (hndlKeyIndAnsBound S b n) (2 ^ w - 1) = hndlKeyIndAnsBound S b n :=
      Nat.min_eq_left (by omega)
    have hOutLenEq : out_R.length = c.data.regs regOutLen := by
      rw [← hOutUnp, unpackWords_length (by omega)]
    have hIns : ∀ i (hi : i < 21), p[basePC + i]? =
        some ((hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase
          (hndlKeyIndAnsBound S b n) basePC)[i]'(by simpa [hndlAnsCapFallbackCode] using hi)) :=
      fun i hi => hProg i (by simpa [hndlAnsCapFallbackCode] using hi)
    have hF1 : ∀ v < 2 ^ 16, Fits w v := fun _ hv =>
      lt_of_lt_of_le hv (le_trans (by decide) hPow64)
    let w0 := c.data.mem stageBase
    let Inv (off tMax : ℕ) (cA : Cfg) : Prop :=
      cA.pc = basePC + off ∧ cA.time ≤ c.time + tMax ∧ E c = E cA ∧
      cA.data.regs regTmp3 = w0 ∧ cA.data.mem = c.data.mem ∧ cA.queries = c.queries ∧
      cA.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∧
      ∀ rg : Fin (linkRegs r_R (r_A + 1)),
        rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → cA.data.regs rg = c.data.regs rg
    let Done : Prop :=
      ∃ (c' : Cfg) (ans_eff : KeyIndResponse),
        E c = E c' ∧ c'.pc = basePC + 21 ∧ ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) gq ans_eff ∧
        (out_R.length ≤ bud → ans_eff = decR gq out_R) ∧ c'.data.regs regOutLen ≤ bud ∧
        BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
          BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
        ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
         (dfltBase ≤ c'.data.regs regOutPtr ∧ c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
        (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
        c'.time ≤ c.time + 19 ∧
        ∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          c'.data.regs rg = c.data.regs rg
    have runFallback : ∀ {tMax : ℕ} {cF : Cfg}, tMax ≤ 15 → Inv 13 tMax cF → bud < out_R.length → Done := fun {tMax cF} htMax hF hGtBud => by
      obtain ⟨hpcF, hTimeF, hs0F, _, hMemF, hQF, hTcF, hRgF⟩ := hF
      let c14 : Cfg := ⟨basePC + 14, cF.data.set regOutPtr dfltBase, cF.time + 1, cF.queries, cF.touched⟩
      let c15 : Cfg := ⟨basePC + 15, ⟨c14.data.regs, Function.update c14.data.mem dfltBase 0⟩,
        c14.time + 1, c14.queries, insert dfltBase c14.touched⟩
      let c16 : Cfg := ⟨basePC + 16, c15.data.set regOutLen 2, c15.time + 1, c15.queries, c15.touched⟩
      let cEnd : Cfg := ⟨basePC + 21, c16.data, c16.time + 1, c16.queries, c16.touched⟩
      have hs13 : E cF = E c14 := by
        simpa [E, c14, hpcF] using exec_const (spec := W) cF (hpcF ▸ hIns 13 (by decide)) (by unfold Fits; omega) (by omega)
      have hs14 : E c14 = E c15 := by
        simpa [E, c15] using exec_store (spec := W) c14 (hIns 14 (by decide)) (by simp [c14, RAMData.set])
          (by simp [c14, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr),
            hRgF regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)), hZ])
          (by dsimp [c14]; omega)
      have hs15 : E c15 = E c16 := by
        simpa [E, c16] using exec_const (spec := W) c15 (hIns 15 (by decide)) (hF1 2 (by decide)) (by dsimp [c15, c14]; omega)
      have hs16 : E c16 = E cEnd := exec_jump (spec := W) c16 (hIns 16 (by decide)) (by dsimp [c16, c15, c14]; omega)
      have hOPe : cEnd.data.regs regOutPtr = dfltBase := by
        simp [cEnd, c16, c15, c14, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
      have hOLe : cEnd.data.regs regOutLen = 2 := by simp [cEnd, c16, RAMData.set]
      have hMeme : cEnd.data.mem = Function.update c.data.mem dfltBase 0 := by simp [cEnd, c16, c15, c14, RAMData.set, hMemF]
      have hGe2 : 2 ≤ bud := by dsimp only [bud]; cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
      refine ⟨cEnd, .noneResp, hs0F.trans (hs13.trans (hs14.trans (hs15.trans hs16))), rfl,
        by change (BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤ _
           dsimp only [BitCodec.encode]; rw [List.length_append, enc_nat_val.1]; simp; omega,
        fun hLe => absurd hLe (by omega), hOLe.symm ▸ hGe2,
        by rw [hOPe, hOLe, hMeme, unpackWords_zero_two (by omega), ← enc_nat_val.1]; rfl,
        Or.inr ⟨hOPe.ge, by rw [hOPe, hOLe]; have := wordsFor_le_one_of_le (w := w) (n := 2) (by omega) (by omega); omega⟩,
        fun addr hOut => by rw [hMeme]; exact Function.update_of_ne (by rcases hOut with h | h <;> omega) _ _,
        hQF, fun x hx => (Finset.mem_insert.1 hx).elim
          (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
          (fun h => Finset.mem_union_left _ (hTcF h)),
        by dsimp [cEnd, c16, c15, c14]; omega, fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (show cEnd.data.regs rg = cF.data.regs rg by
            simp [cEnd, c16, c15, c14, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2.1]).trans
            (hRgF rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1)⟩
    have runSetCap : ∀ {off tMax : ℕ} {cA : Cfg} (val dt : ℕ),
        Inv off tMax cA → tMax + dt ≤ 14 → val = bud →
        E cA = E ⟨basePC + 20, cA.data.set regTmp1 val, cA.time + dt, cA.queries, cA.touched⟩ → Done := by
      intro off tMax cA val dt ⟨_, hTimeA, hs0A, hT3A, hMemA, hQA, hTcA, hRgA⟩ hdt hBud hsStep
      set c20 : Cfg := ⟨basePC + 20, cA.data.set regTmp1 val, cA.time + dt, cA.queries, cA.touched⟩
      have hRg20 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c20.data.regs rg = c.data.regs rg :=
        fun rg h1 h2 h3 => (Function.update_of_ne h1 _ _).trans (hRgA rg h1 h2 h3)
      have hOP20 := hRg20 regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
      have hOL20 := hRg20 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
      have hCap20 : c20.data.regs regTmp1 = bud := by simp [c20, RAMData.set, hBud]
      by_cases hGt : bud < c.data.regs regOutLen
      · let c13 : Cfg := ⟨basePC + 13, c20.data, c20.time + 1, c20.queries, c20.touched⟩
        have hs20 : E c20 = E c13 :=
          exec_branch_lt_true (spec := W) c20 (hIns 20 (by decide)) (by rw [hCap20, hOL20]; exact hGt) (by dsimp [c20]; omega)
        exact runFallback (tMax := 15) le_rfl
          ⟨rfl, by dsimp [c13, c20]; omega, (hs0A.trans hsStep).trans hs20,
            by simp [c13, c20, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1), hT3A],
            hMemA, hQA, hTcA, hRg20⟩ (by omega)
      · let c21 : Cfg := ⟨basePC + 21, c20.data, c20.time + 1, c20.queries, c20.touched⟩
        have hs20 : E c20 = E c21 := by
          simpa [E, c21, c20] using exec_branch_lt_false (spec := W) c20 (hIns 20 (by decide))
            (by rw [hCap20, hOL20]; omega) (by dsimp [c20]; omega)
        exact ⟨c21, decR gq out_R, (hs0A.trans hsStep).trans hs20, rfl,
          by change (BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', (keyIndSpec S).Range q')).length ≤ _
             rw [← hEncPair, List.length_append]; omega,
          fun _ => rfl, by dsimp [c21]; rw [hOL20]; omega,
          by dsimp [c21]; rw [hOP20, hOL20, show c20.data.mem = c.data.mem from hMemA, hOutUnp]; exact hEncPair,
          Or.inl ⟨hOP20, hOL20⟩, fun a _ => congrFun hMemA a, hQA,
          fun x hx => Finset.mem_union_left _ (hTcA hx), by dsimp [c21, c20]; omega,
          fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; exact hRg20 rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1⟩
    have runCap215 : ∀ {tMax : ℕ} {c17 : Cfg}, tMax ≤ 12 → Inv 17 tMax c17 → bud = 2 ^ 15 → Done :=
      fun {tMax c17} htMax hInv hBud15 =>
        let c18 : Cfg := ⟨basePC + 18, c17.data.set regTmp1 (2 ^ 15), c17.time + 1, c17.queries, c17.touched⟩
        runSetCap (2 ^ 15) 2 hInv (by omega) hBud15.symm
          ((show E c17 = E c18 by
              simpa only [E, c18, hInv.1, Nat.add_assoc] using exec_const (spec := W) (maxTime := maxTime) c17
                (hInv.1 ▸ hIns 17 (by decide)) (hF1 (2 ^ 15) (by omega)) (by have := hInv.2.1; omega)).trans
            (exec_jump (spec := W) c18 (hIns 18 (by decide)) (by dsimp [c18]; have := hInv.2.1; omega)))
    have execMaskBr : ∀ (off tMax m v brTgt : ℕ) {cA : Cfg}, Inv off tMax cA →
        tMax + 4 ≤ 19 → m < 2 ^ 16 → v < 2 ^ 16 →
        p[basePC + off]? = some (.const regTmp1 m) →
        p[basePC + (off + 1)]? = some (.bin .and regTmp2 regTmp3 regTmp1) →
        p[basePC + (off + 2)]? = some (.const regTmp1 v) →
        p[basePC + (off + 3)]? = some (.branch (.eq regTmp2 regTmp1) (basePC + brTgt)) →
        ∃ cB : Cfg, Inv (if w0 &&& m = v then brTgt else off + 4) (tMax + 4) cB := by
      intro off tMax m v brTgt cA ⟨hpcA, hTimeA, hs0A, hT3A, hMemA, hQA, hTcA, hRgA⟩ htMax hm hv hI0 hI1 hI2 hI3
      let c1 : Cfg := ⟨basePC + (off + 1), cA.data.set regTmp1 m, cA.time + 1, cA.queries, cA.touched⟩
      let c2 : Cfg := ⟨basePC + (off + 2), c1.data.set regTmp2 (w0 &&& m), c1.time + 1, c1.queries, c1.touched⟩
      let c3 : Cfg := ⟨basePC + (off + 3), c2.data.set regTmp1 v, c2.time + 1, c2.queries, c2.touched⟩
      let cB : Cfg := ⟨basePC + (if w0 &&& m = v then brTgt else off + 4), c3.data, c3.time + 1, c3.queries, c3.touched⟩
      have hs1 : E cA = E c1 := by simpa [E, c1, hpcA, Nat.add_assoc] using exec_const (spec := W) cA (hpcA ▸ hI0) (hF1 m hm) (by omega)
      have hs2 : E c1 = E c2 := by
        simpa [E, c2, c1, Nat.add_assoc] using exec_bin (spec := W) (v := w0 &&& m) c1 hI1
          (by simp [c1, RAMData.set, MainSecurity.RAMBinOp.eval, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1), hT3A])
          (hF1 _ (lt_of_le_of_lt Nat.and_le_right hm)) (by dsimp [c1]; omega)
      have hs3 : E c2 = E c3 := by simpa [E, c3, c2, Nat.add_assoc] using exec_const (spec := W) c2 hI2 (hF1 v hv) (by dsimp [c2, c1]; omega)
      have hT23 : c3.data.regs regTmp2 = w0 &&& m := by simp [c3, c2, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp1)]
      have hs4 : E c3 = E cB := by
        by_cases hM : w0 &&& m = v
        · simpa [E, cB, hM] using exec_branch_eq_true (spec := W) c3 hI3 (by rw [hT23]; simp [c3, RAMData.set, hM]) (by dsimp [c3, c2, c1]; omega)
        · simpa [E, cB, c3, hM, Nat.add_assoc] using exec_branch_eq_false (spec := W) c3 hI3 (by rw [hT23]; simp [c3, RAMData.set, hM]) (by dsimp [c3, c2, c1]; omega)
      exact ⟨cB, rfl, by dsimp [cB, c3, c2, c1]; omega, hs0A.trans (hs1.trans (hs2.trans (hs3.trans hs4))),
        by simp [cB, c3, c2, c1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp2), hT3A],
        hMemA, hQA, hTcA, fun rg h1 h2 h3 =>
          (show c3.data.regs rg = cA.data.regs rg by simp [c3, c2, c1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]).trans (hRgA rg h1 h2 h3)⟩
    have hInv1 : Inv 1 1 ⟨basePC + 1, c.data.set regTmp3 w0, c.time + 1, c.queries, insert stageBase c.touched⟩ :=
      ⟨rfl, le_rfl, by simpa [E, hpc, w0] using exec_load (spec := W) c (hpc ▸ hIns 0 (by decide)) hStg rfl (by omega),
       by simp [RAMData.set], rfl, rfl, fun x hx => (Finset.mem_insert.1 hx).elim
         (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)) (Finset.mem_union_left _),
       fun _ _ _ h3 => Function.update_of_ne h3 _ _⟩
    have hMasks := keyIndQuery_tagMasks (S := S) (by omega) gq hStgUnp
    obtain ⟨c4, hInv4⟩ := execMaskBr 1 1 63 13 17 hInv1 (by decide) (by decide) (by decide)
      (hIns 1 (by decide)) (hIns 2 (by decide)) (hIns 3 (by decide)) (hIns 4 (by decide))
    by_cases hM1 : (w0 &&& 63) = 13
    · simp only [hM1, ↓reduceIte] at hInv4
      exact runCap215 (by decide) hInv4 (by cases gq <;> first | rfl | exact absurd hM1 hMasks.1)
    · simp only [hM1, ↓reduceIte] at hInv4
      obtain ⟨c8, hInv8⟩ := execMaskBr 5 5 253 53 17 hInv4 (by decide) (by decide) (by decide)
        (hIns 5 (by decide)) (hIns 6 (by decide)) (hIns 7 (by decide)) (hIns 8 (by decide))
      by_cases hM2 : (w0 &&& 253) = 53
      · simp only [hM2, ↓reduceIte] at hInv8
        exact runCap215 (by decide) hInv8 (by cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hM2 hMasks.2.1)
      · simp only [hM2, ↓reduceIte] at hInv8
        obtain ⟨c12, hInv12⟩ := execMaskBr 9 9 1023 221 19 hInv8 (by decide) (by decide) (by decide)
          (hIns 9 (by decide)) (hIns 10 (by decide)) (hIns 11 (by decide)) (hIns 12 (by decide))
        by_cases hM3 : (w0 &&& 1023) = 221
        · simp only [hM3, ↓reduceIte] at hInv12
          exact runSetCap (hndlKeyIndAnsBound S b n) 1 hInv12 (by decide)
            (by cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hMasks.2 hM2 | exact absurd hM3 hMasks.2.2)
            (by simpa [E, hInv12.1, Nat.add_assoc] using
                  exec_const (spec := W) c12 (hInv12.1 ▸ (hMinEq ▸ hIns 19 (by decide))) hMaxFit (by have := hInv12.2.1; omega))
        · simp only [hM3, ↓reduceIte] at hInv12
          have hBud10 : hndlKeyIndAnsBudget S b n gq = 2 ^ 10 := by
            cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hMasks.2 hM2 | exact absurd hMasks.2.2 hM3
          exact runFallback (by decide) hInv12 (by dsimp only [bud]; rw [hBud10, hOutLenEq]; exact hOver)

/-! ## §3. Per-Query `qPost_exec_at`, `prog_halts_at`, and `prog_obs_honest_at` -/

/-- Per-query step overhead at maximum answer length `maxAns`. -/
@[expose] def perQueryLinkStepsAt {r_R r_A : ℕ} (P : Link1Params r_R r_A) (maxAns : ℕ) : ℕ :=
  63 * P.n + 21 * maxAns + 2 * P.w + 91

private abbrev nextAdvCfgAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A)
    (gq : G.Domain) (ans : G.Range gq) : RAMCfg r_A :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bits.length,
      writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪
      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }

private theorem capReg_ne_embA1 {r_R r_A : ℕ} (j : Fin 4) (u : Fin r_A) :
    capReg (r_R := r_R) (r_A := r_A + 1) j ≠ embA1 u := by
  fin_cases j <;> exact sysReg_ne_embA1 _ (by decide) u

private theorem capReg_ne_sys_hi {r_R r_A b : ℕ} (hb : b < 22) (h10 : 10 ≤ b) (j : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg b hb := by
  fin_cases j <;> (simp [capReg, sysReg, Fin.ext_iff]; omega)

private theorem advQuerySitesAux_length_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advQuerySitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advQuerySitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> omega

private theorem finSum_update_sub_one {K : ℕ} (rem stepMax : Fin K → ℕ) (k₀ : Fin K) (hpos : 0 < rem k₀) :
    stepMax k₀ + (∑ k : Fin K, Function.update rem k₀ (rem k₀ - 1) k * stepMax k) =
      ∑ k : Fin K, rem k * stepMax k := by
  have hmem : k₀ ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k₀
  rw [← Finset.add_sum_erase _ _ hmem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
  rw [Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)],
    Function.update_self]
  obtain ⟨m, hm⟩ : ∃ m, rem k₀ = m + 1 := ⟨rem k₀ - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; omega

private theorem ite_liftPred_kind_eq {ι : Type} {G : OracleSpec ι} {K : ℕ}
    (kindOf : G.Domain → Fin K) (rem : Fin K → ℕ) (gq : G.Domain) (k : Fin K) :
    (if liftPred (fun t => decide (kindOf t = k)) (.inr gq : (unifSpec + G).Domain) = true
      then rem k - 1 else rem k) =
      Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k := by
  by_cases hkk : k = kindOf gq
  · subst hkk; simp [liftPred]
  · simp [liftPred, Function.update_of_ne hkk, Ne.symm hkk]

private theorem qb_rand_cont {ι : Type} {S : OracleSpec ι} {α : Type} {u : unifSpec.Domain}
    {f : unifSpec.Range u → OracleComp (unifSpec + S) α} {pred : ι → Bool} {m : ℕ}
    (h : IsQueryBoundP (liftM ((unifSpec + S).query (.inl u)) >>= f)
      (fun q => liftPred pred q = true) m) (v : unifSpec.Range u) :
    IsQueryBoundP (f v) (fun q => liftPred pred q = true) m := by
  have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 v
  simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2

private theorem qb_kind_step {ι : Type} {S : OracleSpec ι} {α : Type} {K : ℕ}
    (kindOf : S.Domain → Fin K) (rem : Fin K → ℕ) {gq : S.Domain}
    {f : S.Range gq → OracleComp (unifSpec + S) α}
    (h : ∀ k : Fin K, IsQueryBoundP (liftM ((unifSpec + S).query (.inr gq)) >>= f)
      (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) :
    0 < rem (kindOf gq) ∧ ∀ (a : S.Range gq) (k : Fin K),
      IsQueryBoundP (f a) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
        (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k) := by
  refine ⟨?_, fun a k => ?_⟩
  · rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (h (kindOf gq))).1 with hNot | hGt
    · simp [liftPred] at hNot
    · exact hGt
  · have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (h k)).2 a
    rwa [ite_liftPred_kind_eq kindOf rem gq k] at h2

private theorem evalOracleRAM_eq_map_ramExec {ι : Type} {W : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {dOut : Out} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := W) w RAMMacros.none p dOut T x =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
        ramExec (spec := W) w p T c₀ := by
  unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
  cases o with
  | none => rfl
  | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> rfl

private theorem evalRAMPhase_eq_ramExec_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs =
      ramExec (spec := W) w p fuel c₀ >>= fun o =>
        match o with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r) := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; rfl

private theorem isQueryBoundP_ramExec_of_oa_at {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A m : ℕ} {ansA : G.Domain → ℕ} {p_A : RAMProgram r_A} {dOut_A : Bool}
    {c_A₀ : RAMCfg r_A} {oa : OracleComp (unifSpec + G) Bool} {pred : ι → Bool}
    (hLoad : ramLoad w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀)
    (hEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM w RAMMacros.none p_A dOut_A T_A ()) oa)
    (hBnd : IsQueryBoundP oa (fun t => liftPred pred t = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA) (ramExec w p_A T_A c_A₀))
      (fun t => liftPred pred t = true) m := by
  have hSim := isQueryBoundP_simulateQ_restrictAnsAt ansA hBnd
  rw [← hEq, evalOracleRAM_eq_map_ramExec hLoad, simulateQ_map, isQueryBoundP_map_iff] at hSim
  exact hSim

local macro "tl1a_reloc_sys" : tactic =>
  `(tactic| exact isRelocPreservedReg_sys _ _ (by decide) (by repeat' (apply And.intro); all_goals decide))

local macro "tl1a_nmem" : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' (apply And.intro)
    all_goals first
      | exact (sysReg_ne_fR _ _ _).symm
      | exact (sysReg_ne_regAbortPtr _ _).symm
      | exact (sysReg_ne_embA1 _ _ _).symm
      | exact fR_ne_regAbortPtr _
      | exact embA1_ne_regAbortPtr _
      | exact capReg_ne_sys_hi (by decide) (by decide) _
      | (apply sysReg_ne; decide)))

section Link1Priv

variable {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out] {dOut : Out}

private abbrev LCfg (r_R r_A : ℕ) := RAMCfg (linkRegs r_R (r_A + 1))

private theorem presAbort (hLay : P.LayoutOK dOut) {c₁ c₂ : LCfg r_R r_A}
    (h1 : P.AbortReady c₁)
    (hTc : c₂.touched ⊆ c₁.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hM : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c₂.data.mem addr = c₁.data.mem addr)
    (hP : ∀ rg, IsRelocPreservedReg P.mode rg → c₂.data.regs rg = c₁.data.regs rg) :
    P.AbortReady c₂ := by
  have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  refine ⟨(hP regAbortPtr (isRelocPreservedReg_regAbortPtr P.mode)).trans h1.abortPtr_ok,
    (hP regAbortLen (isRelocPreservedReg_regAbortLen P.mode)).trans h1.abortLen_ok,
    (hM P.abortOutBase (Or.inr (by omega))).trans h1.abortMem_ok, fun a ha => ?_⟩
  rcases Finset.mem_union.1 (hTc ha) with ha1 | ha2
  · exact h1.touched_lt a ha1
  · rw [Finset.mem_Ico] at ha2; dsimp [Link1Params.totalAddrBound]; omega

private theorem advLinkRel_of_init (hLay : P.LayoutOK dOut) {c_R : RAMCfg r_R} {c_A₀ : RAMCfg r_A}
    {c_init c_ex0 : LCfg r_R r_A} (hpcA₀ : c_A₀.pc = 0)
    (hRel1 : PhaseRel P.w P.bankBase P.bankSize c_R c_ex0) (hAb₀ : P.AbortReady c_init)
    (hW₀ : c_init.data.regs regW = P.w) (hStg₀ : c_init.data.regs regStage = P.stageBase)
    (hRegsA₀ : ∀ j : Fin r_A, c_init.data.regs (embA1 j) = c_A₀.data.regs j)
    (hMemA₀ : ∀ a < P.addrBound, c_init.data.mem a = c_A₀.data.mem a)
    (hTcEx0 : c_ex0.touched ⊆ c_init.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hMEx0 : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_ex0.data.mem addr = c_init.data.mem addr)
    (hPEx0 : ∀ rg, IsRelocPreservedReg P.mode rg → c_ex0.data.regs rg = c_init.data.regs rg) :
    P.AdvLinkRel ⟨c_R.data, c_R.touched⟩ c_A₀
      (RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched) := by
  have := hLay.addr_le_bank
  exact ⟨by simp [hpcA₀], hRel1.zero_ok, hRel1.one_ok, (hPEx0 regW (by tl1a_reloc_sys)).trans hW₀,
    hRel1.bank_ok, hRel1.banksz_ok, (hPEx0 regStage (by tl1a_reloc_sys)).trans hStg₀,
    presAbort P hLay hAb₀ hTcEx0 hMEx0 hPEx0, hRel1.caps_fit,
    fun j => (hPEx0 (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans (hRegsA₀ j),
    fun a ha => (hMEx0 a (Or.inl (by omega))).trans (hMemA₀ a ha), hRel1.regs_eq, hRel1.mem_eq⟩

private theorem advLinkRel_of_advStep (hLay : P.LayoutOK dOut) {snap_R : RAMSnapshot r_R}
    {c_A c_A' : RAMCfg r_A} {c_L c_L' : LCfg r_R r_A}
    (hRelA : P.AdvLinkRel snap_R c_A c_L) (hpcL' : c_L'.pc = P.advBasePC + c_A'.pc)
    (hRegsA' : ∀ j : Fin r_A, c_L'.data.regs (embA1 j) = c_A'.data.regs j)
    (hRgOth : ∀ rg, (∀ j : Fin r_A, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA' : ∀ a < P.addrBound, c_L'.data.mem a = c_A'.data.mem a)
    (hMemGe : ∀ a, P.addrBound ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hTcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.addrBound) :
    P.AdvLinkRel snap_R c_A' c_L' := by
  have := hLay.addr_le_bank; have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  have hS : ∀ k hk, c_L'.data.regs (sysReg k hk) = c_L.data.regs (sysReg k hk) :=
    fun k hk => hRgOth _ (sysReg_ne_embA1 k hk)
  exact ⟨hpcL', (hS 0 (by decide)).trans hRelA.zero_ok, (hS 1 (by decide)).trans hRelA.one_ok,
    (hS 2 (by decide)).trans hRelA.w_ok, (hS 3 (by decide)).trans hRelA.bank_ok,
    (hS 4 (by decide)).trans hRelA.banksz_ok, (hS 5 (by decide)).trans hRelA.stage_ok,
    ⟨(hRgOth regAbortPtr fun u => (embA1_ne_regAbortPtr u).symm).trans hRelA.abort_ready.abortPtr_ok,
     (hS 21 (by decide)).trans hRelA.abort_ready.abortLen_ok,
     (hMemGe P.abortOutBase (by omega)).trans hRelA.abort_ready.abortMem_ok, fun a ha => by
       rcases Finset.mem_union.1 (hTcL' ha) with ha1 | ha2
       · exact hRelA.abort_ready.touched_lt a ha1
       · rw [Finset.mem_Ico] at ha2; dsimp [Link1Params.totalAddrBound]; omega⟩,
    fun j => by rw [hRgOth (capReg j) (capReg_ne_embA1 j)]; exact hRelA.caps_fit j,
    hRegsA', hMemA',
    fun i => (hRgOth (fR i) fun u => fR_ne_embA1 i u).trans (hRelA.regs_R i),
    fun u hu => (hMemGe (P.bankBase + u) (by omega)).trans (hRelA.mem_R u hu)⟩

private theorem advLinkRel_stub {snap_R : RAMSnapshot r_R} {c_A : RAMCfg r_A}
    {c_L c_s : LCfg r_R r_A} (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hRg : ∀ rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 1)))),
      c_s.data.regs rg = c_L.data.regs rg)
    (hMem : c_s.data.mem = c_L.data.mem) (hTc : c_s.touched = c_L.touched) :
    c_s.data.regs regZero = 0 ∧ c_s.data.regs regOne = 1 ∧ c_s.data.regs regW = P.w ∧
    c_s.data.regs regBank = P.bankBase ∧ c_s.data.regs regBankSz = P.bankSize ∧
    c_s.data.regs regStage = P.stageBase ∧
    (∀ j : Fin 4, c_s.data.regs (capReg j) = c_L.data.regs (capReg j)) ∧
    (∀ j : Fin 4, Fits P.w (c_s.data.regs (capReg j))) ∧
    P.AbortReady c_s ∧ (∀ i : Fin r_R, c_s.data.regs (fR i) = snap_R.data.regs i) ∧
    (∀ u < P.bankSize, c_s.data.mem (P.bankBase + u) = snap_R.data.mem u) :=
  ⟨(hRg regZero (by tl1a_nmem)).trans hRelA.zero_ok, (hRg regOne (by tl1a_nmem)).trans hRelA.one_ok,
   (hRg regW (by tl1a_nmem)).trans hRelA.w_ok, (hRg regBank (by tl1a_nmem)).trans hRelA.bank_ok,
   (hRg regBankSz (by tl1a_nmem)).trans hRelA.banksz_ok, (hRg regStage (by tl1a_nmem)).trans hRelA.stage_ok,
   fun j => hRg (capReg j) (by tl1a_nmem),
   fun j => by rw [hRg (capReg j) (by tl1a_nmem)]; exact hRelA.caps_fit j,
   ⟨(hRg regAbortPtr (by tl1a_nmem)).trans hRelA.abort_ready.abortPtr_ok,
    (hRg regAbortLen (by tl1a_nmem)).trans hRelA.abort_ready.abortLen_ok,
    hMem ▸ hRelA.abort_ready.abortMem_ok, hTc ▸ hRelA.abort_ready.touched_lt⟩,
   fun i => (hRg (fR i) (by tl1a_nmem)).trans (hRelA.regs_R i), fun u hu => hMem ▸ hRelA.mem_R u hu⟩

private structure QPrePres {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    (c_A : RAMCfg r_A) (outR : Fin r_A) (kSite : ℕ) (gq : G.Domain) (c_h0 : LCfg r_R r_A) : Prop where
  ab : P.AbortReady c_h0
  w_ok : c_h0.data.regs regW = P.w
  stg_ok : c_h0.data.regs regStage = P.stageBase
  alen_ok : c_h0.data.regs regALen = (BitCodec.encode gq).length
  aout_ok : c_h0.data.regs regAOut = c_A.data.regs outR
  ret_ok : c_h0.data.regs regRetIdx = kSite
  unp_stg : unpackWords P.w c_h0.data.mem P.stageBase (c_h0.data.regs regALen) = BitCodec.encode gq
  regs_A : ∀ j : Fin r_A, c_h0.data.regs (embA1 j) = c_A.data.regs j
  mem_A : ∀ a < P.addrBound, c_h0.data.mem a = c_A.data.mem a
  gq_len : (BitCodec.encode gq).length ≤ P.n

private theorem qPost_exec_reloc_at {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {maxTime maxAns : ℕ} {ansA : G.Domain → ℕ}
    (hLay : P.LayoutOK dOut) (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    {c_R_hEnd : RAMCfg r_R} {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {kSite : ℕ}
    (hkSite : kSite < (advQuerySitesAux 0 P.p_A).length)
    (hSiteEq : (advQuerySitesAux 0 P.p_A)[kSite] = (c_A.pc, ptr, len, outR, outLen))
    {gq : G.Domain} {out_R : List Bool} {decR : (t : G.Domain) → List Bool → G.Range t}
    (hEncPair : BitCodec.encode gq ++ out_R = BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
    {c_h0 c : RAMCfg (linkRegs r_R (r_A + 1))} (hPre : QPrePres P c_A outR kSite gq c_h0)
    (hpc : c.pc = P.handleExitPC) (hRelH1 : PhaseRel P.w P.bankBase P.bankSize c_R_hEnd c)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hOB1 : P.bankBase ≤ c.data.regs regOutPtr)
    (hOB2 : c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.bankBase + P.bankSize)
    (hTcExH : c.touched ⊆ c_h0.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hMExH : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c.data.mem addr = c_h0.data.mem addr)
    (hPExH : ∀ rg, IsRelocPreservedReg P.mode rg → c.data.regs rg = c_h0.data.regs rg)
    (hPostA : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits P.w bits
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧
      ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.addrBound)
    (hTime : c.time + (21 * (P.n + maxAns) + 2 * P.w + 74) ≤ maxTime) :
    ∃ (ans_eff : G.Range gq) (c_L' : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G ansA gq ans_eff ∧ (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c_L' ∧
      P.AdvLinkRel ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
        (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans_eff) c_L' ∧
      c_L'.queries = c.queries ∧ activeCapSum P.mode c_L' = activeCapSum P.mode c ∧
      (∀ j : Fin 4, c_L'.data.regs (capReg j) = c.data.regs (capReg j)) ∧
      c_L'.time ≤ c.time + (21 * (P.n + maxAns) + 2 * P.w + 74) := by
  let Cfg := RAMCfg (linkRegs r_R (r_A + 1)); let E : Cfg → _ := ramExec (spec := W) P.w P.prog maxTime
  have hw := hLay.w_ge; have hAB := hLay.addr_le_bank; have hBS := hLay.bank_le_stage
  have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hW : c.data.regs regW = P.w := (hPExH regW (by tl1a_reloc_sys)).trans hPre.w_ok
  have hStg : c.data.regs regStage = P.stageBase := (hPExH regStage (by tl1a_reloc_sys)).trans hPre.stg_ok
  have hAb := presAbort P hLay hPre.ab hTcExH hMExH hPExH
  have hALen : c.data.regs regALen = (BitCodec.encode gq).length := (hPExH regALen (by tl1a_reloc_sys)).trans hPre.alen_ok
  have hAOut : c.data.regs regAOut = c_A.data.regs outR := (hPExH regAOut (by tl1a_reloc_sys)).trans hPre.aout_ok
  have hRet : c.data.regs regRetIdx = kSite := (hPExH regRetIdx (by tl1a_reloc_sys)).trans hPre.ret_ok
  have hQLenLe := hPre.gq_len
  have hStageUnp : unpackWords P.w c.data.mem P.stageBase (c.data.regs regALen) = BitCodec.encode gq := by
    rw [hALen, ← hPre.alen_ok, ← hPre.unp_stg]
    exact unpackWords_congr P.w P.stageBase (c_h0.data.regs regALen) fun _ _ => hMExH _ (Or.inr (by omega))
  have hFb := hFbSpec.len_eq P.fallbackPC; have hFbSteps := hFbSpec.steps_le
  have hDWPos := hFbSpec.dfltWords_pos; have hAnsGe := hFbSpec.ans_ge_min gq; have hAnsLe := hFbSpec.ans_le_max gq
  have hMinEq : min P.nAns_A (2 ^ P.w - 1) = P.nAns_A := Nat.min_eq_left (by have := hLay.nAns_fit; omega)
  have hOutLenEq : out_R.length = c.data.regs regOutLen := by rw [← hOutUnp, unpackWords_length (by omega)]
  obtain ⟨_, _, _, _, _, hQPost, _, _, _, hAdvP⟩ := P.prog_segments hFb
  dsimp only [Link1Params.qPostSeg] at hQPost
  obtain ⟨hQP012, hQPJmp⟩ := ProgAt.split_append hQPost
  obtain ⟨hQP01, hQPPack0⟩ := ProgAt.split_append hQP012
  obtain ⟨hQPHdr, hQPFb⟩ := ProgAt.split_append hQP01
  simp only [List.length_append, List.length_cons, List.length_nil, hFb, concatPackToACode_length] at hQPFb hQPPack0 hQPJmp
  have hQPPack : ProgAt P.prog P.packBasePC (concatPackToACode P.packBasePC) := by
    convert hQPPack0 using 2; dsimp [Link1Params.packBasePC, Link1Params.fallbackPC]; omega
  have hpJmpDisp : P.prog[P.packDonePC]? = some (.jump (advDispBasePC P.advBasePC P.p_A)) := by
    have h0 := hQPJmp 0 (by simp)
    rwa [show P.handleExitPC + (3 + P.fallbackLen + 45) + 0 = P.packDonePC by
      dsimp [Link1Params.packDonePC, Link1Params.packBasePC, Link1Params.fallbackPC]; omega] at h0
  let c₁ : Cfg := ⟨P.handleExitPC + 1, c.data.set regTmp1 P.nAns_A, c.time + 1, c.queries, c.touched⟩
  have hs0 : E c = E c₁ := by
    have hp0 : P.prog[c.pc]? = some (.const regTmp1 P.nAns_A) := by rw [hpc, ← hMinEq]; simpa using hQPHdr 0 (by simp)
    simpa [E, c₁, hpc] using exec_const (spec := W) c hp0 (by have := hLay.nAns_fit; unfold Fits; omega) (by omega)
  have hRg1 : ∀ rg ≠ regTmp1, c₁.data.regs rg = c.data.regs rg := fun _ hne => Function.update_of_ne hne _ _
  have hOL_1 := hRg1 regOutLen (sysReg_ne (by decide))
  have hOP_1 := hRg1 regOutPtr (sysReg_ne (by decide))
  have hAL_1 := hRg1 regALen (sysReg_ne (by decide))
  have hMerged : ∃ (ans_eff : G.Range gq) (c_pk : Cfg),
      ShortAnsAt G ansA gq ans_eff ∧ (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
      E c₁ = E c_pk ∧ c_pk.pc = P.packBasePC ∧ c_pk.queries = c.queries ∧ c_pk.time ≤ c.time + 66 ∧
      c_pk.data.regs regOutLen ≤ ansA gq ∧ P.bankBase ≤ c_pk.data.regs regOutPtr ∧
      c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤ P.dfltBase + P.dfltWords ∧
      BitCodec.encode gq ++ unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) =
        BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q') ∧
      unpackWords P.w c_pk.data.mem P.stageBase (c_pk.data.regs regALen) = BitCodec.encode gq ∧
      (∀ addr, (addr < P.dfltBase ∨ P.dfltBase + P.dfltWords ≤ addr) → c_pk.data.mem addr = c.data.mem addr) ∧
      (∀ x ∈ c_pk.touched, x < P.totalAddrBound) ∧
      ∀ rg : Fin (linkRegs r_R (r_A + 1)),
        rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
        c_pk.data.regs rg = c.data.regs rg := by
    have hp1 : P.prog[P.handleExitPC + 1]? = some (.branch (.lt regTmp1 regOutLen) P.fallbackPC) := by simpa using hQPHdr 1 (by simp)
    have hT1_1 : c₁.data.regs regTmp1 = P.nAns_A := by simp [c₁, RAMData.set]
    by_cases hOver : P.nAns_A < c.data.regs regOutLen
    · let c₂ : Cfg := ⟨P.fallbackPC, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      obtain ⟨c_pk, ans_eff, hsFb, hpcFb, hShortD, hEqD, hOLenD, hEncD, hPtrCase, hMemD, hqD, hTcD, htD, hRgD⟩ :=
        hFbSpec.exec (W := W) (maxTime := maxTime) P.fallbackPC hQPFb gq out_R decR hEncPair c₂ rfl
          ((hRg1 regZero (sysReg_ne (by decide))).trans hRelH1.zero_ok)
          ((hRg1 regOne (sysReg_ne (by decide))).trans hRelH1.one_ok)
          ((hRg1 regW (sysReg_ne (by decide))).trans hW) ((hRg1 regStage (sysReg_ne (by decide))).trans hStg)
          (hOL_1.symm ▸ hOver) (hAL_1.symm ▸ hStageUnp) (by dsimp [c₂]; rw [hOP_1, hOL_1]; exact hOutUnp)
          (by omega) (by dsimp [c₂, c₁]; omega)
      refine ⟨ans_eff, c_pk, hShortD, hEqD,
        (exec_branch_lt_true (spec := W) c₁ hp1 (by rw [hT1_1, hOL_1]; exact hOver) (by dsimp [c₁]; omega)).trans hsFb,
        hpcFb, hqD, by dsimp [c₂, c₁] at htD; omega, hOLenD,
        hPtrCase.elim (fun ⟨h1, _⟩ => by dsimp [c₂] at h1; rw [h1, hOP_1]; exact hOB1) (fun ⟨h1, _⟩ => by omega),
        hPtrCase.elim (fun ⟨h1, h2⟩ => by dsimp [c₂] at h1 h2; rw [h1, h2, hOP_1, hOL_1]; omega) (fun ⟨_, h2⟩ => h2),
        hEncD,
        by rw [(hRgD regALen (by tl1a_nmem)).trans hAL_1, ← hStageUnp]
           exact unpackWords_congr P.w _ _ fun j hj => hMemD _ (Or.inl (by
             have := le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right 1 (wordsFor P.w P.n))
             rw [hALen] at hj; omega)),
        hMemD, fun x hx => by
          have hx' := hTcD hx; dsimp [c₂, c₁] at hx'; simp only [Finset.mem_union, Finset.mem_Ico] at hx'
          dsimp [Link1Params.totalAddrBound]
          rcases hx' with (hx0 | hxS) | hxD
          · exact hAb.touched_lt x hx0
          · have : 1 ≤ max 1 (wordsFor P.w P.n) := Nat.le_max_left _ _; omega
          · omega,
        fun rg hrg => (hRgD rg hrg).trans (hRg1 rg (by simp only [List.mem_cons, not_or] at hrg; exact hrg.2.2.1))⟩
    · let c₂ : Cfg := ⟨P.handleExitPC + 2, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩
      let c_pk : Cfg := ⟨P.packBasePC, c₂.data, c₂.time + 1, c₂.queries, c₂.touched⟩
      refine ⟨decR gq out_R, c_pk,
        by change (BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q')).length ≤ _
           rw [← hEncPair, List.length_append]; omega,
        fun _ => rfl,
        (exec_branch_lt_false (spec := W) c₁ hp1 (by rw [hT1_1, hOL_1]; omega) (by dsimp [c₁]; omega)).trans
          (exec_jump (spec := W) c₂ (by simpa using hQPHdr 2 (by simp)) (by dsimp [c₂, c₁]; omega)),
        rfl, rfl, by dsimp [c_pk, c₂, c₁]; omega, by dsimp [c_pk, c₂]; rw [hOL_1]; omega,
        by dsimp [c_pk, c₂]; rw [hOP_1]; exact hOB1, by dsimp [c_pk, c₂]; rw [hOP_1, hOL_1]; omega,
        by dsimp [c_pk, c₂]; rw [hOP_1, hOL_1]; exact hOutUnp ▸ hEncPair,
        by dsimp [c_pk, c₂]; rw [hAL_1]; exact hStageUnp, fun _ _ => rfl, hAb.touched_lt,
        fun rg hrg => hRg1 rg (by simp only [List.mem_cons, not_or] at hrg; exact hrg.2.2.1)⟩
  obtain ⟨ans_eff, c_pk, hShortEff, hAnsEq, hsMerge, hpcPk, hqPk, htPk, hOLPkLe, hOP1Pk, hOP2Pk,
    hEncPk, hStgUnpPk, hMemPk, hTcPk, hRgPk⟩ := hMerged
  let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q'); let ws := packBits P.w bits
  obtain ⟨hFitBits, hFitOutA, hOutRangeA⟩ := hPostA ans_eff hShortEff
  have hStgPk := (hRgPk regStage (by tl1a_nmem)).trans hStg
  have hALenPk := (hRgPk regALen (by tl1a_nmem)).trans hALen
  have hAOutPk := (hRgPk regAOut (by tl1a_nmem)).trans hAOut
  have hRetPk := (hRgPk regRetIdx (by tl1a_nmem)).trans hRet
  have hTotLenEq : c_pk.data.regs regALen + c_pk.data.regs regOutLen = bits.length := by
    have hL := congrArg List.length hEncPk; rw [List.length_append, unpackWords_length (by omega), ← hALenPk] at hL; exact hL
  have hWsLen : ws.length = wordsFor P.w (c_pk.data.regs regALen + c_pk.data.regs regOutLen) := by
    dsimp [ws]; rw [packBits_length (by omega), hTotLenEq]
  have hOutDisj : c_A.data.regs outR + ws.length ≤ P.addrBound ∨ ws.length = 0 :=
    (Nat.eq_zero_or_pos ws.length).elim Or.inr fun hwpos => Or.inl (by
      have := hOutRangeA (c_A.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by dsimp [ws, bits] at hwpos ⊢; omega⟩)
      omega)
  have hDisjOf : ∀ base nBits, P.addrBound ≤ base → wordsFor P.w nBits ≤ ws.length →
      base + wordsFor P.w nBits ≤ c_A.data.regs outR ∨ c_A.data.regs outR + ws.length ≤ base := fun base nBits _ _ =>
    hOutDisj.elim (fun h => Or.inr (by omega)) fun h => by
      have : wordsFor P.w nBits = 0 := by omega
      rw [h, this]; by_cases base ≤ c_A.data.regs outR <;> [left; right] <;> omega
  obtain ⟨c_pd, hsPack, hpcPd, hSrcBPd, hMemPd, hqPd, hTcPd, htPd, hRgPd⟩ :=
    concatPackToACode_exec (spec := W) (w := P.w) (maxTime := maxTime) (basePC := P.packBasePC)
      (by omega) hQPPack c_pk hpcPk ((hRgPk regZero (by tl1a_nmem)).trans hRelH1.zero_ok)
      ((hRgPk regOne (by tl1a_nmem)).trans hRelH1.one_ok) ((hRgPk regW (by tl1a_nmem)).trans hW)
      (by rw [hStgPk, hAOutPk]; have hW := wordsFor_mono P.w (Nat.le_add_right (c_pk.data.regs regALen) (c_pk.data.regs regOutLen))
          exact (hDisjOf P.stageBase (c_pk.data.regs regALen) (by omega) (by rw [hWsLen]; exact hW)).imp id fun h => by omega)
      (by rw [hAOutPk, ← hWsLen]
          exact hDisjOf (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) (by omega)
            (by rw [hWsLen]; exact wordsFor_mono P.w (Nat.le_add_left _ _)))
      (by rw [hALenPk]; have := hLay.n_fit; unfold Fits; omega)
      (by rw [hStgPk, hALenPk]; have := wordsFor_mono P.w hQLenLe; have := Nat.le_max_right 1 (wordsFor P.w P.n); unfold Fits; omega)
      (by unfold Fits; omega) (by unfold Fits; omega)
      (by rw [hTotLenEq]; exact hFitBits) (by rw [hAOutPk, ← hWsLen]; exact hFitOutA) (by rw [hALenPk]; omega)
  have hConcatEq : unpackWords P.w c_pk.data.mem (c_pk.data.regs regStage) (c_pk.data.regs regALen) ++
      unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) = bits := by
    rw [hStgPk, hStgUnpPk, hEncPk]
  let c_disp : Cfg := ⟨advDispBasePC P.advBasePC P.p_A, c_pd.data, c_pd.time + 1, c_pd.queries, c_pd.touched⟩
  have hsJmpDisp := exec_jump (spec := W) (w := P.w) (maxTime := maxTime) c_pd (by rw [hpcPd]; exact hpJmpDisp) (by rw [hALenPk] at htPd; omega)
  dsimp only [Link1Params.advSeg, compileAdvUnit] at hAdvP
  obtain ⟨_, hAdvTree0⟩ := ProgAt.split_append hAdvP
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length] at hAdvTree0
  let leaves := advDispLeaves (embA1 (r_R := r_R)) P.advBasePC (advQuerySitesAux 0 P.p_A)
  let fuelT := advDispFuel (advQuerySitesAux 0 P.p_A).length
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 P.p_A).length := by simp [leaves, advDispLeaves]
  have hFuelLeW : fuelT ≤ P.w :=
    advDispFuel_le_of_lt_pow (by omega) (lt_of_le_of_lt (advQuerySitesAux_length_le 0 P.p_A) hLay.p_A_fit)
  obtain ⟨c_L', hsTree, hpcL', hMemL', hqL', hTcL', htL', hLeafReg, hRgTree⟩ :=
    binTreeAux_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      fuelT 0 (advDispBasePC P.advBasePC P.p_A) leaves kSite (by rw [hLeavesLen]; exact hkSite)
      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by rw [Nat.zero_add, hLeavesLen]; have := advQuerySitesAux_length_le 0 P.p_A; have := hLay.p_A_fit; unfold Fits; omega)
      (by rwa [show P.advBasePC + (((P.p_A.length + 1) + 5 * (advQuerySitesAux 0 P.p_A).length) +
          3 * (advHaltSitesAux 0 P.p_A).length) = advDispBasePC P.advBasePC P.p_A by dsimp [advDispBasePC]; omega] at hAdvTree0)
      c_disp rfl (by dsimp [c_disp]; rw [Nat.zero_add, hRgPd regRetIdx (by tl1a_nmem), hRetPk])
      (by dsimp [c_disp]; rw [hALenPk] at htPd; omega)
  have hLeafEq : leaves[kSite]'(by rw [hLeavesLen]; exact hkSite) = (embA1 outLen, P.advBasePC + c_A.pc + 1) := by
    simp only [leaves, advDispLeaves, List.getElem_map]; rw [hSiteEq]
  have hPresFull : ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ embA1 outLen →
      rg ∉ ([regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_L'.data.regs rg = c.data.regs rg := fun rg hneOut hnot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rw [hRgTree rg hnot.2.2.2.2.1 (by rw [hLeafEq]; exact hneOut)]
    exact (hRgPd rg (by simp [hnot])).trans (hRgPk rg (by simp [hnot]))
  have hPSys := fun k (hk : k < 22) => hPresFull (sysReg k hk) (sysReg_ne_embA1 k hk outLen)
  have hCapEq := fun j => hPresFull (capReg j) (capReg_ne_embA1 j outLen) (by tl1a_nmem)
  have hMemFinal : c_L'.data.mem = writeWords c_pk.data.mem (c_A.data.regs outR) ws := by
    rw [hMemL']; dsimp [c_disp]; rw [hMemPd, hAOutPk, hConcatEq]
  have hWriteOut : ∀ a, P.addrBound ≤ a → c_L'.data.mem a = c_pk.data.mem a := fun a ha => by
    rw [hMemFinal]; exact hOutDisj.elim (fun h => writeWords_out _ _ _ _ (Or.inr (by omega)))
      (fun h => by rw [List.eq_nil_of_length_eq_zero h, writeWords_nil])
  refine ⟨ans_eff, c_L', hShortEff, hAnsEq, hs0.trans (hsMerge.trans (hsPack.trans (hsJmpDisp.trans hsTree))),
    ?_, by rw [hqL']; dsimp [c_disp]; rw [hqPd, hqPk], activeCapSum_congr fun j _ => hCapEq j, hCapEq,
    by dsimp [c_disp] at htL'; rw [hALenPk] at htPd; omega⟩
  refine ⟨by rw [hpcL', hLeafEq, Nat.add_assoc],
    (hPSys 0 (by decide) (by tl1a_nmem)).trans hRelH1.zero_ok,
    (hPSys 1 (by decide) (by tl1a_nmem)).trans hRelH1.one_ok,
    (hPSys 2 (by decide) (by tl1a_nmem)).trans hW,
    (hPSys 3 (by decide) (by tl1a_nmem)).trans hRelH1.bank_ok,
    (hPSys 4 (by decide) (by tl1a_nmem)).trans hRelH1.banksz_ok,
    (hPSys 5 (by decide) (by tl1a_nmem)).trans hStg,
    ⟨(hPresFull regAbortPtr (embA1_ne_regAbortPtr outLen).symm (by tl1a_nmem)).trans hAb.abortPtr_ok,
     (hPSys 21 (by decide) (by tl1a_nmem)).trans hAb.abortLen_ok,
     (hWriteOut P.abortOutBase (by omega)).trans ((hMemPk P.abortOutBase (Or.inr (by omega))).trans hAb.abortMem_ok),
     fun x hx => by
       rw [hTcL'] at hx; dsimp [c_disp] at hx
       have hxPd := hTcPd hx; rw [hStgPk, hAOutPk, ← hWsLen] at hxPd
       simp only [Finset.mem_union, Finset.mem_Ico] at hxPd; dsimp [Link1Params.totalAddrBound]
       rcases hxPd with ((hxPk | hxS) | hxO) | hxA
       · exact hTcPk x hxPk
       · have := le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right 1 (wordsFor P.w P.n)); rw [hALenPk] at hxS; omega
       · omega
       · have := hOutRangeA x (Finset.mem_Ico.2 hxA); omega⟩,
    fun j => by rw [hCapEq j]; exact hRelH1.caps_fit j, fun j => ?_, fun a ha => ?_,
    fun i => (hPresFull (fR i) (fR_ne_embA1 i outLen) (by tl1a_nmem)).trans (hRelH1.regs_eq i),
    fun u hu => (hWriteOut (P.bankBase + u) (by omega)).trans
      ((hMemPk (P.bankBase + u) (Or.inl (by omega))).trans (hRelH1.mem_eq u hu))⟩
  · by_cases hj : j = outLen
    · subst hj
      rw [show embA1 (r_R := r_R) j = (leaves[kSite]'(by rw [hLeavesLen]; exact hkSite)).1 by rw [hLeafEq],
        hLeafReg, show c_disp.data.regs regSrcB = bits.length by dsimp [c_disp]; rw [hSrcBPd, hConcatEq]]
      simp [bits]
    · dsimp only [nextAdvCfgAt]
      rw [hPresFull (embA1 j) (fun h => hj (embA1_injective h)) (by tl1a_nmem),
        (hPExH (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans (hPre.regs_A j), Function.update_of_ne hj]
  · rw [hMemFinal]; dsimp only [nextAdvCfgAt, ws, bits]; unfold writeWords
    split_ifs with hIn
    · rfl
    · rw [hMemPk a (Or.inl (by omega)), hMExH a (Or.inl (by omega)), hPre.mem_A a ha]

end Link1Priv

private theorem adv_det_exec_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A')) (ht : c_A.time < T_A) :
    ramExec (spec := G) w p_A T_A c_A = ramExec (spec := G) w p_A T_A c_A' := by
  rw [ramExec_step w p_A T_A c_A ht, hSW, pure_bind]

private theorem adv_rand_exec_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A} {s : Fin r_A}
    {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => pure (.next (c_A_next u)))
    (ht : c_A.time < T_A) :
    ramExec (spec := G) w p_A T_A c_A =
      liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) w p_A T_A (c_A_next u) := by
  rw [ramExec_step w p_A T_A c_A ht, hSW, bind_assoc]; exact bind_congr fun _ => by simp only [pure_bind]

private structure Link1Env {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} (G : OracleSpec ιG) (W : OracleSpec ιW) (T : OracleSpec ιT)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {K : ℕ} where
  ansW_halt : W.Domain → ℕ
  ansA : G.Domain → ℕ
  maxAns : ℕ
  dOut : Out
  ws : TransducerWireSpec G W T In Unit Bool Out
  T_A : ℕ
  Q_A : ℕ
  Sp_A : ℕ
  T_L : ℕ
  kindOf : G.Domain → Fin K
  stepMax : Fin K → ℕ
  qKind : Fin K → ℕ
  qFin : ℕ
  Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  hLay : P.LayoutOK dOut
  hMaxAnsFit : P.n + maxAns < 2 ^ P.w
  hLawG : LawfulBitCodec G.Domain
  hNE_W : ShortAnsNonemptyAt W ansW_halt
  hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
    P.fallbackLen P.fallbackSteps ansA P.fallbackCode
  hGameEnc : ws.game.encQ = BitCodec.encode
  hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
    stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq)
  hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
    ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
        c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
        BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
        Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩
  hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
    Inv_loop qRem rem snap →
    ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)

section Link1LoopSec

variable {r_A : ℕ} {R : OracleRAMTransducer} {P : Link1Params R.r r_A}
  {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
  {In Out : Type} [BitCodec In] [BitCodec Out]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {K : ℕ}

private structure Link1CoreInv (E : Link1Env R P G W T (In := In) (Out := Out) (K := K))
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : LCfg R.r r_A)
    (snap_R : RAMSnapshot R.r) (rem : Fin K → ℕ) : Prop where
  hHA : ramRunHaltsAt G P.w P.p_A E.T_A E.Q_A E.Sp_A E.ansA (fun s => ∀ a ∈ s, a < P.addrBound)
    (fun out _ => ∃ b tl, BitCodec.decode (α := Bool) out = some (b, tl)) fuel_A c_A
  hCA : ramCanonQueriesAt G P.w P.n P.p_A E.T_A E.ansA fuel_A c_A
  hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) E.ansA)
    (ramExec P.w P.p_A E.T_A c_A)) (fun q => liftPred (fun t => decide (E.kindOf t = k)) q = true) (rem k)
  hFitsS : RAMDataFits P.w snap_R.data
  hInvS : E.Inv_loop (E.Q_A - c_A.queries) rem snap_R
  hRelA : P.AdvLinkRel snap_R c_A c_L
  hTimeA : c_L.time + (E.T_A - c_A.time) + (E.Q_A - c_A.queries) * perQueryLinkStepsAt P E.maxAns +
    2 * (∑ k : Fin K, rem k * E.stepMax k) + 16 * (∑ k : Fin K, rem k * E.qKind k) +
    9 + (2 * R.tFin + 16 * E.qFin + 3) + (18 + P.bankSize) ≤ E.T_L

private abbrev Link1Env.exec (E : Link1Env R P G W T (In := In) (Out := Out) (K := K)) :=
  ramExec (spec := W) P.w P.prog E.T_L

private abbrev npRamRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ} :=
  Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt (spec := spec) (r := r)

private theorem Link1Env.np_init (E : Link1Env R P G W T (In := In) (Out := Out) (K := K))
    {qInit : ℕ} {counts : Fin K → ℕ} {x : In} {c_R₀ : RAMCfg R.r}
    (hWireIn : E.ws.cIn.encode = BitCodec.encode)
    (hLoadR : ramLoad P.w (RAMSnapshot.empty R.r) (BitCodec.encode x) = some c_R₀)
    (hInitH : ∀ o ∈ supportAnsAt (spec := W) E.ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (E.ws.cIn.encode x)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ E.Inv_loop E.Q_A counts ⟨c.data, c.touched⟩) :
    npRamRunHaltsAt W P.w R.initP R.tInit qInit P.bankSize
      E.ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun _ σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ E.Inv_loop E.Q_A counts σ) R.tInit c_R₀ :=
  np_ramRunHaltsAt_of_phaseSupport (spec := W) E.hNE_W hLoadR (fun _ _ hp => hp.1) fun o' ho' => by
    rw [← hWireIn] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hInv⟩ := hInitH o' ho'
    exact ⟨out, c, rfl, ht, hq, hlt, hInv⟩

private theorem link1_adv_loop (E : Link1Env R P G W T (In := In) (Out := Out) (K := K))
    (Extra Goal : RAMCfg r_A → LCfg R.r r_A → RAMSnapshot R.r → (Fin K → ℕ) → Prop)
    (onDet : ∀ {c_A c_A' c_L c_L' snap_R rem},
      ramStepWithin (spec := G) P.w RAMMacros.none E.T_A P.p_A c_A = pure (.next c_A') →
      c_A.time < E.T_A → c_A'.queries = c_A.queries → E.exec c_L = E.exec c_L' → c_L'.queries = c_L.queries →
      (∀ rg, (∀ j : Fin r_A, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg) →
      Extra c_A c_L snap_R rem → (Extra c_A' c_L' snap_R rem → Goal c_A' c_L' snap_R rem) → Goal c_A c_L snap_R rem)
    (onRand : ∀ {c_A c_L snap_R rem s} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
      {c_L_next : Fin (c_A.data.regs s + 1) → LCfg R.r r_A},
      ramStepWithin (spec := G) P.w RAMMacros.none E.T_A P.p_A c_A =
        (liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun (v : Fin (c_A.data.regs s + 1)) => pure (.next (c_A_next v))) →
      c_A.time < E.T_A → (∀ v, (c_A_next v).queries = c_A.queries) →
      E.exec c_L = (liftM ((unifSpec + W).query (.inl (c_A.data.regs s))) >>= fun (v : Fin (c_A.data.regs s + 1)) => E.exec (c_L_next v)) →
      (∀ v, (c_L_next v).queries = c_L.queries ∧
        ∀ rg, (∀ j : Fin r_A, rg ≠ embA1 j) → (c_L_next v).data.regs rg = c_L.data.regs rg) →
      Extra c_A c_L snap_R rem →
      (∀ v, Extra (c_A_next v) (c_L_next v) snap_R rem → Goal (c_A_next v) (c_L_next v) snap_R rem) →
      Goal c_A c_L snap_R rem)
    (onQuery : ∀ {c_A c_L snap_R rem ptr len outR outLen kSite gq c_h0 c_R_h0},
      let k₀ := E.kindOf gq; let rem' := Function.update rem k₀ (rem k₀ - 1)
      let tStepGq := stepFuel P.w R.tStep R.tStepK E.ws.game gq
      E.Q_A - c_A.queries = (E.Q_A - (c_A.queries + 1)) + 1 → 0 < rem k₀ →
      ramLoad P.w snap_R (BitCodec.encode gq) = some c_R_h0 → RAMDataFits P.w c_R_h0.data →
      E.exec c_L = E.exec c_h0 → c_h0.pc = P.handleBasePC → c_R_h0.pc = 0 → c_R_h0.time = 0 → c_R_h0.queries = 0 →
      PhaseRel P.w P.bankBase P.bankSize c_R_h0 c_h0 →
      c_h0.queries = c_L.queries → activeCapSum P.mode c_h0 = activeCapSum P.mode c_L →
      (∀ j : Fin 4, c_h0.data.regs (capReg j) = c_L.data.regs (capReg j)) →
      QPrePres P c_A outR kSite gq c_h0 →
      E.qKind k₀ + (∑ k : Fin K, rem' k * E.qKind k) = ∑ k : Fin K, rem k * E.qKind k →
      c_h0.time + (2 * tStepGq + 16 * E.qKind k₀ + 3) + (18 + P.bankSize) ≤ E.T_L →
      npRamRunHaltsAt W P.w R.handleP tStepGq (E.qKind k₀) P.bankSize E.ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
        (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          E.Inv_loop (E.Q_A - (c_A.queries + 1)) rem' σ) tStepGq c_R_h0 →
      (∀ K_A : Option (List Bool × RAMCfg r_A) → Bool,
        ∃ k_raw : G.Range gq → OracleComp (unifSpec + G) Bool,
          K_A <$> ramExec (spec := G) P.w P.p_A E.T_A c_A = (liftM ((unifSpec + G).query (.inr gq)) >>= k_raw) ∧
          ∀ ans : G.Range gq, ShortAnsAt G E.ansA gq ans →
            k_raw ans = K_A <$> ramExec (spec := G) P.w P.p_A E.T_A (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans)) →
      (∀ {out_R : List Bool} {c_R_hEnd : RAMCfg R.r} {c_exH : LCfg R.r r_A},
        c_exH.pc = P.handleExitPC → c_R_hEnd.time ≤ tStepGq → c_R_hEnd.queries ≤ E.qKind k₀ →
        BitCodec.encode gq ++ out_R = BitCodec.encode (⟨gq, E.ws.game.decR gq out_R⟩ : Σ q', G.Range q') →
        E.Inv_loop (E.Q_A - (c_A.queries + 1)) rem' ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ →
        RAMDataFits P.w c_R_hEnd.data → PhaseRel P.w P.bankBase P.bankSize c_R_hEnd c_exH →
        unpackWords P.w c_exH.data.mem (c_exH.data.regs regOutPtr) (c_exH.data.regs regOutLen) = out_R →
        P.bankBase ≤ c_exH.data.regs regOutPtr →
        c_exH.data.regs regOutPtr + wordsFor P.w (c_exH.data.regs regOutLen) ≤ P.bankBase + P.bankSize →
        c_exH.time ≤ c_h0.time + 2 * c_R_hEnd.time + 16 * c_R_hEnd.queries + 3 →
        c_exH.touched ⊆ c_h0.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize) →
        (∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_exH.data.mem addr = c_h0.data.mem addr) →
        (∀ rg, IsRelocPreservedReg P.mode rg → c_exH.data.regs rg = c_h0.data.regs rg) →
        ∃ (ans_eff : G.Range gq) (c_L' : LCfg R.r r_A),
          ShortAnsAt G E.ansA gq ans_eff ∧ (out_R.length ≤ E.ansA gq → ans_eff = E.ws.game.decR gq out_R) ∧
          E.exec c_exH = E.exec c_L' ∧ c_L'.queries = c_exH.queries ∧
          activeCapSum P.mode c_L' = activeCapSum P.mode c_exH ∧
          (∀ j : Fin 4, c_L'.data.regs (capReg j) = c_exH.data.regs (capReg j)) ∧
          (Extra (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans_eff) c_L' ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ rem' →
            Goal (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans_eff) c_L' ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ rem')) →
      Extra c_A c_L snap_R rem → Goal c_A c_L snap_R rem)
    (onHalt : ∀ {c_A c_L snap_R rem b c_fin0 c_R_fin0},
      (∀ (K_A : Option (List Bool × RAMCfg r_A) → Bool),
        (∀ out remB c', BitCodec.decode (α := Bool) out = some (b, remB) → K_A (some (out, c')) = b) →
        K_A <$> ramExec (spec := G) P.w P.p_A E.T_A c_A = pure b) →
      ramLoad P.w snap_R (BitCodec.encode b) = some c_R_fin0 → RAMDataFits P.w c_R_fin0.data →
      E.exec c_L = E.exec c_fin0 → c_fin0.pc = P.finBasePC → c_R_fin0.pc = 0 → c_R_fin0.time = 0 → c_R_fin0.queries = 0 →
      PhaseRel P.w P.bankBase P.bankSize c_R_fin0 c_fin0 → P.AbortReady c_fin0 →
      c_fin0.queries = c_L.queries → activeCapSum P.mode c_fin0 = activeCapSum P.mode c_L →
      (∀ j : Fin 4, c_fin0.data.regs (capReg j) = c_L.data.regs (capReg j)) →
      c_fin0.time + (2 * R.tFin + 16 * E.qFin + 3) + (18 + P.bankSize) ≤ E.T_L →
      npRamRunHaltsAt W P.w R.finishP R.tFin E.qFin P.bankSize E.ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
        (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
        R.tFin c_R_fin0 → Extra c_A c_L snap_R rem → Goal c_A c_L snap_R rem) :
    ∀ fuel_A c_A c_L snap_R rem, Link1CoreInv E fuel_A c_A c_L snap_R rem →
      Extra c_A c_L snap_R rem → Goal c_A c_L snap_R rem := by
  have hw := E.hLay.w_ge; have hFb := E.hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, _, _, _, _, _, _, _, _, hSegAdv⟩ := P.prog_segments hFb
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ hC; exact False.elim hC.hHA
  | succ _ ih =>
      intro c_A c_L snap_R rem ⟨hHA, hCA, hQBA, hFitsS, hInvS, hRelA, hTimeA⟩ hEx
      rcases adv_step_classify_at G W (embA1 (r_R := R.r)) embA1_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (by simp [List.nodup_cons, sysReg, Fin.ext_iff]) (fun _ => by tl1a_nmem)
          (maxTime_L := E.T_L) hSegAdv hHA hRelA.pc_eq hRelA.regs_A hRelA.mem_A with
        ⟨c_A', hSW, hHA', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htPreA, hSW, hHA_next, htq_next, hStepL⟩ |
        ⟨ptr, len, outR, outLen, kSite, gq, remBits, hpA, ⟨hkSite, hSiteEq⟩, hqALt,
          htPreQ, hFitPtrA, hQRangeA, hUnpEq, hDecQ, hPostQA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hOutDef, hUnpL, htPreH, _, hHRange, hPostA, hStubH⟩
      · have ⟨htA'_le, _⟩ := tl2_ramRunHaltsAt_bounds hHA'
        obtain ⟨c_L', hExL, hpcL', hRegsA', hRgOth, hMemA', hMemGe, htL', hqL', hTcL'⟩ := hStepL (by omega)
        exact onDet hSW (by omega) hqA' hExL hqL' hRgOth hEx fun hEx' =>
          ih c_A' c_L' snap_R rem ⟨hHA', ramCanonQueriesAt_step_det hCA hSW,
            fun k => adv_det_exec_eq hSW (by omega) ▸ hQBA k, hFitsS, hqA' ▸ hInvS,
            advLinkRel_of_advStep P E.hLay hRelA hpcL' hRegsA' hRgOth hMemA' hMemGe hTcL',
            by rw [hqA', htL', htA']; omega⟩ hEx'
      · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        exact onRand hSW (by omega) (fun v => (htq_next v).2) hExL
          (fun v => let ⟨_, _, hO, _, _, hq, _⟩ := hBrL v; ⟨hq, hO⟩) hEx fun v hExV =>
          let ⟨hpcLv, hRegsAv, hRgOth, hMemLv, htLv, _, hTcLv⟩ := hBrL v
          let ⟨htAv, hqAv⟩ := htq_next v
          let ⟨htAv_le, _⟩ := tl2_ramRunHaltsAt_bounds (hHA_next v)
          ih (c_A_next v) (c_L_next v) snap_R rem ⟨hHA_next v, ramCanonQueriesAt_step_rand hCA hSW v,
            fun k => qb_rand_cont (by
              have hk0 := hQBA k
              rw [adv_rand_exec_eq hSW (by omega), simulateQ_bind, simulateQ_spec_query] at hk0; exact hk0) v,
            hFitsS, hqAv ▸ hInvS,
            advLinkRel_of_advStep P E.hLay hRelA hpcLv hRegsAv hRgOth
              (fun a ha => by rw [hMemLv, randStep_mem_eq hpA hSW v]; exact hRelA.mem_A a ha)
              (fun _ _ => by rw [hMemLv]) (by rw [hTcLv]; exact Finset.subset_union_left),
            by rw [hqAv, htLv, htAv]; omega⟩ hExV
      · let k₀ := E.kindOf gq; let rem' := Function.update rem k₀ (rem k₀ - 1)
        have hQSubEq : E.Q_A - c_A.queries = (E.Q_A - (c_A.queries + 1)) + 1 := by omega
        have hMulSplit : (E.Q_A - c_A.queries) * perQueryLinkStepsAt P E.maxAns =
            (63 * P.n + 21 * E.maxAns + 2 * P.w + 91) + (E.Q_A - (c_A.queries + 1)) * perQueryLinkStepsAt P E.maxAns := by
          rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
        obtain ⟨hLenQLe, hUnpGq, rfl, hCanonNext⟩ :=
          ramCanonQueriesAt_at_query_local E.hLawG hCA hpA htPreQ hFitPtrA hDecQ
        have hGqLen : (BitCodec.encode gq).length ≤ P.n := by
          rw [← hUnpGq, unpackWords_length (by omega)]; exact hLenQLe
        have hPreT : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ E.T_A := by omega
        have hSimQ : simulateQ (restrictAnsAt (spec := G) E.ansA) (ramExec P.w P.p_A E.T_A c_A) =
            liftM ((unifSpec + specAnsAt G E.ansA).query (.inr gq)) >>= fun ans =>
              simulateQ (restrictAnsAt (spec := G) E.ansA)
                (ramExec P.w P.p_A E.T_A (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans.1)) := by
          rw [ramExec_step P.w P.p_A E.T_A c_A (by omega)]; unfold ramStepWithin ramStep
          simp only [hpA, ramInstrPreCost, hPreT, hFitPtrA, hDecQ, ↓reduceIte, bind_assoc, simulateQ_bind]
          change (Subtype.val <$> (liftM ((unifSpec + specAnsAt G E.ansA).query (.inr gq)) :
              OracleComp (unifSpec + specAnsAt G E.ansA) { a : G.Range gq // ShortAnsAt G E.ansA gq a })) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
          obtain ⟨hF1, hF2, hT, _, _⟩ := hPostQA ans.1 ans.2; simp [nextAdvCfgAt, hF1, hF2, hT]
        obtain ⟨hPosRem, hQBNext'⟩ := qb_kind_step (S := specAnsAt G E.ansA) E.kindOf rem
          (fun k => hSimQ ▸ hQBA k)
        obtain ⟨c_st, hsStub, hpcSt, hMemSt, hqSt, hTcSt, htSt, hAPtrSt, hALenSt, hAOutSt, hRetSt, hRgSt⟩ :=
          hStubL (lt_trans (lt_of_lt_of_le hkSite (advQuerySitesAux_length_le 0 P.p_A)) E.hLay.p_A_fit) (by omega)
        obtain ⟨hZSt, hOSt, hWSt, hBkSt, hBSzSt, hStgSt, hCapSt, hCapFitSt, hAbSt, hRgRSt, hMemRSt⟩ :=
          advLinkRel_stub P hRelA hRgSt hMemSt hTcSt
        obtain ⟨c_h0, c_R_h0, hLoadRH, hFitsRH0, hsQPre, hpcH0, hpcRH0, htRH0, hqRH0, hRelH0,
            hAbH0, hqH0, hCSH0, hCapH0, htH0, hWH0, hStgH0, hALenH0, hAOutH0, hRetH0, hUnpStgH0,
            hRegsAH0, hMemAH0⟩ :=
          P.qPre_exec (W := W) (maxTime := E.T_L) E.hLay hFb snap_R hFitsS c_st (BitCodec.encode gq) hpcSt
            hZSt hOSt hWSt hBkSt hBSzSt hStgSt hCapFitSt hAbSt hRgRSt hMemRSt
            (by rw [hMemSt, hAPtrSt, hALenSt, hUnpEq, hUnpGq]) (hALenSt ▸ hLenQLe)
            (by rw [hAPtrSt, hALenSt]; exact hFitPtrA) (by rw [hAPtrSt, hALenSt]; exact hQRangeA) (by omega)
        have hQPre : QPrePres P c_A outR kSite gq c_h0 :=
          ⟨hAbH0, hWH0, hStgH0, hALenH0, hAOutH0.trans hAOutSt, hRetH0.trans hRetSt, hUnpStgH0,
           fun j => (hRegsAH0 j).trans ((hRgSt (embA1 j) (by tl1a_nmem)).trans (hRelA.regs_A j)),
           fun a ha => (hMemAH0 a ha).trans (hMemSt ▸ hRelA.mem_A a ha), hGqLen⟩
        let tStepGq := stepFuel P.w R.tStep R.tStepK E.ws.game gq
        have hFuelLeMax : tStepGq ≤ E.stepMax k₀ := E.hStepFuel gq hGqLen
        have hFS := (finSum_update_sub_one rem E.stepMax k₀ hPosRem).symm
        have hQSumSplit := (finSum_update_sub_one rem E.qKind k₀ hPosRem).symm
        have hNP_hdl := np_ramRunHaltsAt_of_phaseSupport (spec := W)
          (post := fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
            E.Inv_loop (E.Q_A - (c_A.queries + 1)) rem' σ)
          E.hNE_W hLoadRH (fun _ _ hp => hp.1) fun o' ho' => by
            rw [← E.hGameEnc] at ho'
            obtain ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩ :=
              E.hStepH (E.Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hInvS) hPosRem hGqLen o' ho'
            exact ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩
        exact onQuery (ptr := ptr) (len := len) (outR := outR) (outLen := outLen)
          hQSubEq hPosRem hLoadRH hFitsRH0 (hsStub.trans hsQPre) hpcH0 hpcRH0 htRH0 hqRH0 hRelH0
          (hqH0.trans hqSt) (hCSH0.trans (activeCapSum_congr fun j _ => hCapSt j))
          (fun j => (hCapH0 j).trans (hCapSt j)) hQPre hQSumSplit.symm
          (by dsimp only [tStepGq, k₀, rem'] at *; omega) hNP_hdl
          (fun K_A => ⟨fun ans => K_A <$> (do
            let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits P.w b
            let st ← if Fits P.w b.length ∧ Fits P.w (c_A.data.regs outR + wL.length) then
              if (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans).time ≤ E.T_A then
                pure (RAMStep.next (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans)) else pure RAMStep.fault
              else pure RAMStep.fault
            match st with | .next c' => ramExec P.w P.p_A E.T_A c' | .halt out c' => pure (some (out, c')) | .fault => pure none),
            by rw [ramExec_step P.w P.p_A E.T_A c_A (by omega)]; unfold ramStepWithin ramStep
               simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, hFitPtrA, hDecQ, bind_assoc, map_bind]
               refine bind_congr fun ans => ?_; dsimp only [nextAdvCfgAt]
               by_cases h1 : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                 Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)
               · by_cases h2 : c_A.time + (1 + (wordsFor P.w (c_A.data.regs len) +
                     (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)) ≤ E.T_A <;>
                   simp [h1, h2, Nat.add_assoc, Finset.union_assoc]
               · simp [h1],
            fun ans hSh => by
              obtain ⟨hF1, hF2, hTA, _, _⟩ := hPostQA ans hSh
              have hTA' : (nextAdvCfgAt P.w c_A ptr len outR outLen gq ans).time ≤ E.T_A := hTA
              simp [hF1, hF2, hTA']⟩)
          (fun hpcExH htREndH hqREndH hEncPair hInvNext hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H hTExH hTcExH hMExH hPExH => by
            obtain ⟨ans_eff, c_L', hShortEff, hAnsEq, hsQPost, hAdvRel', hqL', hCSL', hCapPost, htL'⟩ :=
              qPost_exec_reloc_at P (W := W) (maxTime := E.T_L) E.hLay E.hMaxAnsFit E.hFbSpec hkSite hSiteEq hEncPair hQPre
                hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH
                (fun ans hSh => let ⟨h1, h2, _, h4, _⟩ := hPostQA ans hSh; ⟨h1, h2, h4⟩)
                (by dsimp only [tStepGq, k₀, rem'] at *; omega)
            obtain ⟨hF1, hF2, hTA', _, hHA_eff⟩ := hPostQA ans_eff hShortEff
            exact ⟨ans_eff, c_L', hShortEff, hAnsEq, hsQPost, hqL', hCSL', hCapPost, fun hEx' =>
              ih _ c_L' ⟨_, _⟩ rem' ⟨hHA_eff, hCanonNext ans_eff hShortEff hF1 hF2 hTA',
                hQBNext' ⟨ans_eff, hShortEff⟩, hFitsRH1, hInvNext, hAdvRel',
                by dsimp only [nextAdvCfgAt, tStepGq, k₀, rem'] at *; omega⟩ hEx'⟩) hEx
      · obtain ⟨b, remB, hDecB⟩ := hPostA
        have hOutCons : outBits = b :: remB := by
          rcases outBits with _ | ⟨b0, tl⟩
          · simp [BitCodec.decode] at hDecB
          · simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDecB; rcases hDecB with ⟨rfl, rfl⟩; rfl
        have hPtrLt : c_A.data.regs ptr < P.addrBound := by
          have hL := unpackWords_length (w := P.w) (by omega) c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
          rw [← hOutDef, hOutCons] at hL; simp at hL
          have hWFPos : 0 < wordsFor P.w (c_A.data.regs len) := by
            simp only [wordsFor, show P.w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          exact hHRange _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        obtain ⟨c_h, hsHStub, hpcH, hMemH, hqH, hTcH, htH, hAPtrH, hALenH, hRgH⟩ := hStubH (by omega)
        obtain ⟨hZH, hOH, _, hBkH, hBSzH, _, hCapH, hCapFitH, hAbH, hRgRH, hMemRH⟩ :=
          advLinkRel_stub P hRelA (fun rg hrg => hRgH rg fun h => hrg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)) hMemH hTcH
        obtain ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsBool, hpcFin0, hpcRF0, htRF0, hqRF0,
            hRelF0, hAbF0, hqF0, hCSF0, hCapF0, htF0⟩ :=
          P.hHandler_exec (W := W) (maxTime := E.T_L) E.hLay hFb snap_R hFitsS c_h b remB hpcH
            hZH hOH hBkH hBSzH hCapFitH hAbH hRgRH hMemRH
            (hAPtrH ▸ hPtrLt) (by rw [hMemH, hAPtrH, hALenH, hUnpL, hOutCons]) (by omega)
        have hNP_fin := np_ramRunHaltsAt_of_phaseSupport (spec := W)
          (post := fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
            ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
          E.hNE_W hLoadRF (fun _ _ hp => hp.1) fun o' ho' => by
            obtain ⟨out, c, rfl, ht, hq, hlt, hDecY⟩ := E.hFinH (E.Q_A - c_A.queries) rem snap_R b hInvS o' ho'
            exact ⟨out, c, rfl, ht, hq, hlt, hDecY⟩
        exact onHalt (fun K_A hKA => by
            rw [ramExec_step P.w P.p_A E.T_A c_A (by omega), hSW, pure_bind, map_pure, hKA outBits remB c_A' hDecB])
          hLoadRF hFitsRF0 (hsHStub.trans hsBool) hpcFin0 hpcRF0 htRF0 hqRF0 hRelF0 hAbF0
          (hqF0.trans hqH) (hCSF0.trans (activeCapSum_congr fun j _ => hCapH j))
          (fun j => (hCapF0 j).trans (hCapH j)) (by omega) hNP_fin hEx

end Link1LoopSec

/-- **Worst-case per-kind halting of `P.prog` under per-query answer budget `ansA` (`prog_halts_at`)**. -/
theorem prog_halts_at {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {ansA : G.Domain → ℕ} {maxAns : ℕ}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L Q_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hLawOut : LawfulBitCodec Out)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : P.mode ≠ .uncapped)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A ansA
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A ansA
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (hInitH : ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hQL : modeCapTotal P.mode P.caps ≤ Q_L ∨ qInit + (∑ k : Fin K, counts k * qKind k) + qFin ≤ Q_L)
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * perQueryLinkStepsAt P maxAns + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      RAMPhaseHaltsStepAt W P.w P.prog T_L Q_L P.totalAddrBound ansW_halt
        (fun s => ∀ a ∈ s, a < P.totalAddrBound)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
        (RAMSnapshot.empty (linkRegs R.r (r_A + 1))) (BitCodec.encode x) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩; intro x hxLen
  let E : Link1Env R P G W T (In := In) (Out := Out) (K := K) :=
    ⟨ansW_halt, ansA, maxAns, dOut, ws, T_A, Q_A, Sp_A, T_L, kindOf, stepMax, qKind, qFin,
     Inv_loop, hLay, hMaxAnsFit, hLawG, hNE_W, hFbSpec, hGameEnc, hStepFuel, hStepH, hFinH⟩
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, _⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, _, _, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, hqL₀, htL₀,
    _, hCS₀, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ := P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by omega)
  refine ramPhaseHaltsStepAt_of_ramExec hNE_W hLoadL fun o ho₀ => ?_
  rw [hsBoot] at ho₀
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH
  rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have finishAbort : ∀ {c_ab}, o ∈ supportAnsAt (spec := W) ansW_halt (ramExec (spec := W) P.w P.prog T_L c_ab) →
      c_ab.pc = P.abortPC → P.AbortReady c_ab → c_ab.time + 2 ≤ T_L → c_ab.queries ≤ Q_L →
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
        (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) :=
    fun {c_ab} hoAb hpcAb hAbReady htAb hqAb => by
      obtain ⟨c_end, hExAb, htEnd, hqEnd, hTcEnd, hDecEnd⟩ := P.abortPC_exec (W := W) hLawOut hLay hFb c_ab hpcAb hAbReady htAb
      rw [hExAb] at hoAb; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoAb
      exact ⟨BitCodec.encode dOut, c_end, hoAb, htEnd, hqEnd ▸ hqAb, hTcEnd, dOut, [], hDecEnd⟩
  rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by omega) hBankFit hMode (hpInitEq ▸ hSegInit)
      (E.np_init hWireIn hLoadR (hInitH x hxLen)) hFitsR₀ hRel₀
      (by rw [hpcInit, hpcR₀]; simp [relocOff]) (by dsimp [perQueryLinkStepsAt] at hTL; omega) o ho₀ with
    ⟨_, c_R_initEnd, c_ex0, hoEx0, hpcEx0, _, _, htREnd0, hqREnd0, ⟨_, hInv0⟩, hFitsR1, hRel1,
      _, _, _, hTEx0, hQEx0, hCSEx0, hTcEx0, hMEx0, hPEx0⟩ |
    ⟨_, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
  · let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
    rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [perQueryLinkStepsAt] at hTL; omega)] at hoEx0
    refine link1_adv_loop E
      (Extra := fun _ c_L _ rem =>
        c_L.queries + activeCapSum P.mode c_L ≤ modeCapTotal P.mode P.caps ∧
        c_L.queries + (∑ k : Fin K, rem k * qKind k) + qFin ≤ qInit + (∑ k : Fin K, counts k * qKind k) + qFin ∧
        o ∈ supportAnsAt (spec := W) ansW_halt (E.exec c_L))
      (Goal := fun _ _ _ _ => ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
        (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
      (fun _ _ _ hExL hqL' hRgOth ⟨hQCap, hQSum, hoL⟩ k => k ⟨by
        rw [hqL', activeCapSum_congr fun j _ => hRgOth (capReg j) (capReg_ne_embA1 j)]; exact hQCap,
        hqL' ▸ hQSum, hExL ▸ hoL⟩)
      (fun _ _ _ hExL hBrL ⟨hQCap, hQSum, hoL⟩ k => by
        rw [hExL] at hoL; simp only [supportAnsAt, simulateQ_bind, support_bind, Set.mem_iUnion] at hoL
        obtain ⟨v, _, hoV⟩ := hoL; obtain ⟨hqLv, hRgOth⟩ := hBrL v
        exact k v ⟨by rw [hqLv, activeCapSum_congr fun j _ => hRgOth (capReg j) (capReg_ne_embA1 j)]; exact hQCap,
          hqLv ▸ hQSum, hoV⟩)
      (fun _ _ _ hFitsRH0 hsPre hpcH0 hpcRH0 htRH0 hqRH0 hRelH0 hqH0 hCSH0 _ hQPre hQSumSplit hTimeHdl hNP_hdl _ stepQPost ⟨hQCap, hQSum, hoL⟩ => by
        rw [hsPre] at hoL; dsimp only [E, Link1Env.exec] at *
        rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by omega) hBankFit hMode (hpHdlEq ▸ hSegHdl)
            hNP_hdl hFitsRH0 hRelH0 (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by omega) o hoL with
          ⟨_, _, c_exH, hoExH, hpcExH, _, _, htREndH, hqREndH, ⟨_, hEncPair, hInvNext⟩, hFitsRH1, hRelH1,
            hOutEqH, hOB1H, hOB2H, hTExH, hQExH, hCSExH, hTcExH, hMExH, hPExH⟩ |
          ⟨_, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
        · obtain ⟨_, c_L', _, _, hsQPost, hqL', hCSL', _, k⟩ :=
            stepQPost hpcExH htREndH hqREndH hEncPair hInvNext hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H
              (by rw [htRH0, hqRH0, Nat.sub_zero, Nat.sub_zero] at hTExH; exact hTExH) hTcExH hMExH hPExH
          exact k ⟨by omega, by omega, hsQPost ▸ hoExH⟩
        · exact finishAbort hoAb hpcAb (presAbort P hLay hQPre.ab hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> omega))
      (fun _ _ hFitsRF0 hsBool hpcFin0 hpcRF0 htRF0 hqRF0 hRelF0 hAbF0 hqF0 hCSF0 _ hTimeFin hNP_fin ⟨hQCap, hQSum, hoL⟩ => by
        rw [hsBool] at hoL; dsimp only [E, Link1Env.exec] at *
        rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by omega) hBankFit hMode (hpFinEq ▸ hSegFin)
            hNP_fin hFitsRF0 hRelF0 (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by omega) o hoL with
          ⟨out_fin, _, c_exF, hoExF, hpcExF, _, _, htREndF, hqREndF, ⟨_, hDecFin⟩, _, _, hOutEqF,
            hOB1F, hOB2F, hTExF, hQExF, hCSExF, hTcExF, hMExF, hPExF⟩ |
          ⟨_, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
        · obtain ⟨c_end, hExFin, htEnd, hqEnd, hTcEnd⟩ := P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin
            hpcExF hOutEqF hOB1F hOB2F (presAbort P hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by omega)
          rw [hExFin] at hoExF
          change o ∈ supportAnsAt (spec := W) ansW_halt (pure (some (out_fin, c_end))) at hoExF
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoExF
          exact ⟨out_fin, c_end, hoExF, htEnd, by rcases hQL with h | h <;> omega, hTcEnd, hDecFin⟩
        · exact finishAbort hoAb hpcAb (presAbort P hLay hAbF0 hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> omega))
      T_A c_A₀ c_L0 ⟨c_R_initEnd.data, c_R_initEnd.touched⟩ counts
      ⟨tl2_ramRunHaltsAt_iff.1 hHaltsA₀', hAdvCanon c_A₀ hLoadA,
        fun k => isQueryBoundP_ramExec_of_oa_at hLoadA hAdvEq (hKindBnd k), hFitsR1,
        by rw [hqA₀, Nat.sub_zero]; exact hInv0,
        advLinkRel_of_init P hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0,
        by dsimp only [E, c_L0]; simp only [hqA₀, htA₀, Nat.sub_zero]; omega⟩
      ⟨by rw [show activeCapSum P.mode c_L0 = activeCapSum P.mode c_ex0 from activeCapSum_congr fun _ _ => rfl]
          dsimp only [c_L0]; rw [hCSEx0, hqL₀, Nat.zero_add]; exact hCS₀,
       by dsimp only [c_L0]; omega, hoEx0⟩
  · exact finishAbort hoAb hpcAb (presAbort P hLay hAb₀ hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> omega)

section QBFuelSec

variable {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r : ℕ}

private theorem isQueryBoundP_ramStepWithin_one (w maxTime : ℕ) (p : RAMProgram r) (c : RAMCfg r) (pred : ι → Bool) :
    IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c)
      (fun t => liftPred pred t = true) 1 := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · simp
  · dsimp only; split_ifs with hPre
    · refine isQueryBoundP_bind (n := 1) (m := 0) ?_
        (fun st _ => by cases st <;> (dsimp only; try split_ifs) <;> simp)
      unfold ramStep; simp only [hp]
      cases ins with
      | rand _ s =>
          change IsQueryBoundP (liftM ((unifSpec + W).query (.inl (c.data.regs s))) >>= _) _ 1
          rw [isQueryBoundP_query_bind_iff]; simp [liftPred]
      | query ptr len _ _ =>
          dsimp only; split_ifs with hF1
          · rcases BitCodec.decode (α := W.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qr
            · simp
            · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr qr.1)) >>= _) _ 1
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inr (by decide), fun _ => by split_ifs <;> simp⟩
          · simp
      | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
      | halt _ _ => dsimp only; split_ifs <;> simp
      | _ => simp
    · simp

private theorem isQueryBoundP_ramRunWithin_fuel (w maxTime : ℕ) (p : RAMProgram r) (pred : ι → Bool) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
        (fun t => liftPred pred t = true) fuel
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin]; rw [← Nat.add_comm 1 fuel]
      refine isQueryBoundP_bind (isQueryBoundP_ramStepWithin_one w maxTime p c pred) fun st _ => ?_
      cases st with
      | next c' => exact isQueryBoundP_ramRunWithin_fuel w maxTime p pred fuel c'
      | halt _ _ | fault => simp

private theorem isQueryBoundP_evalRAMPhase_fuel (w fuel : ℕ) (p : RAMProgram r) (snap : RAMSnapshot r)
    (bs : List Bool) (pred : ι → Bool) :
    IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs)
      (fun t => liftPred pred t = true) fuel := by
  unfold evalRAMPhase ramRunPhase; rw [← Nat.add_zero fuel]
  refine isQueryBoundP_bind ?_ (fun o _ => by cases o <;> simp)
  cases ramLoad w snap bs with
  | none => simp
  | some c₀ => exact isQueryBoundP_ramRunWithin_fuel w fuel p pred fuel c₀

end QBFuelSec

private theorem isQueryBoundP_runRAMHandleLoop_sum {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {aOut : Type}
    [BitCodec G.Domain] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w n : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {K : ℕ} (kindOf : G.Domain → Fin K) (stepMax : Fin K → ℕ)
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n → tStep gq ≤ stepMax (kindOf gq))
    (pred : ιW → Bool) :
    ∀ {oa : OracleComp (unifSpec + G) aOut} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot r),
      AllQueriesFit n oa →
      (∀ k : Fin K, IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      IsQueryBoundP (runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut oa fuel snap)
        (fun t => liftPred pred t = true) (∑ k : Fin K, rem k * stepMax k) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ _; change IsQueryBoundP (pure (b, _)) _ _; simp
  | query_bind q _ ih =>
      intro fuel rem snap hFit hKB
      rcases q with u | gq
      · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
        exact fun v => ih v fuel rem snap (hFit v) fun k => qb_rand_cont (hKB k) v
      · cases fuel with
        | zero => change IsQueryBoundP (pure (cAOut.defaultVal, snap)) _ _; simp
        | succ fuel' =>
            obtain ⟨hPos, hKB'⟩ := qb_kind_step kindOf rem hKB
            rw [← finSum_update_sub_one rem stepMax (kindOf gq) hPos]
            change IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq) >>= _) _ _
            exact isQueryBoundP_bind
              (IsQueryBoundP.mono (isQueryBoundP_evalRAMPhase_fuel w (tStep gq) handleP snap (game.encQ gq) pred)
                (hStepFuel gq hFit.1)) fun p _ => ih (game.decR gq p.1) fuel' _ p.2 (hFit.2 _) (hKB' _)

private theorem kernel_swap_honest_at (R : OracleRAMTransducer)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n Q_A : ℕ} {ansW_halt : W.Domain → ℕ} {ansA : G.Domain → ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop} (ws : TransducerWireSpec G W T In Unit Bool Out)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} (x : In)
    (hAdvEq : eqOnAnsAt (spec := G) ansA oa₁ oa₂) (hAdvFit : AllQueriesFit n oa₂)
    (hKindBnd : ∀ k : Fin K, IsQueryBoundP oa₂ (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hInitHonest : ∀ p₀ ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (ws.cIn.encode x)), Inv_honest Q_A counts p₀.2)
    (hStepHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n →
      ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ ansA gq ∧ Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2) :
    let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
    simulateQ (restrictHonest honestW') (R.evalKernel w RAMMacros.none ws (fun _ => oa₁) x Q_A) =
      simulateQ (restrictHonest honestW') (R.evalKernel w RAMMacros.none ws (fun _ => oa₂) x Q_A) := by
  intro honestW'; let simH : ∀ {α : Type}, OracleComp (unifSpec + W) α → OracleComp (unifSpec + specHonest W honestW') α :=
    simulateQ (restrictHonest honestW')
  unfold OracleRAMTransducer.evalKernel; rw [simulateQ_bind, simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hLoopEq : ∀ {o₁ o₂ : OracleComp (unifSpec + G) Bool} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) ansA o₁ o₂ → AllQueriesFitShortAt G n ansA o₂ →
      (∀ k : Fin K, IsQueryBoundP o₂ (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      Inv_honest fuel rem snap →
      simH (runRAMHandleLoop (W_chal := W) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut o₁ fuel snap) =
      simH (runRAMHandleLoop (W_chal := W) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut o₂ fuel snap) := by
    intro o₁; induction o₁ with
    | pure _ => intro _ _ _ _ hEq _ _ _; rw [eqOnAnsAt_pure_left hEq]; rfl
    | queryBind q _ ih =>
        intro o₂ fuel rem snap hEq hFit hKB hIH; rcases q with u | t
        · obtain ⟨_, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
          change simH (liftM ((unifSpec + W).query (.inl u)) >>= _) = simH (liftM ((unifSpec + W).query (.inl u)) >>= _)
          dsimp only [simH]; rw [simulateQ_bind, simulateQ_bind]
          exact bind_congr fun v => ih v fuel rem snap (hk v) (hFit v) (fun k => qb_rand_cont (hKB k) v) hIH
        · obtain ⟨_, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
          cases fuel with
          | zero => rfl
          | succ fuel' =>
              obtain ⟨hPosK, hKB'⟩ := qb_kind_step kindOf rem hKB
              change simH (evalRAMPhase (spec := W) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game t) snap (ws.game.encQ t) >>= _) =
                simH (evalRAMPhase (spec := W) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game t) snap (ws.game.encQ t) >>= _)
              dsimp only [simH]; rw [simulateQ_bind, simulateQ_bind]
              refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
              obtain ⟨hEncP, hLenP, hIHNext⟩ := hStepHonest fuel' rem snap t hIH hPosK hFit.1 p
                (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp)
              have hShortAns : ShortAnsAt G ansA t (ws.game.decR t p.1) := by
                change (BitCodec.encode (⟨t, ws.game.decR t p.1⟩ : Σ q', G.Range q')).length ≤ _
                rw [← hEncP, List.length_append]; omega
              exact ih (ws.game.decR t p.1) fuel' _ p.2 (hk _ hShortAns) (hFit.2 _ hShortAns) (hKB' _) hIHNext
  dsimp only [simH] at hLoopEq
  rw [simulateQ_bind, simulateQ_bind,
    hLoopEq Q_A counts p₀.2 hAdvEq (allQueriesFitShortAt_of_allQueriesFit ansA hAdvFit) hKindBnd
      (hInitHonest p₀ (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp₀))]

/-- **Full observational equivalence of `Link1Params.prog` along honest challenger runs under
per-query game answer budget `ansA` (`prog_obs_honest_at`)**. -/
theorem prog_obs_honest_at {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {ansA : G.Domain → ℕ} {maxAns : ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hTLFit : T_L ≤ 2 ^ P.w)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hQLenR : ∀ (p_R : RAMProgram R.r) {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      (p_R = R.initP ∨ p_R = R.handleP ∨ p_R = R.finishP) →
      RAMDataFits P.w c_R'.data → p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor P.w (c_R'.data.regs len)), x < P.bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain)
        (unpackWords P.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min P.n_q (2 ^ P.w - 1))
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A ansA
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A ansA
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hAdvFit : AllQueriesFit P.n oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (x : In) (hxLen : (BitCodec.encode x).length ≤ P.n_in)
    (hInitH : ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hInitHonest : ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)), Inv_honest Q_A counts p₀.2)
    (hStepHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ ansA gq ∧
        Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2)
    (hQCaps : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW_halt)
          (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (P.caps j))
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * perQueryLinkStepsAt P maxAns + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
    simulateQ (restrictHonest honestW')
      (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
    simulateQ (restrictHonest honestW')
      (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩; dsimp only
  let E : Link1Env R P G W T (In := In) (Out := Out) (K := K) :=
    ⟨ansW_halt, ansA, maxAns, dOut, ws, T_A, Q_A, Sp_A, T_L, kindOf, stepMax, qKind, qFin,
     Inv_loop, hLay, hMaxAnsFit, hLawG, hNE_W, hFbSpec, hGameEnc, hStepFuel, hStepH, hFinH⟩
  let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
  let simH : ∀ {α : Type}, OracleComp (unifSpec + W) α → OracleComp (unifSpec + specHonest W honestW') α :=
    simulateQ (restrictHonest honestW')
  let oa_RAM := evalOracleRAM (spec := G) P.w RAMMacros.none P.p_A dOut_A T_A ()
  have hKernelSwap := kernel_swap_honest_at R (w := P.w) (n := P.n) (Q_A := Q_A)
    (ansW_halt := ansW_halt) ws kindOf counts Inv_honest x hAdvEq hAdvFit hKindBnd hInitHonest hStepHonest
  rw [← hKernelSwap]
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hQCaps_RAM : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP (simH (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (min (P.caps j) (2 ^ P.w - 1)) := fun j hj => by
    dsimp only [simH]; rw [hKernelSwap]
    refine isQueryBoundP_min (isQueryBoundP_narrowHonest ansW_halt honestW (hQCaps j hj)) ?_
    have hRawFuel : IsQueryBoundP (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A)
        (fun t => liftPred (clsPred j) t = true) (R.tInit + ((∑ k : Fin K, counts k * stepMax k) + R.tFin)) := by
      unfold OracleRAMTransducer.evalKernel
      exact isQueryBoundP_bind (isQueryBoundP_evalRAMPhase_fuel P.w R.tInit R.initP _ _ (clsPred j))
        fun p₀ _ => isQueryBoundP_bind (isQueryBoundP_runRAMHandleLoop_sum P.w P.n R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut kindOf stepMax hStepFuel
          (clsPred j) Q_A counts p₀.2 hAdvFit hKindBnd) fun bs _ => by
          rw [← Nat.add_zero R.tFin]
          exact isQueryBoundP_bind (isQueryBoundP_evalRAMPhase_fuel P.w R.tFin R.finishP bs.2 _ (clsPred j))
            (fun _ _ => by simp)
    exact IsQueryBoundP.mono (isQueryBoundP_narrowHonest ansW_halt honestW
      (isQueryBoundP_simulateQ_restrictAnsAt ansW_halt hRawFuel)) (by dsimp [perQueryLinkStepsAt] at hTL; omega)
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, _⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, htR₀, hqR₀, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, _, htL₀,
    hCapInit, _, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ := P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by omega)
  let K_L : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 1))) → Out :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut
  let K_A : Option (List Bool × RAMCfg r_A) → Bool :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut_A out | none => dOut_A
  change simH _ = simH _
  rw [show simH (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
      K_L <$> simH (ramExec (spec := W) P.w P.prog T_L c_init) by
    dsimp only [simH]; rw [evalOracleRAM_eq_map_ramExec hLoadL, simulateQ_map, hsBoot]; congr 1; ext o; cases o <;> rfl]
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH
  rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have hoa_RAM_eq : oa_RAM = K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A₀ := evalOracleRAM_eq_map_ramExec hLoadA
  let tailComp : RAMCfg r_A → RAMSnapshot R.r → OracleComp (unifSpec + W) Out := fun c_A snap =>
    runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
      (K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A) (Q_A - c_A.queries) snap >>= fun bs =>
      evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
  let liftF : ((List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out) →
      Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun F o =>
    match o with | some (out, c) => simH (F (out, ⟨c.data, c.touched⟩)) | none => simH (F ([], RAMSnapshot.empty R.r))
  have hMemPhaseHon : ∀ {p_R : RAMProgram R.r} {fuel : ℕ} {snap : RAMSnapshot R.r} {bs : List Bool} {c_R c_end : RAMCfg R.r} {out : List Bool},
      ramLoad P.w snap bs = some c_R → some (out, c_end) ∈ support (simH (ramExec (spec := W) P.w p_R fuel c_R)) →
      (out, ⟨c_end.data, c_end.touched⟩) ∈ supportHonest honestW (evalRAMPhase (spec := W) P.w RAMMacros.none p_R fuel snap bs) :=
    fun hLd hMem => supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ (by
      rw [supportHonest, evalRAMPhase_eq_ramExec_bind hLd, simulateQ_bind, mem_support_bind_iff]
      exact ⟨some (_, _), hMem, by simp⟩)
  have hLiftPhase : ∀ {p_R : RAMProgram R.r} {fuel : ℕ} {snap : RAMSnapshot R.r} {bs : List Bool} {c_R : RAMCfg R.r}
      (F : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out),
      ramLoad P.w snap bs = some c_R →
      simH (evalRAMPhase (spec := W) P.w RAMMacros.none p_R fuel snap bs >>= F) =
        simH (ramExec (spec := W) P.w p_R fuel c_R) >>= liftF F :=
    fun F hLd => by
      dsimp only [simH]; rw [evalRAMPhase_eq_ramExec_bind hLd, bind_assoc, simulateQ_bind]
      exact bind_congr fun o => by cases o <;> simp [liftF, simH]
  have hRHS_init : simH (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A) =
      simH (ramExec (spec := W) P.w R.initP R.tInit c_R₀) >>= liftF (fun p₀ => tailComp c_A₀ p₀.2) := by
    unfold OracleRAMTransducer.evalKernel; rw [hWireIn]
    simpa only [tailComp, hoa_RAM_eq, hqA₀, Nat.sub_zero] using hLiftPhase (fun p₀ => tailComp c_A₀ p₀.2) hLoadR
  change K_L <$> simH _ = simH _; rw [hRHS_init]
  refine relocProg_exec_obs_honest K_L (liftF (fun p₀ => tailComp c_A₀ p₀.2))
    (support (simH (ramExec (spec := W) P.w R.initP R.tInit c_R₀)))
    hw (by omega) hBankFit hMode (hpInitEq ▸ hSegInit)
    (fun hF hpR hRg hD => hQLenR R.initP (Or.inl rfl) hF hpR hRg hD)
    (E.np_init hWireIn hLoadR hInitH) hFitsR₀ hRel₀ (by rw [hpcInit, hpcR₀]; simp [relocOff])
    (by dsimp [perQueryLinkStepsAt] at hTL; omega) Set.Subset.rfl
    (fun j hj => by have hC := hQCaps_RAM j hj; rw [hRHS_init] at hC; rwa [hCapInit j])
    fun out₀ c_R_initEnd c_ex0 hMemInit hpcEx0 _ _ htREnd0 hqREnd0 ⟨_, hInv0⟩ hFitsR1 hRel1
      _ _ _ hTEx0 hTcEx0 hMEx0 hPEx0 hCapEx0 => ?_
  let snap₀ : RAMSnapshot R.r := ⟨c_R_initEnd.data, c_R_initEnd.touched⟩
  have hIH0 : Inv_honest Q_A counts snap₀ := hInitHonest (out₀, snap₀) (hWireIn ▸ hMemPhaseHon hLoadR hMemInit)
  let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
  rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [perQueryLinkStepsAt] at hTL; omega)]
  refine link1_adv_loop E
    (Extra := fun c_A c_L snap_R rem => Inv_honest (Q_A - c_A.queries) rem snap_R ∧
      ∀ j : Fin 4, j.val < modeNumClasses P.mode →
        IsQueryBoundP (simH (tailComp c_A snap_R)) (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j)))
    (Goal := fun c_A c_L snap_R _ => K_L <$> simH (E.exec c_L) = simH (tailComp c_A snap_R))
    (fun {c_A c_A' _ _ snap_R _} hSW htLt hqA' hExL _ hRgOth ⟨hIHS, hCapRem⟩ k => by
      have hTailEq : tailComp c_A snap_R = tailComp c_A' snap_R := by dsimp [tailComp]; rw [adv_det_exec_eq hSW htLt, hqA']
      rw [hExL, hTailEq]
      exact k ⟨hqA' ▸ hIHS, fun j hj => by rw [hRgOth (capReg j) (capReg_ne_embA1 j), ← hTailEq]; exact hCapRem j hj⟩)
    (fun {c_A c_L snap_R rem s c_A_next c_L_next} hSW htLt hqA_next hExL hBrL ⟨hIHS, hCapRem⟩ k => by
      have hTailRand : simH (tailComp c_A snap_R) =
          liftM ((unifSpec + specHonest W honestW').query (.inl (c_A.data.regs s))) >>= fun v => simH (tailComp (c_A_next v) snap_R) := by
        dsimp only [simH, tailComp]; rw [adv_rand_exec_eq hSW htLt, map_bind]
        change simulateQ (restrictHonest honestW') ((liftM ((unifSpec + W).query (.inl (c_A.data.regs s))) >>= fun v =>
          runRAMHandleLoop _ _ _ _ _ _ (K_A <$> ramExec P.w P.p_A T_A (c_A_next v)) (Q_A - c_A.queries) snap_R) >>= _) = _
        rw [bind_assoc, simulateQ_bind]; simp only [restrictHonest, simulateQ_query]
        exact bind_congr fun v => by rw [hqA_next v]
      rw [hExL]; dsimp only [simH]; rw [simulateQ_bind, map_bind]; change _ = simH _; rw [hTailRand]
      simp only [restrictHonest, simulateQ_query]
      refine bind_congr fun v => k v ⟨hqA_next v ▸ hIHS, fun j hj => by
        rw [(hBrL v).2 (capReg j) (capReg_ne_embA1 j)]; exact qb_rand_cont (hTailRand ▸ hCapRem j hj) v⟩)
    (fun {c_A c_L snap_R rem ptr len outR outLen kSite gq c_h0 c_R_h0} hQSubEq hPosRem hLoadRH hFitsRH0 hsPre
        hpcH0 hpcRH0 htRH0 hqRH0 hRelH0 _ _ hCapH0 hQPre _ hTimeHdl hNP_hdl hRawQ stepQPost ⟨hIHS, hCapRem⟩ => by
      obtain ⟨k_raw, hExecAQ, hkRawEq⟩ := hRawQ K_A; rw [hsPre]; dsimp only [E, Link1Env.exec] at *
      let tStepGq := stepFuel P.w R.tStep R.tStepK ws.game gq
      let F_hdl_raw : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun pH =>
        runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
          (k_raw (ws.game.decR gq pH.1)) (Q_A - (c_A.queries + 1)) pH.2 >>= fun bs =>
          evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
      have hTailQ : simH (tailComp c_A snap_R) = simH (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0) >>= liftF F_hdl_raw := by
        dsimp only [tailComp]; rw [hExecAQ, hQSubEq]
        change simH ((evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP tStepGq snap_R (ws.game.encQ gq) >>= _) >>= _) = _
        rw [bind_assoc, congrFun hGameEnc gq]
        exact (congrArg simH (bind_congr fun ⟨_, _⟩ => rfl)).trans (hLiftPhase F_hdl_raw hLoadRH)
      rw [hTailQ]
      refine relocProg_exec_obs_honest K_L (liftF F_hdl_raw) (support (simH (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0)))
        hw (by omega) hBankFit hMode (hpHdlEq ▸ hSegHdl)
        (fun hF hpR hRg hD => hQLenR R.handleP (Or.inr (Or.inl rfl)) hF hpR hRg hD)
        hNP_hdl hFitsRH0 hRelH0 (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by omega) Set.Subset.rfl
        (fun j hj => by have hCj := hCapRem j hj; rw [hTailQ] at hCj; rwa [hCapH0 j])
        fun out_R c_R_hEnd c_exH hMemHdl hpcExH _ _ htREndH hqREndH ⟨_, hEncPair, hInvNext⟩
          hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H hTExH hTcExH hMExH hPExH hCapExH => ?_
      let snap_R' : RAMSnapshot R.r := ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
      obtain ⟨_, hOutRLenLe, hIHNext⟩ := hStepHonest (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hIHS) hPosRem hQPre.gq_len
        (out_R, snap_R') (hGameEnc ▸ hMemPhaseHon hLoadRH hMemHdl)
      obtain ⟨ans_eff, c_L', hShortEff, hAnsEq, hsQPost, _, _, hCapPost, k⟩ :=
        stepQPost hpcExH htREndH hqREndH hEncPair hInvNext hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H
          (by rw [htRH0, hqRH0, Nat.sub_zero, Nat.sub_zero] at hTExH; exact hTExH) hTcExH hMExH hPExH
      have rfl_ans : ans_eff = ws.game.decR gq out_R := hAnsEq hOutRLenLe; subst rfl_ans; rw [hsQPost]
      have hFHdlEq : liftF F_hdl_raw (some (out_R, c_R_hEnd)) =
          simH (tailComp (nextAdvCfgAt P.w c_A ptr len outR outLen gq (ws.game.decR gq out_R)) snap_R') := by
        dsimp only [liftF, F_hdl_raw, tailComp, snap_R']; rw [hkRawEq _ hShortEff]
      rw [hFHdlEq]; exact k ⟨hIHNext, fun j hj => by have hCj := hCapExH j hj; rw [hFHdlEq] at hCj; rwa [hCapPost j]⟩)
    (fun {c_A c_L snap_R rem b c_fin0 c_R_fin0} hExecAHalt hLoadRF hFitsRF0 hsBool hpcFin0 hpcRF0 htRF0 hqRF0 hRelF0 hAbF0
        _ _ hCapF0 hTimeFin hNP_fin ⟨_, hCapRem⟩ => by
      rw [hsBool]; dsimp only [E, Link1Env.exec] at *
      let F_fin : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun outP => pure (decodeOrDefault dOut outP.1)
      have hTailFin : simH (tailComp c_A snap_R) = simH (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0) >>= liftF F_fin := by
        dsimp only [tailComp]
        rw [hExecAHalt K_A fun out remB _ hDecB => by dsimp [K_A, decodeOrDefault]; rw [hDecB]]
        change simH (evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap_R (ws.cAOut.encode b) >>=
          fun outP => pure (ws.cOut.decodeOut outP.1)) = _
        rw [hWireAOut, hWireOut]; exact hLiftPhase F_fin hLoadRF
      rw [hTailFin]
      refine relocProg_exec_obs_honest K_L (liftF F_fin) (support (simH (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0)))
        hw (by omega) hBankFit hMode (hpFinEq ▸ hSegFin)
        (fun hF hpR hRg hD => hQLenR R.finishP (Or.inr (Or.inr rfl)) hF hpR hRg hD)
        hNP_fin hFitsRF0 hRelF0 (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by omega) Set.Subset.rfl
        (fun j hj => by have hCj := hCapRem j hj; rw [hTailFin] at hCj; rwa [hCapF0 j])
        fun out_fin _ c_exF _ hpcExF _ _ htREndF hqREndF _ _ _ hOutEqF hOB1F hOB2F hTExF hTcExF hMExF hPExF _ => ?_
      obtain ⟨c_end, hExFin, _, _, _⟩ := P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin
        hpcExF hOutEqF hOB1F hOB2F (presAbort P hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by omega)
      rw [hExFin, simulateQ_pure, map_pure]; simp [liftF, F_fin, K_L, simH])
    T_A c_A₀ c_L0 snap₀ counts
    ⟨tl2_ramRunHaltsAt_iff.1 hHaltsA₀', hAdvCanon c_A₀ hLoadA,
      fun k => isQueryBoundP_ramExec_of_oa_at hLoadA hAdvEq (hKindBnd k), hFitsR1,
      by rw [hqA₀, Nat.sub_zero]; exact hInv0,
      advLinkRel_of_init P hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0,
      by dsimp only [E, c_L0]; simp only [hqA₀, htA₀, Nat.sub_zero]; omega⟩
    ⟨by rw [hqA₀, Nat.sub_zero]; exact hIH0, hCapEx0⟩

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At
