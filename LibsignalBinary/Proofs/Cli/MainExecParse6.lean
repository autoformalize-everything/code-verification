/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse5
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Malformed Command-Line Rejection (`Cli.MainExecParse6`)

Proves `main_parse_malformed_ok`: whenever `ArgvShapeOk args = false`, `main` exits with code `2`
via `main_free_strvec_exit2` (`+0xb58 .. +0xba4`) across `len ∈ {0, 1}`, `len ≥ 4`, `len = 2`
(`a0 ∉ {"send", "recv"}`), and `len = 3` (`a0 ∉ {"init", "keygen"}`) before any `address`,
`read_stdin`, or `read_file("coins")` call in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse6

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  SepProp SepPersistent Entails CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches
  ptsTo ptsToU64 ptsToUninit ptsTo_append regsOwn
  pure_sepConj_intro_left sepConj_mono_left sepConj_elim_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvShapeOk ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_STEP_PHYS IO_STEP_SLOTS readSavedFrame reaches_inspect_regs
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS MainCalleeDeps MainSimdPreserved mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  printableAsciiArg_bytesOfString argvFitsInitialStack_count_and_len
  remArgvGrowSteps remArgvGrowSteps_le_nine
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes MainCstrBufOwn MainStrVecOwn
)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props main_free_strvec_exit2)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (main_collect_args_ok)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  strVec_head_eq printableAscii_eq_of_bytesOfString_eq
  four_bytes_eq_of_word32 six_bytes_eq_of_words step_main_ccmp_1e8
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

private theorem mal_len2 {args : List String} (hlen : args.length = 2)
    (hmal : ArgvShapeOk args = false) (h0 : 0 < args.length) :
    args[0] ≠ "send" ∧ args[0] ≠ "recv" := by
  rcases args with _ | ⟨x0, _ | ⟨x1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  exact ⟨fun h => by subst h; simp [ArgvShapeOk] at hmal,
    fun h => by subst h; simp [ArgvShapeOk] at hmal⟩

private theorem mal_len3 {args : List String} (hlen : args.length = 3)
    (hmal : ArgvShapeOk args = false) (h0 : 0 < args.length) :
    args[0] ≠ "init" ∧ args[0] ≠ "keygen" := by
  rcases args with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨fun h => by subst h; simp [ArgvShapeOk] at hmal,
    fun h => by subst h; simp [ArgvShapeOk] at hmal⟩

private theorem pairs_eq_of_len2 {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp_all

private theorem pairs_eq_of_len3 {α : Type} {l : List α} (h : l.length = 3) :
    ∃ x0 x1 x2, l = [x0, x1, x2] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp_all

private theorem list_eq_of_len4 {α : Type} {l : List α} (h : l.length = 4) :
    ∃ b0 b1 b2 b3, l = [b0, b1, b2, b3] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

private theorem list_eq_of_len6 {α : Type} {l : List α} (h : l.length = 6) :
    ∃ b0 b1 b2 b3 b4 b5, l = [b0, b1, b2, b3, b4, b5] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp_all

set_option maxHeartbeats 400000 in
theorem main_parse_malformed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr : BitVec 64}
    {args : List String} {pairs : List (BitVec 64 × List (BitVec 8))}
    {physAvail slotsAvail : Nat} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = BitVec.ofNat 64 (pairs.length + 1)) (hx1 : rb0.x1 = argv0Ptr)
    (hpairs_len : pairs.length = args.length)
    (hpairs_bs : ∀ k (hk : k < pairs.length), pairs[k].2 = bytesOfString (args[k]'(hpairs_len ▸ hk)))
    (hascii : ∀ a ∈ args, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack args)
    (hmal : ArgvShapeOk args = false)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)
    (hphys : MAIN_MALFORMED_PHYS ≤ physAvail)
    (hslots : MAIN_MALFORMED_SLOTS ≤ slotsAvail)
    (hpost : ∀ (pa' sa' : Nat) (rb' : MachineRegs),
      physAvail - MAIN_MALFORMED_PHYS ≤ pa' →
      slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' →
      rb'.x0 = 2#64 → (m.Heap pa' sa' ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  obtain ⟨hargs_le, harg_len_le⟩ := argvFitsInitialStack_count_and_len hfit
  have hn_le : pairs.length ≤ 2048 := hpairs_len ▸ hargs_le
  have hutf8 : ∀ k (hk : k < pairs.length),
      LibsignalBinary.Proofs.Runtime.Defs.utf8Validate pairs[k].2 = none := by
    intro k hk
    rw [hpairs_bs k hk]
    exact (printableAsciiArg_bytesOfString (hascii _ (List.getElem_mem _))).2.2.2.2
  have hgrow9 := remArgvGrowSteps_le_nine pairs.length 4
  have hphys_col : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_PHYS ≤ physAvail := by
    have := Nat.mul_le_mul_right IO_STEP_PHYS (show 2 + remArgvGrowSteps pairs.length 4 ≤ 16 by omega)
    dsimp [MAIN_MALFORMED_PHYS] at hphys; omega
  have hslots_col : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_SLOTS ≤ slotsAvail := by
    have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 2 + remArgvGrowSteps pairs.length 4 ≤ 16 by omega)
    dsimp [MAIN_MALFORMED_SLOTS] at hslots; omega
  refine main_collect_args_ok deps hsp0_al hsp0_bnd hx0 hx1 hn_le hargv_bnd hutf8 hctx_argv
    hphys_col hslots_col
    (fun cstrBufPtr strBufPtr strCap pa' sa' rbC hpa' hsa' hspC _ h19C h20C h21C h23C h24C hsimdC => ?_)
  have hpa_mal : physAvail - MAIN_MALFORMED_PHYS ≤ pa' := by
    have := Nat.mul_le_mul_right IO_STEP_PHYS (show 2 + remArgvGrowSteps pairs.length 4 ≤ 16 by omega)
    dsimp [MAIN_MALFORMED_PHYS]; omega
  have hsa_mal : slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' := by
    have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 2 + remArgvGrowSteps pairs.length 4 ≤ 16 by omega)
    dsimp [MAIN_MALFORMED_SLOTS]; omega
  have hexit2 : ∀ (rbE : MachineRegs),
      rbE.sp = rb0.sp - 1248#64 → rbE.x19 = cstrBufPtr → rbE.x20 = strBufPtr →
      rbE.x23 = BitVec.ofNat 64 strCap → rbE.x24 = BitVec.ofNat 64 pairs.length →
      MainSimdPreserved rb0 rbE →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xb58#64)
        (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
    intro rbE hspE h19E h20E h23E h24E hsimdE
    exact main_free_strvec_exit2 deps hsp0_al hsp0_bnd hn_le hspE h19E h20E h23E h24E hsimdE
      (fun pa2 rb' hle hx0' => hpost pa2 sa' rb' (Nat.le_trans hpa_mal hle) hsa_mal hx0')
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hrbC_eq : rbC = { rbC with
      sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := strBufPtr,
      x21 := BitVec.ofNat 64 pairs.length, x23 := BitVec.ofNat 64 strCap,
      x24 := BitVec.ofNat 64 pairs.length } := by
    cases rbC; dsimp only at hspC h19C h20C h21C h23C h24C
    subst hspC h19C h20C h21C h23C h24C; rfl
  rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn hrbC_eq]; clear hrbC_eq
  by_cases h2 : pairs.length = 2
  · -- `args = [a0, a1]`, `a0 ∉ {"send", "recv"}`, starts at `mainAtom + 0x2f4`
    simp only [h2, ↓reduceIte]
    have hlen_args : args.length = 2 := hpairs_len.symm.trans h2
    let a0 : String := args[0]'(by omega)
    have h0_pair := hpairs_bs 0 (by omega)
    have ha0_asc : PrintableAsciiArg a0 := hascii a0 (List.getElem_mem _)
    have ha0_len_le : (bytesOfString a0).length ≤ 16384 := harg_len_le a0 (List.getElem_mem _)
    have ⟨hnot_send, hnot_recv⟩ : a0 ≠ "send" ∧ a0 ≠ "recv" := mal_len2 hlen_args hmal (by omega)
    clear hpairs_bs hutf8
    obtain ⟨⟨p0, bs0⟩, p1Pair, hp⟩ := pairs_eq_of_len2 h2
    have hbs0_eq : bs0 = bytesOfString a0 := by simpa [hp, a0] using h0_pair
    have hhead := strVec_head_eq m.Block (strCap := strCap) (strBufPtr := strBufPtr)
      (p0 := p0) (bs0 := bs0) (tl := [p1Pair]) (by simp)
    rw [hp, hhead]
    refine reaches_inspect_regs fun rbCur1 hrbCur1 => ?_
    refine Reaches.mono_pre
      (P' := ⌜4 ≤ strCap ∧ [(p0, bs0), p1Pair].length ≤ strCap ∧ strCap ≤ 4096 ∧
          strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧ strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rbCur1 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr [(p0, bs0), p1Pair] ∗
          ptsToU64 strBufPtr .full p0 ∗
          ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
          ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [p1Pair]) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, bs0), p1Pair].length))
            (16 * (strCap - [(p0, bs0), p1Pair].length)) ∗
          m.Block strBufPtr (16 * strCap) ∗ m.Heap pa' sa' ∗ rest))
      (by sep_perm) (Reaches.pure_left fun hpure_vec => ?_)
    rw [hrbCur1]
    have hstr_al8 : strBufPtr.toNat % 8 = 0 := by have := hpure_vec.2.2.2.2.1; omega
    have hbs0_le : bs0.length ≤ 16384 := hbs0_eq ▸ ha0_len_le
    unfold ptsToU64
    sym_steps 2
    sym_branch hbr_len4
    · refine reaches_inspect_regs fun rbE hrbE => ?_
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbE ∗
          StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
        (by
          subst hp; rw [hhead]; unfold ptsToU64
          rw [eq_true hpure_vec]; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]
          sep_perm) ?_
      exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
        (by rw [hrbE]) (by rw [hrbE, hp]; rfl) (by rw [hrbE]; exact hsimdC)
    · have hlen4 : bs0.length = 4 := by
        have hb := bne_eq_false_iff_eq.mp hbr_len4
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (4#64 : BitVec 64).toNat = 4 from rfl] at htn
        exact htn
      have hslice0 : ctx ⊢
          ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ptsTo p0 .discarded bs0 := by
        simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by omega) hargv_bnd)
      obtain ⟨b0, b1, b2, b3, hbs4⟩ := list_eq_of_len4 hlen4
      refine reaches_inspect_regs fun rbCur2 hrbCur2 => ?_
      refine Reaches.mono_pre
        (P' := ⌜p0 ≠ 0#64 ∧ 0#8 ∉ [b0, b1, b2, b3] ∧ p0.toNat + 4 < 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rbCur2 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
            MainCstrBufOwn m.Block cstrBufPtr [(p0, [b0, b1, b2, b3]), p1Pair] ∗
            ptsTo strBufPtr .full (leBytes64 p0) ∗
            ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
            ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [p1Pair]) ∗
            ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, [b0, b1, b2, b3]), p1Pair].length))
              (16 * (strCap - [(p0, [b0, b1, b2, b3]), p1Pair].length)) ∗
            m.Block strBufPtr (16 * strCap) ∗ m.Heap pa' sa' ∗
            ptsTo p0 .discarded [b0, b1, b2, b3] ∗ rest))
        (by
          subst hbs4; conv_lhs => rw [pers_dup ctx, AtomSep.sepConj_assoc]
          exact Entails.trans (sepConj_mono_left _ hslice0) (by sep_perm))
        (Reaches.pure_left fun ⟨_, _, _⟩ => ?_)
      rw [hrbCur2]
      sym_steps 5
      sym_branch hbr_send
      · exfalso
        simp only [beq_iff_eq] at hbr_send
        have hw32 : word32OfBytesLE [b0, b1, b2, b3] 0 = 0x646e6573#32 :=
          BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hbr_send)
        exact hnot_send (printableAscii_eq_of_bytesOfString_eq ha0_asc
          (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
          (hbs0_eq.symm.trans (hbs4 ▸ four_bytes_eq_of_word32 rfl hw32)))
      · sym_steps 4
        sym_branch hbr_recv
        · refine reaches_inspect_regs fun rbE hrbE => ?_
          let postVec : SepProp :=
            ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
              ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
              MainCstrBufOwn m.Block cstrBufPtr pairs ∗
              MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest
          refine Reaches.mono_pre (P' := postVec)
            (Entails.trans (Q := postVec ∗ ptsTo p0 .discarded [b0, b1, b2, b3])
              (by
                dsimp only [postVec]; subst hp hbs4; rw [hhead]; unfold ptsToU64
                rw [eq_true hpure_vec]; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]
                sep_perm)
              (sepConj_elim_left _ _)) ?_
          exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
            (by rw [hrbE]) (by rw [hrbE, hp]; rfl) (by rw [hrbE]; exact hsimdC)
        · exfalso
          have hb := bne_eq_false_iff_eq.mp hbr_recv
          have hw32 : word32OfBytesLE [b0, b1, b2, b3] 0 = 0x76636572#32 :=
            BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hb)
          exact hnot_recv (printableAscii_eq_of_bytesOfString_eq ha0_asc
            (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
            (hbs0_eq.symm.trans (hbs4 ▸ four_bytes_eq_of_word32 rfl hw32)))
  · -- `pairs.length ≠ 2`, starts at `mainAtom + 0x1b0`
    simp only [h2, ↓reduceIte]
    sym_steps 1
    sym_branch hbr_ne3
    · refine reaches_inspect_regs fun rbE hrbE => ?_
      exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
        (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsimdC)
    · have h3 : pairs.length = 3 := by
        have hb := bne_eq_false_iff_eq.mp hbr_ne3
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (3#64 : BitVec 64).toNat = 3 from rfl] at htn
        exact htn
      have hlen_args : args.length = 3 := hpairs_len.symm.trans h3
      let a0 : String := args[0]'(by omega)
      have h0_pair := hpairs_bs 0 (by omega)
      have ha0_asc : PrintableAsciiArg a0 := hascii a0 (List.getElem_mem _)
      have ha0_len_le : (bytesOfString a0).length ≤ 16384 := harg_len_le a0 (List.getElem_mem _)
      have ⟨hnot_init, hnot_kg⟩ : a0 ≠ "init" ∧ a0 ≠ "keygen" := mal_len3 hlen_args hmal (by omega)
      clear hpairs_bs hutf8
      obtain ⟨⟨p0, bs0⟩, p1Pair, p2Pair, hp⟩ := pairs_eq_of_len3 h3
      have hbs0_eq : bs0 = bytesOfString a0 := by simpa [hp, a0] using h0_pair
      have hhead := strVec_head_eq m.Block (strCap := strCap) (strBufPtr := strBufPtr)
        (p0 := p0) (bs0 := bs0) (tl := [p1Pair, p2Pair]) (by simp)
      rw [hp, hhead]
      refine reaches_inspect_regs fun rbCur3 hrbCur3 => ?_
      refine Reaches.mono_pre
        (P' := ⌜4 ≤ strCap ∧ [(p0, bs0), p1Pair, p2Pair].length ≤ strCap ∧ strCap ≤ 4096 ∧
            strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧ strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rbCur3 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
            MainCstrBufOwn m.Block cstrBufPtr [(p0, bs0), p1Pair, p2Pair] ∗
            ptsToU64 strBufPtr .full p0 ∗
            ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
            ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [p1Pair, p2Pair]) ∗
            ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, bs0), p1Pair, p2Pair].length))
              (16 * (strCap - [(p0, bs0), p1Pair, p2Pair].length)) ∗
            m.Block strBufPtr (16 * strCap) ∗ m.Heap pa' sa' ∗ rest))
        (by sep_perm) (Reaches.pure_left fun hpure_vec => ?_)
      rw [hrbCur3]
      have hstr_al8 : strBufPtr.toNat % 8 = 0 := by have := hpure_vec.2.2.2.2.1; omega
      have hbs0_le : bs0.length ≤ 16384 := hbs0_eq ▸ ha0_len_le
      have hslice0 : ctx ⊢
          ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ptsTo p0 .discarded bs0 := by
        simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by omega) hargv_bnd)
      unfold ptsToU64
      sym_steps 2
      sym_branch hbr_eq4
      · have hlen4 : bs0.length = 4 := by
          simp only [beq_iff_eq] at hbr_eq4
          have htn := congrArg BitVec.toNat hbr_eq4
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              show (4#64 : BitVec 64).toNat = 4 from rfl] at htn
          exact htn
        obtain ⟨b0, b1, b2, b3, hbs4⟩ := list_eq_of_len4 hlen4
        refine reaches_inspect_regs fun rbCur4 hrbCur4 => ?_
        refine Reaches.mono_pre
          (P' := ⌜p0 ≠ 0#64 ∧ 0#8 ∉ [b0, b1, b2, b3] ∧ p0.toNat + 4 < 2 ^ 64⌝ ∗
            (ctx ∗ regsOwn rbCur4 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
              ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
              MainCstrBufOwn m.Block cstrBufPtr [(p0, [b0, b1, b2, b3]), p1Pair, p2Pair] ∗
              ptsTo strBufPtr .full (leBytes64 p0) ∗
              ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
              ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [p1Pair, p2Pair]) ∗
              ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, [b0, b1, b2, b3]), p1Pair, p2Pair].length))
                (16 * (strCap - [(p0, [b0, b1, b2, b3]), p1Pair, p2Pair].length)) ∗
              m.Block strBufPtr (16 * strCap) ∗ m.Heap pa' sa' ∗
              ptsTo p0 .discarded [b0, b1, b2, b3] ∗ rest))
          (by
            subst hbs4; conv_lhs => rw [pers_dup ctx, AtomSep.sepConj_assoc]
            exact Entails.trans (sepConj_mono_left _ hslice0) (by sep_perm))
          (Reaches.pure_left fun ⟨_, _, _⟩ => ?_)
        rw [hrbCur4]
        sym_steps 5
        sym_branch hbr_init
        · refine reaches_inspect_regs fun rbE hrbE => ?_
          let postVec : SepProp :=
            ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
              ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
              MainCstrBufOwn m.Block cstrBufPtr pairs ∗
              MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest
          refine Reaches.mono_pre (P' := postVec)
            (Entails.trans (Q := postVec ∗ ptsTo p0 .discarded [b0, b1, b2, b3])
              (by
                dsimp only [postVec]; subst hp hbs4; rw [hhead]; unfold ptsToU64
                rw [eq_true hpure_vec]; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]
                sep_perm)
              (sepConj_elim_left _ _)) ?_
          exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
            (by rw [hrbE]) (by rw [hrbE, hp]) (by rw [hrbE]; exact hsimdC)
        · exfalso
          have hb := bne_eq_false_iff_eq.mp hbr_init
          have hw32 : word32OfBytesLE [b0, b1, b2, b3] 0 = 0x74696e69#32 :=
            BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hb)
          exact hnot_init (printableAscii_eq_of_bytesOfString_eq ha0_asc
            (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
            (hbs0_eq.symm.trans (hbs4 ▸ four_bytes_eq_of_word32 rfl hw32)))
      · sym_steps 1
        sym_branch hbr_ne6
        · refine reaches_inspect_regs fun rbE hrbE => ?_
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbE ∗
              StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
              ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
              MainCstrBufOwn m.Block cstrBufPtr pairs ∗
              MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
            (by
              subst hp; rw [hhead]; unfold ptsToU64
              rw [eq_true hpure_vec]; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]
              sep_perm) ?_
          exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
            (by rw [hrbE]) (by rw [hrbE, hp]) (by rw [hrbE]; exact hsimdC)
        · have hlen6 : bs0.length = 6 := by
            have hb := bne_eq_false_iff_eq.mp hbr_ne6
            have htn := congrArg BitVec.toNat hb
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (6#64 : BitVec 64).toNat = 6 from rfl] at htn
            exact htn
          obtain ⟨b0, b1, b2, b3, b4, b5, hbs6⟩ := list_eq_of_len6 hlen6
          have hsplit6 : ptsTo p0 .discarded [b0, b1, b2, b3, b4, b5] =
              (ptsTo p0 .discarded [b0, b1, b2, b3] ∗ ptsTo (p0 + 4#64) .discarded [b4, b5]) :=
            ptsTo_append (addr := p0) (dq := .discarded) (bs1 := [b0, b1, b2, b3])
              (bs2 := [b4, b5]) (by simp)
          refine reaches_inspect_regs fun rbCur5 hrbCur5 => ?_
          refine Reaches.mono_pre
            (P' := ⌜p0 ≠ 0#64 ∧ 0#8 ∉ [b0, b1, b2, b3, b4, b5] ∧ p0.toNat + 6 < 2 ^ 64⌝ ∗
              (ctx ∗ regsOwn rbCur5 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
                MainCstrBufOwn m.Block cstrBufPtr [(p0, [b0, b1, b2, b3, b4, b5]), p1Pair, p2Pair] ∗
                ptsTo strBufPtr .full (leBytes64 p0) ∗
                ptsTo (strBufPtr + 8#64) .full (leBytes64 6#64) ∗
                ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [p1Pair, p2Pair]) ∗
                ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, [b0, b1, b2, b3, b4, b5]), p1Pair, p2Pair].length))
                  (16 * (strCap - [(p0, [b0, b1, b2, b3, b4, b5]), p1Pair, p2Pair].length)) ∗
                m.Block strBufPtr (16 * strCap) ∗ m.Heap pa' sa' ∗
                ptsTo p0 .discarded [b0, b1, b2, b3] ∗
                ptsTo (p0 + 4#64) .discarded [b4, b5] ∗ rest))
            (by
              subst hbs6; conv_lhs => rw [pers_dup ctx, AtomSep.sepConj_assoc]
              refine Entails.trans (sepConj_mono_left _ hslice0) ?_
              rw [hsplit6]; sep_perm)
            (Reaches.pure_left fun ⟨_, _, _⟩ => ?_)
          rw [hrbCur5]
          sym_steps 7
          refine step_main_ccmp_1e8 hcode ?_
          dsimp only [AtomSep.evalCondComparePure, AtomSep.evalAddSubNoCarry,
            AtomSep.applyOptPState, MachineRegs.setPState,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
          sym_branch hbr_kg
          · refine reaches_inspect_regs fun rbE hrbE => ?_
            let postVec : SepProp :=
              ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
                MainCstrBufOwn m.Block cstrBufPtr pairs ∗
                MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest
            refine Reaches.mono_pre (P' := postVec)
              (Entails.trans (Q := postVec ∗
                  (ptsTo p0 .discarded [b0, b1, b2, b3] ∗ ptsTo (p0 + 4#64) .discarded [b4, b5]))
                (by
                  dsimp only [postVec]; subst hp hbs6; rw [hhead]; unfold ptsToU64
                  rw [eq_true hpure_vec]; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]
                  sep_perm)
                (sepConj_elim_left _ _)) ?_
            exact hexit2 rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
              (by rw [hrbE]) (by rw [hrbE, hp]) (by rw [hrbE]; exact hsimdC)
          · exfalso
            split at hbr_kg
            · rename_i heq4
              simp at heq4 hbr_kg
              have hw4 : word32OfBytesLE [b0, b1, b2, b3] 0 = 0x6779656b#32 :=
                BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat heq4)
              have hw2 : word16OfBytesLE [b4, b5] 0 = 0x6e65#16 :=
                BitVec.eq_of_toNat_eq (by
                  change (word16OfBytesLE [b4, b5] 0).toNat = 28261
                  dsimp only [MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr] at hbr_kg
                  have h := congrArg BitVec.toNat hbr_kg
                  simp at h
                  have := (word16OfBytesLE [b4, b5] 0).isLt
                  omega)
              exact hnot_kg (printableAscii_eq_of_bytesOfString_eq ha0_asc
                (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
                (hbs0_eq.symm.trans (hbs6 ▸ six_bytes_eq_of_words hw4 hw2)))
            · dsimp only at hbr_kg; exact absurd hbr_kg (by decide)

end LibsignalBinary.Proofs.Cli.MainExecParse6
