/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard -- proof-setup: allow-public-import RAMDataFits, wrapSessFsGuardProg, hndlPrefixPrePrologue, hndlPrefixPostPrologue appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import flatAbortLongQueries appears in public eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in public wrapSessFsGuard_haltsFlat_and_canon
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv appears in public eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Execution, Honest Transport & Hardware `SmFsGuardedShort` for `wrapSessFsGuardProg` (`HndlPrefixFsGuardExec`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).

Proves the four operational theorems consumed by `HndlPrefixWrapProg`, `HndlPrefixWrapCoup`, and
`MultiSessLift` via a shared trampoline/query-site classifier (`fsGuard_postQuery_return` +
`fsGuard_query_classify`):
1. `hndlPrefixPrePrologue_dispatch` & `hndlPrefixPostPrologue_dispatch`
2. `wrapSessFsGuard_haltsFlat_and_canon`
3. `wrapSessFsGuard_honest_support` & `wrapSessFsGuard_honest_exact`
4. `wrapSessFsGuard_smFsGuardedShort` & `eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  eqOnAnsAt evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK
  ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords
  wordsFor writeWords)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA SessGA mprimAnsBudget)
open Computational.Proofs.Hndl.CompCli.Defs (guardPostCorrSm guardPostCorrSmStep smDefaultResp)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (emb8 emb8_injective proj8 proj8Data
  proj8Data_set_emb8 proj8Data_set_hi proj8_empty revDh_iff_len_word s0 s1 s2 s3 s4 s5 s6 s7
  shiftLift8 shiftLift8_length shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec pureExec_bin
  pureExec_branch_eq pureExec_const pureExec_copy pureExec_jump pureExec_load pureExec_runPureSeq
  pureSeqOK pureSeqStep pureSeqStepOK runPureSeq)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits
  encode_mprimSess_nonCorr_none fsGuardAbortStub fsGuardAbortStub_length fsGuardBodyAux
  fsGuardBodyAux_getElem? fsGuardBodyAux_length fsGuardTrampoline fsGuardTrampsAux_getElem?
  fsGuard_noneSynth_exec fsTrampStride hndlPrefixPostPrologue hndlPrefixPostPrologue_length
  hndlPrefixPrePrologue mem_and_one_eq_of_unpackWords_cons mem_and_two_eq_of_unpackWords_cons2
  mprimSessHonestBoth_nonCorr_none qCountAux ramDataFits_of_pureExec ramDataFits_ramLoad
  ramDataFits_set ramDataFits_writeWords sess_corr_resp_and_eight_eq
  shortAnsAt_mprimSess_nonCorr_none wordsFor_eq_sub_div_succ wrapSessFsGuardProg)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (flatAbortLongQueries)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  packBits_mem_lt unpackWords_length writeWords_in)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)

/-! ## §1. Local `PureExec`, Index & Query-Site Helpers -/

private abbrev FsW (Pt : Type) (ℓ : ℕ) := MPrimGA ℓ Pt + SessGA ℓ

private abbrev FsAnsW (Pt : Type) [BitCodec Pt] (ℓ nAns : ℕ) : (FsW Pt ℓ).Domain → ℕ :=
  ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)

private abbrev fsQNextCfg {r : ℕ} (w : ℕ) (c : RAMCfg r) (ptrV nw outV : ℕ) (outLen : Fin r)
    (bits : List Bool) : RAMCfg r :=
  let ws := packBits w bits
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem outV ws⟩
    time := c.time + 1 + nw + ws.length
    queries := c.queries + 1
    touched := c.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }

private theorem fe_s0_val {r : ℕ} : (s0 (r := r)).val = r := rfl
private theorem fe_s1_val {r : ℕ} : (s1 (r := r)).val = r + 1 := rfl
private theorem fe_s2_val {r : ℕ} : (s2 (r := r)).val = r + 2 := rfl
private theorem fe_s3_val {r : ℕ} : (s3 (r := r)).val = r + 3 := rfl
private theorem fe_s4_val {r : ℕ} : (s4 (r := r)).val = r + 4 := rfl
private theorem fe_s5_val {r : ℕ} : (s5 (r := r)).val = r + 5 := rfl
private theorem fe_s6_val {r : ℕ} : (s6 (r := r)).val = r + 6 := rfl
private theorem fe_s7_val {r : ℕ} : (s7 (r := r)).val = r + 7 := rfl
private theorem fe_emb8_ne_add {r : ℕ} (x : Fin r) (k : ℕ) : (emb8 x).val ≠ r + k := by dsimp [emb8]; omega
private theorem fe_add_ne_emb8 {r : ℕ} (x : Fin r) (k : ℕ) : r + k ≠ (emb8 x).val := by dsimp [emb8]; omega
private theorem fe_emb8_ne_r {r : ℕ} (x : Fin r) : (emb8 x).val ≠ r := by dsimp [emb8]; omega
private theorem fe_r_ne_emb8 {r : ℕ} (x : Fin r) : r ≠ (emb8 x).val := by dsimp [emb8]; omega

local macro "fe_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [pureSeqStepOK, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, Fin.ext_iff,
    fe_s0_val, fe_s1_val, fe_s2_val, fe_s3_val, fe_s4_val, fe_s5_val, fe_s6_val, fe_s7_val,
    fe_emb8_ne_add, fe_add_ne_emb8, fe_emb8_ne_r, fe_r_ne_emb8,
    Nat.add_left_cancel_iff, Nat.add_eq_left, Nat.left_eq_add, $ts,*])

section Helpers

private theorem pureExec_congr_end {r w T S n : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c c₁ c₂ : RAMCfg r} (h : PureExec w T S memOK p n c c₁) (heq : c₁ = c₂) :
    PureExec w T S memOK p n c c₂ := heq ▸ h

private theorem mem_support_restrictAnsAt_query_iff {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {q0 : W.Domain} {a : W.Range q0} :
    a ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
      (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))) ↔
    ShortAnsAt W ansW q0 a := by
  simp only [restrictAnsAt, ShortAnsAt, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, support_map, Set.mem_image]
  exact ⟨fun ⟨⟨_, h⟩, _, heq⟩ => heq ▸ h, fun h => ⟨⟨a, h⟩, by simp, rfl⟩⟩

private theorem emb8_ne_hi {r : ℕ} (x : Fin r) (k : ℕ) (hk : k < 8) :
    emb8 x ≠ (⟨r + k, by omega⟩ : Fin (r + 8)) := fun h => by
  have := congrArg Fin.val h; dsimp [emb8] at this; omega

/-- Index lookup in `wrapSessFsGuardProg`: prologue, body, `postRev`, abort stub, trampolines. -/
theorem wrapSessFsGuardProg_getElem?_prol {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < 13) :
    (wrapSessFsGuardProg w p₀ postRev)[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_body {r w : ℕ} (p₀ postRev : RAMProgram r) {k : ℕ} (hk : k < p₀.length) :
    (wrapSessFsGuardProg w p₀ postRev)[k + 13]? =
      match p₀[k]? with
      | some (.query _ _ _ _) =>
          some (.jump ((13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)))
      | some ins => some (shiftLiftInstr8 13 ins)
      | none => none := by
  unfold wrapSessFsGuardProg
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp only [hndlPrefixPostPrologue_length, Nat.add_sub_cancel_right]
  rw [List.getElem?_append_left (by simp [hk])]
  have hB := fsGuardBodyAux_getElem? 13 trampBase 0 p₀ k hk
  dsimp only [trampBase, abortPC, revDhPC] at hB
  cases h : p₀[k]? with
  | none => simpa [h] using hB
  | some ins => cases ins <;> simpa [h] using hB

theorem wrapSessFsGuardProg_getElem?_rev {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < postRev.length) :
    (wrapSessFsGuardProg w p₀ postRev)[j + (13 + p₀.length)]? =
      (shiftLift8 (13 + p₀.length) postRev)[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    Nat.add_sub_cancel_right]
  rw [List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_abort {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < 2) :
    (wrapSessFsGuardProg w p₀ postRev)[(13 + p₀.length + postRev.length) + j]? =
      (fsGuardAbortStub (r := r))[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    shiftLift8_length]
  rw [show 13 + p₀.length + postRev.length + j - (13 + p₀.length + postRev.length) = j by omega,
    List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_tramp {r w : ℕ} (p₀ postRev : RAMProgram r) {k : ℕ}
    {ptr len outR outLen : Fin r} (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {j : ℕ} (hj : j < fsTrampStride) :
    let revDhPC := 13 + p₀.length
    let abortPC := revDhPC + postRev.length
    let trampBase := abortPC + 2
    let base := trampBase + fsTrampStride * qCountAux (p₀.take k)
    (wrapSessFsGuardProg w p₀ postRev)[base + j]? =
      (fsGuardTrampoline w abortPC base (13 + k + 1) ptr len outR outLen)[j]? := by
  intro revDhPC abortPC trampBase base
  unfold wrapSessFsGuardProg
  have hPrefLen : (hndlPrefixPostPrologue (r := r) revDhPC ++
      fsGuardBodyAux 13 trampBase 0 p₀ ++ shiftLift8 revDhPC postRev ++ fsGuardAbortStub).length =
      trampBase := by
    simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
      shiftLift8_length, fsGuardAbortStub_length, trampBase, abortPC, revDhPC]
  rw [List.getElem?_append_right (by rw [hPrefLen]; dsimp [base]; omega), hPrefLen,
    show base + j - trampBase = fsTrampStride * qCountAux (p₀.take k) + j by dsimp [base]; omega]
  simpa [base] using fsGuardTrampsAux_getElem? w abortPC trampBase 13 0 0 p₀ k j hQ hj

/-- Monotonicity of `ramRunHaltsFlat` in `fuel`. -/
theorem ramRunHaltsFlat_mono_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
      f₁ ≤ f₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₁ qP qG wP c →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₂ qP qG wP c
  | 0, _, _, _, _, _, _, h => False.elim h
  | _ + 1, 0, _, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, qP, qG, wP, c, hle, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault | halt _ _ => exact hN
        | next c' =>
            dsimp only at hN ⊢
            cases hpc : p[c.pc]? with
            | none => rw [hpc] at hN; exact ramRunHaltsFlat_mono_fuel (by omega) hN
            | some ins =>
                rw [hpc] at hN
                cases ins with
                | query _ _ _ _ => exact ramRunHaltsFlat_mono_fuel (by omega) hN
                | _ => exact ramRunHaltsFlat_mono_fuel (by omega) hN⟩

/-- Monotonicity of `ramCanonQueriesWhere` in `fuel` when halting within `f₁`. -/
theorem ramCanonQueriesWhere_mono_fuel_of_haltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
      f₁ ≤ f₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₁ qP qG wP c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₁ c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₂ c
  | 0, _, _, _, _, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, _, _, hle, _, _ => by omega
  | f₁ + 1, f₂ + 1, qP, qG, wP, c, hle, ⟨_, _, _, _, _, hNextH⟩, ⟨hCur, hNextC⟩ =>
      ⟨hCur, fun st hst => by
        have hNH := hNextH st hst
        have hNC := hNextC st hst
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            dsimp only at hNH
            cases hpc : p[c.pc]? with
            | none => rw [hpc] at hNH; exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC
            | some ins =>
                rw [hpc] at hNH
                cases ins with
                | query _ _ _ _ => exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC
                | _ => exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC⟩

/-- Prepend a deterministic `PureExec` prefix onto `ramRunHaltsFlat`. -/
theorem pureExec_ramRunHaltsFlat_fg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {k fuel qP qG wP : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c₁) :
    ramRunHaltsFlat W w p T Q S ansW memOK post (k + fuel) qP qG wP c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query a b d e => exact False.elim (hNQ a b d e hpc)
            | _ => trivial
      · rw [hD] at hst
        simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
        subst hst; dsimp only
        cases hpc : p[c.pc]? with
        | none => simpa using ih (hQ.symm ▸ hq) hRest
        | some ins =>
            cases ins with
            | query a b d e => exact False.elim (hNQ a b d e hpc)
            | _ => simpa using ih (hQ.symm ▸ hq) hRest

private theorem abortStub_step1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T abortPC : ℕ} {p : RAMProgram (r + 8)}
    (hAb1 : p[abortPC + 1]? = some (.halt s0 s0))
    {c : RAMCfg (r + 8)} (hpc : c.pc = abortPC) (hTime : c.time + 2 ≤ T) :
    let c₁ : RAMCfg (r + 8) := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
    ramStepWithin (spec := W) w RAMMacros.none T p c₁ =
      pure (.halt [] { c₁ with time := c₁.time + 1 }) := by
  intro c₁
  have hpc1 : p[c₁.pc]? = some (.halt s0 s0) := by dsimp [c₁]; rw [hpc]; exact hAb1
  have hs0 : c₁.data.regs s0 = 0 := by simp [c₁, RAMData.set]
  have h0w : wordsFor w 0 = 0 := by
    unfold wordsFor; split_ifs; rfl; exact Nat.div_eq_of_lt (by omega)
  have hUnp0 : unpackWords w c₁.data.mem 0 0 = [] := by unfold unpackWords; simp [h0w]
  have hIco0 : Finset.Ico 0 (0 + 0) = ∅ := by simp
  unfold ramStepWithin ramStep
  simp only [hpc1, ramInstrPreCost, hs0, h0w, Nat.add_zero,
    show c₁.time + 1 ≤ T by dsimp [c₁]; omega, ↓reduceIte,
    show Fits w 0 from Nat.two_pow_pos w, hUnp0, hIco0, Finset.union_empty, pure_bind]

/-- Execute `fsGuardAbortStub` (`[.const s0 0, .halt s0 s0]`) into `ramRunHaltsFlat` +
`ramCanonQueriesWhere` with output `[]` and `0` queries in `2` steps. -/
theorem abortStub_haltsFlat_and_canon {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S abortPC : ℕ} {p : RAMProgram (r + 8)} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop}
    (hAb0 : p[abortPC]? = some (.const s0 0))
    (hAb1 : p[abortPC + 1]? = some (.halt s0 s0))
    {qP qG wP : ℕ} {c : RAMCfg (r + 8)}
    (hpc : c.pc = abortPC) (hTime : c.time + 2 ≤ T) (hQ : c.queries ≤ Q)
    (hS : c.touched.card ≤ S) (hM : memOK c.touched)
    (hPost : post [] ⟨c.data.set s0 0, c.touched⟩ (c.time + 2) qP qG wP) :
    ramRunHaltsFlat W w p T Q S ansW memOK post 2 qP qG wP c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW 2 c := by
  have e0 := pureExec_const (w := w) (T := T) (p := p) (c := c) (d := s0) (v := 0)
    (by rw [hpc]; exact hAb0) (Nat.two_pow_pos w) (by omega) hS hM
  let c₁ : RAMCfg (r + 8) := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
  have hStep1 := abortStub_step1 (W := W) (w := w) hAb1 hpc hTime
  have hpc1 : p[c₁.pc]? = some (.halt s0 s0) := by dsimp [c₁]; rw [hpc]; exact hAb1
  have hH1 : ramRunHaltsFlat W w p T Q S ansW memOK post 1 qP qG wP c₁ := by
    refine ⟨by dsimp [c₁]; omega, hQ, hS, hM, by unfold ramQueryPreOK; rw [hpc1]; trivial,
      fun st hst => ?_⟩
    rw [hStep1] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨by dsimp [c₁]; omega, hQ, hS, hM, by simpa [c₁, Nat.add_assoc] using hPost⟩
  have hC1 : ramCanonQueriesWhere W w qBufOK p T ansW 1 c₁ := by
    refine ⟨by rw [hpc1]; trivial, fun st hst => ?_⟩
    rw [hStep1] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; trivial
  exact ⟨by simpa using pureExec_ramRunHaltsFlat_fg e0 hQ hH1,
    by simpa using e0.ramCanonQueriesWhere hC1⟩

/-- Execute `fsGuardAbortStub` directly inside `ramRunWithin` in `2` steps, preserving `s7`. -/
theorem abortStub_ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T abortPC : ℕ} {p : RAMProgram (r + 8)}
    (hAb0 : p[abortPC]? = some (.const s0 0))
    (hAb1 : p[abortPC + 1]? = some (.halt s0 s0))
    {fuel : ℕ} {c : RAMCfg (r + 8)}
    (hpc : c.pc = abortPC) (hFuel : 2 ≤ fuel) (hTime : c.time + 2 ≤ T) :
    ramRunWithin (spec := W) w RAMMacros.none p T fuel c =
      pure (some ([], ⟨c.pc + 1, c.data.set s0 0, c.time + 2, c.queries, c.touched⟩)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  have e0 := pureExec_const (w := w) (T := T) (S := c.touched.card) (memOK := fun _ => True)
    (p := p) (c := c) (d := s0) (v := 0) (by rw [hpc]; exact hAb0) (Nat.two_pow_pos w)
    (by omega) le_rfl trivial
  rw [show f' + 2 = 1 + (f' + 1) by omega, e0.ramRunWithin (W := W)]
  change ramStepWithin (spec := W) w RAMMacros.none T p _ >>= _ = _
  rw [abortStub_step1 (W := W) hAb1 hpc hTime, pure_bind]

private theorem supportAnsAt_nonempty {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} (hNE : ShortAnsNonemptyAt W ansW) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    (supportAnsAt (spec := W) ansW oa).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q k ih =>
      rcases q with u | q0
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.zero_lt_succ _⟩
        exact ⟨a, by unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                     exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [restrictAnsAt], ha⟩⟩
      · obtain ⟨a0, ha0⟩ := hNE q0
        obtain ⟨a, ha⟩ := ih a0
        exact ⟨a, by unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                     exact ⟨a0, mem_support_restrictAnsAt_query_iff.2 ha0, ha⟩⟩

private theorem ramStepWithin_time_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    (∀ c', st = .next c' → c.time ≤ c'.time) ∧ (∀ out c', st = .halt out c' → c.time ≤ c'.time) := by
  have hStep0 : ∀ {st₀ : RAMStep r}, st₀ ∈ supportAnsAt (spec := W) ansW (ramStep (spec := W) w RAMMacros.none p c) →
      (∀ c', st₀ = .next c' → c.time ≤ c'.time) ∧ (∀ out c', st₀ = .halt out c' → c.time ≤ c'.time) := by
    intro st₀ hst₀; unfold ramStep at hst₀
    cases hpc : p[c.pc]? with
    | none => simp [hpc, supportAnsAt] at hst₀; subst hst₀; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
    | some ins =>
        rw [hpc] at hst₀
        cases ins with
        | const _ _ | bin _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
            simp only [RAMMacros.none] at hst₀
            split_ifs at hst₀ <;>
              (simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀; subst hst₀;
               exact ⟨by rintro _ ⟨⟩ <;> (dsimp; omega), by rintro _ _ ⟨⟩ <;> (dsimp; omega)⟩)
        | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀; subst hst₀
            exact ⟨by rintro _ ⟨⟩; dsimp; omega, by rintro _ _ ⟨⟩⟩
        | rand _ _ =>
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst₀; obtain ⟨_, _, hv⟩ := hst₀
            split_ifs at hv <;>
              (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; subst hv;
               exact ⟨by rintro _ ⟨⟩ <;> (dsimp; omega), by rintro _ _ ⟨⟩⟩)
        | query _ _ _ _ =>
            dsimp only at hst₀
            split_ifs at hst₀
            · cases hDec : BitCodec.decode (α := W.Domain) _ with
              | none => rw [hDec] at hst₀; simp [supportAnsAt] at hst₀; subst hst₀; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
              | some _ =>
                  rw [hDec] at hst₀; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst₀
                  obtain ⟨_, _, ha⟩ := hst₀
                  split_ifs at ha <;>
                    (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha; subst ha;
                     exact ⟨by rintro _ ⟨⟩ <;> (dsimp; omega), by rintro _ _ ⟨⟩⟩)
            · simp [supportAnsAt] at hst₀; subst hst₀; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  unfold ramStepWithin at hst
  cases hpc : p[c.pc]? with
  | none => simp [hpc, supportAnsAt] at hst; subst hst; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | some ins =>
      rw [hpc] at hst; dsimp only at hst
      split_ifs at hst
      · rw [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨st₀, hst₀, hst⟩ := hst; have h0 := hStep0 hst₀
        cases st₀ with
        | fault => simp at hst; subst hst; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
        | next c' | halt out c' =>
            dsimp only at hst; split_ifs at hst <;>
              (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst;
               exact ⟨by rintro _ ⟨⟩ <;> exact h0.1 _ rfl, by rintro _ _ ⟨⟩ <;> exact h0.2 _ _ rfl⟩)
      · simp [supportAnsAt] at hst; subst hst; exact ⟨by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩

private theorem mem_supportAnsAt_rand {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {m : ℕ} {f : Fin (m + 1) → α} {oa : OracleComp (unifSpec + W) α}
    (hEq : oa = (OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>= fun v => pure (f v))
    (v : Fin (m + 1)) : f v ∈ supportAnsAt (spec := W) ansW oa := by
  rw [hEq, supportAnsAt, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩

/-- Any `ramRunHaltsFlat` configuration under nonempty short answers has at least one halting path. -/
theorem ramRunHaltsFlat_exists_halt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt W ansW) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      ∃ out_e snap_e tU₀ qP_e qG_e wP_e,
        c.time ≤ tU₀ ∧ qP ≤ qP_e ∧ qG ≤ qG_e ∧ wP ≤ wP_e ∧
        post out_e snap_e tU₀ qP_e qG_e wP_e
  | 0, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, ⟨_, _, _, _, _, hNext⟩ => by
      obtain ⟨st, hst⟩ := supportAnsAt_nonempty hNE (ramStepWithin (spec := W) w RAMMacros.none T p c)
      obtain ⟨hNextT, hHaltT⟩ := ramStepWithin_time_le hst
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt out c' =>
          exact ⟨out, ⟨c'.data, c'.touched⟩, c'.time, qP, qG, wP,
            hHaltT out c' rfl, le_rfl, le_rfl, le_rfl, hN.2.2.2.2⟩
      | next c' =>
          obtain ⟨out_e, snap_e, tU₀, qP_e, qG_e, wP_e, ht, hqp, hqg, hwp, hp⟩ :=
            ramRunHaltsFlat_exists_halt hNE hN
          refine ⟨out_e, snap_e, tU₀, qP_e, qG_e, wP_e, le_trans (hNextT c' rfl) ht, ?_, ?_, ?_, hp⟩
          · split_ifs at hqp <;> omega
          · split_ifs at hqg <;> omega
          · split_ifs at hwp <;> omega

/-- Helper: unfold `ramStepWithin` at a canonical `.query` instruction. -/
private theorem ramStepWithin_query_eq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : W.Domain}
    (hpc : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := W.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, [])) :
    ramStepWithin (spec := W) w RAMMacros.none T p c =
      (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
          let ws := packBits w bits
          let nw := wordsFor w (c.data.regs len)
          if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
            let c' := fsQNextCfg w c (c.data.regs ptr) nw (c.data.regs outR) outLen bits
            if c'.time ≤ T then pure (.next c') else pure .fault
          else pure .fault := by
  unfold ramStepWithin ramStep
  simp only [hpc, ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega,
    ↓reduceIte, hFA, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  dsimp only [fsQNextCfg]; split_ifs <;> simp_all

/-- Reusable query-site extractor for `p₀` at `ramRunHaltsFlat` + `ramCanonQueriesWhere`. -/
private theorem ramStep0Query_exec {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ Q S : ℕ} (hw0 : 0 < w)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    {p₀ : RAMProgram r} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {fuel qP qG₀ wP : ℕ} {c₀ : RAMCfg r}
    {ptr len outR outLen : Fin r}
    (hQ0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hH : ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post (fuel + 1) qP qG₀ wP c₀)
    (hCan : ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) (fuel + 1) c₀) :
    let W := FsW Pt ℓ; let ansW := FsAnsW Pt ℓ nAns
    let ptrV := c₀.data.regs ptr; let L := c₀.data.regs len; let outV := c₀.data.regs outR
    let nw := wordsFor w L; let bs := unpackWords w c₀.data.mem ptrV L
    ∃ (q0 : W.Domain),
      c₀.time + 1 + nw ≤ T₀ ∧ Fits w (ptrV + nw) ∧ flatPrefixQBufOK2 Pt ℓ nIO L bs ∧
      1 ≤ L ∧ 1 ≤ nw ∧ bs = BitCodec.encode q0 ∧ BitCodec.decode (α := W.Domain) bs = some (q0, []) ∧
      (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
        let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits w bits
        let c₀' := fsQNextCfg w c₀ ptrV nw outV outLen bits
        Fits w bits.length ∧ Fits w (outV + ws.length) ∧ c₀'.time ≤ T₀ ∧
        c₀'.touched.card ≤ S ∧ memOK c₀'.touched ∧
        ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
          (if bs.head? == some false then qP + 1 else qP)
          (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
          (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' ∧
        ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀') := by
  intro W ansW ptrV L outV nw bs
  obtain ⟨_, _, _, _, _, hNextH0⟩ := hH
  obtain ⟨hCurC0, hNextC0⟩ := hCan
  have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
  have hPreCost0 : c₀.time + 1 + nw ≤ T₀ := by
    by_contra hOver; apply hNotFault0
    simp [ramStepWithin, hQ0, ramInstrPreCost,
      show ¬ c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by dsimp only [nw, L] at hOver; omega, supportAnsAt]
  have hFA0 : Fits w (ptrV + nw) := by
    by_contra hnf; apply hNotFault0
    have hPre0' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by dsimp only [nw, L] at hPreCost0; omega
    simp [ramStepWithin, hQ0, ramInstrPreCost, hPre0', ramStep,
      show ¬ Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) from hnf, supportAnsAt]
  rw [hQ0] at hCurC0; have hBufOK : flatPrefixQBufOK2 Pt ℓ nIO L bs := hCurC0 hPreCost0
  have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
  have hLPos : 1 ≤ L := by rcases hBufOK with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ <;> (have := congrArg List.length hEq; simp [hBSLen] at this; omega)
  have hNwPos : 1 ≤ nw := by dsimp only [nw]; rw [wordsFor_eq_sub_div_succ hw0 hLPos]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hDecQ : ∃ q0 : W.Domain, bs = BitCodec.encode q0 ∧ BitCodec.decode (α := W.Domain) bs = some (q0, []) := by
    rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
    · refine ⟨.inl pq, hEq, ?_⟩; rw [hEq]
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
      have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
    · refine ⟨.inr sq, hEq, ?_⟩; rw [hEq]
      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
      have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
  obtain ⟨q0, hBsEnc, hDec⟩ := hDecQ
  refine ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, fun a ha => ?_⟩
  dsimp only; let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q'); let ws := packBits w bits
  let c₀' := fsQNextCfg w c₀ ptrV nw outV outLen bits
  have hStepEq := ramStepWithin_query_eq hQ0 hPreCost0 hFA0 hDec
  have hMemA : ∀ st, (if Fits w bits.length ∧ Fits w (outV + ws.length) then if c₀'.time ≤ T₀ then RAMStep.next c₀' else .fault else .fault) = st →
      st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun st hst => by
    subst hst; rw [hStepEq]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
    refine ⟨a, mem_support_restrictAnsAt_query_iff.2 ha, ?_⟩
    dsimp only [bits, ws, nw, outV, ptrV, L, c₀', fsQNextCfg] at *; split_ifs <;> simp
  have hF : (Fits w bits.length ∧ Fits w (outV + ws.length)) ∧ c₀'.time ≤ T₀ := by
    by_contra hBad; apply hNotFault0; apply hMemA .fault
    by_cases h1 : Fits w bits.length ∧ Fits w (outV + ws.length)
    · simp [h1, show ¬ c₀'.time ≤ T₀ from fun ht => hBad ⟨h1, ht⟩]
    · simp [h1]
  have hMemNext := hMemA (.next c₀') (by simp [hF.1, hF.2])
  have hNH := hNextH0 (.next c₀') hMemNext; have hNC := hNextC0 (.next c₀') hMemNext
  dsimp only at hNH; rw [hQ0, show c₀'.time - c₀.time - 1 = nw + ws.length by dsimp only [c₀', fsQNextCfg, ws]; omega] at hNH
  have hNH' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
      (if bs.head? == some false then qP + 1 else qP) (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
      (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' := by simpa [bs, ptrV, L] using hNH
  have hTchC₀' : c₀'.touched.card ≤ S ∧ memOK c₀'.touched := by
    cases fuel with | zero => exact False.elim hNH' | succ _ => exact ⟨hNH'.2.2.1, hNH'.2.2.2.1⟩
  exact ⟨hF.1.1, hF.1.2, hF.2, hTchC₀'.1, hTchC₀'.2, hNH', hNC⟩

private theorem nonQueryStep_nh0_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₀ Q S fuel qP qG₀ wP : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {c₀ c₀' : RAMCfg r} (hLt : c₀.pc < p₀.length)
    (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e))
    (hH : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post (fuel + 1) qP qG₀ wP c₀)
    (hMem : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀)) :
    ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀' := by
  have hNH0 := hH.2.2.2.2.2 (.next c₀') hMem
  have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
  dsimp only at hNH0; rw [hpc0] at hNH0
  cases hIns : p₀[c₀.pc] with
  | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
  | _ => simpa [hIns] using hNH0

end Helpers

/-! ## §2. Stage-1 & Stage-2 Prologue Dispatch (`hndlPrefixPrePrologue` / `hndlPrefixPostPrologue`) -/

section PrologueDispatch

/-- Boolean recognizer for `.inl (.inl .revealDhSecrets)` in `(BhGA S ℓ).Domain` (no `Classical`). -/
@[expose] def isRevDhBh {S : Setup} {ℓ : ℕ} : (BhGA S ℓ).Domain → Bool
  | .inl (.inl .revealDhSecrets) => true
  | _ => false

theorem isRevDhBh_eq_true_iff {S : Setup} {ℓ : ℕ} (gq : (BhGA S ℓ).Domain) :
    isRevDhBh gq = true ↔ gq = .inl (.inl .revealDhSecrets) := by
  rcases gq with (kq | _) | _
  · cases kq <;> simp [isRevDhBh]
  · simp [isRevDhBh]
  · simp [isRevDhBh]

private theorem ramLoad_bh_fields {S : Setup} {ℓ r w : ℕ} (hw0 : 0 < w)
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain} {c₀ : RAMCfg (r + 8)}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
    c₀.data.mem 0 = (BitCodec.encode gq).length ∧
    c₀.data.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0 ∧
    0 ∈ c₀.touched ∧ 1 ∈ c₀.touched := by
  have hBsPos : 1 ≤ (BitCodec.encode gq).length := by
    rcases gq with (_ | _) | _
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (true :: _).length; simp
  have hPackPos : 1 ≤ (packBits w (BitCodec.encode gq)).length := by
    rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBsPos]
    exact Nat.succ_le_succ (Nat.zero_le _)
  unfold ramLoad at hLoad; dsimp only at hLoad
  split_ifs at hLoad with hF; cases hLoad
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
    Finset.mem_union_right _ (Finset.mem_range.2 (by omega)),
    Finset.mem_union_right _ (Finset.mem_range.2 (by omega))⟩
  · dsimp only; rw [show (0 : ℕ) = 0 + 0 by rfl, writeWords_in _ _ _ 0 (by simp)]; rfl
  · dsimp only; rw [show (1 : ℕ) = 0 + 1 by rfl, writeWords_in _ _ _ 1 (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPackPos]

/-- Shared 12-instruction prologue dispatch core starting at PC `off` (`0` for Pre, `1` for Post). -/
private theorem hndlPrefixPrologue_core_dispatch {S : Setup} {ℓ r w off revDhPC T S_mem : ℕ}
    {memOK : Finset ℕ → Prop} {p : RAMProgram (r + 8)} (hw64 : 64 ≤ w)
    (hCore : ∀ j < 12, p[off + j]? =
      ([.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) (off + 12), .const s4 12, .branch (.eq s1 s4) (off + 9),
        .jump (off + 12), .const s4 884, .branch (.eq s3 s4) revDhPC, .jump (off + 12)] :
        List (RAMInstr (r + 8)))[j]?)
    {gq : (BhGA S ℓ).Domain} {c : RAMCfg (r + 8)}
    (hpc : c.pc = off) (hDF : RAMDataFits w c.data)
    (hm0 : c.data.mem 0 = (BitCodec.encode gq).length)
    (hm1 : c.data.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0)
    (h0t : 0 ∈ c.touched) (h1t : 1 ∈ c.touched)
    (hTime : c.time + 12 ≤ T) (hS : c.touched.card ≤ S_mem) (hM : memOK c.touched) :
    ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      steps ≤ 12 ∧ PureExec w T S_mem memOK p steps c c₁ ∧
      c₁.pc = (if isRevDhBh gq then revDhPC else off + 12) ∧
      c₁.time = c.time + steps ∧ c₁.queries = c.queries ∧ c₁.touched = c.touched ∧
      proj8Data c₁.data = proj8Data c.data ∧
      c₁.data.regs s6 = c.data.regs s6 ∧ c₁.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  have hFit : ∀ v < 1000, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hIns0 : insert 0 c.touched = c.touched := Finset.insert_eq_of_mem h0t
  have hIns1 : insert 1 c.touched = c.touched := Finset.insert_eq_of_mem h1t
  have hRevIff := revDh_iff_len_word (S := S) (β := CryptoVerification.E2E.BHDRCtlQuery S)
    (γ := ℕ × (SessGA ℓ).Domain) (by omega : 12 ≤ w) gq
  let d0 := c.data.set s0 0
  let d1 := d0.set s1 (c.data.mem 0)
  let d2 := d1.set s2 1
  let d3 := d2.set s3 (c.data.mem 1)
  let d4 := d3.set s4 (c.data.mem 1 &&& 1)
  have hFitAnd : Fits w (c.data.mem 1 &&& 1) := lt_of_le_of_lt Nat.and_le_right (hFit 1 (by decide))
  have hD4 : proj8Data d4 = proj8Data c.data ∧ d4.regs s6 = c.data.regs s6 ∧ d4.regs s7 = c.data.regs s7 ∧
      d4.regs s1 = c.data.mem 0 ∧ d4.regs s2 = 1 ∧ d4.regs s3 = c.data.mem 1 ∧ d4.regs s4 = (c.data.mem 1 &&& 1) :=
    ⟨by simp only [d4, d3, d2, d1, d0, proj8Data_set_hi _ s4 (by simp [s4]),
          proj8Data_set_hi _ s3 (by simp [s3]), proj8Data_set_hi _ s2 (by simp [s2]),
          proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])],
     by fe_simp [d4, d3, d2, d1, d0], by fe_simp [d4, d3, d2, d1, d0],
     by fe_simp [d4, d3, d2, d1], by fe_simp [d4, d3, d2], by fe_simp [d4, d3], by simp [d4, RAMData.set]⟩
  have hSet4 : ∀ {d : RAMData (r + 8)} (v : ℕ), proj8Data d = proj8Data c.data → d.regs s6 = c.data.regs s6 →
      d.regs s7 = c.data.regs s7 → d.regs s1 = c.data.mem 0 → d.regs s3 = c.data.mem 1 →
      proj8Data (d.set s4 v) = proj8Data c.data ∧ (d.set s4 v).regs s6 = c.data.regs s6 ∧
      (d.set s4 v).regs s7 = c.data.regs s7 ∧ (d.set s4 v).regs s1 = c.data.mem 0 ∧
      (d.set s4 v).regs s3 = c.data.mem 1 ∧ (d.set s4 v).regs s4 = v := fun v hP h6 h7 h1 h3 =>
    ⟨by rw [proj8Data_set_hi _ s4 (by simp [s4]), hP], by fe_simp [h6], by fe_simp [h7],
     by fe_simp [h1], by fe_simp [h3], by simp [RAMData.set]⟩
  let mkC (pc' : ℕ) (d' : RAMData (r + 8)) (dt : ℕ) : RAMCfg (r + 8) := ⟨pc', d', c.time + dt, c.queries, c.touched⟩
  have hDone : ∀ (k pc' : ℕ) (d' : RAMData (r + 8)), k ≤ 12 → PureExec w T S_mem memOK p k c (mkC pc' d' k) →
      pc' = (if isRevDhBh gq then revDhPC else off + 12) →
      proj8Data d' = proj8Data c.data → d'.regs s6 = c.data.regs s6 → d'.regs s7 = c.data.regs s7 →
      ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
        steps ≤ 12 ∧ PureExec w T S_mem memOK p steps c c₁ ∧
        c₁.pc = (if isRevDhBh gq then revDhPC else off + 12) ∧
        c₁.time = c.time + steps ∧ c₁.queries = c.queries ∧ c₁.touched = c.touched ∧
        proj8Data c₁.data = proj8Data c.data ∧
        c₁.data.regs s6 = c.data.regs s6 ∧ c₁.data.regs s7 = c.data.regs s7 ∧
        RAMDataFits w c₁.data :=
    fun k pc' d' hk hE hpc' hP h6 h7 => ⟨k, mkC pc' d' k, hk, hE, hpc', rfl, rfl, rfl, hP, h6, h7, ramDataFits_of_pureExec hE hDF⟩
  have e0 : PureExec w T S_mem memOK p 1 c (mkC (off + 1) d0 1) :=
    pureExec_congr_end (pureExec_const (w := w) (T := T) (p := p) (c := c) (d := s0) (v := 0)
      (by rw [hpc]; exact hCore 0 (by decide)) (hFit 0 (by decide)) (by omega) hS hM) (by simp [mkC, hpc, d0])
  have e1 : PureExec w T S_mem memOK p 2 c (mkC (off + 2) d1 2) :=
    pureExec_congr_end (e0.trans (pureExec_load (w := w) (T := T) (p := p) (hCore 1 (by decide)) (by dsimp [mkC]; omega) hS hM))
      (by simp [mkC, d1, d0, RAMData.set, hIns0, Nat.add_assoc])
  have e2 : PureExec w T S_mem memOK p 3 c (mkC (off + 3) d2 3) :=
    pureExec_congr_end (e1.trans (pureExec_const (w := w) (T := T) (p := p) (hCore 2 (by decide)) (hFit 1 (by decide)) (by dsimp [mkC]; omega) hS hM))
      (by simp [mkC, d2, Nat.add_assoc])
  have e3 : PureExec w T S_mem memOK p 4 c (mkC (off + 4) d3 4) :=
    pureExec_congr_end (e2.trans (pureExec_load (w := w) (T := T) (p := p) (hCore 3 (by decide)) (by dsimp [mkC]; omega) hS hM))
      (by simp [mkC, d3, d2, d1, d0, RAMData.set, hIns1, Nat.add_assoc])
  have hd3s3 : d3.regs s3 = c.data.mem 1 := by simp [d3, RAMData.set]
  have hd3s2 : d3.regs s2 = 1 := by simp [d3, d2, RAMData.set, s2, s3, Fin.mk.injEq, Nat.add_left_cancel_iff]
  have e4 : PureExec w T S_mem memOK p 5 c (mkC (off + 5) d4 5) :=
    pureExec_congr_end (e3.trans (pureExec_bin (w := w) (T := T) (p := p) (hCore 4 (by decide))
      (by dsimp [mkC, RAMBinOp.eval]; rw [hd3s3, hd3s2]; exact hFitAnd) (by dsimp [mkC]; omega) hS hM))
      (by simp [mkC, d4, RAMBinOp.eval, hd3s3, hd3s2, Nat.add_assoc])
  have hP5 : PureExec w T S_mem memOK p 6 c (mkC (if (c.data.mem 1 &&& 1) = 1 then off + 12 else off + 6) d4 6) :=
    pureExec_congr_end (e4.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (hCore 5 (by decide)) (by dsimp [mkC]; omega) hS hM))
      (by simp [mkC, hD4.2.2.2.2.2.2, hD4.2.2.2.2.1, Nat.add_assoc])
  by_cases hBit0 : (c.data.mem 1 &&& 1) = 1
  · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
      have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; rw [this.2] at hBit0; simp at hBit0
    exact hDone 6 _ d4 (by decide) hP5 (by simp [hBit0, hNeRev]) hD4.1 hD4.2.1 hD4.2.2.1
  · have hP5' : PureExec w T S_mem memOK p 6 c (mkC (off + 6) d4 6) := pureExec_congr_end hP5 (by simp only [mkC, hBit0, ↓reduceIte])
    let d6 := d4.set s4 12
    have hD6 := hSet4 12 hD4.1 hD4.2.1 hD4.2.2.1 hD4.2.2.2.1 hD4.2.2.2.2.2.1
    have e6 : PureExec w T S_mem memOK p 7 c (mkC (off + 7) d6 7) :=
      pureExec_congr_end (hP5'.trans (pureExec_const (w := w) (T := T) (p := p) (hCore 6 (by decide)) (hFit 12 (by decide)) (by dsimp [mkC]; omega) hS hM))
        (by simp [mkC, d6, Nat.add_assoc])
    have e7 : PureExec w T S_mem memOK p 8 c (mkC (if c.data.mem 0 = 12 then off + 9 else off + 8) d6 8) :=
      pureExec_congr_end (e6.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (hCore 7 (by decide)) (by dsimp [mkC]; omega) hS hM))
        (by simp [mkC, d6, hD6.2.2.2.1, hD6.2.2.2.2.2, Nat.add_assoc])
    by_cases hLen12 : c.data.mem 0 = 12
    · have e7' : PureExec w T S_mem memOK p 8 c (mkC (off + 9) d6 8) := pureExec_congr_end e7 (by simp [mkC, hLen12])
      let d9 := d6.set s4 884
      have hD9 := hSet4 884 hD6.1 hD6.2.1 hD6.2.2.1 hD6.2.2.2.1 hD6.2.2.2.2.1
      have e9 : PureExec w T S_mem memOK p 9 c (mkC (off + 10) d9 9) :=
        pureExec_congr_end (e7'.trans (pureExec_const (w := w) (T := T) (p := p) (hCore 9 (by decide)) (hFit 884 (by decide)) (by dsimp [mkC]; omega) hS hM))
          (by simp [mkC, d9, Nat.add_assoc])
      have e10 : PureExec w T S_mem memOK p 10 c (mkC (if c.data.mem 1 = 884 then revDhPC else off + 11) d9 10) :=
        pureExec_congr_end (e9.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (hCore 10 (by decide)) (by dsimp [mkC]; omega) hS hM))
          (by simp only [mkC, Nat.add_assoc]; rw [show d9.regs s3 = c.data.mem 1 from hD9.2.2.2.2.1, show d9.regs s4 = 884 from hD9.2.2.2.2.2])
      by_cases hW884 : c.data.mem 1 = 884
      · have hRev : isRevDhBh gq = true := (isRevDhBh_eq_true_iff gq).2 (hRevIff.1 ⟨hm0 ▸ hLen12, hm1 ▸ hW884⟩)
        exact hDone 10 _ d9 (by decide) e10 (by simp [hW884, hRev]) hD9.1 hD9.2.1 hD9.2.2.1
      · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
          have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; exact hW884 this.2
        have e10' : PureExec w T S_mem memOK p 10 c (mkC (off + 11) d9 10) :=
          pureExec_congr_end e10 (by simp [mkC, hW884])
        have e11 : PureExec w T S_mem memOK p 11 c (mkC (off + 12) d9 11) :=
          pureExec_congr_end (e10'.trans (pureExec_jump (w := w) (T := T) (p := p) (hCore 11 (by decide)) (by dsimp [mkC]; omega) hS hM))
            (by simp [mkC, Nat.add_assoc])
        exact hDone 11 _ d9 (by decide) e11 (by simp [hNeRev]) hD9.1 hD9.2.1 hD9.2.2.1
    · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
        have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm0] at this; exact hLen12 this.1
      have e7' : PureExec w T S_mem memOK p 8 c (mkC (off + 8) d6 8) :=
        pureExec_congr_end e7 (by simp [mkC, hLen12])
      have e8 : PureExec w T S_mem memOK p 9 c (mkC (off + 12) d6 9) :=
        pureExec_congr_end (e7'.trans (pureExec_jump (w := w) (T := T) (p := p) (hCore 8 (by decide)) (by dsimp [mkC]; omega) hS hM))
          (by simp [mkC, Nat.add_assoc])
      exact hDone 9 _ d6 (by decide) e8 (by simp [hNeRev]) hD6.1 hD6.2.1 hD6.2.2.1

/-- Exact `PureExec` dispatch of `hndlPrefixPrePrologue` (12 instructions). -/
theorem hndlPrefixPrePrologue_dispatch {S : Setup} {ℓ r w revDhPC T S_mem : ℕ}
    {memOK : Finset ℕ → Prop} {p : RAMProgram (r + 8)} (hw64 : 64 ≤ w)
    (hProl : ∀ j < 12, p[j]? = (hndlPrefixPrePrologue (r := r) revDhPC)[j]?)
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    {c₀ : RAMCfg (r + 8)} (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hDFits : RAMDataFits w snap.data)
    (hTime : 12 ≤ T) (hS : c₀.touched.card ≤ S_mem) (hM : memOK c₀.touched) :
    ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      steps ≤ 12 ∧ PureExec w T S_mem memOK p steps c₀ c₁ ∧
      c₁.pc = (if isRevDhBh gq then revDhPC else 12) ∧
      c₁.time = steps ∧ c₁.queries = 0 ∧ c₁.touched = c₀.touched ∧
      proj8Data c₁.data = proj8Data c₀.data ∧
      c₁.data.regs s7 = snap.data.regs s7 ∧ RAMDataFits w c₁.data := by
  obtain ⟨hpc0, ht0, hq0, hregs0, hm0, hm1, h0t, h1t⟩ := ramLoad_bh_fields (by omega) hLoad
  obtain ⟨steps, c₁, hLe, hE, hpc1, ht1, hq1, htch1, hproj1, _, hs7_1, hDF1⟩ :=
    hndlPrefixPrologue_core_dispatch (off := 0) (revDhPC := revDhPC) (T := T) hw64
      (fun j hj => by simpa [hndlPrefixPrePrologue] using hProl j hj) (c := c₀) hpc0
      (ramDataFits_ramLoad hDFits hLoad) hm0 hm1 h0t h1t (by rw [ht0, Nat.zero_add]; exact hTime) hS hM
  exact ⟨steps, c₁, hLe, hE, hpc1, by omega, by omega, htch1, hproj1, by rw [hs7_1, hregs0], hDF1⟩

/-- Exact `PureExec` dispatch of `hndlPrefixPostPrologue` (13 instructions): resets `s6 := 0`. -/
theorem hndlPrefixPostPrologue_dispatch {S : Setup} {ℓ r w revDhPC T S_mem : ℕ}
    {memOK : Finset ℕ → Prop} {p : RAMProgram (r + 8)} (hw64 : 64 ≤ w)
    (hProl : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) revDhPC)[j]?)
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    {c₀ : RAMCfg (r + 8)} (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hDFits : RAMDataFits w snap.data)
    (hTime : 13 ≤ T) (hS : c₀.touched.card ≤ S_mem) (hM : memOK c₀.touched) :
    ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      steps ≤ 13 ∧ PureExec w T S_mem memOK p steps c₀ c₁ ∧
      c₁.pc = (if isRevDhBh gq then revDhPC else 13) ∧
      c₁.time = steps ∧ c₁.queries = 0 ∧ c₁.touched = c₀.touched ∧
      proj8Data c₁.data = proj8Data c₀.data ∧
      c₁.data.regs s6 = 0 ∧ c₁.data.regs s7 = snap.data.regs s7 ∧ RAMDataFits w c₁.data := by
  obtain ⟨hpc0, ht0, hq0, hregs0, hm0, hm1, h0t, h1t⟩ := ramLoad_bh_fields (by omega) hLoad
  have hDF0 := ramDataFits_ramLoad hDFits hLoad
  have es6 := pureExec_const (w := w) (T := T) (p := p) (c := c₀) (d := s6) (v := 0)
    (by rw [hpc0]; exact hProl 0 (by decide)) (Nat.two_pow_pos w) (by omega) hS hM
  let c₀' : RAMCfg (r + 8) := { c₀ with pc := 1, data := c₀.data.set s6 0, time := 1 }
  have es6' : PureExec w T S_mem memOK p 1 c₀ c₀' := pureExec_congr_end es6 (by simp [c₀', hpc0, ht0])
  obtain ⟨steps, c₁, hLe, hE, hpc1, ht1, hq1, htch1, hproj1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPrologue_core_dispatch (off := 1) (revDhPC := revDhPC) hw64
      (fun j hj => by
        have hP := hProl (1 + j) (by omega)
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
            simpa [hndlPrefixPostPrologue] using hP
        | _ + 12, hj => omega)
      (c := c₀') rfl (ramDataFits_of_pureExec es6' hDF0) hm0 hm1 h0t h1t (by dsimp [c₀']; omega) hS hM
  refine ⟨1 + steps, c₁, by omega, es6'.trans hE, hpc1, by dsimp [c₀'] at ht1; omega,
    hq1.trans hq0, htch1, hproj1.trans (proj8Data_set_hi c₀.data s6 (by simp [s6]) 0),
    hs6_1.trans (by simp [c₀', RAMData.set]),
    hs7_1.trans (by simp [c₀', RAMData.set, s6, s7, Fin.mk.injEq, Nat.add_left_cancel_iff, hregs0]), hDF1⟩

end PrologueDispatch

/-! ## §3. Trampoline Entry & Post-Query Return Execution -/

section TrampolineExec

/-- Shared 5-step trampoline entry prefix: `.jump base` + `[.load s0 (emb8 ptr), .const s1 1,
.bin .and s2 s0 s1, .const s3 0]`. -/
private theorem fsGuard_trampEntry_prefix {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 5 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
    ∃ c₅ : RAMCfg (r + 8),
      PureExec w T S memOK p 5 c c₅ ∧
      c₅.pc = base + 4 ∧ c₅.time = c.time + 5 ∧ c₅.queries = c.queries ∧
      c₅.touched = insert (c.data.regs (emb8 ptr)) c.touched ∧
      proj8Data c₅.data = proj8Data c.data ∧
      c₅.data.regs s0 = c.data.mem (c.data.regs (emb8 ptr)) ∧
      c₅.data.regs s2 = (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) ∧
      c₅.data.regs s3 = 0 ∧ c₅.data.regs s6 = c.data.regs s6 ∧
      c₅.data.regs s7 = c.data.regs s7 ∧ RAMDataFits w c₅.data := by
  intro p base
  have hk : k < p₀.length := by by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hQ; cases hQ
  have hBody : p[k + 13]? = some (.jump base) := by
    have := wrapSessFsGuardProg_getElem?_body (w := w) p₀ postRev hk; rw [hQ] at this; exact this
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hS0 := (Finset.card_le_card (Finset.subset_insert _ _)).trans hTchS
  have hM0 := hMemSub _ _ (Finset.subset_insert _ _) hTchM
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have ej := pureExec_jump (w := w) (T := T) (p := p) (c := c) (by rw [hpc]; exact hBody) (by omega) hS0 hM0
  let c1 : RAMCfg (r + 8) := { c with pc := base, time := c.time + 1 }
  let code : List (RAMInstr (r + 8)) := [.load s0 (emb8 ptr), .const s1 1, .bin .and s2 s0 s1, .const s3 0]
  have hCodeOK : pureSeqOK w (insert (c.data.regs (emb8 ptr)) c.touched) code c1 :=
    ⟨Finset.mem_insert_self _ _, hFit1,
     by fe_simp [c1]; exact lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hFit1, Nat.two_pow_pos w, trivial⟩
  have eSeq := ej.trans (pureExec_runPureSeq (T := T) hMemSub hTchS hTchM code c1
    (fun j hj => by
      match j, hj with
      | 0, _ => exact hTramp 0 (by decide)
      | 1, _ => exact hTramp 1 (by decide)
      | 2, _ => exact hTramp 2 (by decide)
      | 3, _ => exact hTramp 3 (by decide)
      | _ + 4, hj => simp [code] at hj)
    (Finset.subset_insert _ _) (by dsimp [c1, code]; omega) hCodeOK)
  refine ⟨runPureSeq code c1, eSeq, by dsimp [code, runPureSeq, pureSeqStep, c1], rfl, rfl, rfl, ?_,
    by fe_simp [code, c1], by fe_simp [code, c1], by fe_simp [code, c1],
    by fe_simp [code, c1], by fe_simp [code, c1], ramDataFits_of_pureExec eSeq hDF⟩
  simp only [code, runPureSeq, pureSeqStep, c1, proj8Data_set_hi _ s3 (by simp [s3]),
    proj8Data_set_hi _ s2 (by simp [s2]), proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])]

/-- Trampoline entry (`MPrimGA`, `bit 0 = 0`): reaches `base + 13` in 6 steps. -/
private theorem fsGuard_trampEntry_mprim {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 6 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p 6 c c₁ ∧
      c₁.pc = base + 13 ∧ c₁.time = c.time + 6 ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched ∧
      proj8Data c₁.data = proj8Data c.data ∧
      c₁.data.regs s2 = 0 ∧ c₁.data.regs s6 = c.data.regs s6 ∧
      c₁.data.regs s7 = c.data.regs s7 ∧ RAMDataFits w c₁.data := by
  intro p base
  obtain ⟨c₅, e5, hpc5, ht5, hq5, htch5, hproj5, _, hs2_5, hs3_5, hs6_5, hs7_5, hDF5⟩ :=
    fsGuard_trampEntry_prefix (T := T) (postRev := postRev) hMemSub hw64 hQ hpc hDF hTchS hTchM (by omega)
  have e6 := e5.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c₅)
    (by rw [hpc5]; exact wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ (j := 4) (by decide))
    (by omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM))
  exact ⟨_, e6, by simp [hs2_5, hBit0, hs3_5, base], by dsimp only; omega, hq5, htch5, hproj5,
    hs2_5.trans hBit0, hs6_5, hs7_5, hDF5⟩

/-- Trampoline entry (`bit 0 = 1`, `s6 ≠ 0`, 2nd `SessGA` query): reaches `abortPC` in 8 steps. -/
private theorem fsGuard_trampEntry_sessAbort {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1)
    (hs6 : c.data.regs s6 ≠ 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 8 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let abortPC := 13 + p₀.length + postRev.length
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p 8 c c₁ ∧
      c₁.pc = abortPC ∧ c₁.time = c.time + 8 ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched := by
  intro p abortPC
  let base := (abortPC + 2) + fsTrampStride * qCountAux (p₀.take k)
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  obtain ⟨c₅, e5, hpc5, ht5, hq5, htch5, _, _, hs2_5, hs3_5, hs6_5, _, _⟩ :=
    fsGuard_trampEntry_prefix (T := T) (postRev := postRev) hMemSub hw64 hQ hpc hDF hTchS hTchM (by omega)
  have e6 : PureExec w T S memOK p 6 c { c₅ with pc := base + 5, time := c.time + 6 } :=
    pureExec_congr_end (e5.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c₅)
      (by rw [hpc5]; exact hTramp 4 (by decide)) (by omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM)))
      (by simp [hs2_5, hBit0, hs3_5, hpc5, ht5, base, abortPC, Nat.add_assoc])
  have e7 : PureExec w T S memOK p 7 c { c₅ with pc := base + 6, time := c.time + 7 } :=
    pureExec_congr_end (e6.trans (pureExec_branch_eq (w := w) (T := T) (p := p)
      (hTramp 5 (by decide)) (by dsimp only; omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM)))
      (by simp [hs6_5, hs6, hs3_5, Nat.add_assoc])
  have e8 := e7.trans (pureExec_jump (w := w) (T := T) (p := p)
    (hTramp 6 (by decide)) (by dsimp only; omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM))
  exact ⟨_, e8, rfl, rfl, hq5, htch5⟩

/-- Trampoline entry (`bit 0 = 1`, `s6 = 0`, 1st `SessGA` query): routes `corr` to `base + 13`
(`s5 := outR`), uncorrupted non-`corr` to `base + 13`, and corrupted non-`corr` to `base + 24`. -/
private theorem fsGuard_trampEntry_sessFirst {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1)
    (hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 ∨
             (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2)
    (hs6 : c.data.regs s6 = 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 13 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
    let isCorr : Bool := decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2)
    let skip : Bool := (!isCorr) && decide (c.data.regs s7 ≠ 0)
    let steps : ℕ := if isCorr then 13 else if skip then 13 else 12
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p steps c c₁ ∧
      c₁.pc = (if skip then base + 24 else base + 13) ∧
      c₁.time = c.time + steps ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched ∧
      proj8Data c₁.data = proj8Data c.data ∧
      c₁.data.regs s2 = (if isCorr then 2 else 0) ∧
      c₁.data.regs s3 = 0 ∧
      (isCorr = true → c₁.data.regs s5 = c.data.regs (emb8 outR)) ∧
      c₁.data.regs s6 = 1 ∧ c₁.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  intro p base isCorr skip steps
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  obtain ⟨c₅, e5, hpc5, ht5, hq5, htch5, hproj5, hs0_5, hs2_5, hs3_5, hs6_5, hs7_5, hDF5⟩ :=
    fsGuard_trampEntry_prefix (T := T) (postRev := postRev) hMemSub hw64 hQ hpc hDF hTchS hTchM (by omega)
  have e6 : PureExec w T S memOK p 6 c { c₅ with pc := base + 5, time := c.time + 6 } :=
    pureExec_congr_end (e5.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c₅)
      (by rw [hpc5]; exact hTramp 4 (by decide)) (by omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM)))
      (by simp [hs2_5, hBit0, hs3_5, hpc5, ht5, base, Nat.add_assoc])
  let c7 : RAMCfg (r + 8) := { c₅ with pc := base + 7, time := c.time + 7 }
  have e7 : PureExec w T S memOK p 7 c c7 :=
    pureExec_congr_end (e6.trans (pureExec_branch_eq (w := w) (T := T) (p := p)
      (hTramp 5 (by decide)) (by dsimp only; omega) (htch5 ▸ hTchS) (htch5 ▸ hTchM)))
      (by simp [c7, hs6_5, hs6, hs3_5, Nat.add_assoc])
  let mid : List (RAMInstr (r + 8)) := [.const s6 1, .const s1 2, .bin .and s2 s0 s1]
  have hMidOK : pureSeqOK w (insert (c.data.regs (emb8 ptr)) c.touched) mid c7 :=
    ⟨hFit 1 (by decide), hFit 2 (by decide), by fe_simp [c7]; exact lt_of_le_of_lt Nat.and_le_right (hFit 2 (by decide)), trivial⟩
  have e10 := e7.trans (pureExec_runPureSeq (T := T) hMemSub hTchS hTchM mid c7
    (fun j hj => by
      match j, hj with
      | 0, _ => exact hTramp 7 (by decide)
      | 1, _ => exact hTramp 8 (by decide)
      | 2, _ => exact hTramp 9 (by decide)
      | _ + 3, hj => simp [mid] at hj)
    (htch5 ▸ Finset.Subset.refl _) (by dsimp [c7, mid]; omega) hMidOK)
  let c10 := runPureSeq mid c7
  have hc10_pc : c10.pc = base + 10 := rfl; have hc10_t : c10.time = c.time + 10 := rfl
  have hc10_tch : c10.touched = insert (c.data.regs (emb8 ptr)) c.touched := htch5
  have hc10_proj : proj8Data c10.data = proj8Data c.data := by
    simpa only [c10, mid, runPureSeq, pureSeqStep, c7, proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s6 (by simp [s6])] using hproj5
  have hc10_s1 : c10.data.regs s1 = 2 := by fe_simp [c10, mid, c7]
  have hc10_s2 : c10.data.regs s2 = (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) := by fe_simp [c10, mid, c7, hs0_5]
  have hc10_s3 : c10.data.regs s3 = 0 := by fe_simp [c10, mid, c7, hs3_5]
  have hc10_s6 : c10.data.regs s6 = 1 := by fe_simp [c10, mid, c7]
  have hc10_s7 : c10.data.regs s7 = c.data.regs s7 := by fe_simp [c10, mid, c7, hs7_5]
  have eBr10 := e10.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c10)
    (by rw [hc10_pc]; exact hTramp 10 (by decide)) (by omega) (hc10_tch ▸ hTchS) (hc10_tch ▸ hTchM))
  rcases hBit1 with hB1_0 | hB1_2
  · have hCF : isCorr = false := by simp [isCorr, hB1_0]
    have e11a : PureExec w T S memOK p 11 c { c10 with pc := base + 11, time := c.time + 11 } :=
      pureExec_congr_end eBr10 (by simp [hc10_s2, hB1_0, hc10_s1, hc10_pc, hc10_t, Nat.add_assoc])
    have e12 := e11a.trans (pureExec_branch_eq (w := w) (T := T) (p := p)
      (hTramp 11 (by decide)) (by dsimp only; omega) (hc10_tch ▸ hTchS) (hc10_tch ▸ hTchM))
    by_cases hs7 : c.data.regs s7 = 0
    · have hSF : skip = false := by simp [skip, hCF, hs7]
      have hSt : steps = 12 := by simp [steps, hCF, hSF]
      rw [hSt]
      exact ⟨_, e12, by simp [hSF, hc10_s7, hc10_s3, hs7], rfl, hq5, hc10_tch,
        hc10_proj, by rw [hc10_s2, hB1_0, hCF]; rfl, hc10_s3, by simp [hCF], hc10_s6, hc10_s7,
        ramDataFits_of_pureExec e12 hDF⟩
    · have hST : skip = true := by simp [skip, hCF, hs7]
      have hSt : steps = 13 := by simp [steps, hCF, hST]
      have e12' : PureExec w T S memOK p 12 c { c10 with pc := base + 12, time := c.time + 12 } :=
        pureExec_congr_end e12 (by simp [hc10_s7, hc10_s3, hs7, Nat.add_assoc])
      have e13 := e12'.trans (pureExec_jump (w := w) (T := T) (p := p)
        (hTramp 12 (by decide)) (by dsimp only; omega) (hc10_tch ▸ hTchS) (hc10_tch ▸ hTchM))
      rw [hSt]
      exact ⟨_, e13, by simp [hST], rfl, hq5, hc10_tch, hc10_proj,
        by rw [hc10_s2, hB1_0, hCF]; rfl, hc10_s3, by simp [hCF], hc10_s6, hc10_s7,
        ramDataFits_of_pureExec e13 hDF⟩
  · have hCT : isCorr = true := by simp [isCorr, hB1_2]
    have hSF : skip = false := by simp [skip, hCT]
    have hSt : steps = 13 := by simp [steps, hCT]
    have e11b : PureExec w T S memOK p 11 c { c10 with pc := base + 68, time := c.time + 11 } :=
      pureExec_congr_end eBr10 (by simp [hc10_s2, hB1_2, hc10_s1, hc10_t])
    have e12 := e11b.trans (pureExec_copy (w := w) (T := T) (p := p)
      (hTramp 68 (by decide)) (by dsimp only; omega) (hc10_tch ▸ hTchS) (hc10_tch ▸ hTchM))
    have e13 := e12.trans (pureExec_jump (w := w) (T := T) (p := p)
      (by dsimp only; rw [show base + 68 + 1 = base + 69 by omega]; exact hTramp 69 (by decide))
      (by dsimp only; omega) (hc10_tch ▸ hTchS) (hc10_tch ▸ hTchM))
    have hc10_out : c10.data.regs (emb8 outR) = c.data.regs (emb8 outR) :=
      congrFun (congrArg RAMData.regs hc10_proj) outR
    rw [hSt]
    refine ⟨_, e13, by simp [hSF], rfl, hq5, hc10_tch,
      (proj8Data_set_hi c10.data s5 (by simp [s5]) _).trans hc10_proj, ?_, ?_, ?_, ?_, ?_,
      ramDataFits_of_pureExec e13 hDF⟩
    · dsimp only [RAMData.set]; rw [Function.update_of_ne (by simp [s2, s5, Fin.mk.injEq]), hc10_s2, hCT]; exact hB1_2
    · dsimp only [RAMData.set]; rw [Function.update_of_ne (by simp [s3, s5, Fin.mk.injEq]), hc10_s3]
    · intro _; simp [RAMData.set, hc10_out]
    · dsimp only [RAMData.set]; rw [Function.update_of_ne (by simp [s6, s5, Fin.mk.injEq]), hc10_s6]
    · dsimp only [RAMData.set]; rw [Function.update_of_ne (by simp [s7, s5, Fin.mk.injEq]), hc10_s7]

/-- Unified post-`.query` return (`base + 14 .. retPC`) for both `isCorr = false` (`s2 = 0`, 3 steps)
and `isCorr = true` (`s2 = 2`, 7 or 8 steps updating `s7 := 1` iff bit 3 of `mem[s5]` is `8`). -/
private theorem fsGuard_trampReturn {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (isCorr : Bool)
    (hpc : c.pc = (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k) + 14)
    (hs2 : c.data.regs s2 = if isCorr then 2 else 0) (hDF : RAMDataFits w c.data)
    (hTchS : (if isCorr then insert (c.data.regs s5) c.touched else c.touched).card ≤ S)
    (hTchM : memOK (if isCorr then insert (c.data.regs s5) c.touched else c.touched))
    (hTime : c.time + (if isCorr then 9 else 3) ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let isSomeB : Bool := isCorr && decide ((c.data.mem (c.data.regs s5) &&& 8) = 8)
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ (if isCorr then 8 else 3) ∧
      PureExec w T S memOK p steps c c' ∧
      c'.pc = 13 + k + 1 ∧ c'.time = c.time + steps ∧ c'.queries = c.queries ∧
      c'.touched = (if isCorr then insert (c.data.regs s5) c.touched else c.touched) ∧
      proj8Data c'.data = proj8Data c.data ∧
      c'.data.regs s6 = c.data.regs s6 ∧
      c'.data.regs s7 = (if isSomeB then 1 else c.data.regs s7) ∧
      RAMDataFits w c'.data := by
  intro p isSomeB
  let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hSub0 : c.touched ⊆ if isCorr then insert (c.data.regs s5) c.touched else c.touched := by
    cases isCorr <;> simp [Finset.subset_insert]
  have hS0 := (Finset.card_le_card hSub0).trans hTchS
  have hM0 := hMemSub _ _ hSub0 hTchM
  let d14 := c.data.set s1 2
  have e14 : PureExec w T S memOK p 1 c ⟨base + 15, d14, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_const (w := w) (T := T) (p := p) (c := c) (d := s1) (v := 2)
      (by rw [hpc]; exact hTramp 14 (by decide)) (hFit 2 (by decide))
      (by cases isCorr <;> simp at hTime <;> omega) hS0 hM0) (by simp [d14, hpc, base, Nat.add_assoc])
  have e15 := e14.trans (pureExec_branch_eq (w := w) (T := T) (p := p)
    (hTramp 15 (by decide)) (by dsimp only; cases isCorr <;> simp at hTime <;> omega) hS0 hM0)
  have hd14s2 : d14.regs s2 = c.data.regs s2 := by simp [d14, RAMData.set, s1, s2, Fin.mk.injEq, Nat.add_left_cancel_iff]
  have hd14s1 : d14.regs s1 = 2 := by simp [d14, RAMData.set]
  cases isCorr with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2 hTchS hTchM hTime ⊢
      have e15' : PureExec w T S memOK p 2 c ⟨base + 16, d14, c.time + 2, c.queries, c.touched⟩ :=
        pureExec_congr_end e15 (by simp [hd14s2, hs2, hd14s1, Nat.add_assoc])
      have e16 := e15'.trans (pureExec_jump (w := w) (T := T) (p := p)
        (hTramp 16 (by decide)) (by dsimp only; omega) hS0 hM0)
      exact ⟨3, _, le_rfl, e16, rfl, rfl, rfl, rfl,
        proj8Data_set_hi c.data s1 (by simp [s1]) 2,
        by simp [d14, RAMData.set, s1, s6, Fin.mk.injEq, Nat.add_left_cancel_iff],
        by simp [isSomeB, d14, RAMData.set, s1, s7, Fin.mk.injEq, Nat.add_left_cancel_iff],
        ramDataFits_of_pureExec e16 hDF⟩
  | true =>
      simp only [↓reduceIte] at hs2 hTchS hTchM hTime ⊢
      let c17 : RAMCfg (r + 8) := ⟨base + 17, d14, c.time + 2, c.queries, c.touched⟩
      have e15' : PureExec w T S memOK p 2 c c17 :=
        pureExec_congr_end e15 (by simp [c17, hd14s2, hs2, hd14s1, Nat.add_assoc])
      let code : List (RAMInstr (r + 8)) := [.load s0 s5, .const s1 8, .bin .and s2 s0 s1]
      have hd14s5 : d14.regs s5 = c.data.regs s5 := by fe_simp [d14]
      have hCodeOK : pureSeqOK w (insert (c.data.regs s5) c.touched) code c17 :=
        ⟨by simp [pureSeqStepOK, c17, hd14s5], hFit 8 (by decide),
         by fe_simp [c17]; exact lt_of_le_of_lt Nat.and_le_right (hFit 8 (by decide)), trivial⟩
      have e20 := e15'.trans (pureExec_runPureSeq (T := T) hMemSub hTchS hTchM code c17
        (fun j hj => by
          match j, hj with
          | 0, _ => exact hTramp 17 (by decide)
          | 1, _ => exact hTramp 18 (by decide)
          | 2, _ => exact hTramp 19 (by decide)
          | _ + 3, hj => simp [code] at hj)
        (Finset.subset_insert _ _) (by dsimp [c17, code]; omega) hCodeOK)
      let c20 := runPureSeq code c17
      have hc20_pc : c20.pc = base + 20 := rfl; have hc20_t : c20.time = c.time + 5 := rfl
      have hc20_tch : c20.touched = insert (c.data.regs s5) c.touched := by dsimp [c20, code, runPureSeq, pureSeqStep, c17]; rw [hd14s5]
      have hc20_proj : proj8Data c20.data = proj8Data c.data := by
        simp only [c20, code, runPureSeq, pureSeqStep, c17, d14, proj8Data_set_hi _ s2 (by simp [s2]),
          proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])]
      have hc20_s1 : c20.data.regs s1 = 8 := by fe_simp [c20, code, c17]
      have hc20_s2 : c20.data.regs s2 = (c.data.mem (c.data.regs s5) &&& 8) := by fe_simp [c20, code, c17, d14]
      have hc20_s6 : c20.data.regs s6 = c.data.regs s6 := by fe_simp [c20, code, c17, d14]
      have hc20_s7 : c20.data.regs s7 = c.data.regs s7 := by fe_simp [c20, code, c17, d14]
      have eBr20 := e20.trans (pureExec_branch_eq (w := w) (T := T) (p := p) (c := c20)
        (by rw [hc20_pc]; exact hTramp 20 (by decide)) (by omega) (hc20_tch ▸ hTchS) (hc20_tch ▸ hTchM))
      by_cases hB8 : (c.data.mem (c.data.regs s5) &&& 8) = 8
      · have e22 : PureExec w T S memOK p 6 c { c20 with pc := base + 22, time := c.time + 6 } :=
          pureExec_congr_end eBr20 (by simp [hc20_s2, hc20_s1, hB8, hc20_t])
        have e23 := e22.trans (pureExec_const (w := w) (T := T) (p := p)
          (hTramp 22 (by decide)) (hFit 1 (by decide)) (by dsimp only; omega) (hc20_tch ▸ hTchS) (hc20_tch ▸ hTchM))
        have e24 := e23.trans (pureExec_jump (w := w) (T := T) (p := p)
          (by dsimp only; rw [show base + 22 + 1 = base + 23 by omega]; exact hTramp 23 (by decide))
          (by dsimp only; omega) (hc20_tch ▸ hTchS) (hc20_tch ▸ hTchM))
        refine ⟨8, _, le_rfl, e24, rfl, rfl, rfl, hc20_tch,
          (proj8Data_set_hi c20.data s7 (by simp [s7]) 1).trans hc20_proj, ?_, ?_,
          ramDataFits_of_pureExec e24 hDF⟩
        · dsimp only [RAMData.set]; rw [Function.update_of_ne (by simp [s6, s7, Fin.mk.injEq]), hc20_s6]
        · simp [RAMData.set, isSomeB, hB8]
      · have e21 : PureExec w T S memOK p 6 c { c20 with pc := base + 21, time := c.time + 6 } :=
          pureExec_congr_end eBr20 (by simp [hc20_s2, hc20_s1, hB8, hc20_pc, hc20_t, Nat.add_assoc])
        have e24 := e21.trans (pureExec_jump (w := w) (T := T) (p := p)
          (hTramp 21 (by decide)) (by dsimp only; omega) (hc20_tch ▸ hTchS) (hc20_tch ▸ hTchM))
        exact ⟨7, _, by decide, e24, rfl, rfl, rfl, hc20_tch, hc20_proj,
          hc20_s6, by simp [isSomeB, hB8, hc20_s7], ramDataFits_of_pureExec e24 hDF⟩

end TrampolineExec

/-! ## §4. Master Non-Query & Query-Site Classifiers -/

section Classifiers

private theorem ramStepWithin_nonQuery_match {r w : ℕ} {p₀ postRev : RAMProgram r}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hpc : c.pc = c₀.pc + 13)
    (hLt : c₀.pc < p₀.length) (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e)) :
    (wrapSessFsGuardProg w p₀ postRev)[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 13) := by
  rw [hpc, wrapSessFsGuardProg_getElem?_body p₀ postRev hLt]
  cases h : p₀[c₀.pc]? with
  | none => rfl
  | some ins =>
      cases ins with
      | query a b d e => exact absurd h (hNoQ a b d e)
      | _ => rfl

@[expose] def NonQueryStepBase {r : ℕ} (w : ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r)
    (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r) : Prop :=
  proj8Data c'.data = c₀'.data ∧ (RAMDataFits w c.data → RAMDataFits w c'.data) ∧
  c'.queries = c.queries ∧ c₀'.queries = c₀.queries ∧
  c'.time = c.time + (c₀'.time - c₀.time) ∧ c₀.time < c₀'.time ∧
  c'.touched ⊆ c₀'.touched ∧ (c.touched = c₀.touched → c'.touched = c₀'.touched) ∧
  c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7

@[expose] def NonQueryStepRes {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w off T₀ T : ℕ) (p₀ : RAMProgram r) (p : RAMProgram (r + 8))
    (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) : Prop :=
  (∃ c' c₀',
    ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') ∧
    ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') ∧
    c'.pc = c₀'.pc + off ∧ NonQueryStepBase w c c₀ c' c₀') ∨
  (∃ out c' c₀',
    ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.halt out c') ∧
    ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.halt out c₀') ∧
    c'.pc = c₀'.pc + off ∧ NonQueryStepBase w c c₀ c' c₀') ∨
  (∃ (m : ℕ) (f : Fin (m + 1) → RAMCfg (r + 8)) (f₀ : Fin (m + 1) → RAMCfg r),
    ramStepWithin (spec := W) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>= fun v => pure (.next (f v))) ∧
    ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
      ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>= fun v => pure (.next (f₀ v))) ∧
    ∀ v, (f v).pc = (f₀ v).pc + off ∧ NonQueryStepBase w c c₀ (f v) (f₀ v))

/-- Unified 3-way classification of any non-`.query` step of `p₀` lifted through `shiftLiftInstr8 off`
inside an enclosing program `p` (`wrapSessFsGuardProg` at `off = 13`, or any `shiftLift8 off p₀` slice). -/
theorem nonQueryStep_shiftLift8_classify {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)} {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hpc : c.pc = c₀.pc + off) (hdata : proj8Data c.data = c₀.data)
    (hTchSub : c.touched ⊆ c₀.touched)
    (hLt : c₀.pc < p₀.length) (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e))
    (hMatch : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off))
    (hNoFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀))
    (hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T) :
    NonQueryStepRes W w off T₀ T p₀ p c c₀ := by
  unfold NonQueryStepRes
  have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
  have hpc1 : p[c.pc]? = some (shiftLiftInstr8 off p₀[c₀.pc]) := by
    rw [hMatch, hpc0]; rfl
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs ≤ T₀ := by
    by_contra hOver; exact hNoFault0 (by simp [ramStepWithin, hpc0, hOver, supportAnsAt])
  have hPre1 := hTimeStep _ hpc0
  have hS6Ne : ∀ d : Fin r, s6 ≠ emb8 d := fun d => (emb8_ne_hi d 6 (by decide)).symm
  have hS7Ne : ∀ d : Fin r, s7 ≠ emb8 d := fun d => (emb8_ne_hi d 7 (by decide)).symm
  have hSetRel : ∀ (d : Fin r) (v : ℕ) (t₁ t₀ : Finset ℕ), (RAMDataFits w c.data → Fits w v) → t₁ ⊆ t₀ →
      (c.touched = c₀.touched → t₁ = t₀) →
      (⟨c.pc + 1, c.data.set (emb8 d) v, c.time + 1, c.queries, t₁⟩ : RAMCfg (r + 8)).pc =
        (⟨c₀.pc + 1, c₀.data.set d v, c₀.time + 1, c₀.queries, t₀⟩ : RAMCfg r).pc + off ∧
      NonQueryStepBase w c c₀ ⟨c.pc + 1, c.data.set (emb8 d) v, c.time + 1, c.queries, t₁⟩
        ⟨c₀.pc + 1, c₀.data.set d v, c₀.time + 1, c₀.queries, t₀⟩ := fun d v t₁ t₀ hf ht hte =>
    ⟨by dsimp only; omega, by rw [proj8Data_set_emb8, hdata], fun hDF => ramDataFits_set hDF _ (hf hDF), rfl, rfl,
      by dsimp only; omega, by dsimp only; omega, ht, hte,
      by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
      by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩
  cases hIns : p₀[c₀.pc] with
  | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
  | «macro» _ _ _ _ _ =>
      exfalso; apply hNoFault0; rw [hIns] at hpc0
      unfold ramStepWithin ramStep RAMMacros.none; simp only [hpc0, supportAnsAt]; split_ifs <;> simp
  | const d v =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      have hf : Fits w v := by by_contra hnf; exact hNoFault0 (by simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt])
      exact Or.inl ⟨_, _, by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hf, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf, ht0], hSetRel d v c.touched c₀.touched (fun _ => hf) hTchSub id⟩
  | copy d s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      exact Or.inl ⟨_, _, by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, ht0],
        hSetRel d (c₀.data.regs s) c.touched c₀.touched (fun hDF => hRegEq s ▸ hDF.1 _) hTchSub id⟩
  | bin op d a b =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      have hf : Fits w (op.eval (c₀.data.regs a) (c₀.data.regs b)) := by
        by_contra hnf; exact hNoFault0 (by simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt])
      exact Or.inl ⟨_, _, by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, hf, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf, ht0], hSetRel d _ c.touched c₀.touched (fun _ => hf) hTchSub id⟩
  | load d a =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      exact Or.inl ⟨_, _, by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, hMemEq, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, ht0],
        hSetRel d (c₀.data.mem (c₀.data.regs a)) (insert (c₀.data.regs a) c.touched) (insert (c₀.data.regs a) c₀.touched)
          (fun hDF => hMemEq ▸ hDF.2 _) (Finset.insert_subset_insert _ hTchSub) (fun hEq => by rw [hEq])⟩
  | store a s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      exact Or.inl ⟨⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs (emb8 a)) (c.data.regs (emb8 s))⟩,
          c.time + 1, c.queries, insert (c.data.regs (emb8 a)) c.touched⟩,
        ⟨c₀.pc + 1, ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
          c₀.time + 1, c₀.queries, insert (c₀.data.regs a) c₀.touched⟩,
        by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, ht0],
        ⟨by dsimp only; omega, by dsimp only [proj8Data]; rw [← hdata]; rfl,
          fun hDF => ⟨hDF.1, fun x => by by_cases hx : x = c.data.regs (emb8 a) <;> simp [hx, hDF.1, hDF.2]⟩,
          rfl, rfl, by dsimp only; omega, by dsimp only; omega,
          by rw [hRegEq]; exact Finset.insert_subset_insert _ hTchSub, fun hEq => by rw [hRegEq, hEq], rfl, rfl⟩⟩
  | jump t =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      exact Or.inl ⟨⟨t + off, c.data, c.time + 1, c.queries, c.touched⟩, ⟨t, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩,
        by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, ht1],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, ht0],
        ⟨rfl, hdata, id, rfl, rfl, by dsimp only; omega, by dsimp only; omega, hTchSub, id, rfl, rfl⟩⟩
  | branch cnd t =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      let holds : Bool := match cnd with
        | .eq i j => decide (c₀.data.regs i = c₀.data.regs j) | .lt i j => decide (c₀.data.regs i < c₀.data.regs j)
      exact Or.inl ⟨⟨if holds then t + off else c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩,
        ⟨if holds then t else c₀.pc + 1, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩,
        by cases cnd <;> simp [ramStepWithin, hpc1, shiftLiftInstr8, RamGadgets.liftCond8, ramInstrPreCost, ramStep, holds, hRegEq, ht1],
        by cases cnd <;> simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, holds, ht0],
        ⟨by dsimp only; split_ifs <;> omega, hdata, id, rfl, rfl, by dsimp only; omega, by dsimp only; omega, hTchSub, id, rfl, rfl⟩⟩
  | halt ptr len =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have hf : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hnf; exact hNoFault0 (by simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt])
      let nw := wordsFor w (c₀.data.regs len)
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      have hPre1' : c.time + 1 + nw ≤ T := by simpa [ramInstrPreCost, nw, Nat.add_assoc] using hPre1
      have hPre0' : c₀.time + 1 + nw ≤ T₀ := by simpa [ramInstrPreCost, nw, Nat.add_assoc] using hPre0
      exact Or.inr (Or.inl ⟨out,
        ⟨c.pc, c.data, c.time + 1 + nw, c.queries, c.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw)⟩,
        ⟨c₀.pc, c₀.data, c₀.time + 1 + nw, c₀.queries, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw)⟩,
        by simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, hMemEq, hf, nw, out, show c.time + (1 + nw) ≤ T by omega, hPre1'],
        by simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf, nw, out, show c₀.time + (1 + nw) ≤ T₀ by omega, hPre0'],
        hpc, hdata, id, rfl, rfl, by dsimp only; omega, by dsimp only; omega, Finset.union_subset_union_left hTchSub,
        fun hEq => by rw [hEq], rfl, rfl⟩)
  | rand d s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have ht1 : c.time + 1 ≤ T := by simpa [ramInstrPreCost] using hPre1
      have ht0 : c₀.time + 1 ≤ T₀ := by simpa [ramInstrPreCost] using hPre0
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := fun v => by
        by_contra hnf; apply hNoFault0; unfold ramStepWithin ramStep
        simp only [hpc0, hPre0, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hnf]⟩
      refine Or.inr (Or.inr ⟨c₀.data.regs s,
        fun v => ⟨c.pc + 1, c.data.set (emb8 d) v.val, c.time + 1, c.queries, c.touched⟩,
        fun v => ⟨c₀.pc + 1, c₀.data.set d v.val, c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_,
        fun v => hSetRel d v.val c.touched c₀.touched (fun _ => hFitV v) hTchSub id⟩)
      · unfold ramStepWithin ramStep; simp only [hpc1, shiftLiftInstr8, ramInstrPreCost, ht1, ↓reduceIte, bind_assoc]
        have hsEq := hRegEq s; revert hsEq; generalize c.data.regs (emb8 s) = m; rintro rfl
        exact bind_congr fun v => by simp [hFitV v, ht1]
      · unfold ramStepWithin ramStep; simp only [hpc0, ramInstrPreCost, ht0, ↓reduceIte, bind_assoc]
        exact bind_congr fun v => by simp [hFitV v, ht0]

private theorem nonQueryStep_classify {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₀ T : ℕ} {p₀ postRev : RAMProgram r} {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hpc : c.pc = c₀.pc + 13) (hdata : proj8Data c.data = c₀.data)
    (hTchSub : c.touched ⊆ c₀.touched)
    (hLt : c₀.pc < p₀.length) (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e))
    (hNoFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀))
    (hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T) :
    NonQueryStepRes W w 13 T₀ T p₀ (wrapSessFsGuardProg w p₀ postRev) c c₀ :=
  nonQueryStep_shiftLift8_classify hpc hdata hTchSub hLt hNoQ (ramStepWithin_nonQuery_match hpc hLt hNoQ) hNoFault0 hTimeStep

end Classifiers

/-! ## §6. Honest-Distribution Support & Exact `s7`-Tracked Transport (`MPrimSessHonestBoth ℓ`) -/

section HonestTransport

/-- Query predicate selecting any `SessGA ℓ` query in `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
@[expose] def isSessDomain {Pt : Type} {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance instDecidablePredIsSessDomain {Pt : Type} {ℓ : ℕ} :
    DecidablePred (isSessDomain (Pt := Pt) (ℓ := ℓ)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

/-- Query predicate selecting any non-`corr` `SessGA ℓ` query in `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
@[expose] def isNonCorrSessDomain {Pt : Type} {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

instance instDecidablePredIsNonCorrSessDomain {Pt : Type} {ℓ : ℕ} :
    DecidablePred (isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr (.inl _)) => isTrue trivial
  | .inr (.inr (.inr _)) => isFalse id

/-- Step handler tracking whether any `SessGA.corr` query returned `some _`. -/
@[expose] def trackCorrFlagStep {Pt : Type} {ℓ : ℕ}
    (P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop) :
    QueryImpl (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
      (StateT Bool (OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)))
  | .inl u => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inl u) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (unifSpec.Range u))
  | .inr (.inl mp) => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr (.inl mp)) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
  | .inr (.inr (.inl sq)) => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr (.inr (.inl sq))) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
  | .inr (.inr (.inr party)) => do
      let a ← StateT.lift
        (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
          (.inr (.inr (.inr party))) :
          OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
      if a.val.isSome then set true
      return a

/-- Run `oa` while tracking the persistent Forward-Secrecy corruption flag `corr : Bool`. -/
@[expose] def trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (initCorr : Bool)
    (oa : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α) :
    OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (α × Bool) :=
  (simulateQ (trackCorrFlagStep P) oa).run initCorr

theorem trackCorrFlag_pure {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (initCorr : Bool) (a : α) :
    trackCorrFlag (P := P) initCorr (pure a) = pure (a, initCorr) := by
  simp [trackCorrFlag]

theorem trackCorrFlag_bind {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α β : Type} (initCorr : Bool)
    (mx : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α)
    (f : α → OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) β) :
    trackCorrFlag (P := P) initCorr (mx >>= f) =
      trackCorrFlag (P := P) initCorr mx >>= fun p => trackCorrFlag (P := P) p.2 (f p.1) := by
  simp [trackCorrFlag, StateT.run_bind]

private theorem bind_congr_on_support {ι : Type} {W : OracleSpec.{0, 0} ι} {α β : Type}
    (mx : OracleComp W α) (f g : α → OracleComp W β)
    (h : ∀ x ∈ support mx, f x = g x) : (mx >>= f) = (mx >>= g) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [h a (by simp)]
  | query_bind q k ih =>
      simp only [bind_assoc]; congr 1; funext u
      exact ih u fun x hx => h x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)

private theorem support_restrictAnsPred_sub_supportAnsAt {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    support (simulateQ (restrictAnsPred (spec := W) P) oa) ⊆ supportAnsAt (spec := W) ansW oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportAnsAt] using hx
  | query_bind q k ih =>
      intro x hx
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨r, hr, hrx⟩ := hx
      unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
      rcases q with u | wq
      · exact ⟨r, by simp [restrictAnsAt], ih r hrx⟩
      · simp only [restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, support_map, Set.mem_image] at hr
        obtain ⟨⟨a, haP⟩, _, rfl⟩ := hr
        exact ⟨a, mem_support_restrictAnsAt_query_iff.2 (hP wq a haP), ih a hrx⟩

private theorem ramRunWithin_restrictAnsPred_eq_of_haltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel₁ fuel₂ qP qG wP : ℕ} {c : RAMCfg r},
      fuel₁ ≤ fuel₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel₁ qP qG wP c →
      simulateQ (restrictAnsPred (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel₁ c) =
      simulateQ (restrictAnsPred (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel₂ c)
  | 0, _, _, _, _, _, _, hH => False.elim hH
  | _ + 1, 0, _, _, _, _, hLe, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, qP, qG, wP, c, hLe, ⟨_, _, _, _, _, hNext⟩ => by
      simp only [ramRunWithin, simulateQ_bind]
      refine bind_congr_on_support _ _ _ fun st hst => ?_
      have hN := hNext st (support_restrictAnsPred_sub_supportAnsAt hP _ hst)
      cases st with
      | fault => exact False.elim hN
      | halt _ _ => rfl
      | next c' =>
          dsimp only at hN
          cases hpc : p[c.pc]? with
          | none => rw [hpc] at hN; exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN
          | some ins =>
              rw [hpc] at hN
              cases ins with
              | query _ _ _ _ => exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN
              | _ => exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN

private theorem simulateQ_restrictAnsPred_ramRunWithin_query {Pt : Type} [BitCodec Pt]
    {ℓ r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : (MPrimGA ℓ Pt + SessGA ℓ).Domain}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    (hpc : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []))
    (hAnsOK : ∀ a, P q0 a →
      let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T)
    (fuel : ℕ) :
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P)
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T (fuel + 1) c) =
    (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr q0) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
          { a : (MPrimGA ℓ Pt + SessGA ℓ).Range q0 // P q0 a }) >>= fun a =>
      let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      let nw := wordsFor w (c.data.regs len)
      let c' : RAMCfg r :=
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
          time := c.time + 1 + nw + ws.length
          queries := c.queries + 1
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
            Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P)
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c') := by
  simp only [ramRunWithin, ramStepWithin_query_eq hpc hPre hFA hDec, bind_assoc, simulateQ_bind]
  simp only [restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun a => ?_
  obtain ⟨hF1, hF2, hT⟩ := hAnsOK a.val a.property
  simp +zetaHave only [Function.comp_apply, id_eq, pure_bind, hF1, hF2, and_self, hT, ↓reduceIte,
    simulateQ_pure]

private theorem isQueryBoundP_nonCorr_of_sess0 {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α)
    (h : m.IsQueryBoundP isSessDomain 0) : m.IsQueryBoundP isNonCorrSessDomain 0 := by
  induction m using OracleComp.inductionOn with
  | pure a => exact OracleComp.isQueryBoundP_pure _ a 0
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      have hNotS : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) q := fun hs => absurd (h.1.resolve_left (fun hn => hn hs)) (by decide)
      have hNotNC : ¬ isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) q := fun hnc => hNotS (by rcases q with _ | (_ | (_ | _)) <;> trivial)
      refine ⟨Or.inl hNotNC, fun v => ?_⟩
      have hV := h.2 v; simp only [hNotS, ↓reduceIte] at hV
      simp only [hNotNC, ↓reduceIte]; exact ih v hV

end HonestTransport

/-! ## §7. Hardware `SmFsGuardedShort` Invariant & `guardPostCorrSm` Equivalence -/

section SmFsGuardedShortSection

/-- Hardware Forward-Secrecy invariant on **all** short oracle answers `≤ ansP` / `≤ nAns`. -/
@[expose] def SmFsGuardedShort {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (ansP : Prim.Domain → ℕ) (nAns : ℕ) (post : α → Bool → Prop) :
    Bool → OracleComp (unifSpec + (Prim + SessGA ℓ)) α → Prop
  | corr, .pure a => post a corr
  | corr, .queryBind q k =>
    match q with
    | .inl _ => ∀ u, SmFsGuardedShort ansP nAns post corr (k u)
    | .inr (.inl mp) => ∀ a, ShortAnsAt Prim ansP mp a → SmFsGuardedShort ansP nAns post corr (k a)
    | .inr (.inr (.inr P)) =>
        ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a →
          SmFsGuardedShort ansP nAns post (corr || a.isSome) (k a)
    | .inr (.inr (.inl sq)) =>
        corr = false ∧
          ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sq) a →
            SmFsGuardedShort ansP nAns post false (k a)

theorem smFsGuardedShort_pure {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post : α → Bool → Prop} {corr : Bool} {a : α}
    (h : post a corr) :
    SmFsGuardedShort (Prim := Prim) (ℓ := ℓ) ansP nAns post corr (pure a) := h

private theorem smFsGuardedShort_query_bind_iff {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post : α → Bool → Prop} {corr : Bool}
    (q : (Prim + SessGA ℓ).Domain)
    (k : (Prim + SessGA ℓ).Range q → OracleComp (unifSpec + (Prim + SessGA ℓ)) α) :
    SmFsGuardedShort (Prim := Prim) (ℓ := ℓ) ansP nAns post corr
      ((liftM (OracleSpec.query (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q)) :
          OracleComp (unifSpec + (Prim + SessGA ℓ)) ((Prim + SessGA ℓ).Range q)) >>= k) ↔
      match q, k with
      | .inl mp, k => ∀ a, ShortAnsAt Prim ansP mp a → SmFsGuardedShort ansP nAns post corr (k a)
      | .inr (.inl sq), k =>
          corr = false ∧
            ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sq) a →
              SmFsGuardedShort ansP nAns post false (k a)
      | .inr (.inr P), k =>
          ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a →
            SmFsGuardedShort ansP nAns post (corr || a.isSome) (k a) := by
  have hEq : ((liftM (OracleSpec.query (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q)) :
        OracleComp (unifSpec + (Prim + SessGA ℓ)) ((Prim + SessGA ℓ).Range q)) >>= k) =
      OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q) k :=
    congrArg (OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q))
      (funext fun u => pure_bind u k)
  rw [hEq]; rcases q with mp | (sq | P) <;> rfl

theorem smFsGuardedShort_mono {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post₁ post₂ : α → Bool → Prop}
    (hImp : ∀ a c, post₁ a c → post₂ a c) :
    ∀ {corr : Bool} {oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α},
      SmFsGuardedShort ansP nAns post₁ corr oa → SmFsGuardedShort ansP nAns post₂ corr oa := by
  intro corr oa
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => exact fun h => hImp a corr h
  | query_bind q k ih =>
      rcases q with u | (mp | (sq | P))
      · exact fun h v => ih v (h v)
      · exact fun h a ha => ih a (h a ha)
      · exact fun ⟨hF, hK⟩ => ⟨hF, fun a ha => ih a (hK a ha)⟩
      · exact fun h a ha => ih a (h a ha)

theorem smFsGuardedShort_bind {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α β : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ}
    {post₁ : α → Bool → Prop} {post₂ : β → Bool → Prop} {corr : Bool}
    {mx : OracleComp (unifSpec + (Prim + SessGA ℓ)) α}
    {f : α → OracleComp (unifSpec + (Prim + SessGA ℓ)) β}
    (hmx : SmFsGuardedShort ansP nAns post₁ corr mx)
    (hf : ∀ a corr', post₁ a corr' → SmFsGuardedShort ansP nAns post₂ corr' (f a)) :
    SmFsGuardedShort ansP nAns post₂ corr (mx >>= f) := by
  induction mx using OracleComp.inductionOn generalizing corr with
  | pure a => exact hf a corr hmx
  | query_bind q k ih =>
      rcases q with u | (mp | (sq | P))
      · exact fun v => ih v (hmx v)
      · exact fun a ha => ih a (hmx a ha)
      · exact ⟨hmx.1, fun a ha => ih a (hmx.2 a ha)⟩
      · exact fun a ha => ih a (hmx a ha)

private theorem smFsGuardedShort_ramRunWithin_mono_fuel {Pt : Type} [BitCodec Pt]
    {ℓ r w nAns T Q S : ℕ} {p : RAMProgram r} {memOK : Finset ℕ → Prop}
    {postH : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {post : Option (List Bool × RAMCfg r) → Bool → Prop} :
    ∀ {fuel₁ fuel₂ qP qG wP : ℕ} {c : RAMCfg r} {corr : Bool},
      fuel₁ ≤ fuel₂ →
      ramRunHaltsFlat (FsW Pt ℓ) w p T Q S (FsAnsW Pt ℓ nAns) memOK postH fuel₁ qP qG wP c →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns post corr
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p T fuel₁ c) →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns post corr
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p T fuel₂ c)
  | 0, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, _, _, _, hLe, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, qP, qG, wP, c, corr, hLe, ⟨_, _, _, _, _, hNext⟩, hG => by
      let W := FsW Pt ℓ; let ansW := FsAnsW Pt ℓ nAns
      have hStepLift : ∀ {α : Type} (mx : OracleComp (unifSpec + W) α)
          (f₁ f₂ : α → OracleComp (unifSpec + W) (Option (List Bool × RAMCfg r))) (b : Bool),
          SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b (mx >>= f₁) →
          (∀ x ∈ supportAnsAt (spec := W) ansW mx, ∀ b',
            SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b' (f₁ x) →
            SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b' (f₂ x)) →
          SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b (mx >>= f₂) := by
        intro α mx f₁ f₂
        induction mx using OracleComp.inductionOn with
        | pure x => intro b h1 hImp; exact hImp x (by simp [supportAnsAt]) b h1
        | query_bind q k ih =>
            intro b h1 hImp
            have hQMem : ∀ {q0 : W.Domain} {k' : (unifSpec + W).Range (.inr q0) → OracleComp (unifSpec + W) α}
                {a : W.Range q0} {x}, ShortAnsAt W ansW q0 a →
                x ∈ supportAnsAt (spec := W) ansW (k' a) →
                x ∈ supportAnsAt (spec := W) ansW ((OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>= k') :=
              fun {q0 k' a x} haS hx => by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                exact ⟨a, mem_support_restrictAnsAt_query_iff.2 haS, hx⟩
            rcases q with u | (mp | (sq | P))
            · exact fun v => ih v b (h1 v) fun x hx => hImp x (by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], hx⟩)
            · exact fun a ha => ih a b (h1 a ha) fun x hx => hImp x (hQMem ((shortAnsAt_sum_inl_iff _ _ _ _ mp a).2 ha) hx)
            · exact ⟨h1.1, fun a ha => ih a false (h1.2 a ha) fun x hx => hImp x (hQMem ((shortAnsAt_sum_inr_iff _ _ _ _ (Sum.inl sq) a).2 ha) hx)⟩
            · exact fun a ha => ih a (b || a.isSome) (h1 a ha) fun x hx => hImp x (hQMem ((shortAnsAt_sum_inr_iff _ _ _ _ (Sum.inr P) a).2 ha) hx)
      refine hStepLift (ramStepWithin (spec := W) w RAMMacros.none T p c) _ _ corr hG fun st hst b' hSt => ?_
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt _ _ => exact hSt
      | next c' =>
          dsimp only at hN
          cases hpc : p[c.pc]? with
          | none => rw [hpc] at hN; exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega) hN hSt
          | some ins => rw [hpc] at hN; cases ins <;> exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega) hN hSt

private theorem flatAbortLongQueries_liftM_probComp {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α β : Type} (n : ℕ) (dflt : β) (m : ProbComp α) (k : α → OracleComp (unifSpec + G) β) :
    flatAbortLongQueries n dflt ((liftM m : OracleComp (unifSpec + G) α) >>= k) =
      (liftM m : OracleComp (unifSpec + G) α) >>= fun a => flatAbortLongQueries n dflt (k a) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u f ih =>
      change flatAbortLongQueries n dflt
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + G) α) >>= k) =
        (OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + G) α) >>= fun a => flatAbortLongQueries n dflt (k a)
      simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem simulateQ_query_fg {ι : Type} {W : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (so : QueryImpl W m) (t : W.Domain) :
    simulateQ so (query (spec := W) t) = so t := by simp [OracleSpec.query]

private theorem guardPostCorrSm_liftM_probComp {St Msg Coins C α β : Type}
    (corr : Bool) (m : ProbComp α)
    (k : α → OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) β) :
    (simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C))
      ((liftM m : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= k)).run' corr =
    (liftM m : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= fun a =>
      (simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C)) (k a)).run' corr := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u f ih =>
      change (simulateQ guardPostCorrSmStep
        ((OracleSpec.query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inl u) :
          OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= k)).run' corr =
        (OracleSpec.query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inl u) :
          OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= fun a =>
            (simulateQ guardPostCorrSmStep (k a)).run' corr
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query, guardPostCorrSmStep,
        OracleQuery.input_query, OracleQuery.cont_query, StateT.run_lift,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      exact bind_congr fun v => by simpa [StateT.run'_eq, map_eq_bind_pure_comp] using ih v

private theorem simulateQ_restrictAnsAt_liftM_probComp_congr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α β : Type} (m : ProbComp α)
    (f g : α → OracleComp (unifSpec + W) β)
    (h : ∀ a ∈ support m,
      simulateQ (restrictAnsAt (spec := W) ansW) (f a) =
      simulateQ (restrictAnsAt (spec := W) ansW) (g a)) :
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= f) =
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= g) := by
  induction m using OracleComp.inductionOn with
  | pure a => exact h a (by simp)
  | query_bind u k ih =>
      change simulateQ (restrictAnsAt (spec := W) ansW)
        ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (Fin (u + 1))) >>=
          fun v => (liftM (k v) : OracleComp (unifSpec + W) α) >>= f) =
        simulateQ (restrictAnsAt (spec := W) ansW)
        ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (Fin (u + 1))) >>=
          fun v => (liftM (k v) : OracleComp (unifSpec + W) α) >>= g)
      simp only [simulateQ_bind, restrictAnsAt, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine bind_congr fun v => ?_
      rw [← simulateQ_bind, ← simulateQ_bind]
      exact ih v fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩)

/-- **Bridge from Hardware `SmFsGuardedShort` to `guardPostCorrSm` Equivalence (`eqOnAnsAt`).** -/
theorem eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nIO nAns : ℕ} {α : Type} {dflt : α}
    (prim : QueryImpl Prim ProbComp)
    (hPrim : ∀ q a, a ∈ support (prim q) → ShortAnsAt Prim ansP q a)
    (oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α)
    (hG : SmFsGuardedShort ansP nAns (fun _ _ => True) false oa) :
    eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
      (guardPostCorrSm (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) oa)))
      (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) oa)) := by
  have go : ∀ (corr : Bool) (c : OracleComp (unifSpec + (Prim + SessGA ℓ)) α),
      SmFsGuardedShort ansP nAns (fun _ _ => True) corr c →
      simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns))
        ((simulateQ guardPostCorrSmStep
          (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) c))).run' corr) =
      simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns))
        (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) c)) := by
    intro corr c
    induction c using OracleComp.inductionOn generalizing corr with
    | pure a => intro _; simp [flatAbortLongQueries, StateT.run'_eq]
    | query_bind q k ih =>
        intro hC
        rcases q with u | (mp | (sq | P))
        · simp only [simulateQ_bind, simPrimAdv, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, flatAbortLongQueries, OracleComp.construct_query_bind,
            StateT.run'_eq, StateT.run_bind, guardPostCorrSmStep, StateT.run_lift,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
            simulateQ_query_fg, restrictAnsAt]
          exact bind_congr fun v => by
            simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using ih v corr (hC v)
        · rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map]
          rw [flatAbortLongQueries_liftM_probComp, guardPostCorrSm_liftM_probComp]
          exact simulateQ_restrictAnsAt_liftM_probComp_congr (prim mp) _ _
            fun a ha => ih a corr (hC a (hPrim mp a ha))
        · rw [smFsGuardedShort_query_bind_iff] at hC
          obtain ⟨rfl, hK⟩ := hC
          rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            flatAbortLongQueries, OracleComp.construct_query_bind]
          split_ifs
          · simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query,
              guardPostCorrSmStep, OracleQuery.input_query, OracleQuery.cont_query,
              StateT.run_get, StateT.run_lift, Bool.false_eq_true, ↓reduceIte,
              map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
              simulateQ_query_fg, restrictAnsAt]
            exact bind_congr fun a => by
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val false (hK a.val a.property)
          · simp [StateT.run'_eq]
        · rw [smFsGuardedShort_query_bind_iff] at hC
          rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            flatAbortLongQueries, OracleComp.construct_query_bind]
          split_ifs
          · simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query,
              guardPostCorrSmStep, OracleQuery.input_query, OracleQuery.cont_query,
              StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
              pure_bind, simulateQ_query_fg, restrictAnsAt]
            refine bind_congr fun a => ?_
            have hC' := hC a.val a.property
            cases hS : a.val.isSome
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val corr (by simpa [hS] using hC')
            · simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val true (by simpa [hS] using hC')
          · simp [StateT.run'_eq]
  exact go false oa hG

end SmFsGuardedShortSection

/-! ## §8. `evalRAMPhase` Wrappers & `trackCorrFlag` / `IsQueryBoundP` Transport Helpers -/

section EvalRAMPhaseWrappers

theorem trackCorrFlag_map {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α β : Type} (f : α → β) (b : Bool)
    (m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α) :
    trackCorrFlag (P := P) b (f <$> m) = Prod.map f id <$> trackCorrFlag (P := P) b m := by
  rw [map_eq_bind_pure_comp, trackCorrFlag_bind, map_eq_bind_pure_comp]
  exact bind_congr fun p => by simp [trackCorrFlag_pure]; rfl

theorem fst_mem_support_of_mem_support_trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} :
    ∀ {b : Bool} {m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α} {p : α × Bool},
      p ∈ support (trackCorrFlag (P := P) b m) → p.1 ∈ support m := by
  intro b m
  induction m using OracleComp.inductionOn generalizing b with
  | pure a =>
      intro p hp; rw [trackCorrFlag_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; simp
  | query_bind q k ih =>
      intro p hp; rw [trackCorrFlag_bind, mem_support_bind_iff] at hp
      obtain ⟨⟨a, b'⟩, _, hp'⟩ := hp; rw [mem_support_bind_iff]; exact ⟨a, by simp, ih a hp'⟩

theorem isQueryBoundP_map_iff {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] {q : ℕ} (f : α → β) (m : OracleComp spec α) :
    (f <$> m).IsQueryBoundP P q ↔ m.IsQueryBoundP P q := by
  induction m using OracleComp.inductionOn generalizing q with
  | pure a =>
      rw [map_pure]
      exact ⟨fun _ => OracleComp.isQueryBoundP_pure P a q, fun _ => OracleComp.isQueryBoundP_pure P (f a) q⟩
  | query_bind t k ih =>
      rw [map_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => (ih a).mp (h2 a)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => (ih a).mpr (h2 a)⟩⟩

private theorem ramLoad_proj8_pair {r w : ℕ} {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ : RAMCfg r} (hL₀ : ramLoad w (proj8 snap) bs = some c₀) :
    ∃ c : RAMCfg (r + 8),
      ramLoad w snap bs = some c ∧ c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧
      c.touched = c₀.touched ∧ proj8Data c.data = c₀.data ∧ c.data.regs = snap.data.regs := by
  unfold ramLoad at hL₀ ⊢; dsimp only at hL₀ ⊢
  split_ifs at hL₀ with hF; cases hL₀
  exact ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩,
    by simp [hF], rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem none_not_mem_support_of_ramRunHaltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop} (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      none ∉ support (simulateQ (restrictAnsPred (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel c))
  | 0, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, ⟨_, _, _, _, _, hNext⟩ => by
      intro hNone
      rw [ramRunWithin.eq_def] at hNone; simp only [simulateQ_bind, mem_support_bind_iff] at hNone
      obtain ⟨st, hst, hRest⟩ := hNone
      have hN := hNext st (support_restrictAnsPred_sub_supportAnsAt hP _ hst)
      cases st with
      | fault => exact hN
      | halt _ _ => simp [simulateQ_pure] at hRest
      | next c' => exact none_not_mem_support_of_ramRunHaltsFlat hP hN hRest

end EvalRAMPhaseWrappers

/-! ## §5. Parameterized FS-Guard Induction Core (`FsGuardCore`) -/

private def nextCorrOf {Pt : Type} {ℓ : ℕ} (corr : Bool) :
    (q : (FsW Pt ℓ).Domain) → (FsW Pt ℓ).Range q → Bool
  | .inr (.inr _), ans => corr || ans.isSome
  | _, _ => corr

private abbrev FsGuardPost {r : ℕ} (w nIO : ℕ)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop) :
    List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop :=
  fun out snap' tU qP' qG' wP' =>
    qG' ≤ 1 ∧
    ((out = [] ∧ ∃ out_e snap₀_e tU₀ qP_e qG_e wP_e,
        qP' ≤ qP_e ∧ wP' ≤ wP_e ∧ tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
        post out_e snap₀_e tU₀ qP_e qG_e wP_e) ∨
     (∃ snap₀' tU₀ qG₀,
        proj8Data snap'.data = snap₀'.data ∧ snap'.touched ⊆ snap₀'.touched ∧
        tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧ post out snap₀' tU₀ qP' qG₀ wP' ∧
        RAMDataFits w snap'.data ∧ snap'.data.regs s7 ≤ 1))

private structure FsCfgInv {r : ℕ} (w nIO qP : ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) : Prop where
  hpc : c.pc = c₀.pc + 13
  hdata : proj8Data c.data = c₀.data
  hDF : RAMDataFits w c.data
  hqLe : c.queries ≤ c₀.queries
  hTchSub : c.touched ⊆ c₀.touched
  hs6Le : c.data.regs s6 ≤ 1
  hs7Le : c.data.regs s7 ≤ 1
  hqPT : qP ≤ c₀.time
  hPot : c.time ≤ c₀.time + 13 + 9 * qP + (if c.data.regs s6 = 0 then 0 else nIO + 60)

private def FsStep0Ans {Pt : Type} [BitCodec Pt] {ℓ r : ℕ} (w nIO nAns T₀ Q S : ℕ)
    (p₀ : RAMProgram r) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (fuel qP qG₀ wP : ℕ) (c₀ : RAMCfg r) (ptr len outR outLen : Fin r)
    (q0 : (FsW Pt ℓ).Domain) : Prop :=
  ∀ (a : (FsW Pt ℓ).Range q0), ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q0 a →
    let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', (FsW Pt ℓ).Range q')
    let ws := packBits w bits
    let nw := wordsFor w (c₀.data.regs len)
    let c₀' := fsQNextCfg w c₀ (c₀.data.regs ptr) nw (c₀.data.regs outR) outLen bits
    Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
    c₀'.touched.card ≤ S ∧ memOK c₀'.touched ∧
    ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel
      (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then qP + 1 else qP)
      (if !((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) then qG₀ + 1 else qG₀)
      (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then wP + (nw + ws.length) else wP) c₀' ∧
    ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀'

private def FsPostRet {Pt : Type} [BitCodec Pt] {ℓ r : ℕ} (w nIO nAns T₀ T Q S : ℕ)
    (p₀ postRev : RAMProgram r) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (fuel qP qG₀ wP : ℕ) (c c₁ : RAMCfg (r + 8)) (c₀ : RAMCfg r)
    (ptr len outR outLen : Fin r) (q0 : (FsW Pt ℓ).Domain) (isMPrim isCorr : Bool) : Prop :=
  ∀ (a : (FsW Pt ℓ).Range q0), ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q0 a →
    let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', (FsW Pt ℓ).Range q')
    let ws := packBits w bits
    let nw := wordsFor w (c₀.data.regs len)
    let c₀' := fsQNextCfg w c₀ (c₀.data.regs ptr) nw (c₀.data.regs outR) outLen bits
    let c₁' := fsQNextCfg w c₁ (c₀.data.regs ptr) nw (c₀.data.regs outR) (emb8 outLen) bits
    Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧ c₁'.time ≤ T ∧
    ∃ (kRet : ℕ) (c₂ : RAMCfg (r + 8)),
      PureExec w T S memOK (wrapSessFsGuardProg w p₀ postRev) kRet c₁' c₂ ∧
      c₂.time = c₁'.time + kRet ∧ c₂.time ≤ c₁'.time + (if isCorr then 9 else 3) ∧ c₂.time ≤ T ∧
      c₂.queries = c₁'.queries ∧
      (c.touched = c₀.touched → c₂.touched = c₀'.touched) ∧
      c₂.data.regs s6 = (if isMPrim then c.data.regs s6 else 1) ∧
      (∀ corr : Bool, c.data.regs s7 = (if corr then 1 else 0) →
        c₂.data.regs s7 = if nextCorrOf corr q0 a then 1 else 0) ∧
      FsCfgInv w nIO (if isMPrim then qP + 1 else qP) c₂ c₀' ∧
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel
        (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
        (if isMPrim then wP + (nw + ws.length) else wP) c₀' ∧
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀'

section FsGuardCore

variable {Pt : Type} [BitCodec Pt]
  {ℓ r w nIO nAns T₀ T Q S : ℕ}
  (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
  (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
  (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
  (hT : 10 * T₀ + nIO + 100 ≤ T)
  {p₀ postRev : RAMProgram r}
  {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
  {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}

include hwLo hT hMemSub in
/-- Shared post-`.query` return certificate at `base + 13` for ANY short answer `a : W.Range q0`. -/
private theorem fsGuard_postQuery_return {fuel qP qG₀ wP : ℕ}
    {c c₁ : RAMCfg (r + 8)} {c₀ : RAMCfg r} {ptr len outR outLen : Fin r}
    (hQ0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    {q0 : (FsW Pt ℓ).Domain} (isMPrim isCorr : Bool)
    (hInv : FsCfgInv w nIO qP c c₀)
    (hpc1 : c₁.pc = (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc) + 13)
    (hq1 : c₁.queries = c.queries)
    (hData1 : proj8Data c₁.data = c₀.data) (hDF1 : RAMDataFits w c₁.data)
    (hTch1 : c₁.touched = insert (c₀.data.regs ptr) c.touched)
    (hs2_1 : c₁.data.regs s2 = if isCorr then 2 else 0)
    (hs5_1 : isCorr = true → c₁.data.regs s5 = c₀.data.regs outR)
    (hs6_1 : c₁.data.regs s6 = if isMPrim then c.data.regs s6 else 1)
    (hs7_1 : c₁.data.regs s7 = c.data.regs s7)
    (hNwPos : 1 ≤ wordsFor w (c₀.data.regs len))
    (hHeadBool : ((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) = isMPrim)
    (hCorrIff : isCorr = true ↔ ∃ P, q0 = .inr (.inr P))
    (hPotStep : ∀ (a : (FsW Pt ℓ).Range q0), ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q0 a →
      let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', (FsW Pt ℓ).Range q'))
      c₁.time + 1 + wordsFor w (c₀.data.regs len) + ws.length + (if isCorr then 9 else 3) ≤
        (c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length) + 13 +
          9 * (if isMPrim then qP + 1 else qP) +
          (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60))
    (hStep0Ans : FsStep0Ans w nIO nAns T₀ Q S p₀ memOK post fuel qP qG₀ wP c₀ ptr len outR outLen q0) :
    FsPostRet w nIO nAns T₀ T Q S p₀ postRev memOK post fuel qP qG₀ wP c c₁ c₀ ptr len outR outLen q0 isMPrim isCorr := by
  intro a ha
  have hw0 : 0 < w := by omega
  let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', (FsW Pt ℓ).Range q')
  let ws := packBits w bits
  let nw := wordsFor w (c₀.data.regs len)
  let c₀' := fsQNextCfg w c₀ (c₀.data.regs ptr) nw (c₀.data.regs outR) outLen bits
  let c₁' := fsQNextCfg w c₁ (c₀.data.regs ptr) nw (c₀.data.regs outR) (emb8 outLen) bits
  obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a ha
  have hPotA := hPotStep a ha
  have hc1'TimeRet : c₁'.time + (if isCorr then 9 else 3) ≤ T := by
    dsimp only [c₁', c₀', fsQNextCfg, ws, bits, nw] at ht0' hPotA ⊢
    have := hInv.hqPT; split_ifs at hPotA ⊢ <;> omega
  have hPtrInIco : c₀.data.regs ptr ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw) :=
    Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have hTch1'Sub : c₁'.touched ⊆ c₀'.touched := by
    dsimp only [c₁', c₀', fsQNextCfg]; rw [hTch1]
    exact Finset.union_subset_union_left (Finset.union_subset
      (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco) (hInv.hTchSub.trans Finset.subset_union_left))
      Finset.subset_union_right)
  have hTch1'Eq : c.touched = c₀.touched → c₁'.touched = c₀'.touched := fun hEq => by
    dsimp only [c₁', c₀', fsQNextCfg]; rw [hTch1, hEq]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hx => Or.inr (hx ▸ hPtrInIco)) Or.inl) Or.inr,
      fun h => h.elim (fun hx => Or.inl (Or.inr hx)) Or.inr⟩
  have hDF1' : RAMDataFits w c₁'.data :=
    ⟨fun x => by
        dsimp only [c₁', fsQNextCfg]; by_cases hx : x = emb8 outLen
        · subst hx; simp only [Function.update_self]; exact hFitBits
        · simp [hx, hDF1.1],
     (ramDataFits_writeWords hDF1.1 hDF1.2 (c₀.data.regs outR) (fun _ hy => packBits_mem_lt bits hy)).2⟩
  have hdata1' : proj8Data c₁'.data = c₀'.data := by
    dsimp only [proj8Data, c₁', c₀', fsQNextCfg]
    have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => congrFun (congrArg RAMData.regs hData1) j
    congr 1
    · funext j; by_cases hj : j = outLen
      · subst hj; simp
      · simp [hj, show emb8 j ≠ emb8 outLen from fun h => hj (emb8_injective h), hReg1 j]
    · exact congrArg (fun m => writeWords m (c₀.data.regs outR) (packBits w bits)) (congrArg RAMData.mem hData1)
  have hNeO : ∀ k (hk : k < 8), (⟨r + k, by omega⟩ : Fin (r + 8)) ≠ emb8 outLen := fun k hk => (emb8_ne_hi outLen k hk).symm
  have hs2_1' : c₁'.data.regs s2 = c₁.data.regs s2 := by simp only [c₁']; exact Function.update_of_ne (hNeO 2 (by decide)) _ _
  have hs6_1' : c₁'.data.regs s6 = c₁.data.regs s6 := by simp only [c₁']; exact Function.update_of_ne (hNeO 6 (by decide)) _ _
  have hs7_1' : c₁'.data.regs s7 = c₁.data.regs s7 := by simp only [c₁']; exact Function.update_of_ne (hNeO 7 (by decide)) _ _
  have hInsOut : isCorr = true → insert (c₁'.data.regs s5) c₁'.touched = c₁'.touched ∧
      c₁'.data.mem (c₁'.data.regs s5) = ws.getD 0 0 := fun hC => by
    obtain ⟨P, hq0P⟩ := hCorrIff.mp hC
    have hBitsPos : 1 ≤ bits.length := by
      subst hq0P; let aOpt : Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) := a
      change 1 ≤ (true :: true :: (match P with | .A => false | .B => true) :: BitCodec.encode aOpt).length; simp
    have hWsPos : 1 ≤ ws.length := by
      dsimp only [ws]; rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBitsPos]
      exact Nat.succ_le_succ (Nat.zero_le _)
    have hs5_1' : c₁'.data.regs s5 = c₀.data.regs outR :=
      (show c₁'.data.regs s5 = c₁.data.regs s5 by
        simp only [c₁']; exact Function.update_of_ne (hNeO 5 (by decide)) _ _).trans (hs5_1 hC)
    refine ⟨Finset.insert_eq_of_mem (hs5_1' ▸ Finset.mem_union_right _
      (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_add_of_pos_right hWsPos⟩)), ?_⟩
    rw [hs5_1']; dsimp only [c₁', fsQNextCfg]
    change writeWords c₁.data.mem (c₀.data.regs outR) ws (c₀.data.regs outR + 0) = ws.getD 0 0
    rw [writeWords_in c₁.data.mem (c₀.data.regs outR) ws 0 hWsPos]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWsPos]
  have hTchRetEq : (if isCorr then insert (c₁'.data.regs s5) c₁'.touched else c₁'.touched) = c₁'.touched := by
    cases isCorr with | false => rfl | true => exact (hInsOut rfl).1
  obtain ⟨kRet, c₂, hkRetLe, hExecR, hpc2, ht2Eq, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
    fsGuard_trampReturn (w := w) (T := T) (S := S) (postRev := postRev) hMemSub hwLo hQ0 (c := c₁') isCorr
      (by dsimp [c₁', fsQNextCfg]; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
      (by rw [hTchRetEq]; exact (Finset.card_le_card hTch1'Sub).trans hTch0'S)
      (by rw [hTchRetEq]; exact hMemSub _ _ hTch1'Sub hTch0'M) hc1'TimeRet
  have hs6_2Eq : c₂.data.regs s6 = if isMPrim then c.data.regs s6 else 1 := (hs6_2.trans hs6_1').trans hs6_1
  have hInv2 : FsCfgInv w nIO (if isMPrim then qP + 1 else qP) c₂ c₀' :=
    { hpc := by dsimp [c₀', fsQNextCfg]; omega
      hdata := hData2.trans hdata1'
      hDF := hDF2
      hqLe := by rw [hq2]; dsimp [c₁', c₀', fsQNextCfg]; have := hInv.hqLe; omega
      hTchSub := by rw [hTch2, hTchRetEq]; exact hTch1'Sub
      hs6Le := by rw [hs6_2Eq]; have := hInv.hs6Le; split_ifs <;> omega
      hs7Le := by rw [hs7_2, hs7_1', hs7_1]; have := hInv.hs7Le; split_ifs <;> omega
      hqPT := by dsimp [c₀', fsQNextCfg]; have := hInv.hqPT; split_ifs <;> omega
      hPot := by
        rw [hs6_2Eq]; dsimp only [c₁', c₀', fsQNextCfg, ws, bits, nw] at ht2Eq hPotA ⊢
        cases isCorr <;> simp at hkRetLe hPotA ⊢ <;> omega }
  have hkRet9 : kRet ≤ if isCorr then 9 else 3 := hkRetLe.trans (by cases isCorr <;> decide)
  refine ⟨hFitBits, hFitOut, ht0', Nat.le_of_add_right_le hc1'TimeRet, kRet, c₂, hExecR, ht2Eq,
    ht2Eq ▸ Nat.add_le_add_left hkRet9 _,
    ht2Eq ▸ (Nat.add_le_add_left hkRet9 _).trans hc1'TimeRet, hq2,
    fun hEq => by rw [hTch2, hTchRetEq]; exact hTch1'Eq hEq, hs6_2Eq, ?_, hInv2,
    by rw [← hHeadBool]; exact hNH0', hNC0'⟩
  intro corr hS7Eq
  rw [hs7_2, hs7_1', hs7_1, hS7Eq]
  cases hC : isCorr with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases q0 with _ | (_ | P)
      · rfl
      · rfl
      · exact absurd (hCorrIff.mpr ⟨P, rfl⟩) (by simp [hC])
  | true =>
      obtain ⟨P, hq0P⟩ := hCorrIff.mp hC
      simp only [Bool.true_and, (hInsOut hC).2]
      subst hq0P
      have hA8 := sess_corr_resp_and_eight_eq (Pt := Pt) (ℓ := ℓ) (by omega : 4 ≤ w) P a
      dsimp only [ws, bits, nextCorrOf]; rw [hA8]
      rcases Bool.eq_false_or_eq_true a.isSome with hS | hS <;> cases corr <;> simp [hS]

include hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub

/-- Master 3-way query-site classifier for `wrapSessFsGuardProg`:
(A) 2nd `SessGA` query -> abort stub; (B) corrupted non-corr `SessGA` -> `none`-synthesizer;
(C) real `.query` at `base + 13` with `FsPostRet`. -/
private theorem fsGuard_query_classify {fuel qP qG₀ wP : ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} {ptr len outR outLen : Fin r}
    (hQ0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hInv : FsCfgInv w nIO qP c c₀)
    (hH : ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post (fuel + 1) qP qG₀ wP c₀)
    (hCan : ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) (fuel + 1) c₀) :
    let W := FsW Pt ℓ
    let ansW := FsAnsW Pt ℓ nAns
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc)
    let ptrV := c₀.data.regs ptr
    let L := c₀.data.regs len
    let outV := c₀.data.regs outR
    let nw := wordsFor w L
    let bs := unpackWords w c₀.data.mem ptrV L
    ∃ (q0 : W.Domain),
      c₀.time + 1 + nw ≤ T₀ ∧ Fits w (ptrV + nw) ∧
      flatPrefixQBufOK2 Pt ℓ nIO L bs ∧ 1 ≤ L ∧ 1 ≤ nw ∧
      bs = BitCodec.encode q0 ∧ BitCodec.decode (α := W.Domain) bs = some (q0, []) ∧
      FsStep0Ans w nIO nAns T₀ Q S p₀ memOK post fuel qP qG₀ wP c₀ ptr len outR outLen q0 ∧
      ((c.data.regs s6 ≠ 0 ∧ (∃ sq, q0 = .inr sq) ∧
        ∃ c₁ : RAMCfg (r + 8),
          PureExec w T S memOK p 8 c c₁ ∧ c₁.pc = 13 + p₀.length + postRev.length ∧
          c₁.time = c.time + 8 ∧ c₁.queries = c.queries ∧
          c₁.touched.card ≤ S ∧ memOK c₁.touched ∧ c₁.time + 2 ≤ T) ∨
       (c.data.regs s6 = 0 ∧ c.data.regs s7 ≠ 0 ∧
        ∃ (sqL : ((CryptoGames.Party × CryptoGames.CBC.Plain ℓ × Option (BitVec 512) ⊕
            CryptoGames.Party × CryptoGames.CBC.Plain ℓ × CryptoGames.CBC.Plain ℓ × Option (BitVec 512)) ⊕
            CryptoGames.Party × CryptoVerification.E2E.Bytes) ⊕
            CryptoGames.Party × CryptoVerification.E2E.Bytes)
          (_hEqQ : q0 = .inr (.inl sqL)) (kNS : ℕ) (c₂ : RAMCfg (r + 8)),
          let a0 : W.Range (.inr (.inl sqL)) :=
            smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
          let c₀' := fsQNextCfg w c₀ ptrV nw outV outLen (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))
          PureExec w T S memOK p (13 + kNS) c c₂ ∧
          c₂.time = c.time + (13 + kNS) ∧ c₂.time ≤ T ∧
          c₂.data.regs s6 = 1 ∧ c₂.data.regs s7 = c.data.regs s7 ∧
          FsCfgInv w nIO qP c₂ c₀' ∧
          ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP (qG₀ + 1) wP c₀' ∧
          ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀') ∨
       (∃ (kEntry : ℕ) (isMPrim isCorr : Bool) (c₁ : RAMCfg (r + 8)),
          PureExec w T S memOK p kEntry c c₁ ∧
          c₁.pc = base + 13 ∧ c₁.time = c.time + kEntry ∧ c₁.queries = c.queries ∧
          proj8Data c₁.data = c₀.data ∧ RAMDataFits w c₁.data ∧
          c₁.touched = insert ptrV c.touched ∧ c₁.touched.card ≤ S ∧ memOK c₁.touched ∧
          c₁.time + 1 + nw ≤ T ∧
          (isMPrim = true ↔ ∃ pq, q0 = .inl pq) ∧ (isMPrim = false → c.data.regs s6 = 0) ∧
          (isCorr = true ↔ ∃ P, q0 = .inr (.inr P)) ∧ (isMPrim = false → isCorr = false → c.data.regs s7 = 0) ∧
          (bs.head? == some false) = isMPrim ∧
          FsPostRet w nIO nAns T₀ T Q S p₀ postRev memOK post fuel qP qG₀ wP c c₁ c₀ ptr len outR outLen q0 isMPrim isCorr)) := by
  intro W ansW p base ptrV L outV nw bs
  have hw0 : 0 < w := by omega
  have ht0 : c₀.time ≤ T₀ := hH.1
  have ⟨hpc, hdata, hDF, hqLe, hTchSub, hs6Le, hs7Le, hqPT, hPot⟩ := hInv
  obtain ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, hStep0Ans⟩ :=
    ramStep0Query_exec hw0 hLawM hLawS hQ0 hH hCan
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
  have hPtrInIco : ptrV ∈ Finset.Ico ptrV (ptrV + nw) := Finset.mem_Ico.2 ⟨le_rfl, by dsimp only [nw, L]; omega⟩
  have hPtrTchOK : (insert ptrV c.touched).card ≤ S ∧ memOK (insert ptrV c.touched) := by
    obtain ⟨a0, ha0⟩ := hNE q0
    obtain ⟨_, _, _, hS', hM', _, _⟩ := hStep0Ans a0 ha0
    have hSub : insert ptrV c.touched ⊆ c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
        Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨q0, a0⟩ : Σ q', W.Range q'))).length) :=
      (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco)
        (hTchSub.trans Finset.subset_union_left)).trans Finset.subset_union_left
    exact ⟨(Finset.card_le_card hSub).trans hS', hMemSub _ _ hSub hM'⟩
  have hTimeC : c.time + 27 ≤ T := by split_ifs at hPot <;> omega
  have hDecEq : ∀ q' : W.Domain, bs = BitCodec.encode q' → q0 = q' := fun q' hEq => by
    have hD1 : BitCodec.decode (α := W.Domain) bs = some (q0, []) := hDec
    rw [hEq] at hD1
    have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode q') = some (q', []) := by
      rcases q' with pq | sq
      · change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
        have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
      · change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
        have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
    rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
  refine ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, hStep0Ans, ?_⟩
  let mkCaseC (kEntry : ℕ) (isMPrim isCorr : Bool) (c₁ : RAMCfg (r + 8))
      (hEntry : PureExec w T S memOK p kEntry c c₁) (hpc1 : c₁.pc = base + 13)
      (ht1 : c₁.time = c.time + kEntry) (hq1 : c₁.queries = c.queries)
      (hData1 : proj8Data c₁.data = proj8Data c.data) (hDF1 : RAMDataFits w c₁.data)
      (hTch1 : c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched)
      (hs2_1 : c₁.data.regs s2 = if isCorr then 2 else 0)
      (hs5_1 : isCorr = true → c₁.data.regs s5 = c₀.data.regs outR)
      (hs6_1 : c₁.data.regs s6 = if isMPrim then c.data.regs s6 else 1) (hs7_1 : c₁.data.regs s7 = c.data.regs s7)
      (hPre1 : c₁.time + 1 + nw ≤ T)
      (hMP : isMPrim = true ↔ ∃ pq, q0 = .inl pq) (hMPs6 : isMPrim = false → c.data.regs s6 = 0)
      (hCorr : isCorr = true ↔ ∃ P, q0 = .inr (.inr P)) (hNCs7 : isMPrim = false → isCorr = false → c.data.regs s7 = 0)
      (hHB : (bs.head? == some false) = isMPrim)
      (hPotS : ∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
        let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))
        c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
          (c₀.time + 1 + nw + ws.length) + 13 + 9 * (if isMPrim then qP + 1 else qP) +
            (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60)) :
      ∃ (kEntry : ℕ) (isMPrim isCorr : Bool) (c₁ : RAMCfg (r + 8)),
        PureExec w T S memOK p kEntry c c₁ ∧ c₁.pc = base + 13 ∧ c₁.time = c.time + kEntry ∧ c₁.queries = c.queries ∧
        proj8Data c₁.data = c₀.data ∧ RAMDataFits w c₁.data ∧ c₁.touched = insert ptrV c.touched ∧
        c₁.touched.card ≤ S ∧ memOK c₁.touched ∧ c₁.time + 1 + nw ≤ T ∧
        (isMPrim = true ↔ ∃ pq, q0 = .inl pq) ∧ (isMPrim = false → c.data.regs s6 = 0) ∧
        (isCorr = true ↔ ∃ P, q0 = .inr (.inr P)) ∧ (isMPrim = false → isCorr = false → c.data.regs s7 = 0) ∧
        (bs.head? == some false) = isMPrim ∧
        FsPostRet w nIO nAns T₀ T Q S p₀ postRev memOK post fuel qP qG₀ wP c c₁ c₀ ptr len outR outLen q0 isMPrim isCorr :=
    ⟨kEntry, isMPrim, isCorr, c₁, hEntry, hpc1, ht1, hq1, hData1.trans hdata, hDF1,
      by rw [hTch1, hRegEq ptr], by rw [hTch1, hRegEq ptr]; exact hPtrTchOK.1,
      by rw [hTch1, hRegEq ptr]; exact hPtrTchOK.2, hPre1, hMP, hMPs6, hCorr, hNCs7, hHB,
      fsGuard_postQuery_return hwLo hT hMemSub hQ0 isMPrim isCorr hInv hpc1 hq1 (hData1.trans hdata) hDF1
        (by rw [hTch1, hRegEq ptr]) hs2_1 hs5_1 hs6_1 hs7_1 hNwPos hHB hCorr hPotS hStep0Ans⟩
  rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, hSqLen, _, hEq⟩
  · have hq0Eq : q0 = .inl pq := hDecEq (.inl pq) hEq
    have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0 := by rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
    obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs6_1, hs7_1, hDF1⟩ :=
      fsGuard_trampEntry_mprim (w := w) (T := T) (S := S) (postRev := postRev) hMemSub hwLo hQ0
        hpc hDF hBit0 (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
    exact Or.inr (Or.inr (mkCaseC 6 true false c₁ hEntry hpc1 ht1 hq1 hData1 hDF1 hTch1 hs2_1 (by simp) hs6_1 hs7_1
      (by dsimp only [nw, L] at hPreCost0 ⊢; split_ifs at hPot <;> omega)
      ⟨fun _ => ⟨pq, hq0Eq⟩, fun _ => rfl⟩ (by simp) ⟨by simp, fun ⟨P, hP⟩ => by rw [hq0Eq] at hP; cases hP⟩
      (by simp) (by dsimp only [bs, ptrV, L]; rw [hEq]; rfl)
      (fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hPot ⊢ <;> omega)))
  · have hq0Eq : q0 = .inr sq := hDecEq (.inr sq) hEq
    have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1 := by rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
    have hHeadF : (bs.head? == some false) = false := by dsimp only [bs, ptrV, L]; rw [hEq]; rfl
    by_cases hs6Zero : c.data.regs s6 = 0
    · have hLLeNIO : L ≤ nIO + 1 := by
        have hEq' : unpackWords w c₀.data.mem ptrV L = true :: BitCodec.encode sq := hEq
        have := congrArg List.length hEq'; rw [hBSLen] at this; simp only [List.length_cons] at this; omega
      cases hSq : sq with
      | inr P =>
          have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: true :: BitCodec.encode P := by rw [hEq, hSq]; rfl
          have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2 := by
            rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, hs5_1, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) hMemSub hwLo hQ0
              hpc hDF hBit0 (Or.inr hBit1) hs6Zero
              (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          simp only [hBit1, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at hEntry hpc1 ht1 hs2_1 hs5_1
          exact Or.inr (Or.inr (mkCaseC 13 false true c₁ hEntry hpc1 ht1 hq1 hData1 hDF1 hTch1 hs2_1
            (fun _ => (hs5_1 trivial).trans (hRegEq outR)) hs6_1 hs7_1
            (by dsimp only [nw, L] at hPreCost0 ⊢; simp only [hs6Zero, ↓reduceIte] at hPot; omega)
            ⟨by simp, fun ⟨pq, hP⟩ => by rw [hq0Eq] at hP; cases hP⟩ (fun _ => hs6Zero)
            ⟨fun _ => ⟨P, hSq ▸ hq0Eq⟩, fun _ => rfl⟩ (by simp) hHeadF
            (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)))
      | inl sqL =>
          have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: false :: BitCodec.encode sqL := by rw [hEq, hSq]; rfl
          have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 := by
            rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs3_1, _, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) hMemSub hwLo hQ0
              hpc hDF hBit0 (Or.inl hBit1) hs6Zero
              (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
          by_cases hs7Zero : c.data.regs s7 = 0
          · have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = false := by rw [hs7Zero]; decide
            simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1 hs2_1
            exact Or.inr (Or.inr (mkCaseC 12 false false c₁ hEntry hpc1 ht1 hq1 hData1 hDF1 hTch1 hs2_1 (by simp) hs6_1 hs7_1
              (by dsimp only [nw, L] at hPreCost0 ⊢; simp only [hs6Zero, ↓reduceIte] at hPot; omega)
              ⟨by simp, fun ⟨pq, hP⟩ => by rw [hq0Eq] at hP; cases hP⟩ (fun _ => hs6Zero)
              ⟨by simp, fun ⟨P, hP⟩ => by rw [hq0Eq, hSq] at hP; cases hP⟩ (fun _ _ => hs7Zero) hHeadF
              (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)))
          · have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = true := by simpa using hs7Zero
            simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1
            have hq0L : q0 = .inr (.inl sqL) := hSq ▸ hq0Eq
            let a0 : W.Range (.inr (.inl sqL)) :=
              smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
            have ha0 : ShortAnsAt W ansW (.inr (.inl sqL)) a0 := shortAnsAt_mprimSess_nonCorr_none (Pt := Pt) hnAns1 sqL
            have hStep0' := hq0L ▸ hStep0Ans
            obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0' a0 ha0
            have hEncNone : BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q') = bs ++ [false] := by
              rw [encode_mprimSess_nonCorr_none (Pt := Pt) sqL, ← hSq, ← hEq]
            have hBitsLen : (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')).length = L + 1 := by
              rw [hEncNone, List.length_append, hBSLen]; rfl
            have hWsEq : packBits w (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')) =
                packBits w (bs ++ [false]) := congrArg (packBits w) hEncNone
            have hWsLen : (packBits w (bs ++ [false])).length = wordsFor w (L + 1) := by
              rw [packBits_length hw0, List.length_append, hBSLen]; rfl
            have hData1' : proj8Data c₁.data = c₀.data := hData1.trans hdata
            have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => congrFun (congrArg RAMData.regs hData1') j
            have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1'
            have hTchCapSub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + wordsFor w (L + 1)) ⊆
                c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                  Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length) := by
              rw [hWsEq, hWsLen, hTch1, hRegEq]
              exact Finset.union_subset_union_left (Finset.union_subset
                (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco) (hTchSub.trans Finset.subset_union_left))
                Finset.subset_union_right)
            have h8NwLe : 8 * nw ≤ nIO + 8 := by
              have hNwEq := wordsFor_eq_sub_div_succ hw0 hLPos
              have hMulDiv := (Nat.mul_le_mul_right _ (by omega : 8 ≤ w)).trans (Nat.mul_div_le (c₀.data.regs len - 1) w)
              dsimp only [nw, L] at hNwEq hLLeNIO ⊢; rw [hNwEq]; omega
            have hTimeNS : c₁.time + 8 * nw + 26 ≤ T := by simp only [hs6Zero, ↓reduceIte] at hPot; omega
            have hTramp : ∀ j < fsTrampStride, p[base + j]? =
                (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + c₀.pc + 1) ptr len outR outLen)[j]? :=
              fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 hj
            obtain ⟨kNS, c₂, hkNS, hExecNS, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
              fsGuard_noneSynth_exec hTramp hMemSub hwLo hwHi (c := c₁) hpc1 hs3_1 hDF1
                (by rw [hReg1]; exact hLPos) (by rw [hReg1, hReg1]; exact hFA0)
                (by rw [hReg1]; exact hBitsLen ▸ hFitBits)
                (by rw [hReg1, hReg1, ← hWsLen, ← hWsEq]; exact hFitOut)
                (by simp only [hReg1]; exact (Finset.card_le_card hTchCapSub).trans hTch0'S)
                (by simp only [hReg1]; exact hMemSub _ _ hTchCapSub hTch0'M)
                (by simp only [hReg1]; exact hTimeNS)
            rw [hReg1] at hkNS
            have hInv2 : FsCfgInv w nIO qP c₂ (fsQNextCfg w c₀ ptrV nw outV outLen (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))) :=
              { hpc := by dsimp [fsQNextCfg]; omega
                hdata := by rw [hData2]; dsimp only [RAMData.set, fsQNextCfg]; rw [hData1, hdata, hMem1, hReg1, hReg1, hReg1, hBitsLen, hWsEq]
                hDF := hDF2
                hqLe := by rw [hq2, hq1]; dsimp [fsQNextCfg]; omega
                hTchSub := by
                  dsimp only [bs, ptrV, outV, nw, L, fsQNextCfg] at hWsEq hWsLen hTchCapSub ⊢
                  rw [hReg1, hReg1, hReg1, hMem1] at hTch2; rw [hWsLen] at hTch2
                  rw [hWsEq, hWsLen] at hTchCapSub ⊢; exact hTch2.trans hTchCapSub
                hs6Le := by rw [hs6_2, hs6_1]
                hs7Le := by rw [hs7_2, hs7_1]; exact hs7Le
                hqPT := by dsimp [fsQNextCfg]; omega
                hPot := by
                  rw [hs6_2, hs6_1]; simp only [hs6Zero, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢
                  dsimp only [fsQNextCfg, nw, L] at h8NwLe ⊢; omega }
            exact Or.inr (Or.inl ⟨hs6Zero, hs7Zero, sqL, hq0L, kNS, c₂, hEntry.trans hExecNS,
              by omega, by dsimp only [nw, L] at hTimeNS ⊢; omega, hs6_2.trans hs6_1, hs7_2.trans hs7_1, hInv2,
              by simpa only [bs, hHeadF, Bool.false_eq_true, Bool.not_false, ↓reduceIte, ptrV, outV, nw, L] using hNH0', hNC0'⟩)
    · obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1⟩ :=
        fsGuard_trampEntry_sessAbort (w := w) (T := T) (S := S) (postRev := postRev) hMemSub hwLo hQ0
          hpc hDF hBit0 hs6Zero (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
      exact Or.inl ⟨hs6Zero, ⟨sq, hq0Eq⟩, c₁, hEntry, hpc1, ht1, hq1,
        by rw [hTch1, hRegEq]; exact hPtrTchOK.1, by rw [hTch1, hRegEq]; exact hPtrTchOK.2,
        by split_ifs at hPot; omega⟩

omit hwLo hwHi hnAns1 hLawM hLawS hNE hMemSub in
/-- Shared non-query classifier setup for `haltsFlat`, `honest_support`, `honest_exact`, and `smFsGuardedShort`. -/
private theorem fsGuard_nonQuery_classify_of_inv {fuel qP qG₀ wP : ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hInv : FsCfgInv w nIO qP c c₀)
    (hH : ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post (fuel + 1) qP qG₀ wP c₀)
    (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e)) :
    c₀.pc < p₀.length ∧ T - c.time = (T - c.time - 1) + 1 ∧ NonQueryStepRes (FsW Pt ℓ) w 13 T₀ T p₀ (wrapSessFsGuardProg w p₀ postRev) c c₀ := by
  have ht0 : c₀.time ≤ T₀ := hH.1
  have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := FsW Pt ℓ) (FsAnsW Pt ℓ nAns)
      (ramStepWithin (spec := FsW Pt ℓ) w RAMMacros.none T₀ p₀ c₀) := fun hf => hH.2.2.2.2.2 .fault hf
  have hLt : c₀.pc < p₀.length := by
    by_contra hGe; exact hNotFault0 (by simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt])
  have hTimeC : c.time + 27 ≤ T := by have hP := hInv.hPot; have hQ := hInv.hqPT; split_ifs at hP <;> omega
  have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
    intro ins hins
    have hPre0' : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
      by_contra hOver; exact hNotFault0 (by simp [ramStepWithin, hins, hOver, supportAnsAt])
    have hP := hInv.hPot; have hQ := hInv.hqPT; split_ifs at hP <;> omega
  exact ⟨hLt, by omega, nonQueryStep_classify (postRev := postRev) hInv.hpc hInv.hdata hInv.hTchSub hLt hNoQ hNotFault0 hTimeStep⟩

/-- **Main Safety & Canon-Query Lift for `wrapSessFsGuardProg`:**
lifts `ramRunHaltsFlat` + `ramCanonQueriesWhere (flatPrefixQBufOK2 Pt ℓ nIO)` from `p₀` to
`wrapSessFsGuardProg w p₀ postRev` with fuel `T - c.time`. -/
private theorem wrapSessFsGuard_haltsFlat_and_canon :
    ∀ (fuel qP qG qG₀ wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      FsCfgInv w nIO qP c c₀ → qG ≤ c.data.regs s6 →
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀ →
      ramRunHaltsFlat (FsW Pt ℓ) w (wrapSessFsGuardProg w p₀ postRev) T Q S (FsAnsW Pt ℓ nAns)
        memOK (FsGuardPost w nIO post) (T - c.time) qP qG wP c ∧
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        (wrapSessFsGuardProg w p₀ postRev) T (FsAnsW Pt ℓ nAns) (T - c.time) c
  | 0, _, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, qP, qG, qG₀, wP, c, c₀, hInv, hqGInv, hH, hCan => by
      let W := FsW Pt ℓ
      let ansW := FsAnsW Pt ℓ nAns
      let p := wrapSessFsGuardProg w p₀ postRev
      obtain ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ := hH
      have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; exact hNotFault0 (by simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt])
      have hSc : c.touched.card ≤ S := (Finset.card_le_card hInv.hTchSub).trans hs0
      have hMc : memOK c.touched := hMemSub _ _ hInv.hTchSub hm0
      have hTimeC : c.time + 27 ≤ T := by have hP := hInv.hPot; have hQ := hInv.hqPT; split_ifs at hP <;> omega
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · obtain ⟨ptr, len, outR, outLen, hQ0⟩ := hIsQ
        obtain ⟨q0, hPre0Q, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, _, hCases⟩ :=
          fsGuard_query_classify hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hQ0 hInv
            ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hCan
        rcases hCases with ⟨hs6NZ, _, c₁, hEntry, hpc1, ht1, hq1, hTch1S, hTch1M, hTimeAb⟩ |
          ⟨_, _, sqL, _, kNS, c₂, hAll, ht2, ht2T, hs6_2, _, hInv2, hNH0'', hNC0''⟩ |
          ⟨kEntry, isMPrim, isCorr, c₁, hEntry, hpc1, ht1, hq1, hData1, hDF1, hTch1, hTch1S, hTch1M,
            hPre1, _, hMPs6, _, _, hHeadBool, hPostRet⟩
        · obtain ⟨out_e, snap₀_e, tU₀, qP_e, qG_e, wP_e, htE, hqPE, _, hwPE, hPostE⟩ :=
            ramRunHaltsFlat_exists_halt hNE (fuel := fuel + 1) ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩
          have hAb := abortStub_haltsFlat_and_canon (W := W) (w := w) (T := T) (Q := Q) (S := S)
            (ansW := ansW) (memOK := memOK) (qBufOK := flatPrefixQBufOK2 Pt ℓ nIO) (post := FsGuardPost w nIO post)
            (qP := qP) (qG := qG) (wP := wP)
            (by simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 0) (by decide))
            (by simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 1) (by decide))
            hpc1 hTimeAb (by have := hInv.hqLe; omega) hTch1S hTch1M
            ⟨by have := hInv.hs6Le; omega, Or.inl ⟨rfl, out_e, snap₀_e, tU₀, qP_e, qG_e, wP_e, hqPE, hwPE,
              by have hPot := hInv.hPot; simp only [hs6NZ, ↓reduceIte] at hPot; omega, hPostE⟩⟩
          have hR := pureExec_ramRunHaltsFlat_fg hEntry (by have := hInv.hqLe; omega) hAb.1
          exact ⟨ramRunHaltsFlat_mono_fuel (by omega) hR,
            ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hR (hEntry.ramCanonQueriesWhere hAb.2)⟩
        · have hIH := wrapSessFsGuard_haltsFlat_and_canon
            fuel qP qG (qG₀ + 1) wP hInv2 (by have := hInv.hs6Le; omega) hNH0'' hNC0''
          have hFuelEq : 13 + kNS + (T - c₂.time) = T - c.time := by omega
          exact ⟨hFuelEq ▸ pureExec_ramRunHaltsFlat_fg hAll (by have := hInv.hqLe; omega) hIH.1,
            hFuelEq ▸ hAll.ramCanonQueriesWhere hIH.2⟩
        · have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => congrFun (congrArg RAMData.regs hData1) j
          have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1
          have hTramp13 : p[c₁.pc]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
            rw [hpc1]; exact wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 (j := 13) (by decide)
          have hStep1Eq := ramStepWithin_query_eq (W := W) (T := T) hTramp13
            (by rw [hReg1]; exact hPre1) (by rw [hReg1, hReg1]; exact hFA0) (by rw [hMem1, hReg1, hReg1]; exact hDec)
          have hFuelC1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          have hBase13 : ramRunHaltsFlat W w p T Q S ansW memOK (FsGuardPost w nIO post) (T - c₁.time) qP qG wP c₁ ∧
              ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c₁.time) c₁ := by
            rw [hFuelC1]
            have hPreOK1 : ramQueryPreOK w p Q S memOK c₁ := by
              unfold ramQueryPreOK; rw [hTramp13]; dsimp only
              have hPre0' := hPre0; unfold ramQueryPreOK at hPre0'; rw [hQ0] at hPre0'; dsimp only at hPre0'
              rw [hReg1, hReg1]
              have hSubI : c₁.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ⊆
                  c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                rw [hTch1]
                exact Finset.union_subset
                  (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
                    (hInv.hTchSub.trans Finset.subset_union_left)) Finset.subset_union_right
              exact ⟨by have := hInv.hqLe; omega, (Finset.card_le_card hSubI).trans hPre0'.2.1, hMemSub _ _ hSubI hPre0'.2.2⟩
            have hNextBoth : ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c₁),
                (match st with
                | .fault => False
                | .next c' =>
                    have isP := match p[c₁.pc]? with
                      | some (.query ptr' len' _ _) => (unpackWords w c₁.data.mem (c₁.data.regs ptr') (c₁.data.regs len')).head? == some false
                      | _ => false
                    have isQ := match p[c₁.pc]? with | some (.query _ _ _ _) => true | _ => false
                    have qP' := if isP then qP + 1 else qP
                    have qG' := if isQ && !isP then qG + 1 else qG
                    have wP' := if isP then wP + (c'.time - c₁.time - 1) else wP
                    ramRunHaltsFlat W w p T Q S ansW memOK (FsGuardPost w nIO post) (T - c₁.time - 1) qP' qG' wP' c'
                | .halt out c' => c'.time ≤ T ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧ memOK c'.touched ∧
                    FsGuardPost w nIO post out ⟨c'.data, c'.touched⟩ c'.time qP qG wP) ∧
                (match st with
                | .fault | .halt _ _ => True
                | .next c' => ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c₁.time - 1) c') := by
              intro st hst
              rw [hStep1Eq, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
              obtain ⟨a, haMem, hstA⟩ := hst
              have ha := mem_support_restrictAnsAt_query_iff.1 haMem
              obtain ⟨hFitBits, hFitOut, _, ht1', kRet, c₂, hExecR, ht2Eq, _, _, _, _, hs6_2, _, hInv2, hNH0'', hNC0'⟩ := hPostRet a ha
              simp only [hReg1, hFitBits, hFitOut, and_self, ↓reduceIte,
                show c₁.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length ≤ T from ht1',
                simulateQ_pure, support_pure, Set.mem_singleton_iff] at hstA
              subst hstA
              have hqGInv2 : (if !isMPrim then qG + 1 else qG) ≤ c₂.data.regs s6 := by
                rw [hs6_2]; cases hMP : isMPrim
                · have := hMPs6 hMP; simp; omega
                · simp; exact hqGInv
              have ⟨hIH_H, hIH_C⟩ := wrapSessFsGuard_haltsFlat_and_canon
                fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG + 1 else qG)
                (if !isMPrim then qG₀ + 1 else qG₀)
                (if isMPrim then wP + (wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length) else wP)
                hInv2 hqGInv2 hNH0'' hNC0'
              have hq1Lt : c₁.queries < Q := by have hP := hPreOK1; unfold ramQueryPreOK at hP; rw [hTramp13] at hP; exact hP.1
              have hFuelLe : kRet + (T - c₂.time) ≤ T - c₁.time - 1 := by dsimp only [fsQNextCfg] at ht2Eq; omega
              have hR := pureExec_ramRunHaltsFlat_fg hExecR (by dsimp only [fsQNextCfg]; omega) hIH_H
              have hC := hExecR.ramCanonQueriesWhere hIH_C
              have hTSub : (c₁.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length) - c₁.time - 1 =
                  wordsFor w (c₀.data.regs len) + (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length := by omega
              have hHead1 : ((unpackWords w c₁.data.mem (c₁.data.regs (emb8 ptr)) (c₁.data.regs (emb8 len))).head? == some false) = isMPrim := by
                rw [hMem1, hReg1, hReg1]; exact hHeadBool
              refine ⟨?_, ramCanonQueriesWhere_mono_fuel_of_haltsFlat hFuelLe hR hC⟩
              dsimp only; rw [hTramp13]; dsimp only
              simp only [hHead1, hTSub, Bool.true_and]
              exact ramRunHaltsFlat_mono_fuel hFuelLe hR
            refine ⟨⟨by omega, by have := hInv.hqLe; omega, hTch1S, hTch1M, hPreOK1, fun st hst => by
                have hN := (hNextBoth st hst).1
                cases st with
                | fault => exact hN
                | halt _ _ => exact hN
                | next _ => dsimp only at hN ⊢; rw [hTramp13] at hN ⊢; exact hN⟩,
              ⟨by rw [hTramp13]; intro _; rw [hMem1, hReg1, hReg1]; exact hBufOK,
               fun st hst => by cases st with | fault => trivial | halt _ _ => trivial | next c' => exact (hNextBoth _ hst).2⟩⟩
          have hFuelE : kEntry + (T - c₁.time) = T - c.time := by omega
          exact ⟨hFuelE ▸ pureExec_ramRunHaltsFlat_fg hEntry (by have := hInv.hqLe; omega) hBase13.1,
            hFuelE ▸ hEntry.ramCanonQueriesWhere hBase13.2⟩
      · have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        obtain ⟨_, hFuelEq, hCls⟩ := fsGuard_nonQuery_classify_of_inv (postRev := postRev) hT hInv ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hNoQ
        have hNotQueryP : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e) := by
          intro a b d e hEq
          rw [ramStepWithin_nonQuery_match hInv.hpc hLt hNoQ, List.getElem?_eq_getElem hLt] at hEq
          cases hIns : p₀[c₀.pc] <;> simp [hIns, shiftLiftInstr8] at hEq
          exact hNoQ _ _ _ _ (hIns ▸ List.getElem?_eq_getElem hLt)
        have hPreOKP : ramQueryPreOK w p Q S memOK c := by
          unfold ramQueryPreOK; cases h : p[c.pc]? with
          | none => trivial | some ins => cases ins <;> first | exact absurd h (hNotQueryP _ _ _ _) | trivial
        have hClose : (∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
            match st with
            | .fault => False
            | .next c' =>
                ramRunHaltsFlat W w p T Q S ansW memOK (FsGuardPost w nIO post) (T - c.time - 1) qP qG wP c' ∧
                ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c.time - 1) c'
            | .halt out c' => c'.time ≤ T ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧ memOK c'.touched ∧
                FsGuardPost w nIO post out ⟨c'.data, c'.touched⟩ c'.time qP qG wP) →
            ramRunHaltsFlat W w p T Q S ansW memOK (FsGuardPost w nIO post) (T - c.time - 1 + 1) qP qG wP c ∧
            ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c.time - 1 + 1) c := by
          intro hSt
          refine ⟨⟨by omega, by have := hInv.hqLe; omega, hSc, hMc, hPreOKP, fun st hst => ?_⟩,
            ⟨?_, fun st hst => ?_⟩⟩
          · have hs := hSt st hst; cases st with
            | fault => exact hs
            | halt out c' => exact hs
            | next c' =>
                dsimp only; cases h : p[c.pc]? with
                | none => simpa [h] using hs.1
                | some ins => cases ins <;> first | exact absurd h (hNotQueryP _ _ _ _) | simpa [h] using hs.1
          · cases h : p[c.pc]? with
            | none => trivial
            | some ins => cases ins <;> first | exact absurd h (hNotQueryP _ _ _ _) | trivial
          · have hs := hSt st hst; cases st with
            | fault | halt _ _ => trivial
            | next c' => exact hs.2
        have hLiftNext : ∀ (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r),
            RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) →
            c'.pc = c₀'.pc + 13 → NonQueryStepBase w c c₀ c' c₀' →
            ramRunHaltsFlat W w p T Q S ansW memOK (FsGuardPost w nIO post) (T - c.time - 1) qP qG wP c' ∧
            ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c.time - 1) c' := by
          intro c' c₀' hMem0 hpc' ⟨hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩
          have hInv' : FsCfgInv w nIO qP c' c₀' :=
            ⟨hpc', hdata', hDF' hInv.hDF, by have := hInv.hqLe; omega, hTch', by have := hInv.hs6Le; omega,
              by have := hInv.hs7Le; omega, by have := hInv.hqPT; omega,
              by rw [hs6']; have := hInv.hPot; split_ifs at this ⊢ <;> omega⟩
          have ⟨hH', hC'⟩ := wrapSessFsGuard_haltsFlat_and_canon fuel qP qG qG₀ wP hInv' (by omega)
            (nonQueryStep_nh0_of_halts hLt hNoQ ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hMem0) (hCan.2 (.next c₀') hMem0)
          exact ⟨ramRunHaltsFlat_mono_fuel (by omega) hH', ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hH' hC'⟩
        rw [hFuelEq]; apply hClose; intro st hst
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hB'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, _, hdata', hDF', _, _, _, _, hTch', _, _, hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
          exact hLiftNext c' c₀' (by rw [hSt0]; simp [supportAnsAt]) hpc' hB'
        · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
          obtain ⟨ht0', _, hs0', hm0', hPost0⟩ := hNextH0 (.halt out c₀') (by rw [hSt0]; simp [supportAnsAt])
          exact ⟨by have hP := hInv.hPot; have hQ := hInv.hqPT; split_ifs at hP <;> omega,
            by have := hInv.hqLe; omega, (Finset.card_le_card hTch').trans hs0', hMemSub _ _ hTch' hm0',
            ⟨by have := hInv.hs6Le; omega, Or.inr ⟨⟨c₀'.data, c₀'.touched⟩, c₀'.time, qG₀,
              hdata', hTch', by have := hInv.hPot; split_ifs at this <;> omega, hPost0, hDF' hInv.hDF, by have := hInv.hs7Le; dsimp only; omega⟩⟩⟩
        · rw [hSt1] at hst
          simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
          obtain ⟨v, _, rfl⟩ := hst; obtain ⟨hpc', hB'⟩ := hRelV v
          exact hLiftNext (f v) (f₀ v) (mem_supportAnsAt_rand hSt0 v) hpc' hB'

/-- Shared non-query single-step `FsCfgInv` + `haltsFlat` builder for `honest_support`,
`honest_exact`, and `smFsGuardedShort`. -/
private theorem fsGuard_nonQuery_step_pack {fuel qP qG₀ wP : ℕ}
    {c c' : RAMCfg (r + 8)} {c₀ c₀' : RAMCfg r}
    (hInv : FsCfgInv w nIO qP c c₀) (hLt : c₀.pc < p₀.length)
    (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e))
    (hH : ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post (fuel + 1) qP qG₀ wP c₀)
    (hCan : ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) (fuel + 1) c₀)
    (hMem0 : RAMStep.next c₀' ∈ supportAnsAt (spec := FsW Pt ℓ) (FsAnsW Pt ℓ nAns)
      (ramStepWithin (spec := FsW Pt ℓ) w RAMMacros.none T₀ p₀ c₀))
    (hpc' : c'.pc = c₀'.pc + 13) (hB' : NonQueryStepBase w c c₀ c' c₀') :
    FsCfgInv w nIO qP c' c₀' ∧
    ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel qP qG₀ wP c₀' ∧
    ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀' ∧
    ramRunHaltsFlat (FsW Pt ℓ) w (wrapSessFsGuardProg w p₀ postRev) T Q S (FsAnsW Pt ℓ nAns)
      memOK (FsGuardPost w nIO post) (T - c'.time) qP 0 wP c' ∧
    T - c'.time ≤ T - c.time - 1 := by
  obtain ⟨hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ := hB'
  have hNH0' := nonQueryStep_nh0_of_halts hLt hNoQ hH hMem0
  have hNC0' := hCan.2 (.next c₀') hMem0
  have hInv' : FsCfgInv w nIO qP c' c₀' :=
    ⟨hpc', hdata', hDF' hInv.hDF, by have := hInv.hqLe; omega, hTch', by have := hInv.hs6Le; omega,
      by have := hInv.hs7Le; omega, by have := hInv.hqPT; omega,
      by rw [hs6']; have := hInv.hPot; split_ifs at this ⊢ <;> omega⟩
  have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub fuel qP 0 qG₀ wP hInv' (Nat.zero_le _) hNH0' hNC0').1
  exact ⟨hInv', hNH0', hNC0', hFlat', by omega⟩

/-- Shared Case-C honest continuation helper (used by BOTH `honest_support` and `honest_exact`). -/
private theorem fsGuard_caseC_honest_step
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a → ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q a)
    {fuel qP qG₀ wP qSess : ℕ} {c c₁ : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : (FsW Pt ℓ).Domain} {isMPrim isCorr : Bool}
    (hs6Sess : c.data.regs s6 + qSess ≤ 1)
    (hMP_iff : isMPrim = true ↔ ∃ pq, q0 = .inl pq) (hMPs6 : isMPrim = false → c.data.regs s6 = 0)
    (hPostRet : FsPostRet w nIO nAns T₀ T Q S p₀ postRev memOK post fuel qP qG₀ wP c c₁ c₀ ptr len outR outLen q0 isMPrim isCorr)
    (hQB : OracleComp.IsQueryBoundP
      (((OracleSpec.query (spec := unifSpec + specAnsPred (FsW Pt ℓ) (MPrimSessHonestBoth ℓ)) (.inr q0) :
        OracleComp (unifSpec + specAnsPred (FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
          { a : (FsW Pt ℓ).Range q0 // MPrimSessHonestBoth ℓ q0 a }) >>= fun a =>
        let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', (FsW Pt ℓ).Range q')
        let nw := wordsFor w (c₀.data.regs len)
        let c₀' : RAMCfg r := fsQNextCfg w c₀ (c₀.data.regs ptr) nw (c₀.data.regs outR) outLen bits
        simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
          (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀')) :
        OracleComp (unifSpec + specAnsPred (FsW Pt ℓ) (MPrimSessHonestBoth ℓ)) _) isSessDomain qSess)
    (a : { a : (FsW Pt ℓ).Range q0 // MPrimSessHonestBoth ℓ q0 a }) :
    let W := FsW Pt ℓ
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    let bitsA := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
    let wsA := packBits w bitsA
    let nwA := wordsFor w (c₀.data.regs len)
    let c₀' := fsQNextCfg w c₀ (c₀.data.regs ptr) nwA (c₀.data.regs outR) outLen bitsA
    let c₁' := fsQNextCfg w c₁ (c₀.data.regs ptr) nwA (c₀.data.regs outR) (emb8 outLen) bitsA
    ∃ c₂ : RAMCfg (r + 8),
      (c.touched = c₀.touched → c₂.touched = c₀'.touched) ∧
      (∀ corr : Bool, c.data.regs s7 = (if corr then 1 else 0) →
        c₂.data.regs s7 = if nextCorrOf corr q0 a.val then 1 else 0) ∧
      c₂.data.regs s6 + (if isMPrim then qSess else qSess - 1) ≤ 1 ∧
      FsCfgInv w nIO (if isMPrim then qP + 1 else qP) c₂ c₀' ∧
      ramRunHaltsFlat W w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel
        (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
        (if isMPrim then wP + (nwA + wsA.length) else wP) c₀' ∧
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀' ∧
      (simulateQ (restrictAnsPred (spec := W) P_hon)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isSessDomain
          (if isMPrim then qSess else qSess - 1) ∧
      simulateQ (restrictAnsPred (spec := W) P_hon)
          (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c₁.time - 1) c₁') =
        simulateQ (restrictAnsPred (spec := W) P_hon)
          (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c₂.time) c₂) := by
  intro W P_hon bitsA wsA nwA c₀' c₁'
  rw [isQueryBoundP_query_bind_iff] at hQB
  obtain ⟨_, _, _, _, kRet, c₂, hExecR, ht2Eq, _, _, _, hTch2Eq, hs6_2, hs7_2Exact, hInv2, hNH0'', hNC0'⟩ :=
    hPostRet a.val (hHonShort q0 a.val a.property)
  have hFlat2 := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
    fuel (if isMPrim then qP + 1 else qP) 0 (if !isMPrim then qG₀ + 1 else qG₀)
    (if isMPrim then wP + (nwA + wsA.length) else wP) hInv2 (Nat.zero_le _) hNH0'' hNC0').1
  have hFuelRet : kRet + (T - c₁.time - 1 - kRet) = T - c₁.time - 1 := by dsimp only [fsQNextCfg] at ht2Eq; omega
  have hQBCont : (simulateQ (restrictAnsPred (spec := W) P_hon)
      (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isSessDomain
        (if isMPrim then qSess else qSess - 1) := by
    have hC := hQB.2 a; cases hMP : isMPrim
    · have hS : isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by
        rcases q0 with pq | sq
        · exact absurd (hMP_iff.mpr ⟨pq, rfl⟩) (by simp [hMP])
        · trivial
      simpa [hS, c₀', bitsA, nwA] using hC
    · obtain ⟨pq, rfl⟩ := hMP_iff.mp hMP; simpa [isSessDomain, c₀', bitsA, nwA] using hC
  have hSessInv2 : c₂.data.regs s6 + (if isMPrim then qSess else qSess - 1) ≤ 1 := by
    rw [hs6_2]; cases hMP : isMPrim
    · have := hMPs6 hMP; have hqPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn (by
        rcases q0 with pq | sq
        · exact absurd (hMP_iff.mpr ⟨pq, rfl⟩) (by simp [hMP])
        · trivial))
      simp; omega
    · simp; exact hs6Sess
  have hRunEq : simulateQ (restrictAnsPred (spec := W) P_hon)
      (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c₁.time - 1) c₁') =
      simulateQ (restrictAnsPred (spec := W) P_hon)
      (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c₂.time) c₂) := by
    rw [← hFuelRet, hExecR.ramRunWithin (W := W)]
    exact (ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort (by dsimp only [fsQNextCfg] at ht2Eq; omega) hFlat2).symm
  exact ⟨c₂, hTch2Eq, hs7_2Exact, hSessInv2, hInv2, hNH0'', hNC0', hQBCont, hRunEq⟩

omit hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub in
private theorem fsGuard_caseC_honest_run_eq
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a → ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q a)
    {fuel qP qG₀ wP kEntry : ℕ} {c c₁ : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : (FsW Pt ℓ).Domain} {isMPrim isCorr : Bool}
    (hQ0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hFA0 : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hDec : BitCodec.decode (α := (FsW Pt ℓ).Domain)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q0, []))
    (hEntry : PureExec w T S memOK (wrapSessFsGuardProg w p₀ postRev) kEntry c c₁)
    (hpc1 : c₁.pc = (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc) + 13)
    (ht1 : c₁.time = c.time + kEntry) (hData1 : proj8Data c₁.data = c₀.data)
    (hPre1 : c₁.time + 1 + wordsFor w (c₀.data.regs len) ≤ T)
    (hPostRet : FsPostRet w nIO nAns T₀ T Q S p₀ postRev memOK post fuel qP qG₀ wP c c₁ c₀ ptr len outR outLen q0 isMPrim isCorr) :
    let W := FsW Pt ℓ
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    simulateQ (restrictAnsPred (spec := W) P_hon)
      (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c.time) c) =
    (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
      OracleComp (unifSpec + specAnsPred W P_hon) { a : W.Range q0 // P_hon q0 a }) >>= fun a =>
      let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
      let nw := wordsFor w (c₀.data.regs len)
      let c₁' := fsQNextCfg w c₁ (c₀.data.regs ptr) nw (c₀.data.regs outR) (emb8 outLen) bits
      simulateQ (restrictAnsPred (spec := W) P_hon)
        (ramRunWithin (spec := W) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c₁.time - 1) c₁') := by
  intro W P_hon
  have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => congrFun (congrArg RAMData.regs hData1) j
  have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1
  have hTramp13 : (wrapSessFsGuardProg w p₀ postRev)[c₁.pc]? =
      some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
    rw [hpc1]; exact wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 (j := 13) (by decide)
  have hFuelE : kEntry + (T - c₁.time) = T - c.time := by omega
  have hFuel1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
  conv_lhs =>
    rw [← hFuelE, hEntry.ramRunWithin (W := FsW Pt ℓ), hFuel1,
      simulateQ_restrictAnsPred_ramRunWithin_query (P := MPrimSessHonestBoth (Pt := Pt) ℓ) hTramp13
        (by rw [hReg1]; exact hPre1) (by rw [hReg1, hReg1]; exact hFA0) (by rw [hMem1, hReg1, hReg1]; exact hDec)
        (fun a ha => let h := hPostRet a (hHonShort q0 a ha); ⟨h.1, by rw [hReg1]; exact h.2.1, by rw [hReg1]; exact h.2.2.2.1⟩)]
  exact bind_congr fun a => by simp only [hReg1, fsQNextCfg]; rfl

/-- **Honest Support Transport (`wrapSessFsGuard_honest_support`):**
under `MPrimSessHonestBoth ℓ` and `s6 + qSess ≤ 1`, every execution halts non-aborting
with `(out, proj8Data c'.data)` in the honest support of `p₀`. -/
private theorem wrapSessFsGuard_honest_support
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a → ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q a) :
    ∀ (fuel qP qG₀ wP qSess : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      FsCfgInv w nIO qP c c₀ → c.data.regs s6 + qSess ≤ 1 →
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀ →
      (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isSessDomain qSess →
      ∀ o ∈ support (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c.time) c)),
        ∃ out c' c₀',
          o = some (out, c') ∧
          some (out, c₀') ∈ support (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
            (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀)) ∧
          proj8Data c'.data = c₀'.data ∧ c'.touched ⊆ c₀'.touched ∧
          RAMDataFits w c'.data ∧ c'.data.regs s7 ≤ 1
  | 0, _, _, _, _, _, _, _, _, hH, _, _, _, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, qSess, c, c₀, hInv, hqSessInv, hH, hCan, hQB, o, ho => by
      let W := FsW Pt ℓ; let ansW := FsAnsW Pt ℓ nAns; let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
      let p := wrapSessFsGuardProg w p₀ postRev
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · obtain ⟨ptr, len, outR, outLen, hQ0⟩ := hIsQ
        obtain ⟨q0, hPre0Q, hFA0, _, _, _, _, hDec, hStep0Ans, hCases⟩ :=
          fsGuard_query_classify hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hQ0 hInv hH hCan
        have hRun0Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon) hQ0 hPre0Q hFA0 hDec
          (fun a ha => let h := hStep0Ans a (hHonShort q0 a ha); ⟨h.1, h.2.1, h.2.2.1⟩) fuel
        rw [hRun0Eq] at hQB ⊢
        rcases hCases with ⟨hs6NZ, ⟨sq, rfl⟩, _⟩ |
          ⟨hs6Zero, _, sqL, rfl, kNS, c₂, hAll, ht2, ht2T, hs6_2, _, hInv2, hNH0'', hNC0''⟩ |
          ⟨kEntry, isMPrim, isCorr, c₁, hEntry, hpc1, ht1, _, hData1, _, _, _, _, hPre1, hMP_iff, hMPs6, _, _, _, hPostRet⟩
        · rw [isQueryBoundP_query_bind_iff] at hQB
          have hqPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn trivial); omega
        · rw [isQueryBoundP_query_bind_iff] at hQB
          let a0 : W.Range (.inr (.inl sqL)) :=
            smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
          have ha0Hon : P_hon (.inr (.inl sqL)) a0 := mprimSessHonestBoth_nonCorr_none (Pt := Pt) sqL
          have hFuelAll : 13 + kNS + (T - c₂.time) = T - c.time := by omega
          rw [← hFuelAll, hAll.ramRunWithin (W := W)] at ho
          have hQBa0 := hQB.2 ⟨a0, ha0Hon⟩; simp only [show isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr (.inr (.inl sqL))) from trivial] at hQBa0
          have hqPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn trivial)
          obtain ⟨out, c', c₀'', hoEq, hMem0'', hData', hTch', hDF', hs7'⟩ :=
            wrapSessFsGuard_honest_support hHonShort
              fuel qP (qG₀ + 1) wP (qSess - 1) hInv2 (by omega) hNH0'' hNC0'' hQBa0 o ho
          exact ⟨out, c', c₀'', hoEq, by rw [mem_support_bind_iff]; exact ⟨⟨a0, ha0Hon⟩, by simp, hMem0''⟩,
            hData', hTch', hDF', hs7'⟩
        · rw [fsGuard_caseC_honest_run_eq hHonShort hQ0 hFA0 hDec hEntry hpc1 ht1 hData1 hPre1 hPostRet,
            mem_support_bind_iff] at ho
          obtain ⟨a, _, hoa⟩ := ho
          obtain ⟨c₂, _, _, hSessInv2, hInv2, hNH0'', hNC0', hQBCont, hRunEq⟩ :=
            fsGuard_caseC_honest_step hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hHonShort
              hqSessInv hMP_iff hMPs6 hPostRet hQB a
          rw [hRunEq] at hoa
          obtain ⟨out, c', c₀'', hoEq, hMem0'', hData', hTch', hDF', hs7'⟩ :=
            wrapSessFsGuard_honest_support hHonShort
              fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q'))).length) else wP)
              (if isMPrim then qSess else qSess - 1) hInv2 hSessInv2 hNH0'' hNC0' hQBCont o hoa
          exact ⟨out, c', c₀'', hoEq, by rw [mem_support_bind_iff]; exact ⟨a, by simp, hMem0''⟩,
            hData', hTch', hDF', hs7'⟩
      · have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        obtain ⟨hLt, hFuelEq, hCls⟩ := fsGuard_nonQuery_classify_of_inv (postRev := postRev) hT hInv hH hNoQ
        rw [hFuelEq] at ho
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hB'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, _, hdata', hDF', _, _, _, _, hTch', _, _, hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · simp only [ramRunWithin, hSt1, hSt0, pure_bind] at hQB ho ⊢
          obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan (by rw [hSt0]; simp [supportAnsAt]) hpc' hB'
          rw [← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort hFuelLe hFlat'] at ho
          exact wrapSessFsGuard_honest_support hHonShort fuel qP qG₀ wP qSess hInv' (by have := hB'.2.2.2.2.2.2.2.2.1; omega) hNH0' hNC0' hQB o ho
        · simp only [ramRunWithin, hSt1, hSt0, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho ⊢
          exact ⟨out, c', c₀', ho, rfl, hdata', hTch', hDF' hInv.hDF, by have := hInv.hs7Le; omega⟩
        · simp only [ramRunWithin, hSt1, hSt0, bind_assoc, pure_bind, simulateQ_bind, restrictAnsPred,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hQB ho ⊢
          rw [mem_support_bind_iff] at ho; obtain ⟨v, _, hov⟩ := ho
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
              OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB
          have hQBv := hQB.2 v; simp only [isSessDomain, ↓reduceIte] at hQBv
          obtain ⟨hpc', hB'⟩ := hRelV v
          obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan (mem_supportAnsAt_rand hSt0 v) hpc' hB'
          rw [← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort hFuelLe hFlat'] at hov
          obtain ⟨out, c', c₀'', hoEq, hMem0'', hData', hTch', hDF', hs7'⟩ :=
            wrapSessFsGuard_honest_support hHonShort fuel qP qG₀ wP qSess hInv' (by have := hB'.2.2.2.2.2.2.2.2.1; omega) hNH0' hNC0' hQBv o hov
          exact ⟨out, c', c₀'', hoEq, by rw [mem_support_bind_iff]; exact ⟨v, by simp, hMem0''⟩, hData', hTch', hDF', hs7'⟩

/-- **Exact `s7`-Tracked Honest-Distribution Transport (`wrapSessFsGuard_honest_exact`):**
under `MPrimSessHonestBoth ℓ`, agrees identically with `trackCorrFlag initCorr` on `p₀`. -/
private theorem wrapSessFsGuard_honest_exact
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a → ShortAnsAt (FsW Pt ℓ) (FsAnsW Pt ℓ nAns) q a) :
    ∀ (fuel qP qG₀ wP qSess : ℕ) (initCorr : Bool) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      FsCfgInv w nIO qP c c₀ → c.touched = c₀.touched →
      c.data.regs s7 = (if initCorr then 1 else 0) → c.data.regs s6 + qSess ≤ 1 →
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀ →
      (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isSessDomain qSess →
      (initCorr = false ∨
        (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
          (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isNonCorrSessDomain 0) →
      simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
        ((fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
          ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c.time) c) =
      (fun (o, corr') => o.map (fun (out, c₀') => ((out, ⟨c₀'.data, c₀'.touched⟩), corr'))) <$>
        trackCorrFlag initCorr
          (simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
            (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ fuel c₀))
  | 0, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, qSess, initCorr, c, c₀, hInv, hTchEq, hs7Eq, hqSessInv, hH, hCan, hQB, hNoNC => by
      let W := FsW Pt ℓ; let ansW := FsAnsW Pt ℓ nAns; let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
      let p := wrapSessFsGuardProg w p₀ postRev
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · obtain ⟨ptr, len, outR, outLen, hQ0⟩ := hIsQ
        obtain ⟨q0, hPre0Q, hFA0, _, _, _, _, hDec, hStep0Ans, hCases⟩ :=
          fsGuard_query_classify hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hQ0 hInv hH hCan
        have hRun0Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon) hQ0 hPre0Q hFA0 hDec
          (fun a ha => let h := hStep0Ans a (hHonShort q0 a ha); ⟨h.1, h.2.1, h.2.2.1⟩) fuel
        rw [hRun0Eq] at hQB hNoNC ⊢
        rcases hCases with ⟨hs6NZ, ⟨sq, rfl⟩, _⟩ | ⟨_, hs7NZ, sqL, rfl, _⟩ |
          ⟨kEntry, isMPrim, isCorr, c₁, hEntry, hpc1, ht1, _, hData1, _, _, _, _, hPre1, hMP_iff, hMPs6, _, _, _, hPostRet⟩
        · rw [isQueryBoundP_query_bind_iff] at hQB
          have hqPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn trivial); omega
        · rcases hNoNC with rfl | hNC0
          · exact absurd hs7Eq hs7NZ
          · rw [isQueryBoundP_query_bind_iff] at hNC0
            exact absurd (hNC0.1.resolve_left (fun hn => hn trivial)) (by decide)
        · rw [simulateQ_map, fsGuard_caseC_honest_run_eq hHonShort hQ0 hFA0 hDec hEntry hpc1 ht1 hData1 hPre1 hPostRet,
            map_bind, trackCorrFlag_bind]
          have hTrQ : trackCorrFlag (P := P_hon) initCorr
              (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                OracleComp (unifSpec + specAnsPred W P_hon) { a : W.Range q0 // P_hon q0 a }) =
              (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                OracleComp (unifSpec + specAnsPred W P_hon) { a : W.Range q0 // P_hon q0 a }) >>= fun a =>
                pure (a, nextCorrOf initCorr q0 a.val) := by
            rcases q0 with mp | (sqL | party)
            · simp [trackCorrFlag, trackCorrFlagStep, nextCorrOf]
            · simp [trackCorrFlag, trackCorrFlagStep, nextCorrOf]
            · simp only [trackCorrFlag, trackCorrFlagStep, nextCorrOf, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc,
                Function.comp_apply, pure_bind]
              refine bind_congr fun a => by cases hS : a.val.isSome <;> cases initCorr <;> simp
          rw [hTrQ, bind_assoc, map_bind]
          refine bind_congr fun a => ?_
          rw [pure_bind]; dsimp only
          obtain ⟨c₂, hTch2Eq, hs7_2Exact, hSessInv2, hInv2, hNH0'', hNC0', hQBCont, hRunEq⟩ :=
            fsGuard_caseC_honest_step hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hHonShort
              hqSessInv hMP_iff hMPs6 hPostRet hQB a
          let nextCorr := nextCorrOf initCorr q0 a.val
          let bitsA := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
          let nwA := wordsFor w (c₀.data.regs len)
          let c₀' := fsQNextCfg w c₀ (c₀.data.regs ptr) nwA (c₀.data.regs outR) outLen bitsA
          have hNoNC2 : nextCorr = false ∨
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isNonCorrSessDomain 0 := by
            rcases q0 with pq | (sqL | party)
            · rcases hNoNC with rfl | hNC0
              · exact Or.inl rfl
              · rw [isQueryBoundP_query_bind_iff] at hNC0
                exact Or.inr (by simpa [isNonCorrSessDomain, c₀', bitsA, nwA, fsQNextCfg] using hNC0.2 a)
            · rcases hNoNC with rfl | hNC0
              · exact Or.inl rfl
              · rw [isQueryBoundP_query_bind_iff] at hNC0
                exact absurd (hNC0.1.resolve_left (fun hn => hn trivial)) (by decide)
            · rw [isQueryBoundP_query_bind_iff] at hQB
              have hqPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn trivial)
              have hMPF : isMPrim = false := Bool.eq_false_iff.2 fun h => by obtain ⟨_, hP⟩ := hMP_iff.mp h; cases hP
              have hqs1 : qSess = 1 := by have := hMPs6 hMPF; omega
              exact Or.inr (isQueryBoundP_nonCorr_of_sess0 _ (by simpa [hMPF, hqs1] using hQBCont))
          rw [hRunEq, ← simulateQ_map]
          exact wrapSessFsGuard_honest_exact hHonShort
            fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
            (if isMPrim then wP + (nwA + (packBits w bitsA).length) else wP)
            (if isMPrim then qSess else qSess - 1) nextCorr hInv2 (hTch2Eq hTchEq) (hs7_2Exact initCorr hs7Eq)
            hSessInv2 hNH0'' hNC0' hQBCont hNoNC2
      · have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        obtain ⟨hLt, hFuelEq, hCls⟩ := fsGuard_nonQuery_classify_of_inv (postRev := postRev) hT hInv hH hNoQ
        rw [hFuelEq]
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hB'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, _, hdata', _, _, _, _, _, _, hTchEq', _, hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan (by rw [hSt0]; simp [supportAnsAt]) hpc' hB'
          simp only [ramRunWithin, hSt1, hSt0, pure_bind] at hQB hNoNC ⊢
          rw [simulateQ_map, ← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort hFuelLe hFlat', ← simulateQ_map]
          exact wrapSessFsGuard_honest_exact hHonShort fuel qP qG₀ wP qSess initCorr hInv'
            (hB'.2.2.2.2.2.2.2.1 hTchEq) (hB'.2.2.2.2.2.2.2.2.2.trans hs7Eq)
            (by have := hB'.2.2.2.2.2.2.2.2.1; omega) hNH0' hNC0' hQB hNoNC
        · simp only [ramRunWithin, hSt1, hSt0, pure_bind, map_pure, simulateQ_pure,
            trackCorrFlag_pure, Option.map_some, proj8, hdata', hTchEq' hTchEq, hs7', hs7Eq]
          cases initCorr <;> rfl
        · simp only [ramRunWithin, hSt1, hSt0, bind_assoc, pure_bind, map_bind, simulateQ_bind,
            restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hQB hNoNC ⊢
          rw [trackCorrFlag_bind]
          have hTrInl : trackCorrFlag (P := P_hon) initCorr
              (query (spec := unifSpec + specAnsPred W P_hon) (.inl m) : OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) =
              (query (spec := unifSpec + specAnsPred W P_hon) (.inl m) : OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>=
                fun v => pure (v, initCorr) := by simp [trackCorrFlag, trackCorrFlagStep]
          rw [hTrInl, bind_assoc, map_bind]
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
              OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB
          refine bind_congr fun v => ?_
          rw [pure_bind]; dsimp only
          have hQBv := hQB.2 v; simp only [isSessDomain, ↓reduceIte] at hQBv
          have hNoNCv : initCorr = false ∨
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel (f₀ v))).IsQueryBoundP isNonCorrSessDomain 0 := by
            rcases hNoNC with hI0 | hNC0
            · exact Or.inl hI0
            · change OracleComp.IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
                  OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hNC0
              rw [isQueryBoundP_query_bind_iff] at hNC0
              exact Or.inr (by simpa [isNonCorrSessDomain] using hNC0.2 v)
          have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩
          obtain ⟨hpc', hB'⟩ := hRelV v
          obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan hMem0 hpc' hB'
          rw [simulateQ_map, ← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort hFuelLe hFlat', ← simulateQ_map]
          exact wrapSessFsGuard_honest_exact hHonShort fuel qP qG₀ wP qSess initCorr hInv'
            (hB'.2.2.2.2.2.2.2.1 hTchEq) (hB'.2.2.2.2.2.2.2.2.2.trans hs7Eq)
            (by have := hB'.2.2.2.2.2.2.2.2.1; omega) hNH0' hNC0' hQBv hNoNCv

/-- **Hardware `SmFsGuardedShort` Theorem for `wrapSessFsGuardProg`:**
holds on ALL short answers `≤ mprimAnsBudget ℓ` / `≤ nAns`, guaranteeing that once `s7 = 1`,
`wrapSessFsGuardProg` never issues any non-`corr` `SessGA` query. -/
private theorem wrapSessFsGuard_smFsGuardedShort :
    let postG : Option (List Bool × RAMCfg (r + 8)) → Bool → Prop := fun o corr' =>
      match o with
      | none => False
      | some (out, c') => out = [] ∨ (RAMDataFits w c'.data ∧ c'.data.regs s7 = if corr' then 1 else 0)
    ∀ (fuel qP qG₀ wP : ℕ) (corr : Bool) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      FsCfgInv w nIO qP c c₀ → c.data.regs s7 = (if corr then 1 else 0) →
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S (FsAnsW Pt ℓ nAns) memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere (FsW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ (FsAnsW Pt ℓ nAns) fuel c₀ →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG corr
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none (wrapSessFsGuardProg w p₀ postRev) T (T - c.time) c)
  | 0, _, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, corr, c, c₀, hInv, hs7Eq, hH, hCan => by
      let W := FsW Pt ℓ; let ansW := FsAnsW Pt ℓ nAns; let p := wrapSessFsGuardProg w p₀ postRev
      let postG : Option (List Bool × RAMCfg (r + 8)) → Bool → Prop := fun o corr' =>
        match o with | none => False | some (out, c') => out = [] ∨ (RAMDataFits w c'.data ∧ c'.data.regs s7 = if corr' then 1 else 0)
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · obtain ⟨ptr, len, outR, outLen, hQ0⟩ := hIsQ
        obtain ⟨q0, _, hFA0, _, _, _, _, hDec, _, hCases⟩ :=
          fsGuard_query_classify hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hQ0 hInv hH hCan
        rcases hCases with ⟨_, _, c₁, hEntry, hpc1, ht1, _, _, _, hTimeAb⟩ |
          ⟨_, _, sqL, _, kNS, c₂, hAll, ht2, ht2T, _, hs7_2, hInv2, hNH0'', hNC0''⟩ |
          ⟨kEntry, isMPrim, isCorr, c₁, hEntry, hpc1, ht1, _, hData1, _, _, _, _, hPre1, hMP_iff, _, hCorrIff, hNonCorrS7, _, hPostRet⟩
        · have hFuelAb : 8 + (T - c.time - 8) = T - c.time := by omega
          rw [← hFuelAb, hEntry.ramRunWithin (W := W), abortStub_ramRunWithin (W := W)
            (by simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 0) (by decide))
            (by simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 1) (by decide))
            hpc1 (by omega) hTimeAb]
          exact Or.inl rfl
        · have hFuelAll : 13 + kNS + (T - c₂.time) = T - c.time := by omega
          rw [← hFuelAll, hAll.ramRunWithin (W := W)]
          exact wrapSessFsGuard_smFsGuardedShort
            fuel qP (qG₀ + 1) wP corr hInv2 (hs7_2.trans hs7Eq) hNH0'' hNC0''
        · have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => congrFun (congrArg RAMData.regs hData1) j
          have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1
          have hTramp13 : p[c₁.pc]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
            rw [hpc1]; exact wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 (j := 13) (by decide)
          have hFuelE : kEntry + (T - c₁.time) = T - c.time := by omega
          have hFuel1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          rw [← hFuelE, hEntry.ramRunWithin (W := W), hFuel1, ramRunWithin,
            ramStepWithin_query_eq (W := W) (T := T) hTramp13
              (by rw [hReg1]; exact hPre1) (by rw [hReg1, hReg1]; exact hFA0) (by rw [hMem1, hReg1, hReg1]; exact hDec),
            bind_assoc, smFsGuardedShort_query_bind_iff]
          have hStepCont : ∀ (a : W.Range q0) (nextCorr : Bool),
              ShortAnsAt W ansW q0 a → nextCorr = nextCorrOf corr q0 a →
              SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG nextCorr
                ((have bits := BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q')
                  have ws := packBits w bits
                  have nw := wordsFor w (c₁.data.regs (emb8 len))
                  if Fits w bits.length ∧ Fits w (c₁.data.regs (emb8 outR) + ws.length) then
                    have c' : RAMCfg (r + 8) := fsQNextCfg w c₁ (c₁.data.regs (emb8 ptr)) nw (c₁.data.regs (emb8 outR)) (emb8 outLen) bits
                    if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
                  else pure RAMStep.fault) >>= fun st =>
                    match st with
                    | RAMStep.next c' => ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c'
                    | RAMStep.halt out c' => pure (some (out, c'))
                    | RAMStep.fault => pure none) := by
            intro a nextCorr ha hNC
            obtain ⟨hFitBits, hFitOut, _, ht1', kRet, c₂, hExecR, ht2Eq, _, _, _, _, _, hs7_2Exact, hInv2, hNH0'', hNC0'⟩ := hPostRet a ha
            dsimp only [fsQNextCfg]; rw [hReg1, hReg1, hReg1]
            simp only [hFitBits, hFitOut, and_self, ↓reduceIte,
              show c₁.time + 1 + wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length ≤ T from ht1', pure_bind]
            have hFuelRet : kRet + (T - c₁.time - 1 - kRet) = T - c₁.time - 1 := by dsimp only [fsQNextCfg] at ht2Eq; omega
            rw [← hFuelRet, hExecR.ramRunWithin (W := W)]
            have hFlat2 := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev)
              hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel (if isMPrim then qP + 1 else qP) 0 (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length) else wP)
              hInv2 (Nat.zero_le _) hNH0'' hNC0').1
            exact smFsGuardedShort_ramRunWithin_mono_fuel (by dsimp only [fsQNextCfg] at ht2Eq; omega : T - c₂.time ≤ T - c₁.time - 1 - kRet) hFlat2
              (wrapSessFsGuard_smFsGuardedShort
                fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
                (if isMPrim then wP + (wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length) else wP)
                nextCorr hInv2 (hNC ▸ hs7_2Exact corr hs7Eq) hNH0'' hNC0')
          dsimp only at hStepCont
          cases hq0 : q0 with
          | inl mp =>
              intro a ha; subst hq0; dsimp only
              convert hStepCont a corr ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) mp a).2 ha) rfl using 2
              funext st; cases st <;> rfl
          | inr sq =>
              cases sq with
              | inl sqL =>
                  subst hq0
                  have hMPF : isMPrim = false := Bool.eq_false_iff.2 fun h => by obtain ⟨_, hp⟩ := hMP_iff.mp h; cases hp
                  have hCF : isCorr = false := Bool.eq_false_iff.2 fun h => by obtain ⟨_, hp⟩ := hCorrIff.mp h; cases hp
                  have hCorrF : corr = false := by have h0 := hNonCorrS7 hMPF hCF; rw [hs7Eq] at h0; cases corr; rfl; simp at h0
                  refine ⟨hCorrF, fun a ha => ?_⟩; dsimp only
                  convert hStepCont a false ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inl sqL) a).2 ha) hCorrF.symm using 2
                  funext st; cases st <;> rfl
              | inr P =>
                  intro a ha; subst hq0; dsimp only
                  convert hStepCont a (corr || a.isSome) ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inr P) a).2 ha) rfl using 2
                  funext st; cases st <;> rfl
      · have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        obtain ⟨hLt, hFuelEq, hCls⟩ := fsGuard_nonQuery_classify_of_inv (postRev := postRev) hT hInv hH hNoQ
        rw [hFuelEq]
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hB'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, _, _, hDF', _, _, _, _, _, _, _, hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · simp only [ramRunWithin, hSt1, pure_bind]
          obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan (by rw [hSt0]; simp [supportAnsAt]) hpc' hB'
          exact smFsGuardedShort_ramRunWithin_mono_fuel hFuelLe hFlat'
            (wrapSessFsGuard_smFsGuardedShort fuel qP qG₀ wP corr hInv' (hB'.2.2.2.2.2.2.2.2.2.trans hs7Eq) hNH0' hNC0')
        · simp only [ramRunWithin, hSt1, pure_bind]; exact Or.inr ⟨hDF' hInv.hDF, hs7'.trans hs7Eq⟩
        · simp only [ramRunWithin, hSt1, bind_assoc, pure_bind]; intro v
          obtain ⟨hpc', hB'⟩ := hRelV v
          obtain ⟨hInv', hNH0', hNC0', hFlat', hFuelLe⟩ := fsGuard_nonQuery_step_pack (postRev := postRev)
            hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hInv hLt hNoQ hH hCan (mem_supportAnsAt_rand hSt0 v) hpc' hB'
          exact smFsGuardedShort_ramRunWithin_mono_fuel hFuelLe hFlat'
            (wrapSessFsGuard_smFsGuardedShort fuel qP qG₀ wP corr hInv' (hB'.2.2.2.2.2.2.2.2.2.trans hs7Eq) hNH0' hNC0')

end FsGuardCore

/-! ## §6. Public `evalRAMPhase` Wrappers -/

section PublicEvalRAMPhaseWrappers

private theorem evalRAMPhase_eq_map_ramRunWithin {Pt : Type} [BitCodec Pt]
    {ℓ r w T₀ : ℕ} {p₀ : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad₀ : ramLoad w snap bs = some c₀) :
    simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ snap bs) =
    (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsPred (spec := FsW Pt ℓ) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := FsW Pt ℓ) w RAMMacros.none p₀ T₀ T₀ c₀) := by
  unfold evalRAMPhase ramRunPhase; rw [hLoad₀]; dsimp only
  rw [simulateQ_bind, map_eq_bind_pure_comp]; exact bind_congr fun o => by cases o <;> simp [simulateQ_pure]

/-- Shared prologue-dispatch initializer for all four `wrapSessFsGuard_evalRAMPhase_*` wrappers. -/
private theorem wrapSessFsGuard_evalRAMPhase_init {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ} (hwLo : 64 ≤ w) (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Le : snap.data.regs s7 ≤ 1)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S_mem (FsAnsW Pt ℓ nAns) memOK post (proj8 snap) (BitCodec.encode gq)) :
    ∃ (c₀ : RAMCfg r) (c : RAMCfg (r + 8)) (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      ramLoad w (proj8 snap) (BitCodec.encode gq) = some c₀ ∧
      ramRunHaltsFlat (FsW Pt ℓ) w p₀ T₀ Q S_mem (FsAnsW Pt ℓ nAns) memOK post T₀ 0 0 0 c₀ ∧
      ramLoad w snap (BitCodec.encode gq) = some c ∧
      c.queries ≤ Q ∧ steps + (T - steps) = T ∧
      PureExec w T S_mem memOK (wrapSessFsGuardProg w p₀ postRev) steps c c₁ ∧
      c₁.touched = c₀.touched ∧ c₁.data.regs s6 = 0 ∧ c₁.data.regs s7 = snap.data.regs s7 ∧
      c₁.time = steps ∧ FsCfgInv w nIO 0 c₁ c₀ := by
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hFlat0
  obtain ⟨c, hLoad, _, _, hq, htch, hdata, _⟩ := ramLoad_proj8_pair hLoad₀
  have hInit0 : 1 ≤ T₀ ∧ c₀.queries ≤ Q ∧ c₀.touched.card ≤ S_mem ∧ memOK c₀.touched := by
    cases hT0 : T₀ with | zero => rw [hT0] at hRun₀; exact False.elim hRun₀ | succ _ =>
      rw [hT0] at hRun₀; exact ⟨by omega, hRun₀.2.1, hRun₀.2.2.1, hRun₀.2.2.2.1⟩
  obtain ⟨hT0Pos, hq0, hs0, hm0⟩ := hInit0
  obtain ⟨steps, c₁, hStepsLe, eProl, hpc1, ht1, hq1, htch1, hdata1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := T) (S_mem := S_mem) (memOK := memOK)
      hwLo (fun j hj => wrapSessFsGuardProg_getElem?_prol p₀ postRev hj)
      hLoad hDF (by omega) (htch ▸ hs0) (htch ▸ hm0)
  have hNotRev : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with | false => rfl | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  simp only [hNotRev, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hC0F : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; exact ⟨rfl, rfl, rfl⟩
  exact ⟨c₀, c, steps, c₁, hLoad₀, hRun₀, hLoad, by omega, Nat.add_sub_cancel' (by omega),
    eProl, htch1.trans htch, hs6_1, hs7_1, ht1,
    ⟨by omega, hdata1.trans hdata, hDF1, by omega, (htch1.trans htch) ▸ Finset.Subset.refl _,
     by omega, by omega, by omega, by rw [ht1, hC0F.2.1, hs6_1]; simp only [↓reduceIte]; omega⟩⟩

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_haltsFlat_and_canon` on `gq ≠ revealDhSecrets`. -/
theorem wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Le : snap.data.regs s7 ≤ 1)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq)) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    let post' : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun out snap' tU qP' qG' wP' =>
        qG' ≤ 1 ∧
        ((out = [] ∧ ∃ out_e snap₀_e tU₀ qP_e qG_e wP_e,
            qP' ≤ qP_e ∧ wP' ≤ wP_e ∧ tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
            post out_e snap₀_e tU₀ qP_e qG_e wP_e) ∨
         (∃ snap₀' tU₀ qG₀,
            proj8Data snap'.data = snap₀'.data ∧ snap'.touched ⊆ snap₀'.touched ∧
            tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧ post out snap₀' tU₀ qP' qG₀ wP' ∧
            RAMDataFits w snap'.data ∧ snap'.data.regs s7 ≤ 1))
    RAMPhaseHaltsFlat W w p T Q S_mem ansW memOK post' snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW snap (BitCodec.encode gq) := by
  intro W ansW p post'
  obtain ⟨c₀, c, steps, c₁, hLoad₀, hRun₀, hLoad, hqC, hFuelEq, eProl, _, _, _, ht1, hInv1⟩ :=
    wrapSessFsGuard_evalRAMPhase_init (postRev := postRev) hwLo hT hDF hs7Le hNeRev hFlat0
  have hMain := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub T₀ 0 0 0 0 hInv1 (Nat.zero_le _) hRun₀ (hCan0 c₀ hLoad₀)
  have hR := pureExec_ramRunHaltsFlat_fg eProl hqC (ht1 ▸ hMain.1)
  rw [hFuelEq] at hR
  refine ⟨⟨c, hLoad, hR⟩, fun c' hL' => ?_⟩
  rw [hLoad] at hL'; cases hL'
  have hC := eProl.ramCanonQueriesWhere (ht1 ▸ hMain.2)
  rwa [hFuelEq] at hC

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_honest_support` on `gq ≠ revealDhSecrets`. -/
theorem wrapSessFsGuard_evalRAMPhase_honest_support {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Le : snap.data.regs s7 ≤ 1)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq))
    (hQB : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
        (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq))),
      ∃ snap₀',
        (pr.1, snap₀') ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq))) ∧
        proj8Data pr.2.data = snap₀'.data ∧ pr.2.touched ⊆ snap₀'.touched ∧
        RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 ≤ 1 := by
  intro W p pr hpr
  obtain ⟨c₀, c, steps, c₁, hLoad₀, hRun₀, hLoad, _, hFuelEq, eProl, _, hs6_1, _, ht1, hInv1⟩ :=
    wrapSessFsGuard_evalRAMPhase_init (postRev := postRev) hwLo hT hDF hs7Le hNeRev hFlat0
  have hEval0 := evalRAMPhase_eq_map_ramRunWithin (Pt := Pt) (ℓ := ℓ) (T₀ := T₀) (p₀ := p₀) hLoad₀
  rw [hEval0] at hQB
  unfold evalRAMPhase ramRunPhase at hpr; rw [hLoad] at hpr; dsimp only at hpr
  have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps); rw [hFuelEq] at hRW
  rw [hRW, simulateQ_bind, mem_support_bind_iff] at hpr
  obtain ⟨o, ho, hprEq⟩ := hpr
  obtain ⟨out, c', c₀', rfl, hc0Mem, hData', hTch', hDF', hs7'⟩ :=
    wrapSessFsGuard_honest_support (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hHonShort
      T₀ 0 0 0 1 hInv1 (by omega) hRun₀ (hCan0 c₀ hLoad₀) ((isQueryBoundP_map_iff _ _).mp hQB) o (ht1 ▸ ho)
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hprEq; subst hprEq
  exact ⟨⟨c₀'.data, c₀'.touched⟩, by rw [hEval0, support_map]; exact ⟨some (out, c₀'), hc0Mem, rfl⟩,
    hData', hTch', hDF', hs7'⟩

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_honest_exact` on `gq ≠ revealDhSecrets`. -/
theorem wrapSessFsGuard_evalRAMPhase_honest_exact {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (initCorr : Bool) {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Eq : snap.data.regs s7 = if initCorr then 1 else 0)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq))
    (hQB : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
        (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1)
    (hNoNC : initCorr = false ∨
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
          (BitCodec.encode gq))).IsQueryBoundP isNonCorrSessDomain 0) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        ((fun pr => ((pr.1, proj8 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
          evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) =
      trackCorrFlag initCorr
        (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq))) := by
  intro W p
  obtain ⟨c₀, c, steps, c₁, hLoad₀, hRun₀, hLoad, _, hFuelEq, eProl, htch1, hs6_1, hs7_1, ht1, hInv1⟩ :=
    wrapSessFsGuard_evalRAMPhase_init (postRev := postRev) hwLo hT hDF (by rw [hs7Eq]; split_ifs <;> omega) hNeRev hFlat0
  have hEval0 := evalRAMPhase_eq_map_ramRunWithin (Pt := Pt) (ℓ := ℓ) (T₀ := T₀) (p₀ := p₀) hLoad₀
  rw [hEval0] at hQB hNoNC ⊢
  have hExact := wrapSessFsGuard_honest_exact (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub hHonShort
    T₀ 0 0 0 1 initCorr hInv1 htch1 (hs7_1.trans hs7Eq) (by omega) hRun₀ (hCan0 c₀ hLoad₀)
    ((isQueryBoundP_map_iff _ _).mp hQB) (hNoNC.imp id fun h => (isQueryBoundP_map_iff _ _).mp h)
  have hNoNone := none_not_mem_support_of_ramRunHaltsFlat hHonShort hRun₀
  let dec : Option ((List Bool × RAMSnapshot r) × Bool) → (List Bool × RAMSnapshot r) × Bool :=
    fun o => match o with | some x => x | none => (([], RAMSnapshot.empty r), false)
  have hLHS : simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
      ((fun pr => ((pr.1, proj8 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
        evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) =
      dec <$> simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        ((fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time) c₁) := by
    unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only
    have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps); rw [hFuelEq] at hRW; rw [hRW, ht1]
    rw [map_bind, simulateQ_bind, simulateQ_map, Functor.map_map, map_eq_bind_pure_comp]
    exact bind_congr fun o => by cases o with
      | none => simp only [dec, map_pure, simulateQ_pure, proj8_empty]; rfl
      | some _ => simp [dec, map_pure, simulateQ_pure]
  rw [hLHS, hExact, trackCorrFlag_map, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_on_support _ _ _ fun pr hpr => ?_
  rcases pr with ⟨o, corr'⟩
  cases o with
  | none => exact absurd (fst_mem_support_of_mem_support_trackCorrFlag hpr) hNoNone
  | some _ => rfl

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_smFsGuardedShort` on `gq ≠ revealDhSecrets`. -/
theorem wrapSessFsGuard_evalRAMPhase_smFsGuardedShort {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (corr : Bool) {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Eq : snap.data.regs s7 = if corr then 1 else 0)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq)) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    SmFsGuardedShort (mprimAnsBudget ℓ) nAns
      (fun pr corr' => pr.1 = [] ∨ (RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = if corr' then 1 else 0))
      corr (evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) := by
  intro W p
  obtain ⟨c₀, c, steps, c₁, hLoad₀, hRun₀, hLoad, _, hFuelEq, eProl, _, _, hs7_1, ht1, hInv1⟩ :=
    wrapSessFsGuard_evalRAMPhase_init (postRev := postRev) hwLo hT hDF (by rw [hs7Eq]; split_ifs <;> omega) hNeRev hFlat0
  have hG := wrapSessFsGuard_smFsGuardedShort (postRev := postRev)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub T₀ 0 0 0 corr hInv1 (hs7_1.trans hs7Eq) hRun₀ (hCan0 c₀ hLoad₀)
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only
  have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps); rw [hFuelEq] at hRW; rw [hRW]
  refine smFsGuardedShort_bind (ht1 ▸ hG) fun o corr' ho => ?_
  cases o with | none => exact False.elim ho | some _ => exact smFsGuardedShort_pure ho

end PublicEvalRAMPhaseWrappers

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
