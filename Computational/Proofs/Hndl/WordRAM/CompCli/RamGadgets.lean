/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public relocation bounds
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux and advHaltSitesAux appear in public bounds
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1

/-!
# Shared Word-RAM Wrapper Gadgets for HNDL CLI Transducers (`RamGadgets`)

Provides lightweight, macro-free Word-RAM program combinators and verified execution lemmas shared
by `HndlHop1Wrap` (wrapping `cliHop1Transducer`) and `HndlKindRam` (wrapping
`haltedKindWideTransducer`) with **zero** edits to existing `WordRAM/**` modules:

1. **8-register embedding & PC shifting (`liftRegs8`, `shiftLift8`, `proj8`):**
   Embeds any `RAMProgram r` into `RAMProgram (r + 8)` with 8 fresh scratch registers `s0..s7` and
   PC offset `off`, transferring `ramRunHaltsAt`, `ramCanonQueriesWhere`, `ramRunWithin`, and tight
   relocation bit-length (`relocPhaseBitsTight`) black-box.
2. **Exact `.revealDhSecrets` & `SM.corr` wire predicates:**
   * `encInRevDh_iff`: `bs.length = 12 ∧ (packBits w bs).headD 0 = 884` iff
     `gq = .inl (.inl .revealDhSecrets)` (on both `BhCliGA S ℓ` and `BhGA S ℓ`).
   * `encOutRevDhBh_eq` (`13` bits, word `1769`) and `encOutRevDhKi_eq` (`11` bits, word `443`).
   * `encSmCorr_iff`: bit-level prefix scan of `BitCodec.encode (i : ℕ)` deciding `SM.corr P`.
3. **In-place prefix-stripper (`shiftPrefixCode`), `.revealDhSecrets` handler (`revDhHandlerCode`),
   and `SM.corr` scanner/refuser (`scanSmCorrCode`, `corrHandlerCode`):**
   All gadgets touch only scratch registers `s0..s7` and low memory `[0 .. wordsFor w nAns]`
   (strictly below `compNatFB nIO < compNatHB nIO`), leaving persistent transducer heap state
   `[HB, hp)` and registers `0..r-1` completely untouched.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  ShortAnsAt bitsToNat evalRAMPhase natFieldBits natToBits packBits packBitsAux
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt
  unpackWords wordBits wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery Setup keyIndSpec)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length unpackWords_length
  wordsFor_zero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. 8-Register Embedding, PC Shifting, and Black-Box Transfer -/

section LiftShift8

/-- Embed `Fin r` into the lower `r` registers of `Fin (r + 8)`. -/
@[expose] def emb8 {r : ℕ} (i : Fin r) : Fin (r + 8) := ⟨i.val, by omega⟩

/-- Eight fresh scratch registers above `0 .. r - 1`. -/
@[expose] def s0 {r : ℕ} : Fin (r + 8) := ⟨r + 0, by omega⟩
@[expose] def s1 {r : ℕ} : Fin (r + 8) := ⟨r + 1, by omega⟩
@[expose] def s2 {r : ℕ} : Fin (r + 8) := ⟨r + 2, by omega⟩
@[expose] def s3 {r : ℕ} : Fin (r + 8) := ⟨r + 3, by omega⟩
@[expose] def s4 {r : ℕ} : Fin (r + 8) := ⟨r + 4, by omega⟩
@[expose] def s5 {r : ℕ} : Fin (r + 8) := ⟨r + 5, by omega⟩
@[expose] def s6 {r : ℕ} : Fin (r + 8) := ⟨r + 6, by omega⟩
@[expose] def s7 {r : ℕ} : Fin (r + 8) := ⟨r + 7, by omega⟩

theorem emb8_injective {r : ℕ} : Function.Injective (emb8 (r := r)) := by
  intro i j h; exact Fin.ext (congrArg (Fin.val : Fin (r + 8) → ℕ) h)

/-- Project `RAMData (r + 8)` back to `RAMData r`. -/
@[expose] def proj8Data {r : ℕ} (d : RAMData (r + 8)) : RAMData r :=
  ⟨fun i => d.regs (emb8 i), d.mem⟩

/-- Project `RAMSnapshot (r + 8)` back to `RAMSnapshot r`. -/
@[expose] def proj8 {r : ℕ} (s : RAMSnapshot (r + 8)) : RAMSnapshot r :=
  ⟨proj8Data s.data, s.touched⟩

theorem proj8_empty (r : ℕ) : proj8 (RAMSnapshot.empty (r + 8)) = RAMSnapshot.empty r := rfl

@[simp] theorem proj8_touched {r : ℕ} (s : RAMSnapshot (r + 8)) :
    (proj8 s).touched = s.touched := rfl

theorem proj8Data_set_emb8 {r : ℕ} (d : RAMData (r + 8)) (i : Fin r) (v : ℕ) :
    proj8Data (d.set (emb8 i) v) = (proj8Data d).set i v := by
  cases d with
  | mk regs mem =>
      simp only [proj8Data, RAMData.set]
      congr 1; funext j
      by_cases h : j = i
      · subst h; simp
      · have hne : emb8 j ≠ emb8 i := fun heq => h (emb8_injective heq)
        simp [Function.update, h, hne]

theorem proj8Data_set_hi {r : ℕ} (d : RAMData (r + 8)) (k : Fin (r + 8)) (hk : r ≤ k.val)
    (v : ℕ) : proj8Data (d.set k v) = proj8Data d := by
  cases d with
  | mk regs mem =>
      simp only [proj8Data, RAMData.set]
      congr 1; funext j
      have hne : emb8 j ≠ k := by
        intro heq; have := congrArg Fin.val heq; dsimp [emb8] at this; omega
      simp [Function.update, hne]

/-- Lift a `RAMCond r` to `RAMCond (r + 8)` via `emb8`. -/
@[expose] def liftCond8 {r : ℕ} : RAMCond r → RAMCond (r + 8)
  | .eq i j => .eq (emb8 i) (emb8 j)
  | .lt i j => .lt (emb8 i) (emb8 j)

/-- Lift a `RAMInstr r` to `RAMInstr (r + 8)` via `emb8` and shift jump/branch PCs by `off`. -/
@[expose] def shiftLiftInstr8 {r : ℕ} (off : ℕ) : RAMInstr r → RAMInstr (r + 8)
  | .const d v => .const (emb8 d) v
  | .copy d s => .copy (emb8 d) (emb8 s)
  | .bin f d i j => .bin f (emb8 d) (emb8 i) (emb8 j)
  | .load d a => .load (emb8 d) (emb8 a)
  | .store a s => .store (emb8 a) (emb8 s)
  | .jump t => .jump (t + off)
  | .branch c t => .branch (liftCond8 c) (t + off)
  | .rand d s => .rand (emb8 d) (emb8 s)
  | .query p l o n => .query (emb8 p) (emb8 l) (emb8 o) (emb8 n)
  | .macro m p l o n => .macro m (emb8 p) (emb8 l) (emb8 o) (emb8 n)
  | .halt p l => .halt (emb8 p) (emb8 l)

/-- Embed a `RAMProgram r` into `RAMProgram (r + 8)` with jump/branch PCs shifted by `off`. -/
@[expose] def shiftLift8 {r : ℕ} (off : ℕ) (p : RAMProgram r) : RAMProgram (r + 8) :=
  p.map (shiftLiftInstr8 off)

/-- Pure register embedding (`off = 0`). -/
abbrev liftRegs8 {r : ℕ} (p : RAMProgram r) : RAMProgram (r + 8) :=
  shiftLift8 0 p

@[simp] theorem shiftLift8_length {r : ℕ} (off : ℕ) (p : RAMProgram r) :
    (shiftLift8 off p).length = p.length := List.length_map _

private theorem natToBits_length_le_add (n off : ℕ) (hoff : off < 128) :
    (natToBits (n + off)).length ≤ (natToBits n).length + 8 := by
  have hLen : ∀ k m, m < 2 ^ k → (natToBits m).length ≤ k := by
    intro k
    induction k with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; simp [natToBits]
    | succ k ih =>
        intro m hm
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons]
            have hdiv : (m' + 1) / 2 < 2 ^ k := by
              rw [Nat.pow_succ] at hm; omega
            exact Nat.succ_le_succ (ih _ hdiv)
  have hPow : ∀ m, m < 2 ^ (natToBits m).length := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons, Nat.pow_succ]
            have hlt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
            have hrec := ih _ hlt
            omega
  refine hLen ((natToBits n).length + 8) (n + off) ?_
  have hn := hPow n
  have h28 : 128 ≤ 2 ^ 7 := by decide
  have h1 : 2 ^ (natToBits n).length ≥ 1 := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_add]
  have h256 : (2 : ℕ) ^ 8 = 256 := by decide
  rw [h256]
  omega

theorem natFieldBits_add_le {t off : ℕ} (hoff : off < 128) :
    natFieldBits (t + off) ≤ natFieldBits t + 16 := by
  unfold natFieldBits
  have h := natToBits_length_le_add t off hoff
  omega

theorem shiftLiftInstr8_bits_le {r : ℕ} {off : ℕ} (hoff : off < 128) (i : RAMInstr r) :
    ramInstrBits (shiftLiftInstr8 off i) ≤ ramInstrBits i + 16 := by
  cases i with
  | jump t =>
      dsimp only [shiftLiftInstr8, ramInstrBits]
      have h := natFieldBits_add_le (t := t) hoff; omega
  | branch c t =>
      cases c <;>
        (dsimp only [shiftLiftInstr8, liftCond8, ramInstrBits, emb8]
         have h := natFieldBits_add_le (t := t) hoff; omega)
  | _ => dsimp only [shiftLiftInstr8, ramInstrBits, emb8]; omega

theorem shiftLiftInstr8_bits_zero {r : ℕ} (i : RAMInstr r) :
    ramInstrBits (shiftLiftInstr8 0 i) = ramInstrBits i := by
  cases i with
  | branch c t => cases c <;> rfl
  | _ => rfl

theorem shiftLift8_instrSum_le {r : ℕ} {off : ℕ} (hoff : off < 128) (p : RAMProgram r) :
    ((shiftLift8 off p).map ramInstrBits).sum ≤ (p.map ramInstrBits).sum + 16 * p.length := by
  induction p with
  | nil => simp [shiftLift8]
  | cons i rest ih =>
      simp only [shiftLift8, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have hi := shiftLiftInstr8_bits_le hoff i
      omega

theorem liftRegs8_instrSum {r : ℕ} (p : RAMProgram r) :
    ((liftRegs8 p).map ramInstrBits).sum = (p.map ramInstrBits).sum := by
  unfold liftRegs8 shiftLift8
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => shiftLiftInstr8_bits_zero i

theorem shiftLift8_querySites_len {r : ℕ} (off : ℕ) :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc (shiftLift8 off p)).length = (advQuerySitesAux pc p).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := shiftLift8_querySites_len off (pc + 1) rest
      cases i <;> simp [shiftLift8, shiftLiftInstr8, advQuerySitesAux] at ih ⊢ <;> exact ih

theorem shiftLift8_haltSites_len {r : ℕ} (off : ℕ) :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advHaltSitesAux pc (shiftLift8 off p)).length = (advHaltSitesAux pc p).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := shiftLift8_haltSites_len off (pc + 1) rest
      cases i <;> simp [shiftLift8, shiftLiftInstr8, advHaltSitesAux] at ih ⊢ <;> exact ih

theorem advQuerySitesAux_append {r : ℕ} :
    ∀ (pc : ℕ) (p q : RAMProgram r),
      (advQuerySitesAux pc (p ++ q)).length =
        (advQuerySitesAux pc p).length + (advQuerySitesAux (pc + p.length) q).length
  | _, [], _ => by simp [advQuerySitesAux]
  | pc, i :: rest, q => by
      have ih := advQuerySitesAux_append (pc + 1) rest q
      have hlen : pc + 1 + rest.length = pc + (i :: rest).length := by simp; omega
      rw [hlen] at ih
      cases i <;> simp [advQuerySitesAux, ih]; omega

theorem advHaltSitesAux_append {r : ℕ} :
    ∀ (pc : ℕ) (p q : RAMProgram r),
      (advHaltSitesAux pc (p ++ q)).length =
        (advHaltSitesAux pc p).length + (advHaltSitesAux (pc + p.length) q).length
  | _, [], _ => by simp [advHaltSitesAux]
  | pc, i :: rest, q => by
      have ih := advHaltSitesAux_append (pc + 1) rest q
      have hlen : pc + 1 + rest.length = pc + (i :: rest).length := by simp; omega
      rw [hlen] at ih
      cases i <;> simp [advHaltSitesAux, ih]; omega

theorem advQuerySitesAux_len_shift {r : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc₁ p).length = (advQuerySitesAux pc₂ p).length
  | _, _, [] => rfl
  | pc₁, pc₂, i :: rest => by
      have ih := advQuerySitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases i <;> simp [advQuerySitesAux, ih]

theorem advHaltSitesAux_len_shift {r : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (p : RAMProgram r),
      (advHaltSitesAux pc₁ p).length = (advHaltSitesAux pc₂ p).length
  | _, _, [] => rfl
  | pc₁, pc₂, i :: rest => by
      have ih := advHaltSitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases i <;> simp [advHaltSitesAux, ih]

theorem liftRegs8_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 248) (p : RAMProgram r) :
    relocPhaseBitsTight (liftRegs8 p) ≤ relocPhaseBitsTight p + 20 := by
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  unfold relocPhaseBitsTight ramProgramBits
  rw [shiftLift8_length, liftRegs8_instrSum, shiftLift8_querySites_len, shiftLift8_haltSites_len]
  omega

theorem prepend_shiftLift8_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 248)
    (pre : RAMProgram (r + 8)) (hPreLen : pre.length < 128) (p : RAMProgram r) :
    relocPhaseBitsTight (pre ++ shiftLift8 pre.length p) ≤
      relocPhaseBitsTight p + 16 * p.length + (pre.map ramInstrBits).sum +
        443 * pre.length + 4929 * (advQuerySitesAux 0 pre).length +
        1409 * (advHaltSitesAux 0 pre).length + 40 := by
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hLenF : natFieldBits (pre.length + p.length) ≤ natFieldBits p.length + 16 := by
    rw [Nat.add_comm]; exact natFieldBits_add_le hPreLen
  have hSum := shiftLift8_instrSum_le hPreLen p
  have hQ : (advQuerySitesAux 0 (pre ++ shiftLift8 pre.length p)).length =
      (advQuerySitesAux 0 pre).length + (advQuerySitesAux 0 p).length := by
    rw [advQuerySitesAux_append, advQuerySitesAux_len_shift (0 + pre.length) 0,
      shiftLift8_querySites_len]
  have hH : (advHaltSitesAux 0 (pre ++ shiftLift8 pre.length p)).length =
      (advHaltSitesAux 0 pre).length + (advHaltSitesAux 0 p).length := by
    rw [advHaltSitesAux_append, advHaltSitesAux_len_shift (0 + pre.length) 0,
      shiftLift8_haltSites_len]
  unfold relocPhaseBitsTight ramProgramBits
  simp only [List.length_append, shiftLift8_length, List.map_append, List.sum_append]
  rw [hQ, hH]
  omega

/-- Project `RAMData (r + 8)` to `RAMData r`, zeroing memory addresses `≥ B`. -/
@[expose] def proj8LtData {r : ℕ} (B : ℕ) (d : RAMData (r + 8)) : RAMData r :=
  ⟨fun i => d.regs (emb8 i), fun a => if a < B then d.mem a else 0⟩

/-- Project `RAMSnapshot (r + 8)` to `RAMSnapshot r`, restricting memory and `touched` to `< B`. -/
@[expose] def proj8Lt {r : ℕ} (B : ℕ) (s : RAMSnapshot (r + 8)) : RAMSnapshot r :=
  ⟨proj8LtData B s.data, s.touched.filter (· < B)⟩

theorem proj8Lt_empty (r B : ℕ) : proj8Lt B (RAMSnapshot.empty (r + 8)) = RAMSnapshot.empty r := by
  unfold proj8Lt proj8LtData RAMSnapshot.empty
  congr 1
  congr 1; funext a; split_ifs <;> rfl

@[simp] theorem proj8Lt_touched {r : ℕ} (B : ℕ) (s : RAMSnapshot (r + 8)) :
    (proj8Lt B s).touched = s.touched.filter (· < B) := rfl

theorem proj8Lt_touched_lt {r : ℕ} (B : ℕ) (s : RAMSnapshot (r + 8)) :
    ∀ a ∈ (proj8Lt B s).touched, a < B := fun _ ha => (Finset.mem_filter.mp ha).2

/-- Lockstep configuration relation between a wrapped `(r + 8)`-register config (preserving
scratch registers `hiRegs`, upper memory `hiMem` on `≥ B`, and upper touched cells `hiTch ⊆ [B, ∞)`)
and an inner `r`-register config operating strictly below `B`. -/
@[expose] def CfgLiftLtRel {r : ℕ} (B off Δt : ℕ) (hiRegs : Fin (r + 8) → ℕ)
    (hiMem : ℕ → ℕ) (hiTch : Finset ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) : Prop :=
  c.pc = c₀.pc + off ∧
  (∀ i : Fin r, c.data.regs (emb8 i) = c₀.data.regs i) ∧
  (∀ k : Fin (r + 8), r ≤ k.val → c.data.regs k = hiRegs k) ∧
  (∀ a < B, c.data.mem a = c₀.data.mem a) ∧
  (∀ a, B ≤ a → c.data.mem a = hiMem a) ∧
  c.time = c₀.time + Δt ∧
  c.queries = c₀.queries ∧
  c.touched = c₀.touched ∪ hiTch

private theorem dropLast_instrSum_le {r : ℕ} (p : RAMProgram r) :
    (p.dropLast.map ramInstrBits).sum ≤ (p.map ramInstrBits).sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l'), List.map_cons,
            List.sum_cons] at ih ⊢
          omega

private theorem dropLast_querySites_le {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc p.dropLast).length ≤ (advQuerySitesAux pc p).length
  | _, [] => le_rfl
  | _, [_] => Nat.zero_le _
  | pc, i :: j :: rest => by
      have ih := dropLast_querySites_le (pc + 1) (j :: rest)
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j rest)]
      cases i <;> simp only [advQuerySitesAux, List.length_cons] at ih ⊢ <;> omega

private theorem dropLast_haltSites_le {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advHaltSitesAux pc p.dropLast).length ≤ (advHaltSitesAux pc p).length
  | _, [] => le_rfl
  | _, [_] => Nat.zero_le _
  | pc, i :: j :: rest => by
      have ih := dropLast_haltSites_le (pc + 1) (j :: rest)
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j rest)]
      cases i <;> simp only [advHaltSitesAux, List.length_cons] at ih ⊢ <;> omega

theorem prepend_dropLast_append_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 248)
    (pre post : RAMProgram (r + 8)) (hSumLen : pre.length + post.length < 128) (p : RAMProgram r) :
    relocPhaseBitsTight (pre ++ shiftLift8 pre.length p.dropLast ++ post) ≤
      relocPhaseBitsTight p + 16 * p.length + (pre.map ramInstrBits).sum +
        (post.map ramInstrBits).sum + 443 * (pre.length + post.length) +
        4929 * ((advQuerySitesAux 0 pre).length + (advQuerySitesAux 0 post).length) +
        1409 * ((advHaltSitesAux 0 pre).length + (advHaltSitesAux 0 post).length) + 40 := by
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hPreLt : pre.length < 128 := by omega
  have hDropLen : p.dropLast.length ≤ p.length := by simp
  have hTotalLen : (pre ++ shiftLift8 pre.length p.dropLast ++ post).length ≤
      p.length + (pre.length + post.length) := by
    simp only [List.length_append, shiftLift8_length]; omega
  have hLenF : natFieldBits (pre ++ shiftLift8 pre.length p.dropLast ++ post).length ≤
      natFieldBits p.length + 16 := by
    have h1 : (natToBits (pre ++ shiftLift8 pre.length p.dropLast ++ post).length).length ≤
        (natToBits (p.length + (pre.length + post.length))).length := by
      have hMono : ∀ a b, a ≤ b → (natToBits a).length ≤ (natToBits b).length := by
        intro a
        induction a using Nat.strong_induction_on with
        | ind a ih =>
            intro b hab
            cases a with
            | zero => simp [natToBits]
            | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                    simp only [natToBits, List.length_cons]
                    exact Nat.succ_le_succ (ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide))
                      _ (Nat.div_le_div_right hab))
      exact hMono _ _ hTotalLen
    have h2 := natFieldBits_add_le (t := p.length) hSumLen
    unfold natFieldBits at h2 ⊢; omega
  have hSumDrop := (shiftLift8_instrSum_le hPreLt p.dropLast).trans
    (Nat.add_le_add (dropLast_instrSum_le p) (Nat.mul_le_mul_left 16 hDropLen))
  have hQ : (advQuerySitesAux 0 (pre ++ shiftLift8 pre.length p.dropLast ++ post)).length ≤
      (advQuerySitesAux 0 pre).length + (advQuerySitesAux 0 p).length +
        (advQuerySitesAux 0 post).length := by
    rw [advQuerySitesAux_append, advQuerySitesAux_append,
      advQuerySitesAux_len_shift (0 + pre.length) 0,
      advQuerySitesAux_len_shift (0 + (pre ++ shiftLift8 pre.length p.dropLast).length) 0,
      shiftLift8_querySites_len]
    have := dropLast_querySites_le 0 p; omega
  have hH : (advHaltSitesAux 0 (pre ++ shiftLift8 pre.length p.dropLast ++ post)).length ≤
      (advHaltSitesAux 0 pre).length + (advHaltSitesAux 0 p).length +
        (advHaltSitesAux 0 post).length := by
    rw [advHaltSitesAux_append, advHaltSitesAux_append,
      advHaltSitesAux_len_shift (0 + pre.length) 0,
      advHaltSitesAux_len_shift (0 + (pre ++ shiftLift8 pre.length p.dropLast).length) 0,
      shiftLift8_haltSites_len]
    have := dropLast_haltSites_le 0 p; omega
  unfold relocPhaseBitsTight ramProgramBits
  simp only [List.length_append, shiftLift8_length, List.map_append, List.sum_append] at hLenF ⊢
  omega

/-- Lockstep configuration relation between a wrapped `(r + 8)`-register config at offset `off`
with time shift `Δt` and an inner `r`-register config. -/
@[expose] def CfgLiftRel {r : ℕ} (off Δt : ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) : Prop :=
  c.pc = c₀.pc + off ∧
  proj8Data c.data = c₀.data ∧
  c.time = c₀.time + Δt ∧
  c.queries = c₀.queries ∧
  c.touched = c₀.touched

private theorem ramInstrPreCost_shiftLift8 {r : ℕ} (w : ℕ) (off : ℕ)
    (i : RAMInstr r) (d : RAMData (r + 8)) :
    ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off i) d.regs =
      ramInstrPreCost w RAMMacros.none i (proj8Data d).regs := by
  cases i <;> rfl

private theorem proj8Data_mem {r : ℕ} (d : RAMData (r + 8)) : (proj8Data d).mem = d.mem := rfl

private theorem ramStepWithin_shiftLift8_support {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hRel : CfgLiftRel off Δt c c₀) :
    ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
      ∃ st₀ ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀),
        match st, st₀ with
        | .fault, .fault => True
        | _, .fault => T₀ + Δt < T
        | .next c', .next c₀' => CfgLiftRel off Δt c' c₀'
        | .halt out c', .halt out₀ c₀' => out = out₀ ∧ CfgLiftRel off Δt c' c₀'
        | _, _ => False := by
  obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
  have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc
  intro st hst
  unfold ramStepWithin at hst ⊢
  rw [hpc'] at hst
  cases hIns : p₀[c₀.pc]? with
  | none =>
      rw [hIns] at hst
      simp only [Option.map_none, supportAnsAt] at hst ⊢
      exact ⟨.fault, rfl, by subst hst; trivial⟩
  | some ins =>
      rw [hIns] at hst
      simp only [Option.map_some] at hst
      have hPre : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
          ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
        rw [← hdata]; exact ramInstrPreCost_shiftLift8 w off ins c.data
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hdata]; rfl
      by_cases hLe₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀
      · have hLe : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
          rw [hPre, htime]; omega
        simp only [hLe, ↓reduceIte] at hst
        simp only [hLe₀, ↓reduceIte]
        cases ins with
        | const d v =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hf : Fits w v
            · simp only [hf, ↓reduceIte] at hst ⊢
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, ↓reduceIte, support_pure, simulateQ_pure,
                  Set.mem_singleton_iff] at hst
                simp only [hle₀, ↓reduceIte, support_pure, simulateQ_pure,
                  Set.mem_singleton_iff]
                subst hst
                refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only; omega
                · rw [proj8Data_set_emb8, hdata]
                · dsimp only; omega
                · exact hq
                · exact htch
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, support_pure, simulateQ_pure,
                    Set.mem_singleton_iff] at hst; subst hst; omega
                · simp only [hle, ↓reduceIte, support_pure, simulateQ_pure,
                    Set.mem_singleton_iff] at hst; subst hst
                  exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hf, ↓reduceIte, support_pure, simulateQ_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | copy d s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst
              simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff]
              subst hst
              refine ⟨_, rfl, by dsimp only; omega, ?_, by dsimp only; omega, hq, htch⟩
              rw [hRegEq s, proj8Data_set_emb8, hdata]
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst
                exact ⟨.fault, by simp [hle₀], trivial⟩
        | bin f d i j =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            rw [hRegEq i, hRegEq j] at hst
            by_cases hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j))
            · simp only [hf, ↓reduceIte] at hst ⊢
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst
                simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff]
                subst hst
                refine ⟨_, rfl, by dsimp only; omega, ?_, by dsimp only; omega, hq, htch⟩
                rw [proj8Data_set_emb8, hdata]
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst; subst hst; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst; subst hst
                  exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hf, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | load d a =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst
              simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff]
              subst hst
              refine ⟨_, rfl, by dsimp only; omega, ?_, by dsimp only; omega, hq, ?_⟩
              · rw [hRegEq a, hMemEq, proj8Data_set_emb8, hdata]
              · rw [hRegEq a, htch]
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst
                exact ⟨.fault, by simp [hle₀], trivial⟩
        | store a s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst
              simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff]
              subst hst
              refine ⟨_, rfl, by dsimp only; omega, ?_, by dsimp only; omega, hq, ?_⟩
              · cases hd : c.data with
                | mk regs mem =>
                    rw [hd] at hdata
                    simp only [proj8Data] at hdata ⊢
                    rw [← hdata]
              · rw [hRegEq a, htch]
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst
                exact ⟨.fault, by simp [hle₀], trivial⟩
        | jump t =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst
              simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff]
              subst hst
              exact ⟨_, rfl, rfl, hdata, by dsimp only; omega, hq, htch⟩
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst; subst hst
                exact ⟨.fault, by simp [hle₀], trivial⟩
        | branch cnd t =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            cases cnd with
            | eq i j =>
                simp only [liftCond8, hRegEq i, hRegEq j] at hst
                by_cases hle₀ : c₀.time + 1 ≤ T₀
                · have hle : c.time + 1 ≤ T := by omega
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst
                  simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff]
                  subst hst
                  refine ⟨_, rfl, ?_, hdata, by dsimp only; omega, hq, htch⟩
                  dsimp only; split_ifs <;> omega
                · by_cases hle : c.time + 1 ≤ T
                  · refine ⟨.fault, by simp [hle₀], ?_⟩
                    simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff] at hst; subst hst; omega
                  · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff] at hst; subst hst
                    exact ⟨.fault, by simp [hle₀], trivial⟩
            | lt i j =>
                simp only [liftCond8, hRegEq i, hRegEq j] at hst
                by_cases hle₀ : c₀.time + 1 ≤ T₀
                · have hle : c.time + 1 ≤ T := by omega
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst
                  simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff]
                  subst hst
                  refine ⟨_, rfl, ?_, hdata, by dsimp only; omega, hq, htch⟩
                  dsimp only; split_ifs <;> omega
                · by_cases hle : c.time + 1 ≤ T
                  · refine ⟨.fault, by simp [hle₀], ?_⟩
                    simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff] at hst; subst hst; omega
                  · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff] at hst; subst hst
                    exact ⟨.fault, by simp [hle₀], trivial⟩
        | rand d s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, bind_assoc,
              pure_bind] at hst ⊢
            rw [hRegEq s] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
            obtain ⟨v, hvMem, hv⟩ := hst
            by_cases hf : Fits w v.val
            · simp only [hf, ↓reduceIte] at hv
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hv
                subst hv
                refine ⟨.next ⟨c₀.pc + 1, c₀.data.set d v.val, c₀.time + 1, c₀.queries, c₀.touched⟩,
                  ⟨v, hvMem, by simp [hf, hle₀]⟩, by dsimp only; omega, ?_,
                  by dsimp only; omega, hq, htch⟩
                rw [proj8Data_set_emb8, hdata]
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, ⟨v, hvMem, by simp [hf, hle₀]⟩, ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hv; subst hv; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hv; subst hv
                  exact ⟨.fault, ⟨v, hvMem, by simp [hf, hle₀]⟩, trivial⟩
            · simp only [hf, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hv
              exact ⟨.fault, ⟨v, hvMem, by simp [hf]⟩, by subst hv; trivial⟩
        | query ptr len out outLen =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
              hRegEq ptr, hRegEq len, hRegEq out, hMemEq] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
            · simp only [hfA, ↓reduceIte] at hst ⊢
              cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
              | none =>
                  rw [hDec] at hst
                  simp only [pure_bind, supportAnsAt, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst ⊢
                  exact ⟨.fault, rfl, by subst hst; trivial⟩
              | some qp =>
                  rw [hDec] at hst
                  simp only [bind_assoc, supportAnsAt, simulateQ_bind,
                    mem_support_bind_iff] at hst ⊢
                  obtain ⟨ans, hansMem, hans⟩ := hst
                  let bits := BitCodec.encode (⟨qp.1, ans⟩ : Σ q' : W.Domain, W.Range q')
                  let ws := packBits w bits
                  by_cases hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length)
                  · simp only [bits, ws] at hfB
                    simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff, exists_eq_left] at hans
                    by_cases hle₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀
                    · have hle : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by
                        omega
                      simp only [bits, ws] at hle₀ hle
                      simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                        Set.mem_singleton_iff] at hans
                      subst hans
                      refine ⟨.next ⟨c₀.pc + 1,
                          ⟨Function.update c₀.data.regs outLen bits.length,
                            writeWords c₀.data.mem (c₀.data.regs out) ws⟩,
                          c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                          c₀.queries + 1,
                          c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                            Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length)⟩,
                        ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]; rfl⟩,
                        by dsimp only; omega, ?_,
                        by dsimp only [ws, bits]; omega, by dsimp only; omega, by dsimp only; rw [htch]⟩
                      have hDataUpd : proj8Data
                          (RAMData.mk (Function.update c.data.regs (emb8 outLen) bits.length)
                            (writeWords c₀.data.mem (c₀.data.regs out) ws)) =
                          RAMData.mk (Function.update c₀.data.regs outLen bits.length)
                            (writeWords c₀.data.mem (c₀.data.regs out) ws) := by
                        simp only [proj8Data]
                        congr 1; funext j
                        by_cases hj : j = outLen
                        · subst hj; simp
                        · have hne : emb8 j ≠ emb8 outLen := fun heq => hj (emb8_injective heq)
                          simp [Function.update, hj, hne, hRegEq j]
                      exact hDataUpd
                    · by_cases hle : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T
                      · simp only [bits, ws] at hle₀ hle
                        refine ⟨.fault, ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]⟩, ?_⟩
                        simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hans; subst hans; omega
                      · simp only [bits, ws] at hle₀ hle
                        simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hans; subst hans
                        exact ⟨.fault, ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]⟩, trivial⟩
                  · simp only [bits, ws] at hfB
                    simp only [hfB, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff, exists_eq_left] at hans
                    exact ⟨.fault, ⟨ans, hansMem, by
                      simp only [hfB, ↓reduceIte, simulateQ_pure, support_pure,
                        Set.mem_singleton_iff, exists_eq_left]⟩, by subst hans; trivial⟩
            · simp only [hfA, ↓reduceIte, pure_bind, supportAnsAt, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | «macro» m ptr len out outLen =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, RAMMacros.none,
              hRegEq ptr, hRegEq len] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
            · simp only [hfA, ↓reduceIte, simulateQ_pure, pure_bind, supportAnsAt, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
            · simp only [hfA, ↓reduceIte, pure_bind, supportAnsAt, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | halt ptr len =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
              hRegEq ptr, hRegEq len, hMemEq, supportAnsAt] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
            · simp only [hfA, ↓reduceIte, pure_bind] at hst ⊢
              by_cases hle₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀
              · have hle : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T := by omega
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst
                simp only [hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff]
                subst hst
                exact ⟨_, rfl, rfl, hpc, hdata, by dsimp only; omega, hq, by dsimp only; rw [htch]⟩
              · by_cases hle : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst; subst hst; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst; subst hst
                  exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hfA, ↓reduceIte, pure_bind, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
      · by_cases hLe : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T
        · refine ⟨.fault, by simp [hLe₀, supportAnsAt], ?_⟩
          cases st <;> first | trivial | (rw [hPre, htime] at hLe; omega)
        · simp only [hLe, ↓reduceIte, supportAnsAt, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst
          subst hst
          exact ⟨.fault, by simp [hLe₀, supportAnsAt], trivial⟩

/-- Transfer `ramRunHaltsAt` from `p₀` to any wrapper `p` containing `shiftLift8 off p₀` at `off`. -/
theorem ramRunHaltsAt_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel fuel' : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel c₀ →
      ramRunHaltsAt W w p T Q S ansW memOK (fun out snap => post out (proj8 snap)) fuel' c
  | 0, _, _, _, _, _, h => False.elim h
  | fuel + 1, 0, _, _, hle, _, _ => by omega
  | fuel + 1, fuel' + 1, c, c₀, hle, hRel, ⟨ht₀, hq₀, hs₀, hm₀, hPre₀, hNext₀⟩ => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      refine ⟨by omega, by omega, by rw [htch]; exact hs₀, by rw [htch]; exact hm₀, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre₀ ⊢
        rw [hpc, hSlice c₀.pc]
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hPre₀
            cases ins with
            | query ptr len out outLen =>
                dsimp only [Option.map_some, shiftLiftInstr8]
                have hp : c.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [← hdata]; rfl
                have hl : c.data.regs (emb8 len) = c₀.data.regs len := by rw [← hdata]; rfl
                rw [hp, hl, hq, htch]; exact hPre₀
            | _ => trivial
      · obtain ⟨st₀, hst₀, hMatch⟩ :=
          ramStepWithin_shiftLift8_support hSlice hT ⟨hpc, hdata, htime, hq, htch⟩ st hst
        have hN := hNext₀ st₀ hst₀
        match st, st₀, hMatch, hN with
        | _, .fault, _, hN => exact False.elim hN
        | .next _, .next _, hMatch, hN =>
            exact ramRunHaltsAt_shiftLift8 hSlice hT fuel fuel' (by omega) hMatch hN
        | .halt out c', .halt out₀ c₀', ⟨hout, hRel'⟩, hN =>
            subst hout
            exact ⟨by have := hRel'.2.2.1; omega, by have := hRel'.2.2.2.1; omega,
              by rw [hRel'.2.2.2.2]; exact hN.2.2.1, by rw [hRel'.2.2.2.2]; exact hN.2.2.2.1,
              by have hP : proj8 ⟨c'.data, c'.touched⟩ = ⟨c₀'.data, c₀'.touched⟩ := by
                   simp only [proj8, hRel'.2.1, hRel'.2.2.2.2]
                 dsimp only; rw [hP]; exact hN.2.2.2.2⟩
        | .fault, .next _, hMatch, _ | .fault, .halt _ _, hMatch, _
        | .next _, .halt _ _, hMatch, _ | .halt _ _, .next _, hMatch, _ =>
            exact False.elim hMatch

/-- Transfer `ramCanonQueriesWhere` from `p₀` to `p` containing `shiftLift8 off p₀` at `off`. -/
theorem ramCanonQueriesWhere_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) (hT' : T ≤ T₀ + Δt) {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop} :
    ∀ (fuel : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      CfgLiftRel off Δt c c₀ →
      ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀ →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c
  | 0, _, _, _, _ => trivial
  | fuel + 1, c, c₀, hRel, ⟨hCan₀, hNext₀⟩ => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      refine ⟨?_, fun st hst => ?_⟩
      · rw [hpc, hSlice c₀.pc]
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hCan₀
            cases ins with
            | query ptr len out outLen =>
                intro hBud
                have hp : c.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [← hdata]; rfl
                have hl : c.data.regs (emb8 len) = c₀.data.regs len := by rw [← hdata]; rfl
                have hm : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
                rw [hl] at hBud
                rw [hp, hl, hm]
                exact hCan₀ (by omega)
            | _ => trivial
      · obtain ⟨st₀, hst₀, hMatch⟩ :=
          ramStepWithin_shiftLift8_support hSlice hT ⟨hpc, hdata, htime, hq, htch⟩ st hst
        have hN := hNext₀ st₀ hst₀
        match st, st₀, hMatch, hN with
        | .next _, .next _, hMatch, hN =>
            exact ramCanonQueriesWhere_shiftLift8 hSlice hT hT' fuel hMatch hN
        | .next _, .fault, hMatch, _ => omega
        | .next _, .halt _ _, hMatch, _ => exact False.elim hMatch
        | .halt _ _, _, _, _ | .fault, _, _, _ => trivial

/-- Transfer `ramCanonQueriesWhere` when `p₀` already halts in `≤ T₀` (so `T` may exceed `T₀ + Δt`). -/
theorem ramCanonQueriesWhere_shiftLift8_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop} :
    ∀ (fuel fuel' : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel c₀ →
      ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀ →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel' c
  | 0, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, 0, _, _, hle, _, _, _ => by omega
  | fuel + 1, fuel' + 1, c, c₀, hle, hRel, hH, ⟨hCan₀, hNext₀⟩ => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      refine ⟨?_, fun st hst => ?_⟩
      · rw [hpc, hSlice c₀.pc]
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hCan₀
            cases ins with
            | query ptr len out outLen =>
                intro _
                have hp : c.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [← hdata]; rfl
                have hl : c.data.regs (emb8 len) = c₀.data.regs len := by rw [← hdata]; rfl
                have hm : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
                have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                  by_contra hOver
                  have hFault : RAMStep.fault ∈ supportAnsAt (spec := W) ansW
                      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    unfold ramStepWithin
                    rw [hIns]
                    have hNotLe : ¬ c₀.time + ramInstrPreCost w RAMMacros.none
                        (.query ptr len out outLen) c₀.data.regs ≤ T₀ := by
                      dsimp only [ramInstrPreCost]; omega
                    simp [hNotLe, supportAnsAt]
                  exact hH.2.2.2.2.2 .fault hFault
                rw [hp, hl, hm]
                exact hCan₀ hPreT
            | _ => trivial
      · obtain ⟨st₀, hst₀, hMatch⟩ :=
          ramStepWithin_shiftLift8_support hSlice hT ⟨hpc, hdata, htime, hq, htch⟩ st hst
        have hN := hNext₀ st₀ hst₀
        have hHN := hH.2.2.2.2.2 st₀ hst₀
        match st, st₀, hMatch, hHN, hN with
        | _, .fault, _, hHN, _ => exact False.elim hHN
        | .next _, .next _, hMatch, hHN, hN =>
            exact ramCanonQueriesWhere_shiftLift8_of_halts hSlice hT fuel fuel' (by omega) hMatch hHN hN
        | .next _, .halt _ _, hMatch, _, _ => exact False.elim hMatch
        | .halt _ _, _, _, _, _ | .fault, _, _, _, _ => trivial

/-- Congruence of `ramRunHaltsAt` under changing `ansBudget` when every reached canonical query has
equal budget under `ans₁` and `ans₂`. -/
theorem ramRunHaltsAt_congr_ansBudget_of_canon {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hEq : ∀ rawLen bs, qBufOK rawLen bs → ∀ q : W.Domain,
      BitCodec.decode bs = some (q, []) → ans₁ q = ans₂ q)
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ans₁ fuel c →
      ramRunHaltsAt W w p T Q S ans₁ memOK post fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c ∧
      ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, ⟨hCan, hCanN⟩, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hSuppEq :
          supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) =
          supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        unfold ramStepWithin
        cases hpc : p[c.pc]? with
        | none => rfl
        | some ins =>
            dsimp only
            split_ifs with hLe
            · cases ins with
              | query ptr len out outLen =>
                  rw [hpc] at hCan
                  dsimp only [ramStep]
                  rw [hpc]
                  dsimp only
                  split_ifs with hfA
                  · have hBud : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                      dsimp only [ramInstrPreCost] at hLe; omega
                    have hQBuf := hCan hBud
                    obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
                    have hDec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
                        some (q0, []) := by
                      rw [hBs]; simpa using hLaw q0 []
                    rw [hDec]
                    have hAEq : ans₁ q0 = ans₂ q0 := hEq _ _ hQBuf q0 hDec
                    have hInr : ∀ (b : W.Domain → ℕ) (a : (unifSpec + W).Range (.inr q0)),
                        a ∈ support (simulateQ (restrictAnsAt (spec := W) b)
                          (query (spec := unifSpec + W) (.inr q0))) ↔
                        ShortAnsAt W b q0 a := fun b a => by
                      have hQ : simulateQ (restrictAnsAt (spec := W) b)
                          (query (spec := unifSpec + W) (.inr q0)) =
                          restrictAnsAt (spec := W) b (.inr q0) := by
                        simp [OracleSpec.query]
                      rw [hQ]
                      simp only [restrictAnsAt, support_map, Set.mem_image]
                      constructor
                      · rintro ⟨⟨x, hx⟩, _, rfl⟩
                        exact hx
                      · intro ha
                        exact ⟨⟨a, ha⟩, by simp, rfl⟩
                    ext st
                    simp only [bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                    constructor
                    · rintro ⟨ans, hMem, hRest⟩
                      refine ⟨ans, ?_, ?_⟩
                      · rw [hInr] at hMem ⊢; unfold ShortAnsAt at hMem ⊢; omega
                      · split_ifs at hRest ⊢ <;>
                          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
                            exists_eq_left] at hRest ⊢ <;>
                          (try split_ifs at hRest ⊢ <;>
                            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢) <;>
                          exact hRest
                    · rintro ⟨ans, hMem, hRest⟩
                      refine ⟨ans, ?_, ?_⟩
                      · rw [hInr] at hMem ⊢; unfold ShortAnsAt at hMem ⊢; omega
                      · split_ifs at hRest ⊢ <;>
                          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
                            exists_eq_left] at hRest ⊢ <;>
                          (try split_ifs at hRest ⊢ <;>
                            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢) <;>
                          exact hRest
                  · simp [supportAnsAt]
              | rand d s =>
                  ext st
                  simp only [ramStep, hpc, bind_assoc, pure_bind, supportAnsAt, simulateQ_bind,
                    mem_support_bind_iff]
                  constructor
                  · rintro ⟨v, _, hRest⟩
                    refine ⟨v, ?_, ?_⟩
                    · erw [simulateQ_query]; simp [restrictAnsAt]
                    · split_ifs at hRest ⊢ <;>
                        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢ <;>
                        (try split_ifs at hRest ⊢ <;>
                          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢) <;>
                        exact hRest
                  · rintro ⟨v, _, hRest⟩
                    refine ⟨v, ?_, ?_⟩
                    · erw [simulateQ_query]; simp [restrictAnsAt]
                    · split_ifs at hRest ⊢ <;>
                        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢ <;>
                        (try split_ifs at hRest ⊢ <;>
                          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest ⊢) <;>
                        exact hRest
              | «macro» m ptr len out outLen =>
                  simp only [ramStep, hpc, RAMMacros.none]
                  split_ifs <;> simp [supportAnsAt]
              | _ =>
                  simp only [ramStep, hpc, pure_bind, supportAnsAt]
                  split_ifs <;> simp
            · rfl
      refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, hCan, fun st hst => ?_⟩
      · rw [hSuppEq] at hst
        have hN := hNext st hst
        have hCN := hCanN st hst
        cases st with
        | fault => exact hN
        | halt _ _ => exact hN
        | next c' => exact (ramRunHaltsAt_congr_ansBudget_of_canon hLaw hEq hCanQ fuel hCN hN).1
      · rw [hSuppEq] at hst
        have hN := hNext st hst
        have hCN := hCanN st hst
        cases st with
        | next c' => exact (ramRunHaltsAt_congr_ansBudget_of_canon hLaw hEq hCanQ fuel hCN hN).2
        | _ => trivial

end LiftShift8

/-! ## §2. Bit-Packing Arithmetic & Exact `.revealDhSecrets` / `SM.corr` Wire Predicates -/

section BitWireLemmas

theorem bitsToNat_lt_two_pow : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt_two_pow bs
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

theorem testBit_bitsToNat : ∀ (bs : List Bool) (i : ℕ),
    (bitsToNat bs).testBit i = bs.getD i false
  | [], i => by simp [bitsToNat]
  | b :: bs, 0 => by
      simp only [bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      cases b <;> simp
  | b :: bs, i + 1 => by
      have ih := testBit_bitsToNat bs i
      simp only [bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at ih ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.testBit_succ, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]
        exact ih
      · simp only [↓reduceIte]
        rw [Nat.testBit_succ]
        have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        rw [hdiv]
        exact ih

theorem packBitsAux_getD {w : ℕ} (hw : 0 < w) :
    ∀ (fuel : ℕ) (bs : List Bool) (i : ℕ),
      wordsFor w bs.length ≤ fuel →
      (packBitsAux w fuel bs).getD i 0 = bitsToNat ((bs.drop (i * w)).take w)
  | 0, bs, i, h => by
      have h0 : bs.length = 0 := by
        unfold wordsFor at h
        simp only [Nat.ne_of_gt hw, ↓reduceIte] at h
        by_contra hne
        have : 1 ≤ (bs.length + w - 1) / w := Nat.div_pos (by omega) hw
        omega
      have hbs : bs = [] := List.eq_nil_of_length_eq_zero h0
      subst hbs; simp [packBitsAux, bitsToNat]
  | fuel + 1, [], i, _ => by simp [packBitsAux, bitsToNat]
  | fuel + 1, b :: bs, 0, _ => by simp [packBitsAux]
  | fuel + 1, b :: bs, i + 1, h => by
      simp only [packBitsAux, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have hDropLen : wordsFor w ((b :: bs).drop w).length ≤ fuel := by
        unfold wordsFor at h ⊢
        simp only [Nat.ne_of_gt hw, ↓reduceIte, List.length_drop] at h ⊢
        by_cases hle : (b :: bs).length ≤ w
        · have : (b :: bs).length - w = 0 := by omega
          rw [this, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
        · have hsub : (b :: bs).length - w + w - 1 = (b :: bs).length - 1 := by omega
          have hdiv : ((b :: bs).length + w - 1) / w = ((b :: bs).length - 1) / w + 1 := by
            have : (b :: bs).length + w - 1 = (b :: bs).length - 1 + w := by omega
            rw [this, Nat.add_div_right _ hw]
          rw [hsub]; omega
      rw [← List.getD_eq_getElem?_getD, packBitsAux_getD hw fuel _ i hDropLen, List.drop_drop,
        Nat.succ_mul, Nat.add_comm]

theorem packBits_getD {w : ℕ} (hw : 0 < w) (bs : List Bool) (i : ℕ) :
    (packBits w bs).getD i 0 = bitsToNat ((bs.drop (i * w)).take w) :=
  packBitsAux_getD hw (wordsFor w bs.length) bs i le_rfl

theorem packBits_getD_lt_two_pow {w : ℕ} (hw : 0 < w) (bs : List Bool) (i : ℕ) :
    (packBits w bs).getD i 0 < 2 ^ w := by
  rw [packBits_getD hw]
  exact lt_of_lt_of_le (bitsToNat_lt_two_pow _)
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem testBit_packBits_getD {w : ℕ} (hw : 0 < w) (bs : List Bool) (pos : ℕ) :
    ((packBits w bs).getD (pos / w) 0).testBit (pos % w) = bs.getD pos false := by
  rw [packBits_getD hw, testBit_bitsToNat]
  have hlt : pos % w < w := Nat.mod_lt pos hw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt, List.getElem?_drop]
  have heq : pos / w * w + pos % w = pos := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos w
  rw [heq]

theorem getD_unpackWords {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n j : ℕ) (hj : j < n) :
    (unpackWords w mem a n).getD j false = (mem (a + j / w)).testBit (j % w) := by
  unfold unpackWords
  have hlen : n ≤ ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))).length := by
    rw [List.length_flatMap]
    simp only [wordBits, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range]
    unfold wordsFor
    simp only [Nat.ne_of_gt hw, ↓reduceIte]
    have hdiv := Nat.div_add_mod (n + w - 1) w
    have hmod := Nat.mod_lt (n + w - 1) hw
    rw [Nat.mul_comm] at hdiv
    omega
  have hget : ∀ (k : ℕ) (f : ℕ → ℕ) (idx : ℕ), idx < k * w →
      ((List.range k).flatMap fun i => wordBits w (f i))[idx]? =
        some ((f (idx / w)).testBit (idx % w)) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
        intro f idx hidx
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlenL : ((List.range k).flatMap fun i => wordBits w (f i)).length = k * w := by
          rw [List.length_flatMap]
          simp [wordBits]
        by_cases hlt : idx < k * w
        · rw [List.getElem?_append_left (by omega)]
          exact ih f idx hlt
        · rw [List.getElem?_append_right (by omega), hlenL]
          have hsub : idx - k * w < w := by rw [Nat.succ_mul] at hidx; omega
          have hq : idx / w = k := by
            apply Nat.div_eq_of_lt_le
            · exact Nat.le_of_not_lt hlt
            · exact hidx
          have hr : idx % w = idx - k * w := by
            have := Nat.div_add_mod idx w
            rw [hq, Nat.mul_comm] at this; omega
          simp only [wordBits, List.getElem?_ofFn, hsub, ↓reduceDIte, hq, hr]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  have hjlt : j < wordsFor w n * w := by
    have := hlen
    rw [List.length_flatMap] at this
    simp only [wordBits, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range] at this
    omega
  rw [hget (wordsFor w n) (fun i => mem (a + i)) j hjlt]
  rfl

/-- Exact 12-bit wire encoding of `.inl (.inl .revealDhSecrets)` on `BhCliGA` / `BhGA`. -/
@[expose] def encInRevDhBits : List Bool :=
  false :: false :: BitCodec.encode (10 : ℕ)

/-- Exact 13-bit wire encoding of `.inr (.inl (.inl .revealDhSecrets))` on `MPrimGA + BhGA`. -/
@[expose] def encOutRevDhBhBits : List Bool := true :: encInRevDhBits

/-- Exact 11-bit wire encoding of `.inr .revealDhSecrets` on `MPrimGA + keyIndSpec S`. -/
@[expose] def encOutRevDhKiBits : List Bool := true :: BitCodec.encode (10 : ℕ)

private theorem natToBits_10 : natToBits 10 = [false, true, false, true] := by
  have h0 : natToBits 0 = [] := by unfold natToBits; rfl
  have h1 : natToBits 1 = [true] := by rw [natToBits]; simp [h0]
  have h2 : natToBits 2 = [false, true] := by rw [natToBits]; simp [h1]
  have h5 : natToBits 5 = [true, false, true] := by rw [natToBits]; simp [h2]
  rw [natToBits]; simp [h5]

private theorem encode_nat_10 :
    BitCodec.encode (10 : ℕ) =
      [true, false, true, true, true, false, true, true, false, false] := by
  change ((natToBits 10).flatMap fun b => [true, b]) ++ [false, false] = _
  rw [natToBits_10]; rfl

theorem encInRevDhBits_len : encInRevDhBits.length = 12 := by
  unfold encInRevDhBits; rw [encode_nat_10]; rfl
theorem encInRevDhBits_nat : bitsToNat encInRevDhBits = 884 := by
  unfold encInRevDhBits; rw [encode_nat_10]; rfl
theorem encOutRevDhBhBits_len : encOutRevDhBhBits.length = 13 := by
  unfold encOutRevDhBhBits encInRevDhBits; rw [encode_nat_10]; rfl
theorem encOutRevDhBhBits_nat : bitsToNat encOutRevDhBhBits = 1769 := by
  unfold encOutRevDhBhBits encInRevDhBits; rw [encode_nat_10]; rfl
theorem encOutRevDhKiBits_len : encOutRevDhKiBits.length = 11 := by
  unfold encOutRevDhKiBits; rw [encode_nat_10]; rfl
theorem encOutRevDhKiBits_nat : bitsToNat encOutRevDhKiBits = 443 := by
  unfold encOutRevDhKiBits; rw [encode_nat_10]; rfl

theorem encode_revDh_bhCli (S : Setup) (ℓ : ℕ) :
    BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhCliGA S ℓ).Domain) = encInRevDhBits := rfl

theorem encode_revDh_bh (S : Setup) (ℓ : ℕ) :
    BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) = encInRevDhBits := rfl

theorem encode_revDh_mprimBh (S : Setup) (ℓ : ℕ) :
    BitCodec.encode (.inr (.inl (.inl .revealDhSecrets)) :
      (MPrimGA ℓ CryptoGames.RFC7748.X25519Pt + BhGA S ℓ).Domain) = encOutRevDhBhBits := rfl

theorem encode_revDh_mprimKi (S : Setup) (ℓ : ℕ) :
    BitCodec.encode (.inr .revealDhSecrets :
      (MPrimGA ℓ CryptoGames.RFC7748.X25519Pt + keyIndSpec S).Domain) = encOutRevDhKiBits := rfl

private theorem bitsToNat_inj_of_len_eq :
    ∀ {xs ys : List Bool}, xs.length = ys.length → bitsToNat xs = bitsToNat ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hnat => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [bitsToNat] at hnat
      have hxy : x = y := by cases x <;> cases y <;> first | rfl | (simp at hnat; omega)
      subst hxy
      have hrest : bitsToNat xs = bitsToNat ys := by cases x <;> simp at hnat <;> omega
      rw [bitsToNat_inj_of_len_eq hlen hrest]

theorem revDh_iff_len_word {S : Setup} {β γ : Type} [BitCodec β] [BitCodec γ]
    {w : ℕ} (hw12 : 12 ≤ w) (gq : (KeyIndQuery S ⊕ β) ⊕ γ) :
    ((BitCodec.encode gq).length = 12 ∧ (packBits w (BitCodec.encode gq)).getD 0 0 = 884) ↔
      gq = .inl (.inl .revealDhSecrets) := by
  have hw0 : 0 < w := by omega
  constructor
  · rintro ⟨hlen, hword⟩
    rw [packBits_getD hw0, Nat.zero_mul, List.drop_zero, List.take_of_length_le (by omega)] at hword
    have hbs : BitCodec.encode gq = encInRevDhBits :=
      bitsToNat_inj_of_len_eq (hlen.trans encInRevDhBits_len.symm)
        (hword.trans encInRevDhBits_nat.symm)
    rcases gq with (kq | b) | c
    · have hkq : BitCodec.encode kq = BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) := by
        change false :: false :: BitCodec.encode kq =
          false :: false :: BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) at hbs
        exact (List.cons.inj (List.cons.inj hbs).2).2
      have hdec := lawful_keyIndQuery S kq []
      have hdec2 := lawful_keyIndQuery S .revealDhSecrets []
      rw [hkq] at hdec
      have heq := Option.some.inj (hdec.symm.trans hdec2)
      exact congrArg (fun x => Sum.inl (Sum.inl x)) (Prod.mk.inj heq).1
    · change false :: true :: BitCodec.encode b = false :: false :: _ at hbs
      simp at hbs
    · change true :: BitCodec.encode c = false :: false :: _ at hbs
      simp at hbs
  · rintro rfl
    have hlen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (KeyIndQuery S ⊕ β) ⊕ γ)).length = 12 :=
      encInRevDhBits_len
    refine ⟨hlen, ?_⟩
    rw [packBits_getD hw0, Nat.zero_mul, List.drop_zero, List.take_of_length_le (by omega)]
    exact encInRevDhBits_nat

/-- Exact bit characterization of `BitCodec.encode (i : ℕ)` for `scanSmCorrCode`:
at every `2 * k < 2 * (natToBits i).length`, bit `2 * k` is `true`; at `2 * (natToBits i).length`,
bit is `false`. -/
theorem natEncode_pair_bit (i : ℕ) (tail : List Bool) :
    (∀ k < (natToBits i).length, (BitCodec.encode i ++ tail).getD (2 * k) false = true) ∧
    (BitCodec.encode i ++ tail).getD (2 * (natToBits i).length) false = false ∧
    (BitCodec.encode i).length = 2 * (natToBits i).length + 2 := by
  have hFlat : ∀ (xs : List Bool) (rest : List Bool),
      (∀ k < xs.length, (xs.flatMap (fun b => [true, b]) ++ rest).getD (2 * k) false = true) ∧
      (xs.flatMap (fun b => [true, b]) ++ rest).getD (2 * xs.length) false = rest.getD 0 false ∧
      (xs.flatMap (fun b => [true, b])).length = 2 * xs.length := by
    intro xs rest
    induction xs with
    | nil => simp
    | cons x xs ih =>
        refine ⟨fun k hk => ?_, ?_, ?_⟩
        · cases k with
          | zero => simp
          | succ k' =>
              have hk' : k' < xs.length := by simp at hk; omega
              have := ih.1 k' hk'
              simpa [Nat.mul_succ, Nat.add_assoc] using this
        · have := ih.2.1
          simpa [Nat.mul_succ, Nat.add_assoc] using this
        · simp [ih.2.2]; omega
  have h := hFlat (natToBits i) ([false, false] ++ tail)
  have hEnc : BitCodec.encode i = ((natToBits i).flatMap fun b => [true, b]) ++ [false, false] := rfl
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [hEnc, List.append_assoc]; exact h.1 k hk
  · rw [hEnc, List.append_assoc]; simpa using h.2.1
  · rw [hEnc, List.length_append, h.2.2]; simp

theorem natEncode_data_bit (i : ℕ) (tail : List Bool) :
    ∀ k < (natToBits i).length,
      (BitCodec.encode i ++ tail).getD (2 * k + 1) false = (natToBits i).getD k false := by
  have hFlat : ∀ (xs : List Bool) (rest : List Bool) (k : ℕ), k < xs.length →
      (xs.flatMap (fun b => [true, b]) ++ rest).getD (2 * k + 1) false = xs.getD k false := by
    intro xs rest
    induction xs with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
            have hk' : k' < xs.length := by simp at hk; omega
            have := ih k' hk'
            simpa [Nat.mul_succ, Nat.add_assoc] using this
  intro k hk
  have hEnc : BitCodec.encode i = ((natToBits i).flatMap fun b => [true, b]) ++ [false, false] := rfl
  rw [hEnc, List.append_assoc]
  exact hFlat (natToBits i) ([false, false] ++ tail) k hk

theorem bitsToNat_natToBits (i : ℕ) : bitsToNat (natToBits i) = i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      cases i with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          rw [natToBits]
          dsimp only [bitsToNat]
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
          rw [ih _ hlt]
          by_cases hmod : (m + 1) % 2 = 1
          · simp [hmod]; omega
          · have h0 : (m + 1) % 2 = 0 := by
              have := Nat.mod_lt (m + 1) (by decide : 0 < 2); omega
            simp [hmod]; omega

theorem bitsToNat_take_lt_pow (xs : List Bool) (k : ℕ) :
    bitsToNat (xs.take k) < 2 ^ k := by
  induction k generalizing xs with
  | zero => simp [bitsToNat]
  | succ k ih =>
      cases xs with
      | nil => simp [bitsToNat]
      | cons x xs =>
          simp only [List.take_succ_cons, bitsToNat, Nat.pow_succ]
          have := ih xs
          cases x <;> simp <;> omega

theorem bitsToNat_take_succ (xs : List Bool) {k : ℕ} (hk : k < xs.length) :
    bitsToNat (xs.take (k + 1)) =
      bitsToNat (xs.take k) + if xs.getD k false then 2 ^ k else 0 := by
  induction k generalizing xs with
  | zero =>
      cases xs with
      | nil => simp at hk
      | cons x xs => cases x <;> simp [bitsToNat]
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons x xs =>
          have hk' : k < xs.length := by simp at hk; omega
          have hrec := ih xs hk'
          simp only [List.take_succ_cons, bitsToNat, List.getD_cons_succ, hrec, Nat.pow_succ]
          cases x <;> cases xs.getD k false <;> simp <;> omega

theorem two_pow_pred_le_of_natToBits_len (i : ℕ) (hPos : 0 < (natToBits i).length) :
    2 ^ ((natToBits i).length - 1) ≤ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      cases i with
      | zero => simp [natToBits] at hPos
      | succ m =>
          rw [natToBits] at hPos ⊢
          simp only [List.length_cons] at hPos ⊢
          cases hlen : (natToBits ((m + 1) / 2)).length with
          | zero => simp
          | succ k =>
              have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
              have hrec := ih _ hlt (by omega)
              rw [hlen] at hrec
              simp only [Nat.add_sub_cancel, Nat.pow_succ] at hrec ⊢
              omega

end BitWireLemmas

/-! ## §3. Deterministic Straight-Line / Loop Execution Helpers -/

section DetExec

/-- Execute one pure (non-query, non-rand, non-macro, non-halt) instruction deterministically in
`ramRunHaltsAt`, `ramCanonQueriesWhere`, and `ramRunWithin`. -/
theorem ramStepWithin_pure_det {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hStep : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c')) :
    ∀ {ansW : W.Domain → ℕ},
      supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) =
        {.next c'} := by
  intro ansW
  rw [hStep]
  simp [supportAnsAt]

theorem ramRunHaltsAt_pure_step {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c c' : RAMCfg r}
    (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (ht : c.time ≤ T) (hq : c.queries ≤ Q) (hs : c.touched.card ≤ S) (hm : memOK c.touched)
    (hStep : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c'))
    (hNext : ramRunHaltsAt W w p T Q S ansW memOK post fuel c') :
    ramRunHaltsAt W w p T Q S ansW memOK post (fuel + 1) c := by
  refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
  · unfold ramQueryPreOK
    cases hpc : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len o ol => exact False.elim (hNotQ ptr len o ol hpc)
        | _ => trivial
  · rw [ramStepWithin_pure_det hStep, Set.mem_singleton_iff] at hst
    subst hst; exact hNext

theorem ramCanonQueriesWhere_pure_step {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop} {c c' : RAMCfg r}
    (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (hStep : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c'))
    (hNext : ramCanonQueriesWhere W w qBufOK p T ansW fuel c') :
    ramCanonQueriesWhere W w qBufOK p T ansW (fuel + 1) c := by
  refine ⟨?_, fun st hst => ?_⟩
  · cases hpc : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len o ol => exact False.elim (hNotQ ptr len o ol hpc)
        | _ => trivial
  · rw [ramStepWithin_pure_det hStep, Set.mem_singleton_iff] at hst
    subst hst; exact hNext

end DetExec

/-! ## §4. In-Place Prefix Stripper (`shiftPrefixCode`) -/

section ShiftPrefix

/-- 28-instruction in-place right-bit-shift gadget: shifts packed `w`-bit words at
`mem[s0 .. s0 + wordsFor w s1 - 1]` right by `k` bits (`0 < k < w`) and sets `s1 := s1 - k`,
leaving `s0` unchanged and touching only `[s0, s0 + wordsFor w s1)` and scratch `s2..s7`. -/
@[expose] def shiftPrefixCode {r : ℕ} (w k basePC : ℕ) : RAMProgram (r + 8) :=
  [ .const s3 (w - 1),
    .bin .add s2 s1 s3,
    .const s3 w,
    .bin .div s2 s2 s3,
    .const s3 k,
    .bin .sub s1 s1 s3,
    .const s3 0,
    .branch (.lt s3 s2) (basePC + 9),
    .jump (basePC + 28),
    .bin .add s4 s0 s3,
    .load s5 s4,
    .const s6 k,
    .bin .shiftRight s5 s5 s6,
    .const s6 1,
    .bin .add s6 s3 s6,
    .branch (.lt s6 s2) (basePC + 17),
    .jump (basePC + 24),
    .bin .add s7 s0 s6,
    .load s7 s7,
    .const s6 (2 ^ k - 1),
    .bin .and s7 s7 s6,
    .const s6 (w - k),
    .bin .shiftLeft s7 s7 s6,
    .bin .or s5 s5 s7,
    .store s4 s5,
    .const s6 1,
    .bin .add s3 s3 s6,
    .jump (basePC + 7) ]

@[simp] theorem shiftPrefixCode_length {r : ℕ} (w k basePC : ℕ) :
    (shiftPrefixCode (r := r) w k basePC).length = 28 := rfl

theorem shiftPrefixCode_querySites {r : ℕ} (w k basePC pc : ℕ) :
    (advQuerySitesAux pc (shiftPrefixCode (r := r) w k basePC)).length = 0 := rfl

theorem shiftPrefixCode_haltSites {r : ℕ} (w k basePC pc : ℕ) :
    (advHaltSitesAux pc (shiftPrefixCode (r := r) w k basePC)).length = 0 := rfl

/-- Functional specification of one shifted word `i < m`: `(cur >>> k) ||| ((nxt &&& (2^k - 1)) <<< (w - k))`. -/
@[expose] def shiftedWord (w k m : ℕ) (mem : ℕ → ℕ) (outPtr i : ℕ) : ℕ :=
  let lo := mem (outPtr + i) >>> k
  if i + 1 < m then
    lo ||| ((mem (outPtr + i + 1) &&& (2 ^ k - 1)) <<< (w - k))
  else lo

theorem shiftedWord_lt_two_pow {w k m : ℕ} (_hk : 0 < k) (hkw : k < w)
    (mem : ℕ → ℕ) (outPtr i : ℕ) (hCur : mem (outPtr + i) < 2 ^ w) :
    shiftedWord w k m mem outPtr i < 2 ^ w := by
  unfold shiftedWord
  have hlo : mem (outPtr + i) >>> k < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hCur
  split_ifs with hlt
  · apply Nat.or_lt_two_pow hlo
    rw [Nat.shiftLeft_eq]
    have hAnd : mem (outPtr + i + 1) &&& (2 ^ k - 1) < 2 ^ k := by
      have h1 : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
      exact Nat.and_lt_two_pow (mem (outPtr + i + 1)) h1
    have hMul : (mem (outPtr + i + 1) &&& (2 ^ k - 1)) * 2 ^ (w - k) < 2 ^ k * 2 ^ (w - k) :=
      Nat.mul_lt_mul_of_pos_right hAnd (Nat.two_pow_pos _)
    rw [← Nat.pow_add, Nat.add_sub_cancel' hkw.le] at hMul
    exact hMul
  · exact hlo

theorem testBit_shiftedWord {w k m : ℕ} (_hk : 0 < k) (hkw : k < w)
    (mem : ℕ → ℕ) (outPtr i b : ℕ) (hb : b < w)
    (hCur : mem (outPtr + i) < 2 ^ w) :
    (shiftedWord w k m mem outPtr i).testBit b =
      if b + k < w then (mem (outPtr + i)).testBit (b + k)
      else if i + 1 < m then (mem (outPtr + i + 1)).testBit (b + k - w)
      else false := by
  unfold shiftedWord
  split_ifs with h1 h2 h3
  · rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hge : ¬ w - k ≤ b := by omega
    simp [hge, Nat.add_comm]
  · rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hge : w - k ≤ b := by omega
    have hLoF : (mem (outPtr + i)).testBit (k + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hCur (Nat.pow_le_pow_right (by decide) (by omega)))
    have hSub : b - (w - k) = b + k - w := by omega
    have hLtK : b + k - w < k := by omega
    simp [hge, hLoF, hSub, hLtK]
  · rw [Nat.testBit_shiftRight]; congr 1; omega
  · rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hCur (Nat.pow_le_pow_right (by decide) (by omega)))

/-- If `mem[outPtr .. outPtr + m - 1]` holds `packBits w bs` (`m = wordsFor w bs.length`,
`k ≤ bs.length`), then replacing each word `i < m` by `shiftedWord w k m mem outPtr i` yields
`unpackWords w mem' outPtr (bs.length - k) = bs.drop k`. -/
theorem unpackWords_shifted {w k : ℕ} (hk : 0 < k) (hkw : k < w)
    (mem mem' : ℕ → ℕ) (outPtr : ℕ) (bs : List Bool) (hkl : k ≤ bs.length)
    (hMem : ∀ i < wordsFor w bs.length, mem (outPtr + i) = (packBits w bs).getD i 0)
    (hMem' : ∀ i < wordsFor w bs.length,
      mem' (outPtr + i) = shiftedWord w k (wordsFor w bs.length) mem outPtr i) :
    unpackWords w mem' outPtr (bs.length - k) = bs.drop k := by
  have hw0 : 0 < w := by omega
  apply List.ext_getElem
  · rw [unpackWords_length hw0, List.length_drop]
  · intro j hj1 hj2
    have hj : j < bs.length - k := by rw [unpackWords_length hw0] at hj1; exact hj1
    have hEqD : (unpackWords w mem' outPtr (bs.length - k))[j] =
        (unpackWords w mem' outPtr (bs.length - k)).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
    have hDropD : (bs.drop k)[j] = bs.getD (j + k) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + j < bs.length by omega),
        Nat.add_comm]
    rw [hEqD, hDropD, getD_unpackWords hw0 mem' outPtr (bs.length - k) j hj]
    have hqLt : j / w < wordsFor w bs.length := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have h1 : j < bs.length := by omega
      have h2 : j / w * w ≤ j := Nat.div_mul_le_self j w
      by_contra hge
      have hge' : (bs.length + w - 1) / w ≤ j / w := Nat.le_of_not_lt hge
      have hmul : (bs.length + w - 1) / w * w ≤ j / w * w := Nat.mul_le_mul_right w hge'
      have hdiv := Nat.div_add_mod (bs.length + w - 1) w
      have hmod := Nat.mod_lt (bs.length + w - 1) hw0
      rw [Nat.mul_comm] at hdiv
      omega
    have hCur : mem (outPtr + j / w) < 2 ^ w := by
      rw [hMem _ hqLt]; exact packBits_getD_lt_two_pow hw0 bs _
    rw [hMem' _ hqLt, testBit_shiftedWord hk hkw mem outPtr (j / w) (j % w) (Nat.mod_lt j hw0) hCur]
    split_ifs with hlt hnext
    · rw [hMem _ hqLt]
      have hq : (j + k) / w = j / w := by
        have hdm := Nat.div_add_mod j w
        rw [Nat.mul_comm] at hdm
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [Nat.add_mul, Nat.one_mul]; omega
      have hr : (j + k) % w = j % w + k := by
        have h1 := Nat.div_add_mod j w
        have h2 := Nat.div_add_mod (j + k) w
        rw [hq] at h2; omega
      rw [← hq, ← hr, testBit_packBits_getD hw0]
    · have hAdd : outPtr + j / w + 1 = outPtr + (j / w + 1) := by omega
      rw [hAdd, hMem _ hnext]
      have hq : (j + k) / w = j / w + 1 := by
        have hdm := Nat.div_add_mod j w
        have hmod := Nat.mod_lt j hw0
        rw [Nat.mul_comm] at hdm
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hr : (j + k) % w = j % w + k - w := by
        have h1 := Nat.div_add_mod j w
        have h2 := Nat.div_add_mod (j + k) w
        rw [hq, Nat.mul_add, Nat.mul_one] at h2; omega
      rw [← hq, ← hr, testBit_packBits_getD hw0]
    · exfalso
      apply hnext
      have hjk : (j / w + 1) * w ≤ j + k := by
        have hdm := Nat.div_add_mod j w
        rw [Nat.mul_comm] at hdm
        rw [Nat.succ_mul]; omega
      have hlt' : (j / w + 1) * w < bs.length := by omega
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have hdiv : j / w + 1 ≤ (bs.length - 1) / w := by
        apply Nat.le_div_iff_mul_le hw0 |>.mpr
        omega
      have heq : (bs.length + w - 1) / w = (bs.length - 1) / w + 1 := by
        have : bs.length + w - 1 = bs.length - 1 + w := by omega
        rw [this, Nat.add_div_right _ hw0]
      omega

end ShiftPrefix

/-! ## §5. `.revealDhSecrets` Handler & `SM.corr` Scanner Programs -/

section HandlerPrograms

/-- 34-instruction `.revealDhSecrets` RAM handler: writes 1-word query `qConst` (`qLen` bits)
at `mem[0]`, issues 1 `.query` writing the answer to `mem[0..]`, shifts out the `qLen`-bit query
prefix in-place via `shiftPrefixCode`, and halts with `BitCodec.encode resp`. -/
@[expose] def revDhHandlerCode {r : ℕ} (w qConst qLen basePC : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .const s1 qConst,
    .store s0 s1,
    .const s2 qLen,
    .query s0 s2 s0 s1 ] ++
  shiftPrefixCode w qLen (basePC + 5) ++
  [ .halt s0 s1 ]

@[simp] theorem revDhHandlerCode_length {r : ℕ} (w qConst qLen basePC : ℕ) :
    (revDhHandlerCode (r := r) w qConst qLen basePC).length = 34 := rfl

theorem revDhHandlerCode_querySites {r : ℕ} (w qConst qLen basePC pc : ℕ) :
    (advQuerySitesAux pc (revDhHandlerCode (r := r) w qConst qLen basePC)).length = 1 := rfl

theorem revDhHandlerCode_haltSites {r : ℕ} (w qConst qLen basePC pc : ℕ) :
    (advHaltSitesAux pc (revDhHandlerCode (r := r) w qConst qLen basePC)).length = 1 := rfl

/-- 20-instruction `SM.corr` wire scanner (invoked only when bit 0 of input `bs` is `1`, i.e.,
`gq = .inr (i, sq)`): skips framed `BitCodec.encode i`, reads bit 0 of `BitCodec.encode sq`, and
jumps to `corrPC` if `1` (`SM.corr`) or `fallPC` if `0`. Purely read-only on `mem[1..]`. -/
@[expose] def scanSmCorrCode {r : ℕ} (w basePC corrPC fallPC : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 1,
    .const s1 w,
    .const s2 1,
    .const s3 2,
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .bin .add s0 s0 s3,
    .branch (.eq s5 s2) (basePC + 4),
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .branch (.eq s5 s2) corrPC,
    .jump fallPC ]

@[simp] theorem scanSmCorrCode_length {r : ℕ} (w basePC corrPC fallPC : ℕ) :
    (scanSmCorrCode (r := r) w basePC corrPC fallPC).length = 20 := rfl

theorem scanSmCorrCode_querySites {r : ℕ} (w basePC corrPC fallPC pc : ℕ) :
    (advQuerySitesAux pc (scanSmCorrCode (r := r) w basePC corrPC fallPC)).length = 0 := rfl

theorem scanSmCorrCode_haltSites {r : ℕ} (w basePC corrPC fallPC pc : ℕ) :
    (advHaltSitesAux pc (scanSmCorrCode (r := r) w basePC corrPC fallPC)).length = 0 := rfl

/-- 5-instruction `SM.corr` refusal handler: stores `0` at `mem[0]` and halts with `[false]`
(`BitCodec.encode none`), 0 oracle queries, touching only `mem[0]`. -/
@[expose] def corrHandlerCode {r : ℕ} : RAMProgram (r + 8) :=
  [ .const s0 0,
    .const s1 0,
    .store s0 s1,
    .const s1 1,
    .halt s0 s1 ]

@[simp] theorem corrHandlerCode_length {r : ℕ} :
    (corrHandlerCode (r := r)).length = 5 := rfl

theorem corrHandlerCode_querySites {r : ℕ} (pc : ℕ) :
    (advQuerySitesAux pc (corrHandlerCode (r := r))).length = 0 := rfl

theorem corrHandlerCode_haltSites {r : ℕ} (pc : ℕ) :
    (advHaltSitesAux pc (corrHandlerCode (r := r))).length = 1 := rfl

/-- 71-instruction HNDL Hop-1 prologue prepended to `shiftLift8 71 R₁.handleP`:
* `.inl (.inl .revealDhSecrets)` → `revDhHandlerCode` (1 query to `MPrimGA + BhGA`, 0 state change),
* `.inr (i, .inr P)` (`SM.corr`) → `corrHandlerCode` (0 queries, returns `[false]`, 0 state change),
* all other queries → jumps to `71` (`R₁.handleP` untouched!). -/
@[expose] def hndlHop1Prologue {r : ℕ} (w : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 12,
    .const s4 12,
    .branch (.eq s1 s4) 9,
    .jump 71,
    .const s4 884,
    .branch (.eq s3 s4) 37,
    .jump 71 ] ++
  scanSmCorrCode w 12 32 71 ++
  corrHandlerCode ++
  revDhHandlerCode w 1769 13 37

@[simp] theorem hndlHop1Prologue_length {r : ℕ} (w : ℕ) :
    (hndlHop1Prologue (r := r) w).length = 71 := rfl

theorem hndlHop1Prologue_querySites {r : ℕ} (w pc : ℕ) :
    (advQuerySitesAux pc (hndlHop1Prologue (r := r) w)).length = 1 := rfl

theorem hndlHop1Prologue_haltSites {r : ℕ} (w pc : ℕ) :
    (advHaltSitesAux pc (hndlHop1Prologue (r := r) w)).length = 2 := rfl

/-- 44-instruction HNDL Kind prologue prepended to `shiftLift8 44 R₂.handleP`:
* `.inl (.inl .revealDhSecrets)` → `revDhHandlerCode` (1 query to `MPrimGA + keyIndSpec S`, 0 state change),
* all other queries → jumps to `44` (`R₂.handleP` untouched!). -/
@[expose] def hndlKindPrologue {r : ℕ} (w : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .load s1 s0,
    .const s2 12,
    .branch (.eq s1 s2) 5,
    .jump 44,
    .const s0 1,
    .load s3 s0,
    .const s2 884,
    .branch (.eq s3 s2) 10,
    .jump 44 ] ++
  revDhHandlerCode w 443 11 10

@[simp] theorem hndlKindPrologue_length {r : ℕ} (w : ℕ) :
    (hndlKindPrologue (r := r) w).length = 44 := rfl

theorem hndlKindPrologue_querySites {r : ℕ} (w pc : ℕ) :
    (advQuerySitesAux pc (hndlKindPrologue (r := r) w)).length = 1 := rfl

theorem hndlKindPrologue_haltSites {r : ℕ} (w pc : ℕ) :
    (advHaltSitesAux pc (hndlKindPrologue (r := r) w)).length = 1 := rfl

/-- 59-instruction FS-guarded `SM` wire scanner (invoked only when bit 0 of input `bs` is `1`,
i.e. `gq = .inr (i, sq)`):
* Decodes the low `min (natToBits i).length (w - 1)` bits of `i` into `s7` (`s7 = i` if
  `i < qStart < 2 ^ (w - 2)`, else `s7 ≥ qStart` via sentinel `qStart`),
* Skips any remaining bits of `BitCodec.encode i` in 8 instructions per bit pair,
* Reads bit 0 of `BitCodec.encode sq`:
  - If `1` (`SM.corr P`): jumps to `fallPC` with `s7` holding `i` (if `i < qStart`) or `≥ qStart`;
  - If `0` (non-`corr` SM): if `s7 < qStart` and `mem[corrBase + s7] ≠ 0`, jumps to `refPC`
    (`corrHandlerCode`, returning `[false]` with 0 oracle queries); otherwise sets `s7 := qStart`
    and jumps to `fallPC`. -/
@[expose] def scanSmGuardCode {r : ℕ} (w qStart corrBase basePC refPC fallPC : ℕ) :
    RAMProgram (r + 8) :=
  [ .const s0 1,
    .const s1 w,
    .const s2 1,
    .const s3 1,
    .const s7 0,
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .branch (.eq s5 s2) (basePC + 13),
    .jump (basePC + 39),
    .bin .add s0 s0 s2,
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .branch (.eq s5 s2) (basePC + 22),
    .jump (basePC + 23),
    .bin .add s7 s7 s3,
    .bin .add s0 s0 s2,
    .const s6 (2 * w - 1),
    .branch (.eq s0 s6) (basePC + 28),
    .bin .add s3 s3 s3,
    .jump (basePC + 5),
    .const s7 qStart,
    .const s3 2,
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .bin .add s0 s0 s3,
    .branch (.eq s5 s2) (basePC + 30),
    .jump (basePC + 41),
    .const s3 2,
    .bin .add s0 s0 s3,
    .bin .div s4 s0 s1,
    .bin .add s4 s4 s2,
    .load s5 s4,
    .bin .mod s6 s0 s1,
    .bin .shiftRight s5 s5 s6,
    .bin .and s5 s5 s2,
    .branch (.eq s5 s2) fallPC,
    .const s6 qStart,
    .branch (.lt s7 s6) (basePC + 51),
    .jump fallPC,
    .const s4 corrBase,
    .bin .add s4 s4 s7,
    .load s5 s4,
    .const s6 0,
    .branch (.eq s5 s6) (basePC + 57),
    .jump refPC,
    .const s7 qStart,
    .jump fallPC ]

@[simp] theorem scanSmGuardCode_length {r : ℕ} (w qStart corrBase basePC refPC fallPC : ℕ) :
    (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC).length = 59 := rfl

theorem scanSmGuardCode_querySites {r : ℕ} (w qStart corrBase basePC refPC fallPC pc : ℕ) :
    (advQuerySitesAux pc (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)).length = 0 := rfl

theorem scanSmGuardCode_haltSites {r : ℕ} (w qStart corrBase basePC refPC fallPC pc : ℕ) :
    (advHaltSitesAux pc (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)).length = 0 := rfl

/-- 12-instruction FS post-`corr` epilogue appended right after `shiftLift8 112 R₁.handleP.dropLast`:
if `s7 < qStart` and output bit 0 is `1` (`some _`), marks `mem[corrBase + s7] := 1`, then
executes `.halt (emb8 ptr) (emb8 len)`. -/
@[expose] def corrEpilogueCode {r : ℕ} (qStart corrBase epPC : ℕ) (ptr len : Fin r) :
    RAMProgram (r + 8) :=
  [ .const s0 qStart,
    .branch (.lt s7 s0) (epPC + 3),
    .jump (epPC + 11),
    .load s0 (emb8 ptr),
    .const s1 1,
    .bin .and s0 s0 s1,
    .branch (.eq s0 s1) (epPC + 8),
    .jump (epPC + 11),
    .const s0 corrBase,
    .bin .add s0 s0 s7,
    .store s0 s1,
    .halt (emb8 ptr) (emb8 len) ]

@[simp] theorem corrEpilogueCode_length {r : ℕ} (qStart corrBase epPC : ℕ) (ptr len : Fin r) :
    (corrEpilogueCode (r := r) qStart corrBase epPC ptr len).length = 12 := rfl

theorem corrEpilogueCode_querySites {r : ℕ} (qStart corrBase epPC : ℕ) (ptr len : Fin r) (pc : ℕ) :
    (advQuerySitesAux pc (corrEpilogueCode (r := r) qStart corrBase epPC ptr len)).length = 0 := rfl

theorem corrEpilogueCode_haltSites {r : ℕ} (qStart corrBase epPC : ℕ) (ptr len : Fin r) (pc : ℕ) :
    (advHaltSitesAux pc (corrEpilogueCode (r := r) qStart corrBase epPC ptr len)).length = 1 := rfl

/-- 112-instruction FS-guarded HNDL Hop-1 prologue prepended to
`shiftLift8 112 R₁.handleP.dropLast ++ corrEpilogueCode ...`:
* `.inl (.inl .revealDhSecrets)` → `revDhHandlerCode` (1 query to `MPrimGA + BhGA`, 0 state change),
* `.inr (i, .inl sq)` with `i < qStart` and `mem[corrBase + i] ≠ 0` → `corrHandlerCode`
  (0 queries, returns `[false]`, 0 state change),
* `.inr (i, .inr P)` (`SM.corr`) → jumps to `112` with `s7 = i` (if `i < qStart`, else `≥ qStart`)
  so `corrEpilogueCode` sets `mem[corrBase + i] := 1` iff `R₁.handleP` returns `some _`,
* all other queries → sets `s7 := qStart` and jumps to `112` (`R₁.handleP` untouched!). -/
@[expose] def hndlHop1FsPrologue {r : ℕ} (w qStart corrBase : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 14,
    .const s4 12,
    .branch (.eq s1 s4) 10,
    .const s7 qStart,
    .jump 112,
    .const s4 884,
    .branch (.eq s3 s4) 78,
    .const s7 qStart,
    .jump 112 ] ++
  scanSmGuardCode w qStart corrBase 14 73 112 ++
  corrHandlerCode ++
  revDhHandlerCode w 1769 13 78

@[simp] theorem hndlHop1FsPrologue_length {r : ℕ} (w qStart corrBase : ℕ) :
    (hndlHop1FsPrologue (r := r) w qStart corrBase).length = 112 := rfl

theorem hndlHop1FsPrologue_querySites {r : ℕ} (w qStart corrBase pc : ℕ) :
    (advQuerySitesAux pc (hndlHop1FsPrologue (r := r) w qStart corrBase)).length = 1 := rfl

theorem hndlHop1FsPrologue_haltSites {r : ℕ} (w qStart corrBase pc : ℕ) :
    (advHaltSitesAux pc (hndlHop1FsPrologue (r := r) w qStart corrBase)).length = 2 := rfl

end HandlerPrograms

end Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
