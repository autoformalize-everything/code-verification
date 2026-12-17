/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Native Word-RAM Realization of `verifyMacSkipAdv`

Constructs a concrete 16-register native word-RAM program `verifyMacSkipProg` (`w = 128`,
`RAMMacros.none`) realizing `cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)` within the benchmark
budget (`T_A = 2 ^ 64`, `Q = 2064`, `D_A = 2 ^ 32`, `n = 2 ^ 16`, single bank `< 2 ^ 124`),
discharging `BenchmarkAdmissibleAdversary ℓ (verifyMacSkipAdv ℓ)` for every `ℓ ≤ 1024`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot ShortAnsAt bitsToNat eqOnAnsAt evalOracleRAM natFieldBits natToBits
  packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords wordBits
  wordsFor writeWords)
open MainSecurity.Complexity (AddressBankCap WordRAMGameRealizesBudget)
open CryptoGames (Party)
open SignalPqxdh (KeyIndQuery KeyIndResponse PreKeyBundleInput SessionId)
open CryptoVerification.E2E (BHDRCtlQuery cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhKeygenCliGA cliKeygenBitCodecDrSigma
  cliKeygenBitCodecX25519Pt cliKeygenGameAnsBudget cliKeygenInhabitedX25519Pt)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkAdmissibleAdversary benchmarkAdvice
  benchmarkMaxMsgLen benchmarkN benchmarkQep benchmarkQueries benchmarkSetup benchmarkSteps
  benchmarkW)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow lawfulBitCodec_bitVec
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.DslWordCodecProofs (flatMap_wordBits_length packBits_length
  packBits_lt packBits_spec wordBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (forgedWhisper forgedWhisper_length
  forgedWhisper_split)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv (cliGameAdversaryReassoc_verifyMacSkipAdv
  enc_genSPK enc_initPrin0 enc_initPrin1 enc_list_bv8_len enc_nat_five enc_nat_four enc_nat_one
  enc_nat_two enc_nat_zero injectLoopReassoc maxBundleRespBits prin0 prin1 runOneSessionReassoc
  sendIdx0 sendIdx1 sendIdx2 spkIdx0 verifyMacSkipAdv verifyMacSkipAdv_allQueriesFit
  verifyMacSkipAdv_bounds verifyMacSkipAdv_honestCoins verifyMacSkipReassoc)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. Bit-Packing, `unpackWords`, and `natFieldBits` Helpers -/

private theorem wordsFor_128_eq (n : ℕ) : wordsFor 128 n = (n + 127) / 128 := by
  unfold wordsFor; rfl

private theorem wordsFor_128_pos {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 128) : wordsFor 128 n = 1 := by
  rw [wordsFor_128_eq]; omega

private theorem wordsFor_128_le {n m : ℕ} (h : n ≤ m) : wordsFor 128 n ≤ wordsFor 128 m := by
  rw [wordsFor_128_eq, wordsFor_128_eq]; exact Nat.div_le_div_right (by omega)

private theorem le_wordsFor_mul (w : ℕ) (hw : 0 < w) (n : ℕ) : n ≤ wordsFor w n * w := by
  unfold wordsFor; rw [ite_eq_right (by omega)]
  have hmod := Nat.div_add_mod (n + w - 1) w; have hlt := Nat.mod_lt (n + w - 1) hw
  rw [Nat.mul_comm] at hmod; omega

private theorem natToBits_length_le : ∀ (k n : ℕ), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by have h0 : n = 0 := Nat.lt_one_iff.mp hn; subst h0; simp [natToBits]
  | _ + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hn => by
      have ih := natToBits_length_le k ((m + 1) / 2) (by rw [Nat.pow_succ] at hn; omega)
      unfold natToBits; simp only [List.length_cons]; omega

private theorem natFieldBits_le_of_lt_pow {k n : ℕ} (hn : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits; have := natToBits_length_le k n hn; omega

private theorem packBits_getD_lt (bs : List Bool) (i : ℕ) : (packBits 128 bs).getD i 0 < 2 ^ 128 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < (packBits 128 bs).length
  · rw [List.getElem?_eq_getElem hi]; exact packBits_lt 128 bs _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]; decide

private theorem list_flatMap_getElem_wordBits (w : ℕ) (hw : 0 < w) (ws : List ℕ) (pos : ℕ)
    (hpos : pos < ws.length * w) :
    (ws.flatMap (wordBits w))[pos]'(by rw [flatMap_wordBits_length]; exact hpos) =
      (ws[pos / w]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))).testBit (pos % w) := by
  induction ws generalizing pos with
  | nil => simp at hpos
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      by_cases hlt : pos < w
      · rw [List.getElem_append_left (by rw [wordBits_length]; exact hlt)]
        simp [wordBits, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hge : w ≤ pos := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by rw [wordBits_length]; exact hge)]
        have hrec := ih (pos - w) (by simp only [List.length_cons, Nat.succ_mul] at hpos; omega)
        have hd : pos / w = (pos - w) / w + 1 := by have := Nat.div_eq_sub_div hw hge; omega
        simp only [wordBits_length, hrec, hd, Nat.mod_eq_sub_mod hge, List.getElem_cons_succ]

private theorem unpackWords_length (w : ℕ) (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) :
    (unpackWords w mem a n).length = n := by
  unfold unpackWords
  rw [List.length_take, ← List.flatMap_map, flatMap_wordBits_length, List.length_map,
    List.length_range, Nat.min_eq_left (le_wordsFor_mul w hw n)]

private theorem unpackWords_getElem (w : ℕ) (hw : 0 < w) (mem : ℕ → ℕ) (a n pos : ℕ) (hpos : pos < n) :
    (unpackWords w mem a n)[pos]'(by rw [unpackWords_length w hw]; exact hpos) =
      (mem (a + pos / w)).testBit (pos % w) := by
  unfold unpackWords; rw [List.getElem_take]
  have hmap : ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))) =
      ((List.range (wordsFor w n)).map fun i => mem (a + i)).flatMap (wordBits w) := by
    rw [List.flatMap_map]
  have hge := le_wordsFor_mul w hw n
  have hmul : pos < ((List.range (wordsFor w n)).map fun i => mem (a + i)).length * w := by
    simp only [List.length_map, List.length_range]; omega
  have hEq : (((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i)))[pos]'(by
      rw [hmap, flatMap_wordBits_length, List.length_map, List.length_range]; omega)) =
      (((List.range (wordsFor w n)).map fun i => mem (a + i)).flatMap (wordBits w))[pos]'(by
      rw [flatMap_wordBits_length]; exact hmul) := by congr 1
  rw [hEq, list_flatMap_getElem_wordBits w hw _ pos hmul]; simp

private theorem testBit_packBits (w : ℕ) (hw : 0 < w) (bs : List Bool) (pos : ℕ) (hpos : pos < bs.length) :
    ((packBits w bs).getD (pos / w) 0).testBit (pos % w) = bs[pos] := by
  obtain ⟨k, _, hspec⟩ := packBits_spec hw bs
  have hlen : (packBits w bs).length = wordsFor w bs.length := packBits_length hw bs
  have hmul : pos < (packBits w bs).length * w := by
    rw [hlen]; exact lt_of_lt_of_le hpos (le_wordsFor_mul w hw bs.length)
  have hdivLt : pos / w < (packBits w bs).length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdivLt, Option.getD_some,
    ← list_flatMap_getElem_wordBits w hw (packBits w bs) pos hmul]
  have hidx : ((packBits w bs).flatMap (wordBits w))[pos]'(by rw [flatMap_wordBits_length]; exact hmul) =
      (bs ++ List.replicate k false)[pos]'(by rw [List.length_append]; omega) := by congr 1
  rw [hidx, List.getElem_append_left hpos]

private theorem testBit_bitsToNat_of_lt (bs : List Bool) (pos : ℕ) (hpos : pos < bs.length) :
    (bitsToNat bs).testBit pos = bs[pos] := by
  induction bs generalizing pos with
  | nil => simp at hpos
  | cons b tl ih =>
      cases pos with
      | zero => rw [Nat.testBit_zero]; cases b <;> simp [bitsToNat]
      | succ k =>
          rw [Nat.testBit_succ, show bitsToNat (b :: tl) / 2 = bitsToNat tl by cases b <;> (simp [bitsToNat]; try omega)]
          exact ih k (by simp at hpos; omega)

private theorem testBit_eq_false_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem testBit_bitsToNat_ge (bs : List Bool) (pos : ℕ) (hpos : bs.length ≤ pos) :
    (bitsToNat bs).testBit pos = false :=
  testBit_eq_false_of_lt (lt_of_lt_of_le (bitsToNat_lt_two_pow bs) (Nat.pow_le_pow_right (by decide) hpos))

private theorem unpackWords_single_word (mem : ℕ → ℕ) (a : ℕ) (bs : List Bool)
    (hlen : bs.length ≤ 128) (hmem : mem a = bitsToNat bs) :
    unpackWords 128 mem a bs.length = bs := by
  apply List.ext_getElem (unpackWords_length 128 (by decide) mem a bs.length)
  intro pos _ h2
  rw [unpackWords_getElem 128 (by decide) mem a bs.length pos h2,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero, hmem,
    testBit_bitsToNat_of_lt bs pos h2]

private theorem testBit_shiftLeft_right_clear (x k i : ℕ) :
    ((x >>> k) <<< k).testBit i = (decide (k ≤ i) && x.testBit i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ i <;> simp [h, Nat.testBit_shiftRight]

private theorem testBit_and_two_pow_sub_one (x k i : ℕ) :
    (x &&& (2 ^ k - 1)).testBit i = (decide (i < k) && x.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem shiftRight_lt_two_pow {x k : ℕ} (hx : x < 2 ^ 128) : x >>> k < 2 ^ 128 := by
  rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx

private theorem shiftLeft_and_mask_lt (w1 delta : ℕ) (hd : delta ≤ 128) :
    (w1 &&& (2 ^ delta - 1)) <<< (128 - delta) < 2 ^ 128 := by
  have ha : w1 &&& (2 ^ delta - 1) < 2 ^ delta := by
    have : w1 &&& (2 ^ delta - 1) ≤ 2 ^ delta - 1 := Nat.and_le_right
    have : 1 ≤ 2 ^ delta := Nat.one_le_two_pow; omega
  rw [Nat.shiftLeft_eq]
  have hmul := Nat.mul_lt_mul_of_pos_right ha (by positivity : 0 < 2 ^ (128 - delta))
  rwa [← Nat.pow_add, Nat.add_sub_cancel' hd] at hmul

private theorem shift_combine_lt (w0 w1 delta : ℕ) (hd : delta ≤ 128) (hw0 : w0 < 2 ^ 128) :
    (w0 >>> delta) ||| ((w1 &&& (2 ^ delta - 1)) <<< (128 - delta)) < 2 ^ 128 :=
  Nat.or_lt_two_pow (shiftRight_lt_two_pow hw0) (shiftLeft_and_mask_lt w1 delta hd)

private theorem clear_or_hdr_lt (w0 hdrLen hdrVal : ℕ) (hw0 : w0 < 2 ^ 128)
    (hLen : hdrLen ≤ 128) (hHdr : hdrVal < 2 ^ hdrLen) :
    ((w0 >>> hdrLen) <<< hdrLen) ||| hdrVal < 2 ^ 128 :=
  Nat.or_lt_two_pow
    (by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hw0)
    (lt_of_lt_of_le hHdr (Nat.pow_le_pow_right (by decide) hLen))

private theorem fits_of_lt_65537 {x : ℕ} (hx : x < 65537) : Fits 128 x := lt_trans hx (by decide)

/-! ## 2. Joint Step-Inductive Word-RAM Engine (`JointOK`) -/

/-- Default output decoding used by `evalOracleRAM` when `Out = Bool`. -/
@[expose] def decodeRamBool (dOut : Bool) : Option (List Bool × RAMCfg 16) → Bool
  | some (out, _) =>
      match BitCodec.decode (α := Bool) out with
      | some (y, _) => y
      | none => dOut
  | none => dOut

/-- All touched addresses fit below `65537` (which implies both `card ≤ 65537` and `< 2 ^ 124`). -/
@[expose] def MemSmall (touched : Finset ℕ) : Prop :=
  ∀ a ∈ touched, a < 65537

private theorem memSmall_card {touched : Finset ℕ} (h : MemSmall touched) :
    touched.card ≤ 65537 := by
  have hsub : touched ⊆ Finset.range 65537 := fun a ha => Finset.mem_range.mpr (h a ha)
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem memSmall_bank {touched : Finset ℕ} (h : MemSmall touched) :
    ∀ a ∈ touched, a < AddressBankCap.single.toNat benchmarkW := fun a ha =>
  lt_trans (h a ha) (by show 65537 < 2 ^ (128 - 4); decide)

private theorem memSmall_insert {touched : Finset ℕ} (h : MemSmall touched)
    (a : ℕ) (ha : a < 65537) : MemSmall (insert a touched) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact ha
  · exact h x hx'

private theorem memSmall_union_ico {touched : Finset ℕ} {a b : ℕ}
    (h : MemSmall touched) (hb : b ≤ 65537) : MemSmall (touched ∪ Finset.Ico a b) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx' | hx'
  · exact h x hx'
  · exact lt_of_lt_of_le (Finset.mem_Ico.mp hx').2 hb

/-- Joint certificate from `(fuel, c)` discharging `ramRunHaltsAt`, `ramCanonQueriesWhere`, and
`eqOnAnsAt` in a single pass over `ramStepWithin`. -/
@[expose] def JointOK {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (p : RAMProgram 16) (ansBudget : spec.Domain → ℕ)
    (fuel : ℕ) (c : RAMCfg 16) (m : OracleComp (unifSpec + spec) Bool) : Prop :=
  ramRunHaltsAt spec 128 p benchmarkSteps benchmarkQueries.qTot 65537 ansBudget MemSmall
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c ∧
  ramCanonQueriesWhere spec 128
    (fun rawLen bs => rawLen ≤ benchmarkN ∧ ∃ q : spec.Domain, bs = BitCodec.encode q)
    p benchmarkSteps ansBudget fuel c ∧
  eqOnAnsAt (spec := spec) ansBudget
    (decodeRamBool false <$> ramRunWithin (spec := spec) 128 RAMMacros.none p benchmarkSteps fuel c)
    m

section JointOKLemmas

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
  {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
  {m : OracleComp (unifSpec + spec) Bool}

private theorem jointOK_det {c c' : RAMCfg 16}
    (hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c = pure (.next c'))
    (hnoq : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen))
    (ht : c.time ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel c' m) :
    JointOK spec p ansBudget (fuel + 1) c m := by
  have hstEq : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c), st = .next c' :=
    fun st hst => by rw [hstep] at hst; simpa [supportAnsAt] using hst
  refine ⟨⟨ht, hq, memSmall_card hm, hm, ?_, fun st hst => hstEq st hst ▸ hnext.1⟩,
    ⟨?_, fun st hst => hstEq st hst ▸ hnext.2.1⟩, ?_⟩
  · unfold ramQueryPreOK
    cases hp : p[c.pc]? with
    | none => trivial
    | some ins => cases ins <;> first | exact (hnoq _ _ _ _ hp).elim | trivial
  · cases hp : p[c.pc]? with
    | none => trivial
    | some ins => cases ins <;> first | exact (hnoq _ _ _ _ hp).elim | trivial
  · unfold eqOnAnsAt; rw [ramRunWithin, hstep, pure_bind]; exact hnext.2.2

private theorem jointOK_const {d : Fin 16} {v : ℕ}
    (hp : p[pc]? = some (.const d v)) (hv : Fits 128 v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, hv, RAMData.set])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_copy_eq {d s : Fin 16} {v : ℕ}
    (hp : p[pc]? = some (.copy d s)) (hval : regs s = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, RAMData.set, hval])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_bin_eq {op : RAMBinOp} {d i j : Fin 16} {v : ℕ}
    (hp : p[pc]? = some (.bin op d i j)) (hval : op.eval (regs i) (regs j) = v) (hv : Fits 128 v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, hval, hv, RAMData.set])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_load_eq {d a : Fin 16} {addr v : ℕ}
    (hp : p[pc]? = some (.load d a)) (haddr : regs a = addr) (hval : mem addr = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, insert addr tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, RAMData.set, haddr, hval])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_store_eq {a s : Fin 16} {addr v : ℕ}
    (hp : p[pc]? = some (.store a s)) (haddr : regs a = addr) (hval : regs s = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨pc + 1, ⟨regs, Function.update mem addr v⟩, tm + 1, qs, insert addr tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, haddr, hval])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_jump {t : ℕ} (hp : p[pc]? = some (.jump t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨t, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_branch_lt {i j : Fin 16} {t : ℕ}
    (hp : p[pc]? = some (.branch (.lt i j) t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨if regs i < regs j then t else pc + 1, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_branch_eq {i j : Fin 16} {t : ℕ}
    (hp : p[pc]? = some (.branch (.eq i j) t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨if regs i = regs j then t else pc + 1, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h) (by dsimp; omega) hq hm hnext

private theorem jointOK_halt_false {c : RAMCfg 16} {ptr len : Fin 16}
    (hp : p[c.pc]? = some (.halt ptr len)) (hptr : c.data.regs ptr ≤ 65536)
    (hlen : c.data.regs len = 1) (hzero : c.data.mem (c.data.regs ptr) = 0)
    (ht : c.time + 2 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched) :
    JointOK spec p ansBudget (fuel + 1) c (pure false) := by
  have hwf1 : wordsFor 128 1 = 1 := wordsFor_128_pos le_rfl (by decide)
  have hfit : Fits 128 (c.data.regs ptr + 1) :=
    lt_of_le_of_lt (by omega : c.data.regs ptr + 1 ≤ 65537) (by decide)
  have hunp : unpackWords 128 c.data.mem (c.data.regs ptr) 1 = [false] :=
    unpackWords_single_word c.data.mem (c.data.regs ptr) [false] (by decide) hzero
  let c' : RAMCfg 16 :=
    { c with time := c.time + 2, touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + 1) }
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c = pure (.halt [false] c') := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, hlen, hwf1, show c.time + (1 + 1) ≤ benchmarkSteps by omega,
      ↓reduceIte, hfit, hunp, pure_bind, c', show c.time + 1 + 1 = c.time + 2 by omega]
  have hm' : MemSmall c'.touched := memSmall_union_ico hm (by omega)
  have hstEq : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c),
      st = .halt [false] c' := fun st hst => by rw [hstep] at hst; simpa [supportAnsAt] using hst
  refine ⟨⟨by omega, hq, memSmall_card hm, hm, by simp [ramQueryPreOK, hp],
      fun st hst => by rw [hstEq st hst]; exact ⟨ht, hq, memSmall_card hm', hm', ⟨false, [], rfl⟩⟩⟩,
    ⟨by simp [hp], fun st hst => by rw [hstEq st hst]; trivial⟩, ?_⟩
  unfold eqOnAnsAt; rw [ramRunWithin, hstep, pure_bind]; simp [decodeRamBool, BitCodec.decode]

private theorem jointOK_rand255 {d s : Fin 16} {k : Fin 256 → OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.rand d s)) (hsReg : regs s = 255)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : ∀ v : Fin 256,
      JointOK spec p ansBudget fuel ⟨pc + 1, ⟨Function.update regs d v.val, mem⟩, tm + 1, qs, tc⟩ (k v)) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩
      (query (spec := unifSpec + spec) (.inl 255) >>= k) := by
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ =
      (query (spec := unifSpec + spec) (.inl 255) : OracleComp (unifSpec + spec) (Fin 256)) >>=
        fun v => pure (.next ⟨pc + 1, ⟨Function.update regs d v.val, mem⟩, tm + 1, qs, tc⟩) := by
    unfold ramStepWithin ramStep; simp only [hp, ramInstrPreCost, ht, ↓reduceIte, bind_assoc]; rw [hsReg]
    refine bind_congr fun v => ?_
    simp only [show Fits 128 v.val from lt_trans v.isLt (by decide), ↓reduceIte, pure_bind, ht, RAMData.set]
  have hsupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩),
      ∃ v : Fin 256, st = .next ⟨pc + 1, ⟨Function.update regs d v.val, mem⟩, tm + 1, qs, tc⟩ := by
    intro st hst; rw [hstep] at hst; unfold supportAnsAt at hst; rw [simulateQ_bind] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨v, _, hv⟩
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; exact ⟨v, hv⟩
  refine ⟨⟨by dsimp; omega, hq, memSmall_card hm, hm, by simp [ramQueryPreOK, hp],
      fun st hst => by rcases hsupp st hst with ⟨v, rfl⟩; exact (hnext v).1⟩,
    ⟨by simp [hp], fun st hst => by rcases hsupp st hst with ⟨v, rfl⟩; exact (hnext v).2.1⟩, ?_⟩
  unfold eqOnAnsAt; rw [ramRunWithin, hstep, bind_assoc]; simp only [pure_bind]
  rw [map_eq_pure_bind, bind_assoc, simulateQ_bind, simulateQ_bind]
  exact bind_congr fun v => by rw [← map_eq_pure_bind]; exact (hnext v).2.2

private theorem jointOK_query {c : RAMCfg 16} {ptr len out outLen : Fin 16}
    {q : spec.Domain} {k : spec.Range q → OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hptrEnd : c.data.regs ptr + wordsFor 128 (c.data.regs len) ≤ 65537)
    (hlenLe : c.data.regs len ≤ benchmarkN)
    (hunpack : unpackWords 128 c.data.mem (c.data.regs ptr) (c.data.regs len) = BitCodec.encode q)
    (hdec : BitCodec.decode (α := spec.Domain) (BitCodec.encode q) = some (q, []))
    (htPre : c.time + 1 + wordsFor 128 (c.data.regs len) ≤ benchmarkSteps)
    (hqPre : c.queries + 1 ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched)
    (hAnsOk : ∀ (ans : spec.Range q), ShortAnsAt spec ansBudget q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits 128 bits
      Fits 128 bits.length ∧ Fits 128 (c.data.regs out + ws.length) ∧
      c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length ≤ benchmarkSteps ∧
      JointOK spec p ansBudget fuel
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs out) ws⟩
          time := c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length
          queries := c.queries + 1
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor 128 (c.data.regs len)) ∪
            Finset.Ico (c.data.regs out) (c.data.regs out + ws.length) }
        (k ans)) :
    JointOK spec p ansBudget (fuel + 1) c (query (spec := unifSpec + spec) (.inr q) >>= k) := by
  have hqFit : Fits 128 (c.data.regs ptr + wordsFor 128 (c.data.regs len)) := lt_of_le_of_lt hptrEnd (by decide)
  have hmPre : MemSmall (c.touched ∪ Finset.Ico (c.data.regs ptr) _) := memSmall_union_ico hm hptrEnd
  let mkNext (ans : spec.Range q) : RAMCfg 16 :=
    let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits 128 bits
    { pc := c.pc + 1
      data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs out) ws⟩
      time := c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length
      queries := c.queries + 1
      touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor 128 (c.data.regs len)) ∪
        Finset.Ico (c.data.regs out) (c.data.regs out + ws.length) }
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c =
      (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits 128 bits
          if Fits 128 bits.length ∧ Fits 128 (c.data.regs out + ws.length) then
            if (mkNext ans).time ≤ benchmarkSteps then pure (.next (mkNext ans)) else pure .fault
          else pure .fault := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, show c.time + (1 + wordsFor 128 (c.data.regs len)) ≤ benchmarkSteps by omega,
      ↓reduceIte, hqFit, hunpack, hdec, bind_assoc, mkNext]
    exact bind_congr fun ans => by split_ifs <;> simp only [pure_bind, ↓reduceIte, *]
  have hSimQ : simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) =
      Subtype.val <$> (query (spec := unifSpec + MainSecurity.specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + MainSecurity.specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a }) := by simp [restrictAnsAt]
  have hsupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c),
      ∃ (a : spec.Range q), ShortAnsAt spec ansBudget q a ∧ st = .next (mkNext a) := by
    intro st hst; rw [hstep] at hst; unfold supportAnsAt at hst; rw [simulateQ_bind, hSimQ] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨ans, hans, hst'⟩
    rw [support_map] at hans; rcases hans with ⟨⟨a, ha⟩, -, rfl⟩
    obtain ⟨hf1, hf2, ht', _⟩ := hAnsOk a ha; dsimp only at hst'
    simp only [hf1, hf2, and_self, ↓reduceIte, mkNext, ht', simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hst'
    exact ⟨a, ha, hst'⟩
  refine ⟨⟨by omega, by omega, memSmall_card hm, hm,
      by simp only [ramQueryPreOK, hp]; exact ⟨hqPre, memSmall_card hmPre, hmPre⟩,
      fun st hst => by rcases hsupp st hst with ⟨a, ha, rfl⟩; exact (hAnsOk a ha).2.2.2.1⟩,
    ⟨by simp only [hp, hunpack]; intro _; exact ⟨hlenLe, q, rfl⟩,
      fun st hst => by rcases hsupp st hst with ⟨a, ha, rfl⟩; exact (hAnsOk a ha).2.2.2.2.1⟩, ?_⟩
  unfold eqOnAnsAt; simp only [ramRunWithin, hstep, map_eq_pure_bind, bind_assoc, simulateQ_bind, hSimQ]
  refine bind_congr fun a => ?_
  obtain ⟨hf1, hf2, ht', hJ⟩ := hAnsOk a.val a.property
  simp only [hf1, hf2, and_self, ↓reduceIte, mkNext, ht', simulateQ_pure, pure_bind]
  rw [← map_eq_pure_bind, ← simulateQ_map]; exact hJ.2.2

end JointOKLemmas

/-! ## 3. Codec Decoding and `genSPK` Tag-4 Prefix-Freeness -/

private abbrev CliGA (ℓ : ℕ) := BhKeygenCliGA benchmarkSetup ℓ

private abbrev sigEnc {ℓ : ℕ} {q : (CliGA ℓ).Domain} (a : (CliGA ℓ).Range q) : List Bool :=
  BitCodec.encode (α := Σ q', (CliGA ℓ).Range q') ⟨q, a⟩

private abbrev spkAnsBits (ℓ : ℕ) (bnd : PreKeyBundleInput) : List Bool :=
  BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++
    BitCodec.encode (KeyIndResponse.bundleResp bnd)

private theorem decode_keyInd (ℓ : ℕ) (q : KeyIndQuery benchmarkSetup) :
    BitCodec.decode (α := (CliGA ℓ).Domain) (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl q))) =
      some (.inl (.inl q), []) := by
  have h := lawful_keyIndQuery benchmarkSetup q []; rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2)) (Option.map (fun p => (Sum.inl p.1, p.2))
    (BitCodec.decode (α := KeyIndQuery benchmarkSetup) (BitCodec.encode q))) = _
  rw [h]; rfl

private theorem decode_startDR (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk) :
    BitCodec.decode (α := (CliGA ℓ).Domain)
      (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inr (.startDR (.sendNoOPK prin0 s))))) =
      some (.inl (.inr (.startDR (.sendNoOPK prin0 s))), []) := by
  have h := lawful_sessionId benchmarkSetup (SessionId.sendNoOPK prin0 s) []; rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2)) (Option.map (fun p => (Sum.inr p.1, p.2))
    (Option.map (fun p => (BHDRCtlQuery.startDR p.1, p.2))
      (BitCodec.decode (α := SessionId benchmarkSetup)
        (BitCodec.encode (SessionId.sendNoOPK (S := benchmarkSetup) prin0 s))))) = _
  rw [h]; rfl

private theorem decode_injectA (ℓ s : ℕ) (bs : List (BitVec 8)) :
    BitCodec.decode (α := (CliGA ℓ).Domain)
      (BitCodec.encode (α := (CliGA ℓ).Domain) (.inr (s, .inl (.inr (.A, bs))))) =
      some (.inr (s, .inl (.inr (.A, bs))), []) := by
  let sm := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain
  have hParty : LawfulBitCodec Party := by rintro (_ | _) rest <;> simp [BitCodec.encode, BitCodec.decode]
  have hPair := lawfulBitCodec_prod hParty (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (.A, bs) []
  rw [List.append_nil] at hPair
  have hInner : BitCodec.decode (α := sm) (BitCodec.encode (α := sm) (.inl (.inr (.A, bs)))) =
      some (.inl (.inr (.A, bs)), []) := by
    change Option.map (fun p => (Sum.inl p.1, p.2)) (Option.map (fun p => (Sum.inr p.1, p.2))
      (BitCodec.decode (α := Party × List (BitVec 8)) (BitCodec.encode (α := Party × List (BitVec 8)) (.A, bs)))) = _
    rw [hPair]; rfl
  have hProd : BitCodec.decode (α := ℕ × sm) (BitCodec.encode (α := ℕ × sm) (s, .inl (.inr (.A, bs)))) =
      some ((s, .inl (.inr (.A, bs))), []) := by
    change (do let (a, r1) ← BitCodec.decode (α := ℕ) (BitCodec.encode s ++ BitCodec.encode (α := sm) (.inl (.inr (.A, bs))))
               let (b, r2) ← BitCodec.decode (α := sm) r1; some ((a, b), r2)) = _
    rw [lawfulBitCodec_nat]; dsimp only [Bind.bind, Option.bind]; rw [hInner]
  change Option.map (fun p => (Sum.inr p.1, p.2))
    (BitCodec.decode (α := ℕ × sm) (BitCodec.encode (α := ℕ × sm) (s, .inl (.inr (.A, bs))))) = _
  rw [hProd]; rfl

private theorem sigma_genSPK_encode (ℓ : ℕ) (rSpk : KeyIndResponse) :
    sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk =
      BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode rSpk := by
  change false :: false :: (BitCodec.encode (KeyIndQuery.genSPK (S := benchmarkSetup) prin1 spkIdx0) ++ BitCodec.encode rSpk) =
    (false :: false :: BitCodec.encode (KeyIndQuery.genSPK (S := benchmarkSetup) prin1 spkIdx0)) ++ BitCodec.encode rSpk
  simp [List.cons_append]

private theorem genSPK_check_iff (ℓ : ℕ) (rSpk : KeyIndResponse) :
    let bits := sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk
    let w0 := (packBits 128 bits).getD 0 0
    (22 ≤ bits.length ∧ bits.length ≤ maxBundleRespBits ∧ ((w0 >>> 14) &&& 255) = 0x35) ↔
    ∃ bnd, rSpk = .bundleResp bnd ∧ (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits := by
  intro bits w0
  have hbits := sigma_genSPK_encode ℓ rSpk
  have hprefLen : (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0)))).length = 14 := by
    rw [enc_genSPK]; rfl
  have hbitsLen : bits.length = 14 + (BitCodec.encode rSpk).length := by
    dsimp only [bits]; rw [hbits, List.length_append, hprefLen]
  have htag4 : bitsToNat (BitCodec.encode (4 : ℕ)) = 0x35 := by rw [enc_nat_four]; decide
  have htag4Len : (BitCodec.encode (4 : ℕ)).length = 8 := by rw [enc_nat_four]; rfl
  have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
  have hw0_bit : ∀ i < 8, (hpos : 14 + i < bits.length) →
      ((w0 >>> 14) &&& 255).testBit i = bits[14 + i]'hpos := fun i hi hpos => by
    have htb := testBit_packBits 128 (by decide) bits (14 + i) hpos
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htb
    rw [h255, testBit_and_two_pow_sub_one, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight, htb]
  constructor
  · rintro ⟨hge22, hleMax, hw0⟩
    have hrLen : 8 ≤ (BitCodec.encode rSpk).length := by omega
    have htake : (BitCodec.encode rSpk).take 8 = BitCodec.encode (4 : ℕ) := by
      apply List.ext_getElem (by simp [htag4Len, hrLen])
      intro i _ hi2
      have hi : i < 8 := by rw [htag4Len] at hi2; exact hi2
      have hpos : 14 + i < bits.length := by omega
      rw [List.getElem_take]
      have hbitEq : bits[14 + i]'hpos = (BitCodec.encode rSpk)[i]'(by omega) := by
        have h1 : bits[14 + i]'hpos = (BitCodec.encode (α := (CliGA ℓ).Domain)
            (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode rSpk)[14 + i]'(by rw [← hbits]; exact hpos) := by
          congr 1
        rw [h1, List.getElem_append_right (by omega)]; simp only [hprefLen, Nat.add_sub_cancel_left]
      rw [← hbitEq, ← hw0_bit i hi hpos, hw0, ← htag4, testBit_bitsToNat_of_lt _ i (by rw [htag4Len]; exact hi)]
    have hdec4 : BitCodec.decode (α := ℕ) (BitCodec.encode rSpk) = some (4, (BitCodec.encode rSpk).drop 8) := by
      nth_rw 1 [← List.take_append_drop 8 (BitCodec.encode rSpk), htake]; exact lawfulBitCodec_nat 4 _
    have htag : ∀ (k : ℕ) (rest : List Bool), k ≠ 4 → BitCodec.encode rSpk = BitCodec.encode k ++ rest → False :=
      fun k rest hk h => by rw [h, lawfulBitCodec_nat] at hdec4; exact hk (Prod.mk.inj (Option.some.inj hdec4)).1
    cases rSpk with
    | bundleResp bnd =>
        refine ⟨bnd, rfl, ?_⟩
        have hbLen : (BitCodec.encode (KeyIndResponse.bundleResp bnd)).length = 8 + (BitCodec.encode bnd).length := by
          change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd).length = _; rw [List.length_append, htag4Len]
        omega
    | noneResp => exact False.elim (htag 0 [] (by decide) (by rw [List.append_nil]; rfl))
    | initPrinResp _ _ => exact False.elim (htag 1 _ (by decide) (List.append_assoc ..))
    | pkResp _ => exact False.elim (htag 2 _ (by decide) rfl)
    | corrResp _ _ => exact False.elim (htag 3 _ (by decide) (List.append_assoc ..))
    | hdrResp _ => exact False.elim (htag 5 _ (by decide) rfl)
    | initUnfreshResp _ _ => exact False.elim (htag 6 _ (by decide) (List.append_assoc ..))
    | acceptFreshResp => exact False.elim (htag 7 [] (by decide) (by rw [List.append_nil]; rfl))
    | drKeyResp _ => exact False.elim (htag 8 _ (by decide) rfl)
    | dhSecretsResp a b c d =>
        exact False.elim (htag 9 (BitCodec.encode a ++ (BitCodec.encode b ++ (BitCodec.encode c ++ BitCodec.encode d)))
          (by decide) (by
            change (((BitCodec.encode (9 : ℕ) ++ BitCodec.encode a) ++ BitCodec.encode b) ++
              BitCodec.encode c) ++ BitCodec.encode d = _
            simp only [List.append_assoc]))
    | spkSkResp _ => exact False.elim (htag 10 _ (by decide) rfl)
  · rintro ⟨bnd, rfl, hle⟩
    have hbits' : bits = BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++
        (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd) := hbits
    have hlen : bits.length = 22 + (BitCodec.encode bnd).length := by
      rw [hbits', List.length_append, hprefLen, List.length_append, htag4Len]; omega
    refine ⟨by omega, by omega, Nat.eq_of_testBit_eq fun i => ?_⟩
    by_cases hi : i < 8
    · have hpos : 14 + i < bits.length := by omega
      rw [hw0_bit i hi hpos]
      have hidx : bits[14 + i]'hpos = (BitCodec.encode (4 : ℕ))[i]'(by rw [htag4Len]; omega) := by
        have h1 : bits[14 + i]'hpos = (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++
            (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd))[14 + i]'(by rw [← hbits']; exact hpos) := by congr 1
        rw [h1, List.getElem_append_right (by omega)]; simp only [hprefLen, Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (by rw [htag4Len]; omega)]
      rw [hidx, ← htag4, testBit_bitsToNat_of_lt _ i (by rw [htag4Len]; omega)]
    · rw [h255, testBit_and_two_pow_sub_one, decide_eq_false hi, Bool.false_and]
      exact (testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x35 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))).symm

/-! ## 4. Concrete 16-Register Word-RAM Program `verifyMacSkipProg` -/

/-- Query buffer address (`[0, 512)`). -/
@[expose] def qBufAddr : ℕ := 0

/-- `genSPK` response buffer address (`[4096, 8192)`). -/
@[expose] def ansBufAddr : ℕ := 4096

/-- Scratch answer buffer address for all non-`genSPK` queries (`[16384, 32768)`). -/
@[expose] def scratchAnsAddr : ℕ := 16384

/-- Output buffer address for `.halt` (`[65536, 65537)`). -/
@[expose] def outBufAddr : ℕ := 65536

local notation "rQPtr" => (0 : Fin 16)
local notation "rQLen" => (1 : Fin 16)
local notation "rOutPtr" => (2 : Fin 16)
local notation "rOutLen" => (3 : Fin 16)
local notation "rSpkLen" => (4 : Fin 16)
local notation "rSpkWords" => (5 : Fin 16)
local notation "rIdx" => (6 : Fin 16)
local notation "rLim" => (7 : Fin 16)
local notation "rW0" => (8 : Fin 16)
local notation "rW1" => (9 : Fin 16)
local notation "rTmp" => (10 : Fin 16)
local notation "rAddr" => (11 : Fin 16)
local notation "rVal" => (12 : Fin 16)
local notation "rRand" => (13 : Fin 16)
local notation "rConst" => (14 : Fin 16)

@[simp] private theorem update_fin16_apply (f : Fin 16 → ℕ) (a b : Fin 16) (v : ℕ) :
    Function.update f a v b = if b = a then v else f b :=
  Function.update_apply f a v b

/-- Session index `s ∈ {0, 1, 2}` as `Fin benchmarkSetup.N_send_no_opk`. -/
@[expose] def sessSendIdx : Fin 3 → Fin benchmarkSetup.N_send_no_opk
  | ⟨0, _⟩ => sendIdx0
  | ⟨1, _⟩ => sendIdx1
  | ⟨2, _⟩ => sendIdx2

/-- Bit-encoded `inject (s, (.A, forgedWhisper 0#8))` template (independent of `ℓ`). -/
@[expose] def injZeroBits (s : Fin 3) : List Bool :=
  true :: (BitCodec.encode s.val ++ (false :: true :: false :: BitCodec.encode (forgedWhisper 0#8)))

/-- Packed 128-bit word `i` of `injZeroBits s`. -/
@[expose] def injZeroWord (s : Fin 3) (i : ℕ) : ℕ :=
  (packBits 128 (injZeroBits s)).getD i 0

private theorem injZeroWord_lt (s : Fin 3) (i : ℕ) : injZeroWord s i < 2 ^ 128 :=
  packBits_getD_lt (injZeroBits s) i

@[expose] def initHdrLen (s : Fin 3) : ℕ := 14 + 2 * s.val
@[expose] def initDelta (s : Fin 3) : ℕ := 8 - 2 * s.val
@[expose] def initCompShift (s : Fin 3) : ℕ := 128 - initDelta s
@[expose] def initDeltaMask (s : Fin 3) : ℕ := 2 ^ initDelta s - 1
@[expose] def initHdrBits (s : Fin 3) : List Bool :=
  false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++ BitCodec.encode s.val)
@[expose] def initHdrVal : Fin 3 → ℕ
  | ⟨0, _⟩ => 0xdc
  | ⟨1, _⟩ => 0x30dc
  | ⟨2, _⟩ => 0xd0dc
@[expose] def startWordVal : Fin 3 → ℕ
  | ⟨0, _⟩ => 0xe
  | ⟨1, _⟩ => 0x30e
  | ⟨2, _⟩ => 0xd0e
@[expose] def startBitLen (s : Fin 3) : ℕ := 10 + 2 * s.val
@[expose] def injBitLen (s : Fin 3) : ℕ := 799 + 2 * s.val
@[expose] def injByteShift (s : Fin 3) : ℕ := 17 + 2 * s.val

private theorem initHdrBits_spec (s : Fin 3) :
    (initHdrBits s).length = initHdrLen s ∧ bitsToNat (initHdrBits s) = initHdrVal s := by
  fin_cases s <;>
    simp only [initHdrBits, initHdrLen, initHdrVal, enc_nat_five, enc_nat_zero, enc_nat_one,
      enc_nat_two] <;> decide

private theorem startQuery_spec (ℓ : ℕ) (s : Fin 3) :
    let bs := BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s)))))
    bs.length = startBitLen s ∧ bitsToNat bs = startWordVal s := by
  fin_cases s <;>
    (change (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
       BitCodec.encode (sessSendIdx _).val)).length = _ ∧
       bitsToNat (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
       BitCodec.encode (sessSendIdx _).val)) = _
     simp only [sessSendIdx, sendIdx0, sendIdx1, sendIdx2, startBitLen, startWordVal,
       enc_nat_zero, enc_nat_one, enc_nat_two]; decide)

private theorem enc_s_val_len (s : Fin 3) : (BitCodec.encode s.val).length = 2 + 2 * s.val := by
  fin_cases s <;> simp only [enc_nat_zero, enc_nat_one, enc_nat_two] <;> decide

private theorem injZeroBits_length (s : Fin 3) : (injZeroBits s).length = injBitLen s := by
  unfold injZeroBits injBitLen
  rw [List.length_cons, List.length_append, enc_s_val_len, List.length_cons, List.length_cons,
    List.length_cons, enc_list_bv8_len, forgedWhisper_length]
  omega

/-- 6-instruction block issuing a single-word query `(wVal, bitLen)` with output to `outAddr`. -/
@[expose] def blkSingleWordQuery (wVal bitLen outAddr : ℕ) : RAMProgram 16 :=
  [ .const rQPtr qBufAddr
  , .const rVal wVal
  , .store rQPtr rVal
  , .const rQLen bitLen
  , .const rOutPtr outAddr
  , .query rQPtr rQLen rOutPtr rOutLen ]

/-- 22-instruction block checking `22 ≤ rOutLen ≤ 60000` and `(ansBuf[0] >>> 14) &&& 255 = 0x35`,
branching to `haltPc` on failure, and otherwise saving `(rSpkLen, rSpkWords)` and zeroing
`mem[ansBuf + rSpkWords]`. -/
@[expose] def blkCheckSpk (pc0 haltPc : ℕ) : RAMProgram 16 :=
  [ .const rTmp 22
  , .branch (.lt rOutLen rTmp) haltPc
  , .const rTmp maxBundleRespBits
  , .branch (.lt rTmp rOutLen) haltPc
  , .const rAddr ansBufAddr
  , .load rW0 rAddr
  , .const rTmp 14
  , .bin .shiftRight rW0 rW0 rTmp
  , .const rTmp 255
  , .bin .and rW0 rW0 rTmp
  , .const rTmp 0x35
  , .branch (.eq rW0 rTmp) (pc0 + 13)
  , .jump haltPc
  , .copy rSpkLen rOutLen
  , .const rTmp 127
  , .bin .add rSpkWords rSpkLen rTmp
  , .const rTmp 128
  , .bin .div rSpkWords rSpkWords rTmp
  , .const rAddr ansBufAddr
  , .bin .add rAddr rAddr rSpkWords
  , .const rVal 0
  , .store rAddr rVal ]

/-- 18-instruction store of the 6 constant words (`0, 1, 2, 3, 5, 6`) of `injZeroBits s`. -/
@[expose] def blkWriteInjConstWords (s : Fin 3) : RAMProgram 16 :=
  [ .const rAddr (qBufAddr + 0), .const rVal (injZeroWord s 0), .store rAddr rVal
  , .const rAddr (qBufAddr + 1), .const rVal (injZeroWord s 1), .store rAddr rVal
  , .const rAddr (qBufAddr + 2), .const rVal (injZeroWord s 2), .store rAddr rVal
  , .const rAddr (qBufAddr + 3), .const rVal (injZeroWord s 3), .store rAddr rVal
  , .const rAddr (qBufAddr + 5), .const rVal (injZeroWord s 5), .store rAddr rVal
  , .const rAddr (qBufAddr + 6), .const rVal (injZeroWord s 6), .store rAddr rVal ]

/-- 22-instruction shift-copy loop sub-block `[0..21]` of `blkSession`. -/
@[expose] def blkShiftCopy (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  [ .const rIdx 0
  , .branch (.lt rIdx rSpkWords) (pc0 + 3)
  , .jump (pc0 + 22)
  , .const rAddr ansBufAddr
  , .bin .add rAddr rAddr rIdx
  , .load rW0 rAddr
  , .const rTmp 1
  , .bin .add rAddr rAddr rTmp
  , .load rW1 rAddr
  , .const rTmp (initDelta s)
  , .bin .shiftRight rW0 rW0 rTmp
  , .const rTmp (initDeltaMask s)
  , .bin .and rW1 rW1 rTmp
  , .const rTmp (initCompShift s)
  , .bin .shiftLeft rW1 rW1 rTmp
  , .bin .or rW0 rW0 rW1
  , .const rAddr qBufAddr
  , .bin .add rAddr rAddr rIdx
  , .store rAddr rW0
  , .const rTmp 1
  , .bin .add rIdx rIdx rTmp
  , .jump (pc0 + 1) ]

/-- 13-instruction header-patch + `initiateNoOPK` query sub-block `[22..34]` of `blkSession`. -/
@[expose] def blkPatchInit (s : Fin 3) : RAMProgram 16 :=
  [ .const rAddr qBufAddr
  , .load rW0 rAddr
  , .const rTmp (initHdrLen s)
  , .bin .shiftRight rW0 rW0 rTmp
  , .bin .shiftLeft rW0 rW0 rTmp
  , .const rTmp (initHdrVal s)
  , .bin .or rW0 rW0 rTmp
  , .store rAddr rW0
  , .const rQPtr qBufAddr
  , .const rTmp (initDelta s)
  , .bin .sub rQLen rSpkLen rTmp
  , .const rOutPtr scratchAnsAddr
  , .query rQPtr rQLen rOutPtr rOutLen ]

/-- 2-instruction uniform byte draw sub-block `[41..42]` of `blkSession`. -/
@[expose] def blkRandByte : RAMProgram 16 :=
  [ .const rConst 255
  , .rand rRand rConst ]

/-- 20-instruction inject setup + 64-iteration loop sub-block `[61..80]` of `blkSession`. -/
@[expose] def blkInjBody (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  [ .const rQPtr qBufAddr
  , .const rQLen (injBitLen s)
  , .const rOutPtr scratchAnsAddr
  , .const rIdx 0
  , .const rLim 64
  , .const rAddr (qBufAddr + 4)
  , .branch (.lt rIdx rLim) (pc0 + 69)
  , .jump (pc0 + 81)
  , .bin .add rTmp rRand rIdx
  , .const rConst 255
  , .bin .and rTmp rTmp rConst
  , .const rConst (injByteShift s)
  , .bin .shiftLeft rTmp rTmp rConst
  , .const rVal (injZeroWord s 4)
  , .bin .or rVal rVal rTmp
  , .store rAddr rVal
  , .query rQPtr rQLen rOutPtr rOutLen
  , .const rConst 1
  , .bin .add rIdx rIdx rConst
  , .jump (pc0 + 67) ]

/-- 81-instruction per-session block starting at `pc0`. -/
@[expose] def blkSession (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  blkShiftCopy pc0 s ++
  blkPatchInit s ++
  blkSingleWordQuery (startWordVal s) (startBitLen s) scratchAnsAddr ++
  blkRandByte ++
  blkWriteInjConstWords s ++
  blkInjBody pc0 s

private theorem blkSession_length (pc0 : ℕ) (s : Fin 3) : (blkSession pc0 s).length = 81 := by
  simp [blkSession, blkShiftCopy, blkPatchInit, blkSingleWordQuery, blkRandByte,
    blkWriteInjConstWords, blkInjBody]

/-- 5-instruction halt block emitting `[false]`. -/
@[expose] def blkHaltFalse : RAMProgram 16 :=
  [ .const rOutPtr outBufAddr
  , .const rVal 0
  , .store rOutPtr rVal
  , .const rQLen 1
  , .halt rOutPtr rQLen ]

/-- Complete 288-instruction native word-RAM program realizing `verifyMacSkipReassoc ℓ`. -/
@[expose] def verifyMacSkipProg : RAMProgram 16 :=
  blkSingleWordQuery 0 6 scratchAnsAddr ++
  blkSingleWordQuery 48 8 scratchAnsAddr ++
  blkSingleWordQuery 820 14 ansBufAddr ++
  blkCheckSpk 18 283 ++
  blkSession 40 ⟨0, by decide⟩ ++
  blkSession 121 ⟨1, by decide⟩ ++
  blkSession 202 ⟨2, by decide⟩ ++
  blkHaltFalse

private theorem verifyMacSkipProg_length : verifyMacSkipProg.length = 288 := by
  simp [verifyMacSkipProg, blkSingleWordQuery, blkCheckSpk, blkSession_length, blkHaltFalse]

private def instrOk300 : RAMInstr 16 → Prop
  | .const _ v => v < 2 ^ 128
  | .jump t | .branch _ t => t < 2 ^ 16
  | .macro .. => False
  | _ => True

private theorem ramInstrBits_le_300 {ins : RAMInstr 16} (h : instrOk300 ins) :
    ramInstrBits ins ≤ 300 := by
  have hreg : ∀ r : Fin 16, natFieldBits r.val ≤ 10 := fun r =>
    natFieldBits_le_of_lt_pow (k := 4) r.isLt
  match ins, h with
  | .const d v, h =>
      have := natFieldBits_le_of_lt_pow (k := 128) h
      have := hreg d; dsimp only [ramInstrBits]; omega
  | .jump t, h =>
      have := natFieldBits_le_of_lt_pow (k := 16) h
      dsimp only [ramInstrBits]; omega
  | .branch (.eq i j) t, h | .branch (.lt i j) t, h =>
      have := natFieldBits_le_of_lt_pow (k := 16) h
      have := hreg i; have := hreg j; dsimp only [ramInstrBits]; omega
  | .macro .., h => exact False.elim h
  | .copy d s, _ | .load d s, _ | .store d s, _ | .rand d s, _ | .halt d s, _ =>
      have := hreg d; have := hreg s; dsimp only [ramInstrBits]; omega
  | .bin _ d i j, _ =>
      have := hreg d; have := hreg i; have := hreg j; dsimp only [ramInstrBits]; omega
  | .query a b c d, _ =>
      have := hreg a; have := hreg b; have := hreg c; have := hreg d
      dsimp only [ramInstrBits]; omega

private theorem list_sum_map_le {α : Type} (f : α → ℕ) (B : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a (List.mem_cons_self ..)
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

theorem verifyMacSkipProg_bits_le :
    ramProgramBits verifyMacSkipProg + (BitCodec.encode false).length ≤ benchmarkAdvice := by
  have hok : ∀ ins ∈ verifyMacSkipProg, instrOk300 ins := by
    simp only [verifyMacSkipProg, blkSingleWordQuery, blkCheckSpk, blkSession,
      blkShiftCopy, blkPatchInit, blkRandByte, blkWriteInjConstWords, blkInjBody,
      blkHaltFalse, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, instrOk300, injZeroWord_lt, true_and, and_true,
      qBufAddr, ansBufAddr, scratchAnsAddr, outBufAddr, maxBundleRespBits,
      initDelta, initDeltaMask, initCompShift, initHdrLen, initHdrVal,
      startWordVal, startBitLen, injBitLen, injByteShift]
    norm_num
  have hsum := list_sum_map_le ramInstrBits 300 verifyMacSkipProg
    (fun ins h => ramInstrBits_le_300 (hok ins h))
  rw [verifyMacSkipProg_length] at hsum
  have hr : natFieldBits 16 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hl : natFieldBits verifyMacSkipProg.length ≤ 20 := by
    rw [verifyMacSkipProg_length]
    exact natFieldBits_le_of_lt_pow (k := 9) (by decide)
  have hb : (BitCodec.encode false).length = 1 := rfl
  unfold ramProgramBits benchmarkAdvice
  omega

/-! ## 5. Unpacking Lemmas for Shift-Copy (`initiateNoOPK`) and Byte-Patch (`inject`) -/

private theorem unpackWords_shiftCopy (ℓ : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput) (mem : ℕ → ℕ)
    (hMem : ∀ i < wordsFor 128 (22 + (BitCodec.encode bnd).length),
      let w0 := (packBits 128 (spkAnsBits ℓ bnd)).getD i 0
      let w1 := (packBits 128 (spkAnsBits ℓ bnd)).getD (i + 1) 0
      let comb := (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)
      mem (qBufAddr + i) =
        if i = 0 then (((comb >>> initHdrLen s) <<< initHdrLen s) ||| initHdrVal s) else comb) :
    unpackWords 128 mem qBufAddr (22 + (BitCodec.encode bnd).length - initDelta s) =
      BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))) := by
  set bndBits := BitCodec.encode bnd
  set spkBits := spkAnsBits ℓ bnd
  have hSpkEq : spkBits = (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++
      BitCodec.encode (4 : ℕ)) ++ bndBits := by simp only [spkBits, spkAnsBits, List.append_assoc]; rfl
  have hPref22 : (BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++
      BitCodec.encode (4 : ℕ)).length = 22 := by rw [List.length_append, enc_genSPK, enc_nat_four]; rfl
  have hSpkLen : spkBits.length = 22 + bndBits.length := by rw [hSpkEq, List.length_append, hPref22]
  have hInitEq : BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))) =
      initHdrBits s ++ bndBits := by fin_cases s <;> rfl
  obtain ⟨hHdrLen, hHdrVal⟩ := initHdrBits_spec s
  have hSum : initHdrLen s + initDelta s = 22 := by unfold initHdrLen initDelta; omega
  have hInitLen : (initHdrBits s ++ bndBits).length = 22 + bndBits.length - initDelta s := by
    rw [List.length_append, hHdrLen]; omega
  rw [hInitEq]
  apply List.ext_getElem (by rw [unpackWords_length 128 (by decide), hInitLen])
  intro pos _ hpos
  rw [unpackWords_getElem 128 (by decide) mem qBufAddr _ pos (by rw [← hInitLen]; exact hpos)]
  have hMemI := hMem (pos / 128) (by rw [wordsFor_128_eq]; omega)
  dsimp only at hMemI; rw [hMemI]
  set i := pos / 128; set b := pos % 128
  have hbLt : b < 128 := Nat.mod_lt pos (by decide)
  have hposDecomp : 128 * i + b = pos := Nat.div_add_mod pos 128
  have hcombTB : ∀ (j k : ℕ), k < 128 → (hlt : 128 * j + k + initDelta s < spkBits.length) →
      (((packBits 128 spkBits).getD j 0 >>> initDelta s) |||
        (((packBits 128 spkBits).getD (j + 1) 0 &&& initDeltaMask s) <<< initCompShift s)).testBit k =
      spkBits[128 * j + k + initDelta s]'hlt := by
    intro j k hk hlt
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hDeltaLt : initDelta s < 128 := by unfold initDelta; omega
    have hComp : initCompShift s = 128 - initDelta s := rfl
    have htb := testBit_packBits 128 (by decide) spkBits (128 * j + k + initDelta s) hlt
    by_cases hlow : k < 128 - initDelta s
    · simp only [show ¬ initCompShift s ≤ k by omega, decide_false, Bool.false_and, Bool.or_false]
      rw [show (128 * j + k + initDelta s) / 128 = j by omega,
        show (128 * j + k + initDelta s) % 128 = k + initDelta s by omega] at htb
      rwa [Nat.add_comm (initDelta s) k]
    · have h0 : ((packBits 128 spkBits).getD j 0).testBit (initDelta s + k) = false :=
        testBit_eq_false_of_lt (lt_of_lt_of_le (packBits_getD_lt spkBits j) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [h0, show initCompShift s ≤ k by omega, decide_true, Bool.true_and, Bool.false_or]
      unfold initDeltaMask; rw [testBit_and_two_pow_sub_one, decide_eq_true (by omega), Bool.true_and]
      rwa [show (128 * j + k + initDelta s) / 128 = j + 1 by omega,
        show (128 * j + k + initDelta s) % 128 = k - initCompShift s by omega] at htb
  by_cases hposHdr : pos < initHdrLen s
  · have hi0 : i = 0 := Nat.div_eq_of_lt (by unfold initHdrLen at hposHdr; omega)
    have hbEq : b = pos := Nat.mod_eq_of_lt (by unfold initHdrLen at hposHdr; omega)
    simp only [hi0, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_right_clear,
      show ¬ initHdrLen s ≤ b by omega, decide_false, Bool.false_and, Bool.false_or]
    rw [List.getElem_append_left (by rw [hHdrLen]; exact hposHdr), ← hHdrVal,
      testBit_bitsToNat_of_lt (initHdrBits s) b (by rw [hHdrLen]; omega)]
    congr 1
  · have hSpkPos : pos + initDelta s < spkBits.length := by rw [hSpkLen]; omega
    have hSpkVal : spkBits[pos + initDelta s]'hSpkPos = (initHdrBits s ++ bndBits)[pos]'hpos := by
      have h1 : spkBits[pos + initDelta s]'hSpkPos =
          ((BitCodec.encode (α := (CliGA ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (4 : ℕ)) ++
            bndBits)[pos + initDelta s]'(by rw [← hSpkEq]; exact hSpkPos) := by congr 1
      rw [h1, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      congr 1; rw [hPref22, hHdrLen]; omega
    have hidx : spkBits[128 * i + b + initDelta s]'(by rw [hSpkLen]; omega) = spkBits[pos + initDelta s]'hSpkPos := by
      congr 1; omega
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_right_clear,
        show initHdrLen s ≤ b by omega, decide_true, Bool.true_and]
      have hHdrFalse : (initHdrVal s).testBit b = false := by
        rw [← hHdrVal]; exact testBit_bitsToNat_ge _ b (by rw [hHdrLen]; omega)
      rw [hHdrFalse, Bool.or_false, ← Nat.testBit_or]
      exact (hcombTB 0 b hbLt (by omega)).trans (by simpa [hi0] using hidx.trans hSpkVal)
    · simp only [hi0, ↓reduceIte]
      exact (hcombTB i b hbLt (by omega)).trans (hidx.trans hSpkVal)

private theorem encode_list_append_cons {α : Type} [BitCodec α] (xs : List α) (y : α) (ys : List α) :
    BitCodec.encode (xs ++ y :: ys) =
      (xs.flatMap fun x => true :: BitCodec.encode x) ++ (true :: BitCodec.encode y) ++ BitCodec.encode ys := by
  induction xs with
  | nil => change true :: (BitCodec.encode y ++ BitCodec.encode ys) = _; simp
  | cons a tl ih => change true :: (BitCodec.encode a ++ BitCodec.encode (tl ++ y :: ys)) = _; rw [ih]; simp [List.append_assoc]

private theorem flatMap_enc_bv8_len (xs : List (BitVec 8)) :
    (xs.flatMap fun x => true :: BitCodec.encode x).length = 9 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp [show (BitCodec.encode a).length = 8 by simp [BitCodec.encode], ih]; omega

private theorem injBits_eq_split (ℓ : ℕ) (s : Fin 3) (b : BitVec 8) :
    ∃ pre suf : List Bool,
      pre.length = 529 + 2 * s.val ∧
      BitCodec.encode (α := (CliGA ℓ).Domain) (.inr (s.val, .inl (.inr (.A, forgedWhisper b)))) =
        pre ++ BitCodec.encode b ++ suf ∧
      injZeroBits s = pre ++ BitCodec.encode (0#8 : BitVec 8) ++ suf := by
  let pBytes := (forgedWhisper 0#8).take 58
  let sBytes := (forgedWhisper 0#8).drop 59
  let pre : List Bool :=
    true :: (BitCodec.encode s.val ++
      (false :: true :: false :: ((pBytes.flatMap fun x => true :: BitCodec.encode x) ++ [true])))
  let suf : List Bool := BitCodec.encode sBytes
  have hpreLen : pre.length = 529 + 2 * s.val := by
    have := enc_s_val_len s
    simp only [pre, List.length_cons, List.length_append, List.length_nil, flatMap_enc_bv8_len,
      show pBytes.length = 58 by simp [pBytes, forgedWhisper_length]]; omega
  have hsplit : ∀ x : BitVec 8, BitCodec.encode (forgedWhisper x) =
      (pBytes.flatMap fun y => true :: BitCodec.encode y) ++ (true :: BitCodec.encode x) ++ suf := fun x => by
    have hsp := forgedWhisper_split x; rw [List.append_assoc] at hsp
    change forgedWhisper x = pBytes ++ x :: sBytes at hsp; rw [hsp]; exact encode_list_append_cons pBytes x sBytes
  refine ⟨pre, suf, hpreLen, ?_, ?_⟩
  · change true :: (BitCodec.encode s.val ++ (false :: true :: false :: BitCodec.encode (forgedWhisper b))) = _
    rw [hsplit b]; simp [pre, List.append_assoc]
  · unfold injZeroBits; rw [hsplit 0#8]; simp [pre, List.append_assoc]

private theorem unpackWords_injPatch (ℓ : ℕ) (s : Fin 3) (b : BitVec 8) (mem : ℕ → ℕ)
    (hOther : ∀ i < 7, i ≠ 4 → mem (qBufAddr + i) = injZeroWord s i)
    (h4 : mem (qBufAddr + 4) = injZeroWord s 4 ||| (b.toNat <<< injByteShift s)) :
    unpackWords 128 mem qBufAddr (injBitLen s) =
      BitCodec.encode (α := (CliGA ℓ).Domain) (.inr (s.val, .inl (.inr (.A, forgedWhisper b)))) := by
  obtain ⟨pre, suf, hpreLen, hEqB, hEq0⟩ := injBits_eq_split ℓ s b
  have hbLen : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
  have h0Len : (BitCodec.encode (0#8 : BitVec 8)).length = 8 := by simp [BitCodec.encode]
  have hLenB : (pre ++ BitCodec.encode b ++ suf).length = injBitLen s := by
    have hLen0 := injZeroBits_length s; rw [hEq0] at hLen0
    simp only [List.length_append, hbLen, h0Len] at hLen0 ⊢; exact hLen0
  rw [hEqB]
  apply List.ext_getElem (by rw [unpackWords_length 128 (by decide), hLenB])
  intro pos _ hpos
  rw [unpackWords_getElem 128 (by decide) mem qBufAddr (injBitLen s) pos (by rw [← hLenB]; exact hpos)]
  have hposLt0 : pos < (injZeroBits s).length := by rw [injZeroBits_length, ← hLenB]; exact hpos
  have hdivLt7 : pos / 128 < 7 := by unfold injBitLen at hLenB; omega
  have htb0 : (injZeroWord s (pos / 128)).testBit (pos % 128) = (injZeroBits s)[pos]'hposLt0 :=
    testBit_packBits 128 (by decide) (injZeroBits s) pos hposLt0
  have hidx0 : (injZeroBits s)[pos]'hposLt0 =
      (pre ++ BitCodec.encode (0#8 : BitVec 8) ++ suf)[pos]'(by rw [← hEq0]; exact hposLt0) := by congr 1
  by_cases hInByte : pre.length ≤ pos ∧ pos < pre.length + 8
  · have hdiv4 : pos / 128 = 4 := by omega
    have hmodEq : pos % 128 = injByteShift s + (pos - pre.length) := by unfold injByteShift; omega
    have hOffLt : pos - pre.length < 8 := by omega
    rw [hdiv4, h4, Nat.testBit_or, Nat.testBit_shiftLeft, hmodEq]
    have h0false : (injZeroWord s 4).testBit (injByteShift s + (pos - pre.length)) = false := by
      have htb := htb0; rw [hdiv4, hmodEq] at htb
      rw [htb, hidx0, List.getElem_append_left (by simp [h0Len]; omega), List.getElem_append_right hInByte.1]
      have : ∀ i (hi : i < 8), (BitCodec.encode (0#8 : BitVec 8))[i]'(by simp [BitCodec.encode]; omega) = false :=
        fun i hi => by interval_cases i <;> simp [BitCodec.encode]
      exact this (pos - pre.length) hOffLt
    rw [h0false, Bool.false_or]
    simp only [Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp [hbLen]; omega), List.getElem_append_right hInByte.1]
    have : ∀ i (hi : i < 8), b.toNat.testBit i = (BitCodec.encode b)[i]'(by simp [BitCodec.encode]; omega) :=
      fun i hi => by interval_cases i <;> simp [BitCodec.encode, BitVec.getElem_eq_testBit_toNat]
    exact this (pos - pre.length) hOffLt
  · have hSame : (pre ++ BitCodec.encode b ++ suf)[pos]'hpos = (injZeroBits s)[pos]'hposLt0 := by
      rw [hidx0]
      by_cases hlt : pos < pre.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
          List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
      · rw [List.getElem_append_right (by simp [hbLen]; omega),
          List.getElem_append_right (by simp [h0Len]; omega)]
        congr 1; simp [hbLen, h0Len]
    rw [hSame, ← htb0]
    by_cases hdiv4 : pos / 128 = 4
    · rw [hdiv4, h4, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hShiftZero : (decide (injByteShift s ≤ pos % 128) && b.toNat.testBit (pos % 128 - injByteShift s)) = false := by
        by_cases hge : injByteShift s ≤ pos % 128
        · have hge8 : 8 ≤ pos % 128 - injByteShift s := by unfold injByteShift at hge ⊢; omega
          simp [hge, testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge8))]
        · simp [hge]
      rw [hShiftZero, Bool.or_false]
    · rw [hOther (pos / 128) hdivLt7 hdiv4]

/-! ## 6. Block-Level `JointOK` Certificates and Main Admissibility Theorem -/

/-- `blk` sits at offset `o` in `verifyMacSkipProg`. -/
private def ProgAt (o : ℕ) (blk : RAMProgram 16) : Prop :=
  ∀ i < blk.length, verifyMacSkipProg[o + i]? = blk[i]?

private theorem progAt_get {o : ℕ} {blk : RAMProgram 16} (h : ProgAt o blk) {i : ℕ}
    (hi : i < blk.length) : verifyMacSkipProg[o + i]? = some blk[i] := by
  rw [h i hi, List.getElem?_eq_getElem hi]

private theorem eq_of_pc {pc o i : ℕ} {x : Option (RAMInstr 16)}
    (hpc : pc = o + i) (h : verifyMacSkipProg[o + i]? = x) : verifyMacSkipProg[pc]? = x :=
  hpc ▸ h

private theorem progAt_split {p₁ p₂ : RAMProgram 16} {o : ℕ}
    (h : ProgAt o (p₁ ++ p₂)) : ProgAt o p₁ ∧ ProgAt (o + p₁.length) p₂ :=
  ⟨fun i hi => by rw [h i (by simp; omega), List.getElem?_append_left hi],
   fun i hi => by
     rw [Nat.add_assoc, h (p₁.length + i) (by simp; omega),
       List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]⟩

private theorem progAt_main :
    ProgAt 0 (blkSingleWordQuery 0 6 scratchAnsAddr) ∧
    ProgAt 6 (blkSingleWordQuery 48 8 scratchAnsAddr) ∧
    ProgAt 12 (blkSingleWordQuery 820 14 ansBufAddr) ∧
    ProgAt 18 (blkCheckSpk 18 283) ∧
    ProgAt 40 (blkSession 40 ⟨0, by decide⟩) ∧
    ProgAt 121 (blkSession 121 ⟨1, by decide⟩) ∧
    ProgAt 202 (blkSession 202 ⟨2, by decide⟩) ∧
    ProgAt 283 blkHaltFalse := by
  have h : ProgAt 0 verifyMacSkipProg := fun _ _ => by simp
  unfold verifyMacSkipProg at h
  obtain ⟨h, hHalt⟩ := progAt_split h
  obtain ⟨h, hS2⟩ := progAt_split h
  obtain ⟨h, hS1⟩ := progAt_split h
  obtain ⟨h, hS0⟩ := progAt_split h
  obtain ⟨h, hChk⟩ := progAt_split h
  obtain ⟨h, hSpk⟩ := progAt_split h
  obtain ⟨hI0, hI1⟩ := progAt_split h
  simp only [List.length_append, blkSingleWordQuery, blkCheckSpk, blkSession_length,
    List.length_cons, List.length_nil] at hI0 hI1 hSpk hChk hS0 hS1 hS2 hHalt
  exact ⟨hI0, hI1, hSpk, hChk, hS0, hS1, hS2, hHalt⟩

private theorem progAt_sess {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt o (blkShiftCopy o s) ∧
    ProgAt (o + 22) (blkPatchInit s) ∧
    ProgAt (o + 35) (blkSingleWordQuery (startWordVal s) (startBitLen s) scratchAnsAddr) ∧
    ProgAt (o + 41) blkRandByte ∧
    ProgAt (o + 43) (blkWriteInjConstWords s) ∧
    ProgAt (o + 61) (blkInjBody o s) := by
  unfold blkSession at h
  obtain ⟨h, hBody⟩ := progAt_split h
  obtain ⟨h, hWInj⟩ := progAt_split h
  obtain ⟨h, hRand⟩ := progAt_split h
  obtain ⟨h, hStart⟩ := progAt_split h
  obtain ⟨hSC, hPatch⟩ := progAt_split h
  simp only [List.length_append, blkShiftCopy, blkPatchInit, blkSingleWordQuery, blkRandByte,
    blkWriteInjConstWords, List.length_cons, List.length_nil] at hSC hPatch hStart hRand hWInj hBody
  refine ⟨hSC, hPatch, ?_, ?_, ?_, ?_⟩ <;> simpa [Nat.add_assoc]

private theorem jointOK_storeConst {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {a v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp0 : p[pc]? = some (.const rAddr a)) (hp1 : p[pc + 1]? = some (.const rVal v))
    (hp2 : p[pc + 2]? = some (.store rAddr rVal))
    (ha : a < 65537) (hv : Fits 128 v)
    (ht : tm + 3 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot) (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 3, ⟨Function.update (Function.update regs rAddr a) rVal v, Function.update mem a v⟩,
        tm + 3, qs, insert a tc⟩ m) :
    JointOK spec p ansBudget (fuel + 3) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m := by
  refine jointOK_const hp0 (fits_of_lt_65537 ha) (by omega) hq hm ?_
  refine jointOK_const hp1 hv (by omega) hq hm ?_
  refine jointOK_store_eq (addr := a) (v := v) (by rw [Nat.add_assoc]; exact hp2)
    (by simp) (by simp) (by omega) hq hm ?_
  simpa [Nat.add_assoc] using hnext

private theorem initDeltaMask_lt (s : Fin 3) : initDeltaMask s < 65537 := by
  fin_cases s <;> decide

private theorem initHdrVal_lt (s : Fin 3) : initHdrVal s < 65537 := by
  fin_cases s <;> decide

private theorem startWordVal_lt (s : Fin 3) : startWordVal s < 65537 := by
  fin_cases s <;> decide

local macro "ram_t" : tactic =>
  `(tactic| (
    try simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
    try dsimp
    simp only [benchmarkSteps, sigEnc] at *
    omega))

local macro "ram_fit" : tactic =>
  `(tactic| exact fits_of_lt_65537 (by
    simp only [qBufAddr, ansBufAddr, scratchAnsAddr, outBufAddr, maxBundleRespBits,
      initHdrLen, initDelta, initCompShift, injBitLen, injByteShift, startBitLen, sigEnc] at *; omega))

local macro "step_const" g:term:arg k:term:arg hv:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_const (eq_of_pc (by omega) ($g $k (by omega))) $hv
    (by ram_t) (by omega) $hm ?_)

local macro "step_const64" g:term:arg k:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_const (eq_of_pc (by omega) ($g $k (by omega))) (by ram_fit)
    (by ram_t) (by omega) $hm ?_)

local macro "step_copy" g:term:arg k:term:arg v:term:arg hval:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_copy_eq (v := $v) (eq_of_pc (by omega) ($g $k (by omega))) $hval
    (by ram_t) (by omega) $hm ?_)

local macro "step_bin" g:term:arg k:term:arg v:term:arg hev:term:arg hv:term:arg hm:term:arg :
    tactic =>
  `(tactic| refine jointOK_bin_eq (v := $v) (eq_of_pc (by omega) ($g $k (by omega))) $hev $hv
    (by ram_t) (by omega) $hm ?_)

local macro "step_load" g:term:arg k:term:arg a:term:arg v:term:arg hval:term:arg hm:term:arg :
    tactic =>
  `(tactic| refine jointOK_load_eq (addr := $a) (v := $v) (eq_of_pc (by omega) ($g $k (by omega)))
    (by simp) $hval (by ram_t) (by omega) $hm ?_)

local macro "step_store" g:term:arg k:term:arg a:term:arg v:term:arg ha:term:arg hm:term:arg :
    tactic =>
  `(tactic| refine jointOK_store_eq (addr := $a) (v := $v) (eq_of_pc (by omega) ($g $k (by omega)))
    $ha (by simp) (by ram_t) (by omega) $hm ?_)

local macro "step_jump" g:term:arg k:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_jump (eq_of_pc (by omega) ($g $k (by omega)))
    (by ram_t) (by omega) $hm ?_)

local macro "step_blt" g:term:arg k:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_branch_lt (eq_of_pc (by omega) ($g $k (by omega)))
    (by ram_t) (by omega) $hm ?_)

local macro "step_beq" g:term:arg k:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_branch_eq (eq_of_pc (by omega) ($g $k (by omega)))
    (by ram_t) (by omega) $hm ?_)

private abbrev GameOK (ℓ fuel : ℕ) (c : RAMCfg 16) (m : OracleComp (unifSpec + CliGA ℓ) Bool) : Prop :=
  JointOK (CliGA ℓ) verifyMacSkipProg (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c m

local macro "step_storeConst" g:term:arg k:term:arg hv:term:arg hm:term:arg : tactic =>
  `(tactic| refine jointOK_storeConst
    (eq_of_pc (by omega) ($g $k (by omega)))
    (eq_of_pc (by omega) ($g ($k + 1) (by omega)))
    (eq_of_pc (by omega) ($g ($k + 2) (by omega)))
    (by unfold qBufAddr; omega) $hv (by ram_t) (by omega) $hm ?_)

/-- Halt block at `pc = 283` halts cleanly emitting `[false]` (`Bool.false`). -/
private theorem haltFalse_ok (ℓ fuel : ℕ) (c : RAMCfg 16)
    (hpc : c.pc = 283) (hfuel : 5 ≤ fuel)
    (ht : c.time + 10 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched) :
    GameOK ℓ fuel c (pure false) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by omega⟩
  have g := fun i hi => progAt_get progAt_main.2.2.2.2.2.2.2 (i := i) hi
  simp only [blkHaltFalse, List.length_cons, List.length_nil] at g
  step_const64 g 0 hm; step_const64 g 1 hm; step_store g 2 outBufAddr 0 (by simp) hm
  have hm1 := memSmall_insert hm outBufAddr (by unfold outBufAddr; omega)
  step_const64 g 3 hm1
  exact jointOK_halt_false (eq_of_pc (by dsimp; omega) (g 4 (by omega)))
    (by simp [outBufAddr]) (by simp) (by simp) (by ram_t) hq hm1

/-- Generic certificate for a 6-instruction `blkSingleWordQuery` block. -/
private theorem singleWordQuery_ok (ℓ o wVal bitLen outAddr fuel : ℕ)
    (q : (CliGA ℓ).Domain) (k : (CliGA ℓ).Range q → OracleComp (unifSpec + CliGA ℓ) Bool) (c : RAMCfg 16)
    (hprog : ProgAt o (blkSingleWordQuery wVal bitLen outAddr))
    (hpc : c.pc = o) (hfuel : 6 ≤ fuel) (hwVal : wVal < 65537) (hbit1 : 1 ≤ bitLen) (hbit128 : bitLen ≤ 128)
    (hout : outAddr ≤ 16384) (hEncLen : (BitCodec.encode q).length = bitLen)
    (hEncVal : bitsToNat (BitCodec.encode q) = wVal)
    (hDec : BitCodec.decode (α := (CliGA ℓ).Domain) (BitCodec.encode q) = some (q, []))
    (hAnsCap : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep q ≤ 2 ^ 17)
    (ht : c.time + 2000 ≤ benchmarkSteps) (hq : c.queries + 1 ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched)
    (hCont : ∀ (ans : (CliGA ℓ).Range q),
      (sigEnc ans).length ≤ bitLen + 2 ^ 17 → (packBits 128 (sigEnc ans)).length ≤ 1026 →
      MemSmall (insert qBufAddr c.touched ∪ Finset.Ico qBufAddr (qBufAddr + 1) ∪
        Finset.Ico outAddr (outAddr + (packBits 128 (sigEnc ans)).length)) →
      GameOK ℓ (fuel - 6)
        { pc := o + 6
          data := ⟨Function.update (Function.update (Function.update (Function.update
              (Function.update c.data.regs rQPtr qBufAddr) rVal wVal) rQLen bitLen)
              rOutPtr outAddr) rOutLen (sigEnc ans).length,
            writeWords (Function.update c.data.mem qBufAddr wVal) outAddr (packBits 128 (sigEnc ans))⟩
          time := c.time + 7 + (packBits 128 (sigEnc ans)).length
          queries := c.queries + 1
          touched := insert qBufAddr c.touched ∪ Finset.Ico qBufAddr (qBufAddr + 1) ∪
            Finset.Ico outAddr (outAddr + (packBits 128 (sigEnc ans)).length) }
        (k ans)) :
    GameOK ℓ fuel c (query (spec := unifSpec + CliGA ℓ) (.inr q) >>= k) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by omega⟩
  have g := fun i hi => progAt_get hprog (i := i) hi
  simp only [blkSingleWordQuery, List.length_cons, List.length_nil] at g
  step_const64 g 0 hm; step_const g 1 (fits_of_lt_65537 hwVal) hm; step_store g 2 qBufAddr wVal (by simp) hm
  have hm1 := memSmall_insert hm qBufAddr (by unfold qBufAddr; omega)
  step_const64 g 3 hm1; step_const64 g 4 hm1
  have hwf : wordsFor 128 bitLen = 1 := wordsFor_128_pos hbit1 hbit128
  have hunp : unpackWords 128 (Function.update c.data.mem qBufAddr wVal) qBufAddr bitLen = BitCodec.encode q := by
    rw [← hEncLen]; exact unpackWords_single_word _ qBufAddr _ (by omega) (by simp [hEncVal])
  refine jointOK_query (q := q) (eq_of_pc (by dsimp; omega) (g 5 (by omega)))
    (by simp [hwf, qBufAddr]) (by simp; unfold benchmarkN; omega) (by simpa using hunp) hDec
    (by simp [hwf]; ram_t) hq hm1 ?_
  intro ans hShort; dsimp only
  have hBitsLe : (sigEnc ans).length ≤ bitLen + 2 ^ 17 := by
    unfold ShortAnsAt sigEnc at *; rw [hEncLen] at hShort; omega
  have hWsLen : (packBits 128 (sigEnc ans)).length ≤ 1026 := by
    rw [packBits_length (by decide)]; exact (wordsFor_128_le hBitsLe).trans (by rw [wordsFor_128_eq]; omega)
  have hm' := memSmall_union_ico
    (memSmall_union_ico (a := qBufAddr) (b := qBufAddr + 1) hm1 (by unfold qBufAddr; omega))
    (a := outAddr) (b := outAddr + (packBits 128 (sigEnc ans)).length) (by omega)
  refine ⟨lt_of_le_of_lt (Nat.le_trans hBitsLe (by omega : bitLen + 2 ^ 17 ≤ 128 + 2 ^ 17)) (by decide),
    by simp only [update_fin16_apply, ↓reduceIte]; ram_fit,
    by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hwf]; ram_t, ?_⟩
  simpa [hpc, hwf, show o + 1 + 1 + 1 + 1 + 1 + 1 = o + 6 by omega,
    show c.time + 1 + 1 + 1 + 1 + 1 + 1 + 1 = c.time + 7 by omega, show f + 6 - 6 = f by omega]
    using hCont ans hBitsLe hWsLen hm'

/-- Memory invariant on `ansBuf` holding `genSPK 1 0` bundle response `bnd`. -/
private def AnsBufHoldsBundle (ℓ : ℕ) (bnd : PreKeyBundleInput) (mem : ℕ → ℕ) : Prop :=
  ∀ i ≤ wordsFor 128 (22 + (BitCodec.encode bnd).length),
    mem (ansBufAddr + i) = (packBits 128 (spkAnsBits ℓ bnd)).getD i 0

private theorem wordsFor_bundle_le {bnd : PreKeyBundleInput}
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits) :
    wordsFor 128 (22 + (BitCodec.encode bnd).length) ≤ 469 := by
  rw [wordsFor_128_eq]; unfold maxBundleRespBits at hLen; omega

private theorem ansBufHoldsBundle_update_qBuf {ℓ : ℕ} {bnd : PreKeyBundleInput} {mem : ℕ → ℕ}
    {a v : ℕ} (h : AnsBufHoldsBundle ℓ bnd mem) (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (ha : a < ansBufAddr) : AnsBufHoldsBundle ℓ bnd (Function.update mem a v) := fun i hi => by
  have := wordsFor_bundle_le hLen; rw [Function.update_of_ne (by omega)]; exact h i hi

private theorem ansBufHoldsBundle_writeWords_scratch {ℓ : ℕ} {bnd : PreKeyBundleInput}
    {mem : ℕ → ℕ} {ws : List ℕ} (h : AnsBufHoldsBundle ℓ bnd mem)
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits) :
    AnsBufHoldsBundle ℓ bnd (writeWords mem scratchAnsAddr ws) := fun i hi => by
  have := wordsFor_bundle_le hLen; unfold writeWords
  rw [ite_eq_right (by unfold ansBufAddr scratchAnsAddr; omega)]; exact h i hi

/-- Shift-copy loop (`i = 0 .. rSpkWords - 1`). -/
private theorem shiftCopyLoop_ok (ℓ o : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (hprog : ProgAt o (blkSession o s)) (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (m : OracleComp (unifSpec + CliGA ℓ) Bool) :
    ∀ (rem idx fuel : ℕ) (c : RAMCfg 16),
      let nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
      idx + rem = nW → c.pc = o + 1 →
      c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      c.data.regs rSpkWords = nW → c.data.regs rIdx = idx →
      AnsBufHoldsBundle ℓ bnd c.data.mem →
      (∀ j < idx,
        let w0 := (packBits 128 (spkAnsBits ℓ bnd)).getD j 0
        let w1 := (packBits 128 (spkAnsBits ℓ bnd)).getD (j + 1) 0
        c.data.mem (qBufAddr + j) = (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)) →
      20 * rem + 2 ≤ fuel → c.time + 20 * rem + 2 ≤ benchmarkSteps →
      c.queries ≤ benchmarkQueries.qTot → MemSmall c.touched →
      (∀ (cExit : RAMCfg 16),
        cExit.pc = o + 22 → cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
        cExit.data.regs rSpkWords = nW → AnsBufHoldsBundle ℓ bnd cExit.data.mem →
        (∀ j < nW,
          let w0 := (packBits 128 (spkAnsBits ℓ bnd)).getD j 0
          let w1 := (packBits 128 (spkAnsBits ℓ bnd)).getD (j + 1) 0
          cExit.data.mem (qBufAddr + j) = (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)) →
        cExit.time ≤ c.time + 20 * rem + 2 → cExit.queries = c.queries → MemSmall cExit.touched →
        GameOK ℓ (fuel - (20 * rem + 2)) cExit m) →
      GameOK ℓ fuel c m := by
  intro rem
  induction rem with
  | zero =>
      intro idx fuel c nW hIdx hpc hSL hSW hRIdx hAns hDone hfuel ht hq hm hCont
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess hprog).1 (i := i) hi
      simp only [blkShiftCopy, List.length_cons, List.length_nil] at g
      step_blt g 1 hm; simp only [hRIdx, hSW, show ¬ idx < nW by omega, ↓reduceIte]; step_jump g 2 hm
      simpa [show c.time + 1 + 1 = c.time + 2 by omega] using
        hCont { c with pc := o + 22, time := c.time + 2 } rfl hSL hSW hAns (fun j hj => hDone j (by omega))
          (by dsimp; omega) rfl hm
  | succ rem ih =>
      intro idx fuel c nW hIdx hpc hSL hSW hRIdx hAns hDone hfuel ht hq hm hCont
      have hnWLe : nW ≤ 469 := wordsFor_bundle_le hLen
      have hidxLt : idx < nW := by omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 20 := ⟨fuel - 20, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess hprog).1 (i := i) hi
      simp only [blkShiftCopy, List.length_cons, List.length_nil] at g
      let w0 := (packBits 128 (spkAnsBits ℓ bnd)).getD idx 0
      let w1 := (packBits 128 (spkAnsBits ℓ bnd)).getD (idx + 1) 0
      let w0s := w0 >>> initDelta s; let w1m := w1 &&& initDeltaMask s
      let w1s := w1m <<< initCompShift s; let comb := w0s ||| w1s
      have hw0Lt := packBits_getD_lt (spkAnsBits ℓ bnd) idx
      have hMaskLt := initDeltaMask_lt s
      have hw1sFit : Fits 128 w1s := shiftLeft_and_mask_lt w1 (initDelta s) (by unfold initDelta; omega)
      have hCombFit : Fits 128 comb := shift_combine_lt w0 w1 (initDelta s) (by unfold initDelta; omega) hw0Lt
      step_blt g 1 hm; simp only [hRIdx, hSW, hidxLt, ↓reduceIte]
      step_const64 g 3 hm; step_bin g 4 (ansBufAddr + idx) (by simp [RAMBinOp.eval, hRIdx]) (by ram_fit) hm
      step_load g 5 (ansBufAddr + idx) w0 (hAns idx (le_of_lt hidxLt)) hm
      have hm1 := memSmall_insert hm (ansBufAddr + idx) (by unfold ansBufAddr; omega)
      step_const64 g 6 hm1; step_bin g 7 (ansBufAddr + idx + 1) (by simp [RAMBinOp.eval]) (by ram_fit) hm1
      step_load g 8 (ansBufAddr + idx + 1) w1 (by rw [Nat.add_assoc]; exact hAns (idx + 1) hidxLt) hm1
      have hm2 := memSmall_insert hm1 (ansBufAddr + idx + 1) (by unfold ansBufAddr; omega)
      step_const64 g 9 hm2; step_bin g 10 w0s (by simp [RAMBinOp.eval, w0s]) (shiftRight_lt_two_pow hw0Lt) hm2
      step_const g 11 (fits_of_lt_65537 hMaskLt) hm2
      step_bin g 12 w1m (by simp [RAMBinOp.eval, w1m]) (lt_of_le_of_lt Nat.and_le_right (lt_trans hMaskLt (by decide))) hm2
      step_const64 g 13 hm2; step_bin g 14 w1s (by simp [RAMBinOp.eval, w1s]) hw1sFit hm2
      step_bin g 15 comb (by simp [RAMBinOp.eval, comb]) hCombFit hm2
      step_const64 g 16 hm2; step_bin g 17 (qBufAddr + idx) (by simp [RAMBinOp.eval, hRIdx]) (by ram_fit) hm2
      step_store g 18 (qBufAddr + idx) comb (by simp) hm2
      have hm3 := memSmall_insert hm2 (qBufAddr + idx) (by unfold qBufAddr; omega)
      step_const64 g 19 hm3; step_bin g 20 (idx + 1) (by simp [RAMBinOp.eval, hRIdx]) (by ram_fit) hm3
      step_jump g 21 hm3
      refine ih (idx + 1) f _ (by omega) rfl (by simp [hSL]) (by simp [hSW, nW]) (by simp)
        (ansBufHoldsBundle_update_qBuf hAns hLen (by unfold qBufAddr ansBufAddr; omega))
        (fun j hj => by dsimp only; by_cases hje : j = idx
                        · subst hje; rw [Function.update_self]
                        · rw [Function.update_of_ne (by omega)]; exact hDone j (by omega))
        (by omega) (by ram_t) hq hm3 ?_
      intro cExit hpcE hSLE hSWE hAnsE hDoneE htE hqE hmE
      rw [show f - (20 * rem + 2) = f + 20 - (20 * (rem + 1) + 2) by omega]
      exact hCont cExit hpcE hSLE hSWE hAnsE hDoneE (by dsimp at htE; omega) hqE hmE

/-- Certificate for the 64-iteration `inject` loop inside `blkSession o s`. -/
private theorem injectLoop_ok (ℓ o : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput) (r : ℕ)
    (hprog : ProgAt o (blkSession o s)) (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen) (hr : r < 256) (cont : OracleComp (unifSpec + CliGA ℓ) Bool) :
    ∀ (rem j fuel : ℕ) (c : RAMCfg 16),
      j + rem = 64 → c.pc = o + 67 →
      c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      c.data.regs rQPtr = qBufAddr → c.data.regs rQLen = injBitLen s →
      c.data.regs rOutPtr = scratchAnsAddr → c.data.regs rIdx = j →
      c.data.regs rLim = 64 → c.data.regs rAddr = qBufAddr + 4 → c.data.regs rRand = r →
      AnsBufHoldsBundle ℓ bnd c.data.mem →
      (∀ i < 7, i ≠ 4 → c.data.mem (qBufAddr + i) = injZeroWord s i) →
      13 * rem + 2 ≤ fuel → c.time + 120 * rem + 2 ≤ benchmarkSteps →
      c.queries + rem ≤ benchmarkQueries.qTot → MemSmall c.touched →
      (∀ (cExit : RAMCfg 16),
        cExit.pc = o + 81 → cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
        cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
        AnsBufHoldsBundle ℓ bnd cExit.data.mem →
        cExit.time ≤ c.time + 120 * rem + 2 → cExit.queries = c.queries + rem → MemSmall cExit.touched →
        GameOK ℓ (fuel - (13 * rem + 2)) cExit cont) →
      GameOK ℓ fuel c (injectLoopReassoc ℓ s.val r j rem >>= fun _ => cont) := by
  intro rem
  induction rem with
  | zero =>
      intro j fuel c hj hpc hSL hSW _ _ _ hRI hRL _ _ hAns _ hfuel ht hq hm hCont
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess hprog).2.2.2.2.2 (i := i) hi
      simp only [blkInjBody, List.length_cons, List.length_nil] at g
      simp only [injectLoopReassoc, pure_bind]
      step_blt g 6 hm; simp only [hRI, hRL, show ¬ j < 64 by omega, ↓reduceIte]; step_jump g 7 hm
      simpa [show c.time + 1 + 1 = c.time + 2 by omega] using
        hCont { c with pc := o + 81, time := c.time + 2 } rfl hSL hSW hAns (by dsimp; omega) (by dsimp) hm
  | succ rem ih =>
      intro j fuel c hj hpc hSL hSW hQP hQL hOP hRI hRL hRA hRR hAns hConst hfuel ht hq hm hCont
      have hjLt : j < 64 := by omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 13 := ⟨fuel - 13, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess hprog).2.2.2.2.2 (i := i) hi
      simp only [blkInjBody, List.length_cons, List.length_nil] at g
      unfold injectLoopReassoc; rw [bind_assoc]
      let bv := BitVec.ofNat 8 ((r + j) % 256); let bMod := (r + j) % 256
      let bSh := bMod <<< injByteShift s; let w4 := injZeroWord s 4 ||| bSh
      have hbvNat : bv.toNat = bMod := by
        simp only [bv, bMod, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      have hAnd255 : (r + j) &&& 255 = bMod := Nat.and_two_pow_sub_one_eq_mod (r + j) 8
      have hShiftLt : bSh < 2 ^ 128 := by
        dsimp only [bSh, bMod]; rw [Nat.shiftLeft_eq]
        have h2 := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (r + j) (by decide : 0 < 2 ^ 8)) (by positivity : 0 < 2 ^ injByteShift s)
        rw [← Nat.pow_add] at h2
        exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by unfold injByteShift; omega))
      have hOrLt : w4 < 2 ^ 128 := Nat.or_lt_two_pow (injZeroWord_lt s 4) hShiftLt
      step_blt g 6 hm; simp only [hRI, hRL, hjLt, ↓reduceIte]
      step_bin g 8 (r + j) (by simp [RAMBinOp.eval, hRR, hRI]) (by ram_fit) hm
      step_const64 g 9 hm; step_bin g 10 bMod (by simp [RAMBinOp.eval, hAnd255, bMod]) (fits_of_lt_65537 (by dsimp only [bMod]; omega)) hm
      step_const64 g 11 hm; step_bin g 12 bSh (by simp [RAMBinOp.eval, bSh]) hShiftLt hm
      step_const g 13 (injZeroWord_lt s 4) hm; step_bin g 14 w4 (by simp [RAMBinOp.eval, w4]) hOrLt hm
      step_store g 15 (qBufAddr + 4) w4 (by simp [hRA]) hm
      have hmS := memSmall_insert hm (qBufAddr + 4) (by unfold qBufAddr; omega)
      let qInj : (CliGA ℓ).Domain := .inr (s.val, .inl (.inr (.A, forgedWhisper bv)))
      have hwf7 : wordsFor 128 (injBitLen s) = 7 := by rw [wordsFor_128_eq]; unfold injBitLen; omega
      have hunp : unpackWords 128 (Function.update c.data.mem (qBufAddr + 4) w4) qBufAddr (injBitLen s) = BitCodec.encode qInj :=
        unpackWords_injPatch ℓ s bv _
          (fun i hi hne => by rw [Function.update_of_ne (by omega)]; exact hConst i hi hne)
          (by rw [Function.update_self, hbvNat])
      refine jointOK_query (q := qInj) (eq_of_pc rfl (g 16 (by omega)))
        (by simp [hQP, hQL, hwf7, qBufAddr]) (by simp [hQL]; unfold injBitLen benchmarkN; omega)
        (by simpa [hQP, hQL] using hunp) (decode_injectA ℓ s.val (forgedWhisper bv))
        (by simp [hQL, hwf7]; ram_t) (by dsimp; omega) hmS ?_
      intro ans hShort; dsimp only
      have hQEncLen : (BitCodec.encode qInj).length = injBitLen s := by
        have := congrArg List.length hunp; rw [unpackWords_length 128 (by decide)] at this; exact this.symm
      have hBitsLe : (sigEnc ans).length ≤ 10050 := by
        unfold ShortAnsAt at hShort; rw [hQEncLen] at hShort
        have hBud : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep qInj =
            8 * ℓ + 1024 + 2 * (Nat.log 2 (benchmarkQep + 1) + 1) := rfl
        rw [hBud, show Nat.log 2 (benchmarkQep + 1) = 4 by unfold benchmarkQep; decide] at hShort
        unfold injBitLen at hShort; unfold benchmarkMaxMsgLen at hℓ
        exact le_trans hShort (by have := s.isLt; omega)
      have hWsLe : (packBits 128 (sigEnc ans)).length ≤ 79 := by
        rw [packBits_length (by decide)]; exact (wordsFor_128_le hBitsLe).trans (by rw [wordsFor_128_eq])
      refine ⟨lt_of_le_of_lt hBitsLe (by decide),
        by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP]; ram_fit,
        by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]; ram_t, ?_⟩
      have hmAfterQ : MemSmall (insert (qBufAddr + 4) c.touched ∪ Finset.Ico qBufAddr (qBufAddr + 7) ∪
          Finset.Ico scratchAnsAddr (scratchAnsAddr + (packBits 128 (sigEnc ans)).length)) :=
        memSmall_union_ico (memSmall_union_ico hmS (by unfold qBufAddr; omega)) (by unfold scratchAnsAddr; omega)
      simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQP, hQL, hOP, hwf7]
      step_const64 g 17 hmAfterQ; step_bin g 18 (j + 1) (by simp [RAMBinOp.eval, hRI]) (by ram_fit) hmAfterQ
      step_jump g 19 hmAfterQ
      have hConstNew : ∀ k < 7, k ≠ 4 →
          (writeWords (Function.update c.data.mem (qBufAddr + 4) w4) scratchAnsAddr (packBits 128 (sigEnc ans)))
            (qBufAddr + k) = injZeroWord s k := fun k hk hne => by
        unfold writeWords; rw [ite_eq_right (by unfold qBufAddr scratchAnsAddr; omega), Function.update_of_ne (by omega)]
        exact hConst k hk hne
      refine ih (j + 1) f _ (by omega) rfl (by simp [hSL]) (by simp [hSW]) (by simp [hQP])
        (by simp [hQL]) (by simp [hOP]) (by simp) (by simp [hRL]) (by simp [hRA]) (by simp [hRR])
        (by dsimp only
            exact ansBufHoldsBundle_writeWords_scratch
              (ansBufHoldsBundle_update_qBuf hAns hLen (by unfold qBufAddr ansBufAddr; omega)) hLen)
        (fun k hk hne => hConstNew k hk hne)
        (by omega) (by ram_t) (by dsimp; omega) hmAfterQ ?_
      intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
      rw [show f - (13 * rem + 2) = f + 13 - (13 * (rem + 1) + 2) by omega]
      exact hCont cExit hpcE hSLE hSWE hAnsE (by dsimp only [sigEnc] at htE hWsLe; omega) (by dsimp at hqE; omega) hmE

/-- Steps `+43..+80` of `blkSession o s` (6 constant words, 6 register inits, 64-step inject loop). -/
private theorem sessionWriteInjSetup_ok (ℓ o fuel : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (r : ℕ) (c : RAMCfg 16) (cont : OracleComp (unifSpec + CliGA ℓ) Bool)
    (hprog : ProgAt o (blkSession o s)) (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen) (hr : r < 256) (hpc : c.pc = o + 43)
    (hSL : c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length)
    (hSW : c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length))
    (hRR : c.data.regs rRand = r) (hAns : AnsBufHoldsBundle ℓ bnd c.data.mem)
    (hfuel : 858 ≤ fuel) (ht : c.time + 7710 ≤ benchmarkSteps)
    (hq : c.queries + 64 ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched)
    (hCont : ∀ (cExit : RAMCfg 16),
      cExit.pc = o + 81 → cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      AnsBufHoldsBundle ℓ bnd cExit.data.mem →
      cExit.time ≤ c.time + 7710 → cExit.queries = c.queries + 64 → MemSmall cExit.touched →
      GameOK ℓ (fuel - 858) cExit cont) :
    GameOK ℓ fuel c (injectLoopReassoc ℓ s.val r 0 64 >>= fun _ => cont) := by
  have gW := fun i hi => progAt_get (progAt_sess hprog).2.2.2.2.1 (i := i) hi
  have gI := fun i hi => progAt_get (progAt_sess hprog).2.2.2.2.2 (i := i) hi
  simp only [blkWriteInjConstWords, blkInjBody, List.length_cons, List.length_nil] at gW gI
  obtain ⟨f2, rfl⟩ : ∃ f2, fuel = f2 + 24 := ⟨fuel - 24, by omega⟩
  step_storeConst gW 0 (injZeroWord_lt s 0) hm
  have hm0 := memSmall_insert hm (qBufAddr + 0) (by unfold qBufAddr; omega)
  step_storeConst gW 3 (injZeroWord_lt s 1) hm0
  have hm1 := memSmall_insert hm0 (qBufAddr + 1) (by unfold qBufAddr; omega)
  step_storeConst gW 6 (injZeroWord_lt s 2) hm1
  have hm2 := memSmall_insert hm1 (qBufAddr + 2) (by unfold qBufAddr; omega)
  step_storeConst gW 9 (injZeroWord_lt s 3) hm2
  have hm3 := memSmall_insert hm2 (qBufAddr + 3) (by unfold qBufAddr; omega)
  step_storeConst gW 12 (injZeroWord_lt s 5) hm3
  have hm5 := memSmall_insert hm3 (qBufAddr + 5) (by unfold qBufAddr; omega)
  step_storeConst gW 15 (injZeroWord_lt s 6) hm5
  have hm6 := memSmall_insert hm5 (qBufAddr + 6) (by unfold qBufAddr; omega)
  step_const64 gI 0 hm6; step_const64 gI 1 hm6; step_const64 gI 2 hm6
  step_const64 gI 3 hm6; step_const64 gI 4 hm6; step_const64 gI 5 hm6
  refine injectLoop_ok ℓ o s bnd r hprog hLen hℓ hr cont 64 0 f2 _ rfl
    (by dsimp; omega) (by simp [hSL]) (by simp [hSW]) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [hRR]) ?_ ?_ (by omega) (by ram_t) (by dsimp; omega) hm6 ?_
  · dsimp only
    repeat apply ansBufHoldsBundle_update_qBuf _ hLen (by unfold qBufAddr ansBufAddr; omega)
    exact hAns
  · intro i hi hne; dsimp only; interval_cases i <;> simp at hne ⊢
  · intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
    rw [show f2 - (13 * 64 + 2) = f2 + 24 - 858 by omega]
    exact hCont cExit hpcE hSLE hSWE hAnsE (by dsimp at htE; omega) (by dsimp at hqE; omega) hmE

/-- Certificate for one full 81-instruction session `blkSession o s`. -/
private theorem session_ok (ℓ o fuel : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (c : RAMCfg 16) (cont : OracleComp (unifSpec + CliGA ℓ) Bool)
    (hprog : ProgAt o (blkSession o s)) (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen) (hpc : c.pc = o)
    (hSL : c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length)
    (hSW : c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length))
    (hAns : AnsBufHoldsBundle ℓ bnd c.data.mem) (hfuel : 12000 ≤ fuel)
    (ht : c.time + 22000 ≤ benchmarkSteps) (hq : c.queries + 66 ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched)
    (hCont : ∀ (fExit : ℕ) (cExit : RAMCfg 16),
      fuel - 12000 ≤ fExit → cExit.pc = o + 81 →
      cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      AnsBufHoldsBundle ℓ bnd cExit.data.mem →
      cExit.time ≤ c.time + 22000 → cExit.queries = c.queries + 66 → MemSmall cExit.touched →
      GameOK ℓ fExit cExit cont) :
    GameOK ℓ fuel c (runOneSessionReassoc ℓ (sessSendIdx s) bnd >>= fun _ => cont) := by
  have hS := progAt_sess hprog
  have gSC := fun i hi => progAt_get hS.1 (i := i) hi
  have gP := fun i hi => progAt_get hS.2.1 (i := i) hi
  have gR := fun i hi => progAt_get hS.2.2.2.1 (i := i) hi
  simp only [blkShiftCopy, blkPatchInit, blkRandByte, List.length_cons, List.length_nil] at gSC gP gR
  set nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
  have hnWLe : nW ≤ 469 := wordsFor_bundle_le hLen
  have hnWPos : 1 ≤ nW := by dsimp only [nW]; rw [wordsFor_128_eq]; omega
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
  step_const64 gSC 0 hm
  refine shiftCopyLoop_ok ℓ o s bnd hprog hLen _ nW 0 f0 _ (by omega) (by dsimp; omega)
    (by simp [hSL]) (by simp [hSW, nW]) (by simp) hAns (fun _ h => by omega)
    (by omega) (by ram_t) (by dsimp; omega) hm ?_
  intro c1 hpc1 hSL1 hSW1 hAns1 hCopied1 ht1 hq1 hm1
  dsimp only at ht1 hq1
  obtain ⟨f1, hf1⟩ : ∃ f1, f0 - (20 * nW + 2) = f1 + 13 := ⟨f0 - (20 * nW + 2) - 13, by omega⟩
  rw [hf1]; unfold runOneSessionReassoc; simp only [bind_assoc]
  have hComb0Lt : ((packBits 128 (spkAnsBits ℓ bnd)).getD 0 0 >>> initDelta s) |||
      (((packBits 128 (spkAnsBits ℓ bnd)).getD 1 0 &&& initDeltaMask s) <<< initCompShift s) < 2 ^ 128 :=
    shift_combine_lt _ _ (initDelta s) (by unfold initDelta; omega) (packBits_getD_lt _ 0)
  have hHdr := initHdrBits_spec s
  have hPatchLt := clear_or_hdr_lt _ (initHdrLen s) (initHdrVal s) hComb0Lt
    (by unfold initHdrLen; omega) (by rw [← hHdr.2, ← hHdr.1]; exact bitsToNat_lt_two_pow _)
  have hMem0Eq : c1.data.mem qBufAddr =
      ((packBits 128 (spkAnsBits ℓ bnd)).getD 0 0 >>> initDelta s) |||
      (((packBits 128 (spkAnsBits ℓ bnd)).getD 1 0 &&& initDeltaMask s) <<< initCompShift s) := by
    simpa [Nat.add_zero] using hCopied1 0 hnWPos
  let m0 := c1.data.mem qBufAddr; let m0r := m0 >>> initHdrLen s
  let m0l := m0r <<< initHdrLen s; let m0p := m0l ||| initHdrVal s
  let initLen := 22 + (BitCodec.encode bnd).length - initDelta s
  step_const64 gP 0 hm1; step_load gP 1 qBufAddr m0 rfl hm1
  have hm1a := memSmall_insert hm1 qBufAddr (by unfold qBufAddr; omega)
  step_const64 gP 2 hm1a
  step_bin gP 3 m0r (by simp [RAMBinOp.eval, m0r]) (by dsimp only [m0r, m0]; rw [hMem0Eq]; exact shiftRight_lt_two_pow hComb0Lt) hm1a
  step_bin gP 4 m0l (by simp [RAMBinOp.eval, m0l])
    (by dsimp only [m0l, m0r, m0]; rw [hMem0Eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hComb0Lt) hm1a
  step_const gP 5 (fits_of_lt_65537 (initHdrVal_lt s)) hm1a
  step_bin gP 6 m0p (by simp [RAMBinOp.eval, m0p]) (by dsimp only [m0p, m0l, m0r, m0]; rw [hMem0Eq]; exact hPatchLt) hm1a
  step_store gP 7 qBufAddr m0p (by simp) hm1a
  have hm1b := memSmall_insert hm1a qBufAddr (by unfold qBufAddr; omega)
  step_const64 gP 8 hm1b; step_const64 gP 9 hm1b
  step_bin gP 10 initLen (by simp [RAMBinOp.eval, hSL1, initLen]) (by ram_fit) hm1b
  step_const64 gP 11 hm1b
  let qInit : (CliGA ℓ).Domain := .inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))
  have hQInitLenLe : initLen ≤ maxBundleRespBits := by dsimp only [initLen]; unfold maxBundleRespBits at hLen ⊢; omega
  have hQInitWLe : wordsFor 128 initLen ≤ 469 :=
    (wordsFor_128_le hQInitLenLe).trans (by rw [wordsFor_128_eq]; unfold maxBundleRespBits; omega)
  have hunpInit : unpackWords 128 (Function.update c1.data.mem qBufAddr m0p) qBufAddr initLen = BitCodec.encode qInit :=
    unpackWords_shiftCopy ℓ s bnd _ fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, Nat.add_zero, Function.update_self]; dsimp only [m0p, m0l, m0r, m0]; rw [hMem0Eq]
      · simp only [hi0, ↓reduceIte]; rw [Function.update_of_ne (by omega)]; exact hCopied1 i hi
  refine jointOK_query (q := qInit) (eq_of_pc (by dsimp; omega) (gP 12 (by omega)))
    (by simp [qBufAddr]; omega) (by simp; unfold maxBundleRespBits at hQInitLenLe; unfold benchmarkN; omega)
    (by simpa using hunpInit) (decode_keyInd ℓ (.initiateNoOPK prin0 (sessSendIdx s) bnd))
    (by simp; ram_t) (by dsimp; omega) hm1b ?_
  intro ansInit hShortInit; dsimp only
  have hQInitEncLen : (BitCodec.encode qInit).length = initLen := by
    have := congrArg List.length hunpInit; rw [unpackWords_length 128 (by decide)] at this; exact this.symm
  have hInitBitsLe : (sigEnc ansInit).length ≤ maxBundleRespBits + 2 ^ 17 := by
    unfold ShortAnsAt sigEnc at *
    have hBud : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep qInit = 2 ^ 17 := rfl
    rw [hQInitEncLen, hBud] at hShortInit; omega
  have hInitWsLe : (packBits 128 (sigEnc ansInit)).length ≤ 1493 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hInitBitsLe).trans (by rw [wordsFor_128_eq]; unfold maxBundleRespBits; omega)
  refine ⟨lt_of_le_of_lt hInitBitsLe (by unfold maxBundleRespBits; decide),
    by simp only [update_fin16_apply, ↓reduceIte]; ram_fit, by ram_t, ?_⟩
  have hStartSpec := startQuery_spec ℓ s
  refine singleWordQuery_ok ℓ (o + 35) (startWordVal s) (startBitLen s) scratchAnsAddr f1
    (.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s))))) _ _ hS.2.2.1
    (by dsimp; omega) (by omega) (startWordVal_lt s)
    (by unfold startBitLen; omega) (by unfold startBitLen; omega) (by unfold scratchAnsAddr; omega)
    hStartSpec.1 hStartSpec.2 (decode_startDR ℓ (sessSendIdx s))
    (by change 512 ≤ 2 ^ 17; decide) (by ram_t) (by dsimp; omega)
    (by dsimp only [sigEnc] at *; simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
        exact memSmall_union_ico (memSmall_union_ico hm1b (by unfold qBufAddr; omega)) (by unfold scratchAnsAddr; omega)) ?_
  intro ansStart _ hStartWsLe hm3
  obtain ⟨f2, hf2⟩ : ∃ f2, f1 - 6 = f2 + 2 := ⟨f1 - 6 - 2, by omega⟩
  rw [hf2]; dsimp only; step_const64 gR 0 hm3
  refine jointOK_rand255 (eq_of_pc rfl (gR 1 (by omega))) (by simp) (by ram_t) (by omega) hm3 ?_
  intro r
  rw [show (sessSendIdx s).val = s.val by fin_cases s <;> rfl]
  refine sessionWriteInjSetup_ok ℓ o f2 s bnd r.val _ cont hprog hLen hℓ r.isLt
    rfl (by simp [hSL1]) (by simp [hSW1]) (by simp)
    (by dsimp only; simp only [update_fin16_apply, ↓reduceIte]
        exact ansBufHoldsBundle_writeWords_scratch (ansBufHoldsBundle_update_qBuf
          (ansBufHoldsBundle_writeWords_scratch (ansBufHoldsBundle_update_qBuf hAns1 hLen
            (by unfold qBufAddr ansBufAddr; omega)) hLen) hLen (by unfold qBufAddr ansBufAddr; omega)) hLen)
    (by omega) (by ram_t) (by dsimp; omega) hm3 ?_
  intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
  refine hCont (f2 - 858) cExit (by omega) hpcE hSLE hSWE hAnsE ?_ (by dsimp at hqE; omega) hmE
  dsimp only [sigEnc] at htE ht1 hInitWsLe hStartWsLe
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte] at htE; omega

/-- Certificate for `blkCheckSpk` followed by the 3 sessions and `blkHaltFalse`. -/
private theorem afterGenSPK_ok (ℓ fuel : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) (rSpk : KeyIndResponse)
    (c : RAMCfg 16) (hpc : c.pc = 18) (hfuel : 40000 ≤ fuel)
    (hOutLen : c.data.regs rOutLen = (sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk).length)
    (hMem : ∀ i < (packBits 128 (sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk)).length,
      c.data.mem (ansBufAddr + i) =
        (packBits 128 (sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk)).getD i 0)
    (hLenCap : c.data.regs rOutLen ≤ 14 + 2 ^ 17)
    (ht : c.time + 70000 ≤ benchmarkSteps) (hq : c.queries + 198 ≤ benchmarkQueries.qTot) (hm : MemSmall c.touched) :
    GameOK ℓ fuel c
      (match rSpk with
       | .bundleResp bnd =>
           if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then do
             runOneSessionReassoc ℓ sendIdx0 bnd; runOneSessionReassoc ℓ sendIdx1 bnd
             runOneSessionReassoc ℓ sendIdx2 bnd; return false
           else return false
       | _ => return false) := by
  have g := fun i hi => progAt_get progAt_main.2.2.2.1 (i := i) hi
  simp only [blkCheckSpk, List.length_cons, List.length_nil] at g
  set bits := sigEnc (ℓ := ℓ) (q := .inl (.inl (.genSPK prin1 spkIdx0))) rSpk
  have hCheck := genSPK_check_iff ℓ rSpk
  have hGoalFalse : ¬ (22 ≤ bits.length ∧ bits.length ≤ maxBundleRespBits ∧
      (((packBits 128 bits).getD 0 0 >>> 14) &&& 255) = 0x35) →
      (match rSpk with
       | .bundleResp bnd =>
           if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then do
             runOneSessionReassoc ℓ sendIdx0 bnd; runOneSessionReassoc ℓ sendIdx1 bnd
             runOneSessionReassoc ℓ sendIdx2 bnd; return false
           else return false
       | _ => return false) = pure false := fun hneg => by
    cases rSpk with
    | bundleResp bnd => dsimp only; simp [show ¬ ((BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits) from fun hle => hneg (hCheck.mpr ⟨bnd, rfl, hle⟩)]
    | _ => rfl
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 22 := ⟨fuel - 22, by omega⟩
  step_const64 g 0 hm; step_blt g 1 hm
  by_cases hlt22 : bits.length < 22
  · simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hlt22]; rw [hGoalFalse (by omega)]
    exact haltFalse_ok ℓ (f0 + 20) _ rfl (by omega) (by ram_t) (by dsimp; omega) hm
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hlt22]
  step_const64 g 2 hm; step_blt g 3 hm
  by_cases hgtMax : maxBundleRespBits < bits.length
  · simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hgtMax]; rw [hGoalFalse (by omega)]
    exact haltFalse_ok ℓ (f0 + 18) _ rfl (by omega) (by ram_t) (by dsimp; omega) hm
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hgtMax]
  have hPackPos : 0 < (packBits 128 bits).length := by rw [packBits_length (by decide), wordsFor_128_eq]; omega
  let w0 := (packBits 128 bits).getD 0 0; let w0s := w0 >>> 14; let w0tag := w0s &&& 255
  step_const64 g 4 hm
  step_load g 5 ansBufAddr w0 (by rw [← Nat.add_zero ansBufAddr]; exact hMem 0 hPackPos) hm
  have hm1 := memSmall_insert hm ansBufAddr (by unfold ansBufAddr; omega)
  step_const64 g 6 hm1; step_bin g 7 w0s (by simp [RAMBinOp.eval, w0s]) (shiftRight_lt_two_pow (packBits_getD_lt bits 0)) hm1
  step_const64 g 8 hm1; step_bin g 9 w0tag (by simp [RAMBinOp.eval, w0tag]) (lt_of_le_of_lt Nat.and_le_right (by decide)) hm1
  step_const64 g 10 hm1; step_beq g 11 hm1
  by_cases htag : (((packBits 128 bits).getD 0 0 >>> 14) &&& 255) = 0x35
  · obtain ⟨bnd, rfl, hBndLen⟩ := hCheck.mp ⟨by change 22 ≤ bits.length; omega, by change bits.length ≤ maxBundleRespBits; omega, htag⟩
    have hBitsEq : bits = spkAnsBits ℓ bnd := sigma_genSPK_encode ℓ (.bundleResp bnd)
    have hBitsLen : bits.length = 22 + (BitCodec.encode bnd).length := by
      rw [hBitsEq, List.length_append, enc_genSPK]
      change 14 + (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd).length = _
      rw [List.length_append, enc_nat_four]; simp; omega
    simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, w0tag, w0s, w0, htag, hBndLen]
    let nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
    have hnWLe : nW ≤ 469 := wordsFor_bundle_le hBndLen
    step_copy g 13 (22 + (BitCodec.encode bnd).length) (by simp [hOutLen, hBitsLen]) hm1
    step_const64 g 14 hm1; step_bin g 15 (22 + (BitCodec.encode bnd).length + 127) (by simp [RAMBinOp.eval]) (by ram_fit) hm1
    step_const64 g 16 hm1; step_bin g 17 nW (by simp [RAMBinOp.eval, nW, wordsFor_128_eq]) (by ram_fit) hm1
    step_const64 g 18 hm1; step_bin g 19 (ansBufAddr + nW) (by simp [RAMBinOp.eval]) (by ram_fit) hm1
    step_const64 g 20 hm1; step_store g 21 (ansBufAddr + nW) 0 (by simp) hm1
    have hm2 := memSmall_insert hm1 (ansBufAddr + nW) (by unfold ansBufAddr; omega)
    have hAnsReady : AnsBufHoldsBundle ℓ bnd (Function.update c.data.mem (ansBufAddr + nW) 0) := fun i hi => by
      by_cases hie : i = nW
      · subst hie; rw [Function.update_self, ← hBitsEq]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_eq (show (packBits 128 bits).length = nW by rw [packBits_length (by decide), hBitsLen]))]
      · rw [Function.update_of_ne (by omega), ← hBitsEq]
        exact hMem i (by rw [packBits_length (by decide), hBitsLen]; omega)
    refine session_ok ℓ 40 (f0 + 1) ⟨0, by decide⟩ bnd _ _ progAt_main.2.2.2.2.1 hBndLen hℓ rfl
      (by simp) (by simp [nW]) hAnsReady (by omega) (by ram_t) (by dsimp; omega) hm2 ?_
    intro fS1 cS1 hfS1 hpcS1 hSLS1 hSWS1 hAnsS1 htS1 hqS1 hmS1; dsimp only at htS1 hqS1
    refine session_ok ℓ 121 fS1 ⟨1, by decide⟩ bnd cS1 _ progAt_main.2.2.2.2.2.1 hBndLen hℓ
      hpcS1 hSLS1 hSWS1 hAnsS1 (by omega) (by ram_t) (by omega) hmS1 ?_
    intro fS2 cS2 hfS2 hpcS2 hSLS2 hSWS2 hAnsS2 htS2 hqS2 hmS2
    refine session_ok ℓ 202 fS2 ⟨2, by decide⟩ bnd cS2 (pure false) progAt_main.2.2.2.2.2.2.1
      hBndLen hℓ hpcS2 hSLS2 hSWS2 hAnsS2 (by omega) (by ram_t) (by omega) hmS2 ?_
    intro fH cH hfH hpcH _ _ _ htH hqH hmH
    exact haltFalse_ok ℓ fH cH hpcH (by omega) (by ram_t) (by omega) hmH
  · simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, w0tag, w0s, w0, htag]
    rw [hGoalFalse (fun h => htag h.2.2)]; step_jump g 12 hm1
    exact haltFalse_ok ℓ (f0 + 9) _ rfl (by omega) (by ram_t) (by dsimp; omega) hm1

/-- Top-level `JointOK` from `c₀` (loaded from `RAMSnapshot.empty 16` on `[]`). -/
private theorem verifyMacSkip_jointOK (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    let c₀ : RAMCfg 16 :=
      { pc := 0, data := ⟨(RAMSnapshot.empty 16).data.regs, writeWords (RAMSnapshot.empty 16).data.mem 0 [0]⟩
        time := 0, queries := 0, touched := (RAMSnapshot.empty 16).touched ∪ Finset.range 1 }
    GameOK ℓ benchmarkSteps c₀ (verifyMacSkipReassoc ℓ) := by
  intro c₀
  have hm0 : MemSmall c₀.touched := fun a ha => by
    simp only [c₀, RAMSnapshot.empty, Finset.empty_union, Finset.mem_range] at ha; omega
  unfold verifyMacSkipReassoc
  refine singleWordQuery_ok ℓ 0 0 6 scratchAnsAddr benchmarkSteps (.inl (.inl (.initPrin prin0))) _ c₀
    progAt_main.1 rfl (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold scratchAnsAddr; omega) (by rw [enc_initPrin0]; rfl) (by rw [enc_initPrin0]; decide)
    (decode_keyInd ℓ (.initPrin prin0)) le_rfl (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm0 ?_
  intro ans0 _ hWs0 hm1
  refine singleWordQuery_ok ℓ 6 48 8 scratchAnsAddr (benchmarkSteps - 6) (.inl (.inl (.initPrin prin1))) _ _
    progAt_main.2.1 rfl (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold scratchAnsAddr; omega) (by rw [enc_initPrin1]; rfl) (by rw [enc_initPrin1]; decide)
    (decode_keyInd ℓ (.initPrin prin1)) le_rfl (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm1 ?_
  intro ans1 _ hWs1 hm2
  refine singleWordQuery_ok ℓ 12 820 14 ansBufAddr (benchmarkSteps - 6 - 6) (.inl (.inl (.genSPK prin1 spkIdx0))) _ _
    progAt_main.2.2.1 rfl (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold ansBufAddr; omega) (by rw [enc_genSPK]; rfl) (by rw [enc_genSPK]; decide)
    (decode_keyInd ℓ (.genSPK prin1 spkIdx0)) le_rfl (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm2 ?_
  intro rSpk hBitsSpk hWsSpk hm3
  refine (fun h => by convert h using 1; cases rSpk <;> rfl)
    (afterGenSPK_ok ℓ (benchmarkSteps - 6 - 6 - 6) hℓ rSpk _ rfl (by unfold benchmarkSteps; omega) (by simp)
      (fun i hi => by unfold writeWords; simp only [Nat.le_add_right, true_and, Nat.add_lt_add_left hi ansBufAddr, ↓reduceIte, Nat.add_sub_cancel_left])
      (by simpa using hBitsSpk) (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm3)

private theorem ramRunHaltsAt_mono_mem {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime Q Sp : ℕ} {ansBudget : W.Domain → ℕ} {p : RAMProgram r}
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hImp : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₁ post fuel c →
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₂ post fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨ht, hq, hs, hm, hpre, hst⟩ =>
      ⟨ht, hq, hs, hImp _ hm, by
        unfold ramQueryPreOK at hpre ⊢
        split at hpre
        · exact ⟨hpre.1, hpre.2.1, hImp _ hpre.2.2⟩
        · exact trivial,
       fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact False.elim h
        | next c' => exact ramRunHaltsAt_mono_mem hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, hImp _ h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Native Word-RAM realization of `cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)` within the
concrete benchmark budget for every plaintext length `ℓ ≤ 1024`. -/
theorem verifyMacSkipAdv_wordRAM (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    WordRAMGameRealizesBudget (BhKeygenCliGA benchmarkSetup ℓ)
      .single benchmarkW benchmarkN
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep)
      benchmarkSteps benchmarkQueries.qTot benchmarkAdvice
      (cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)) := by
  refine ⟨⟨65537, 16, verifyMacSkipProg, false, verifyMacSkipProg_bits_le, ?_⟩,
    verifyMacSkipAdv_allQueriesFit ℓ⟩
  intro x _
  cases x
  let c₀ : RAMCfg 16 :=
    { pc := 0
      data := ⟨(RAMSnapshot.empty 16).data.regs,
        writeWords (RAMSnapshot.empty 16).data.mem 0 [0]⟩
      time := 0
      queries := 0
      touched := (RAMSnapshot.empty 16).touched ∪ Finset.range 1 }
  have hLoad : ramLoad benchmarkW (RAMSnapshot.empty 16) (BitCodec.encode PUnit.unit) = some c₀ := by
    have henc : BitCodec.encode PUnit.unit = [] := rfl
    have hpb : packBits 128 [] = [] := by decide
    simp only [benchmarkW, ramLoad, henc, hpb, List.length_nil, Nat.zero_add,
      show Fits 128 0 by decide, show Fits 128 1 by decide, and_self, ↓reduceIte, c₀]
  have hJ := verifyMacSkip_jointOK ℓ hℓ
  refine ⟨⟨c₀, hLoad, ramRunHaltsAt_mono_mem (fun _ => memSmall_bank) hJ.1⟩,
    fun c hEq => by rw [hLoad] at hEq; cases hEq; exact hJ.2.1, ?_⟩
  rw [cliGameAdversaryReassoc_verifyMacSkipAdv]
  unfold evalOracleRAM MainSecurity.ramRunPhase
  rw [hLoad]
  dsimp only
  unfold benchmarkW
  convert hJ.2.2 using 1
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  cases r with
  | none => rfl
  | some p =>
      dsimp only [Function.comp_def, decodeRamBool]
      cases BitCodec.decode (α := Bool) p.1 <;> rfl

/-- `verifyMacSkipAdv ℓ` is a `BenchmarkAdmissibleAdversary` for every `ℓ ≤ 1024`. -/
theorem verifyMacSkipAdv_admissible (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    BenchmarkAdmissibleAdversary ℓ (verifyMacSkipAdv ℓ) :=
  ⟨verifyMacSkipAdv_bounds ℓ, verifyMacSkipAdv_honestCoins ℓ, verifyMacSkipAdv_wordRAM ℓ hℓ⟩

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam
