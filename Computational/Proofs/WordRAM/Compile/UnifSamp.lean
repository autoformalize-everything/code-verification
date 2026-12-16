/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Words  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import

/-!
# Uniform sampler code (`UnifSamp`): shared helpers & `SampCode` for `unifSamplers`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.UnifSamp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  wordsFor ramInstrPreCost ramStepWithin ramLiftCoins)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Env Iface UniformSamplerTag sampleIndex
  unifSamplers opSampMacros bits SigCodec atomicSig AtomicBaseUnif atomicBaseSamplers)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind runInK runIn_step runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc adv_time ramStep_rand)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp
  wireSpec wireCoins AnsPred ansGuard guardRun wireEval wireEvalA gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode)

/-! ## 1. Word-width arithmetic -/

@[expose] def wordCap (w : Nat) : Nat := 2 ^ w - 1

theorem wordCap_ge_two_pow_35 {w : Nat} (hw35 : 35 ≤ w) : 2 ^ 35 - 1 ≤ wordCap w := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hw35; unfold wordCap; omega

theorem fits_pos {w n : Nat} (h : Fits w n) (hn : 0 < n) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [Fits] at h; omega
  · exact hw

theorem fits_mono {w a b : Nat} (hb : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab hb

theorem sixteen_mul_lt_two_pow {w : Nat} (hw : 35 ≤ w) : 16 * w < 2 ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 35 + k := ⟨w - 35, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have : 16 ≤ 2 ^ (35 + k) :=
      le_trans (by norm_num : 16 ≤ 2 ^ 35) (Nat.pow_le_pow_right (by omega) (by omega))
    omega

private theorem wordsFor_le_of {w n k : Nat} (hw : 0 < w) (h : n + w - 1 < (k + 1) * w) :
    wordsFor w n ≤ k := by
  unfold wordsFor; rw [ite_eq_right_iff.2 (by omega)]
  have := (Nat.div_lt_iff_lt_mul hw).2 h; omega

theorem wordsFor_256_le {w : Nat} (hw : 35 ≤ w) : wordsFor w 256 ≤ 8 :=
  wordsFor_le_of (by omega) (by omega)
theorem wordsFor_512_le {w : Nat} (hw : 35 ≤ w) : wordsFor w 512 ≤ 15 :=
  wordsFor_le_of (by omega) (by omega)
theorem wordsFor_mono (w : Nat) {a b : Nat} (hab : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split; exact le_rfl; exact Nat.div_le_div_right (by omega)

theorem wordsFor_zero (w : Nat) : wordsFor w 0 = 0 := by
  unfold wordsFor; split; rfl; exact Nat.div_eq_of_lt (by omega)

/-! ## 2. Concrete sampler blocks -/

@[expose] def sampBoolPre : List (RAMInstr numRegs) := [.const r2 1]
@[expose] def sampBoolSuf (dst : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub r2 r2 r3, .const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampBoolBlk (dst : Nat) : List (RAMInstr numRegs) :=
  sampBoolPre ++ [.rand r3 r2] ++ sampBoolSuf dst
@[expose] def sampIdxZeroBlk (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 0, .const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampIdxPosPre (w k : Nat) : List (RAMInstr numRegs) :=
  [.const r2 (min k (wordCap w))]
@[expose] def sampIdxPosSuf (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampIdxPosBlk (w k dst : Nat) : List (RAMInstr numRegs) :=
  sampIdxPosPre w k ++ [.rand r2 r2] ++ sampIdxPosSuf dst
@[expose] def sampBasePre : List (RAMInstr numRegs) := [.copy r2 regHp, .const r3 0]
@[expose] def sampBaseSuf (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const r3 w, .bin .div r4 r4 r3, .bin .add regHp r2 r4,
   .const r3 dst, .bin .add r3 regFp r3, .store r3 r2]
@[expose] def sampBaseBlk (w id dst : Nat) : List (RAMInstr numRegs) :=
  sampBasePre ++ [.macro id r2 r3 r2 r4] ++ sampBaseSuf w dst

/-! ## 3. Guard/coin helpers and single-step `JSpec` primitives -/

section SimHelpers

theorem ansGuard_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (A : AnsPred I)
    {α : Type} (p : ProbComp α) :
    (simulateQ (ansGuard I A) (simulateQ (wireCoins I) p)).run =
      some <$> simulateQ (wireCoins I) p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp [wireCoins, ansGuard, ih]

theorem guardRun_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (A : AnsPred I)
    {α β : Type} (g : α → Option β) (p : ProbComp α) :
    guardRun I A (g <$> simulateQ (wireCoins I) p) = g <$> simulateQ (wireCoins I) p := by
  rw [← simulateQ_map, guardRun, ansGuard_wireCoins]; simp [simulateQ_map]

theorem wireEvalA_sample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ) :
    wireEvalA I A (Comp.sample s e) ρ = some <$> simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ)) :=
  ansGuard_wireCoins I A _

theorem support_simulateQ_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {α : Type} (p : ProbComp α) : support (simulateQ (wireCoins I) p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp [wireCoins, ih]

theorem mem_gsupp_sample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    (ρ : Env Γ) {v : (I.smp.sTy s).denote} (hv : v ∈ support (I.smp.samp s (e.eval ρ))) :
    v ∈ gsupp I A (wireEval (Comp.sample s e) ρ) := by
  change some v ∈ support (wireEvalA I A (Comp.sample s e) ρ)
  rw [wireEvalA_sample, support_map]; exact ⟨v, by rwa [support_simulateQ_wireCoins], rfl⟩

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

theorem jspec_straight {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (is : List (RAMInstr numRegs)) (o : Nat) (hblk : BlockAt p o is)
    {α : Type} (v : α) :
    JSpec (spec := spec) w M p o is.length (SafeAll w is)
      (fun c v' c' => v' = v ∧ c' = execs is c) is.length
      (fun c => pure (some (v, execs is c))) :=
  (JSpec.ofDet (P := fun _ _ => True) v (execs is)
    ((straight_spec (spec := spec) w M p is o hblk).mono (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl)).mono
    (fun _ h => h) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl

theorem jspec_rand {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o : Nat} (d s : Fin numRegs) (u : Nat)
    (h : p[o]? = some (.rand d s)) :
    JSpec (spec := spec) w M p o 1 (fun c => c.data.regs s = u ∧ Fits w u)
      (fun c (v : Fin (u + 1)) c' => c' = adv c (c.data.set d v.val) c.touched) 1
      (fun c => (fun v : Fin (u + 1) => some (v, adv c (c.data.set d v.val) c.touched)) <$>
        (query (spec := unifSpec + spec) (.inl u) : OracleComp (unifSpec + spec) (Fin (u + 1)))) where
  run c hpc hc T hT := by
    obtain ⟨hu, hfit⟩ := hc
    rw [runIn_step w M p o (o + 1) T c (by simp only [InR]; omega) (by omega)]
    unfold ramStepWithin; rw [show p[c.pc]? = some (.rand d s) from hpc ▸ h]; dsimp only
    rw [ite_eq_left (by simp [ramInstrPreCost]; omega),
      ramStep_rand w M p c d s (hpc ▸ h) (hu ▸ hfit)]
    cases hu; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, pure_bind]
    refine bind_congr fun v => ?_
    simp only [adv_time, show c.time + 1 ≤ T by omega, ite_true, pure_bind, runInK, lt_add_one]
    exact runIn_out w M p o (o + 1) T _ (by simp only [InR, adv_pc, hpc]; omega)
  post c hpc _ v c' hv := by
    rw [support_map] at hv; obtain ⟨u', -, he⟩ := hv; injection he with he'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    exact ⟨by simp [hpc], by simp only [adv_time]; omega, rfl⟩

end SimHelpers

section IndexHelpers

theorem bool_fin2_word (u : Fin 2) :
    1 - u.val = if (FinEnum.equiv (α := Bool)).symm u then 1 else 0 := by fin_cases u <;> decide
theorem uniformSample_fin_succ (k : Nat) : ($ᵗ (Fin (k + 1)) : ProbComp (Fin (k + 1))) = $[0..k] := rfl
theorem selectElem_bool_eq :
    ($ᵗ Bool : ProbComp Bool) = (fun u : Fin 2 => (FinEnum.equiv (α := Bool)).symm u) <$> $[0..1] := rfl
theorem sampleIndex_zero_eq : sampleIndex 0 = pure 0 := rfl
theorem sampleIndex_succ_eq (k : Nat) :
    sampleIndex (k + 1) = (fun u : Fin (k + 1) => u.val) <$> $[0..k] := by
  simp [sampleIndex, uniformSample_fin_succ, map_eq_bind_pure_comp]
theorem mem_support_sampleIndex_last (k : Nat) : k ∈ support (sampleIndex (k + 1)) := by
  rw [sampleIndex_succ_eq, support_map]; exact ⟨⟨k, Nat.lt_succ_self k⟩, by simp, rfl⟩

end IndexHelpers

/-! ## 4. Macro-table contract & `SampCode` definitions -/

section Contracts

variable {S : Sig} [SigCodec S] {Bs : Type} (f : Bs → S.Base) (cost : Bs → Nat)
  [∀ b, SampleableType (S.den (f b))]

structure UnifBaseSampImpl (w : Nat) (M : RAMMacros) where
  id : Bs → Nat
  cost_le : ∀ b, M.cost (id b) ≤ cost b
  run : ∀ b, M.run (id b) [] =
    (fun y => some (@BitCodec.encode _ ((Ty.base (S := S) (f b)).wordCodec w) y)) <$>
      ($ᵗ (S.den (f b)))

@[expose] def UnifBaseSampImpl.ofOpSampMacros {f : Bs → S.Base} {cost : Bs → Nat}
    [∀ b, SampleableType (S.den (f b))] (w : Nat) (O : Ops S) (id : Bs → Nat)
    (enc : O.Op ⊕ (unifSamplers (S := S) f cost).Samp → Nat)
    (dec : Nat → Option (O.Op ⊕ (unifSamplers (S := S) f cost).Samp))
    (hdec : ∀ b, dec (id b) = some (.inr (.base b))) :
    UnifBaseSampImpl f cost w (opSampMacros w O (unifSamplers (S := S) f cost) enc dec) where
  id := id
  cost_le b := by dsimp only [opSampMacros, _root_.MainSecurity.RAMMacros.ofTable]; rw [hdec b]; exact le_rfl
  run b := by dsimp only [opSampMacros, _root_.MainSecurity.RAMMacros.ofTable]; rw [hdec b]; rfl

end Contracts

section Code

variable {Bs : Type}

@[expose] def unifSampGen (w : Nat) (id : Bs → Nat) : UniformSamplerTag Bs → Gen
  | .bool => fun _ dst _ => sampBoolBlk dst
  | .index 0 => fun _ dst _ => sampIdxZeroBlk dst
  | .index (k + 1) => fun _ dst _ => sampIdxPosBlk w k dst
  | .base b => fun _ dst _ => sampBaseBlk w (id b) dst

@[expose] def unifSampLen : UniformSamplerTag Bs → Nat
  | .bool => 6 | .index 0 => 4 | .index (_ + 1) => 5 | .base _ => 9

@[expose] def unifSampReq : UniformSamplerTag Bs → Nat := fun _ => 1

variable {S : Sig} {ι : Type} {T : OracleSpec ι}

@[expose] def unifSampCodeOf (f : Bs → S.Base) (cost : Bs → Nat)
    [∀ b, SampleableType (S.den (f b))] (I : Iface S T) (w : Nat) (id : Bs → Nat) :
    SampCode { I with smp := unifSamplers (S := S) f cost } where
  gS := unifSampGen w id; lS := unifSampLen; rS := unifSampReq; XS := fun _ _ => 0

@[expose] def unifSampCode {f : Bs → S.Base} {cost : Bs → Nat}
    [∀ b, SampleableType (S.den (f b))] {I : Iface S T} (w : Nat) (id : Bs → Nat)
    (hI : I.smp = unifSamplers (S := S) f cost) : SampCode I :=
  Eq.ndrec (motive := fun s => SampCode { I with smp := s }) (unifSampCodeOf f cost I w id) hI.symm

@[expose] def atomicBitLen : AtomicBaseUnif → Nat | .bv128 => 128 | .bv256 => 256 | .bv512 => 512
theorem atomicBitLen_le (b : AtomicBaseUnif) : atomicBitLen b ≤ 512 := by cases b <;> decide

@[expose] def atomicSampCode {ℓ : Nat} {Pt : Type} {I : Iface (atomicSig ℓ Pt) T}
    (w : Nat) (id : AtomicBaseUnif → Nat)
    (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) : SampCode I := unifSampCode w id hI

end Code

/-! ## 5. Per-tag `PrimOKC` proofs for `.index` and `.bool` -/

section PrimProofs

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι}

abbrev withUnifSamp (f : Bs → S.Base) (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))]
    (I : Iface S T) : Iface S T := { I with smp := unifSamplers (S := S) f cost }

abbrev withUnifSampFn (f : Bs → S.Base) (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))]
    (sampFn : (s : UniformSamplerTag Bs) → Unit →
      ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T) : Iface S T :=
  { I with smp := { unifSamplers (S := S) f cost with samp := sampFn } }

theorem jspec_pre1_rand_suf {ι' : Type} {spec : OracleSpec ι'} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o : Nat} {α : Type}
    (pre suf : List (RAMInstr numRegs)) (d s : Fin numRegs) (u : Nat)
    (val : Fin (u + 1) → α) {Pre : RAMCfg numRegs → Prop}
    (hpreLen : pre.length = 1) (hblk : BlockAt p o (pre ++ [.rand d s] ++ suf))
    (hSafePre : ∀ c, Pre c → SafeAll w pre c)
    (hRand : ∀ c, Pre c → (execs pre c).data.regs s = u ∧ Fits w u)
    (hSafeSuf : ∀ c (v : Fin (u + 1)), Pre c →
      SafeAll w suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched)) :
    JSpec (spec := spec) w M p o (1 + 1 + suf.length) Pre
      (fun c a c' => ∃ v : Fin (u + 1), a = val v ∧
        c' = execs suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched))
      (1 + 1 + suf.length)
      (fun c => (fun v : Fin (u + 1) => some (val v,
          execs suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched))) <$>
        simulateQ (ramLiftCoins spec) ($[0..u] : ProbComp (Fin (u + 1)))) := by
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk (by simp [hpreLen] : (pre ++ [RAMInstr.rand d s]).length = 2)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 hpreLen
  have j12 := JSpec.bind
    ((hpreLen ▸ jspec_straight (spec := spec) (w := w) (M := M) pre o hb1 ()).mono
      hSafePre (fun _ _ _ _ h => h) le_rfl)
    (fun _ => jspec_rand (spec := spec) (w := w) (M := M) d s u hb2.singleton)
    (fun c _ _ _ hc _ ⟨_, hc₁⟩ => hc₁ ▸ hRand c hc)
  have j123 := JSpec.bind j12
    (fun v => jspec_straight (spec := spec) suf (o + (1 + 1)) (by simpa [Nat.add_assoc] using hb3) (val v))
    (fun c v _ _ hc _ ⟨_, _, _, ⟨_, hc₁⟩, _, hc₂⟩ => by subst hc₁; subst hc₂; exact hSafeSuf c v hc)
  refine (j123.congr_F (fun _ _ _ => by
    simp [obind, ramLiftCoins, ProbComp.uniformFin_def, map_eq_bind_pure_comp, bind_assoc])).mono
    (fun _ h => h)
    (fun _ _ _ _ ⟨v, _, _, ⟨_, _, _, ⟨_, hc₁⟩, _, hc₂⟩, _, ha, hc'⟩ => by
      subst hc₁; subst hc₂; exact ⟨v, ha, hc'⟩) le_rfl

theorem primOKC_index_zero_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit →
      ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hB : 4 ≤ B) (hs : sampFn (.index 0) () = pure 0) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost (UniformSamplerTag.index 0)) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 4, fun _ _ =>
    le_trans (show 4 ≤ B * 1 by omega) (Nat.mul_le_mul_left B (by show 1 ≤ bits 0 + 1; omega)), ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  refine ⟨fun c => pure (some (0, execs (sampIdxZeroBlk dst) c)),
    fun _ => by simp [wireEvalA_sample, hs],
    (jspec_straight (spec := wireSpec (withUnifSampFn f cost sampFn I))
      (sampIdxZeroBlk dst) o hblk (0 : Nat)).mono
      (fun c ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
        have h0 : Fits w 0 := Nat.two_pow_pos w
        simp +decide [sampIdxZeroBlk, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, h0,
          fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
      (fun c v c' _ ⟨hv, hc'⟩ => by
        subst hv; subst hc'; have h0 : Fits w 0 := Nat.two_pow_pos w
        exact ⟨⟨by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval, Interface.Repr, h0],
          fun a _ ha => by
            simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
          mem_gsupp_sample (withUnifSampFn f cost sampFn I) A (.index 0) (.var .zero) ρ (by simp [hs])⟩)
      le_rfl⟩

theorem primOKC_index_succ_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit →
      ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hB : 5 ≤ B) (hs : sampFn (.index (k + 1)) () = sampleIndex (k + 1)) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index (k + 1)) (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost (UniformSamplerTag.index (k + 1))) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 5, fun _ _ =>
    le_trans (show 5 ≤ B * 1 by omega)
      (Nat.mul_le_mul_left B (by show 1 ≤ bits (k + 1) + 1; omega)), ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSampFn f cost sampFn I) (Ty.unit :: Δ) .nat :=
    Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index (k + 1)) (.var .zero)
  by_cases hcf : compFitsW w sEnc A cm ρ
  · have hkFit : Fits w k := hcf.2 k (by
      change k ∈ support (sampFn (.index (k + 1)) ()); rw [hs]; exact mem_support_sampleIndex_last k)
    have hmin : min k (wordCap w) = k := by unfold wordCap; unfold Fits at hkFit; omega
    have j := jspec_pre1_rand_suf (spec := wireSpec (withUnifSampFn f cost sampFn I)) (w := w)
      (M := M) (sampIdxPosPre w k) (sampIdxPosSuf dst) r2 r2 k Fin.val
      (Pre := fun c => FramePre w sEnc ρ offs hb dst room 5 c ∧ compFitsW w sEnc A cm ρ) rfl hblk
      (fun _ _ => by simp +decide [sampIdxPosPre, hmin, SafeAll, Safe, hkFit])
      (fun _ _ => ⟨by simp +decide [sampIdxPosPre, hmin, execs, exec, RAMData.set], hkFit⟩)
      (fun c _ ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
        simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
          fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
    refine ⟨_, fun _ => by
      rw [show ramLiftCoins (wireSpec (withUnifSampFn f cost sampFn I)) = wireCoins _ from rfl,
        guardRun_wireCoins, wireEvalA_sample]
      change _ = some <$> simulateQ (wireCoins _) (sampFn (.index (k + 1)) ())
      rw [hs, sampleIndex_succ_eq, simulateQ_map]; simp [Functor.map_map],
      j.mono (fun _ h => h) (fun c v c' _ ⟨u, hv, hc'⟩ => by
        subst hv; subst hc'
        exact ⟨⟨by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval,
               Interface.Repr, fits_mono hkFit (Nat.le_of_lt_succ u.isLt)],
          fun a _ ha => by
            simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
          mem_gsupp_sample _ A (.index (k + 1)) (.var .zero) ρ
            (by change u.val ∈ support (sampFn (.index (k + 1)) ())
                rw [hs, sampleIndex_succ_eq, support_map]; exact ⟨u, by simp, rfl⟩)⟩) le_rfl⟩
  · exact ⟨fun c => (fun v => some (v, c)) <$>
        simulateQ (wireCoins (withUnifSampFn f cost sampFn I)) (sampleIndex (k + 1)),
      fun _ => by
        rw [guardRun_wireCoins, wireEvalA_sample]
        change _ = some <$> simulateQ _ (sampFn (.index (k + 1)) ()); rw [hs]; simp [Functor.map_map],
      JSpec.vacuous (fun _ hc => hcf hc.2)⟩

theorem primOKC_bool_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit →
      ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hw : 1 ≤ w) (hB : 6 ≤ B) (hs : sampFn .bool () = $ᵗ Bool) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost UniformSamplerTag.bool) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 6, fun _ _ => by show 6 ≤ B * 1; omega, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSampFn f cost sampFn I) (Ty.unit :: Δ) .bool :=
    Comp.sample (I := withUnifSampFn f cost sampFn I) UniformSamplerTag.bool (.var .zero)
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  let bOf (u : Fin 2) : Bool := (FinEnum.equiv (α := Bool)).symm u
  have j := jspec_pre1_rand_suf (spec := wireSpec (withUnifSampFn f cost sampFn I)) (w := w)
    (M := M) sampBoolPre (sampBoolSuf dst) r3 r2 1 bOf
    (Pre := fun c => FramePre w sEnc ρ offs hb dst room 6 c ∧ compFitsW w sEnc A cm ρ) rfl hblk
    (fun _ _ => by simp +decide [sampBoolPre, SafeAll, Safe, h1Fit])
    (fun _ _ => ⟨by simp +decide [sampBoolPre, execs, exec, RAMData.set], h1Fit⟩)
    (fun c u ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
      simp +decide [sampBoolPre, sampBoolSuf, adv, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        fits_mono h1Fit (by omega : 1 - u.val ≤ 1), fits_mono hfit (by omega : dst ≤ _),
        fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
  refine ⟨_, fun _ => by
    rw [show ramLiftCoins (wireSpec (withUnifSampFn f cost sampFn I)) = wireCoins _ from rfl,
      guardRun_wireCoins, wireEvalA_sample]
    change _ = some <$> simulateQ (wireCoins _) (sampFn .bool ())
    rw [hs, selectElem_bool_eq, simulateQ_map]; simp [bOf, Functor.map_map],
    j.mono (fun _ h => h) (fun c v c' _ ⟨u, hv, hc'⟩ => by
      subst hv; subst hc'
      exact ⟨⟨by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by dsimp only [Interface.Repr, bOf]; rw [← bool_fin2_word u]
           simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        fun a _ ha => by
          simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval,
            Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
        mem_gsupp_sample _ A .bool (.var .zero) ρ
          (by change bOf u ∈ support (sampFn .bool ()); rw [hs]; exact mem_support_uniformSample _)⟩)
      le_rfl⟩

end PrimProofs

end Computational.Proofs.WordRAM.Compile.UnifSamp
