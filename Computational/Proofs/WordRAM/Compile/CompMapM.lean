/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompListLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: the `mapM` template (`Comp.mapM K l f`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompMapM

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface mapML bits)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_congr mem_support_obind
  runIn runIn_sub runIn_out InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data condHolds
  spec_branch spec_jump)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW EnvFitsW wireSpec wireEval AnsPred guardRun wireEvalA gsupp
  ansGuard cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det seq_det)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits r2 r3 r4 r5 fits_one)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (r6 r7 r8 r9 r10 r11 r12 r13)
open Computational.Proofs.WordRAM.Compile.Templates.ListLoops (dwFn dwTime dwTime_eq
  blockSpec_pointwise dw_det)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt guardRun_obind
  guardRun_pure obind_pure_comp map_obind obind_map)
open Computational.Proofs.WordRAM.Compile.CompLoop (loopT condHolds_goto)
open Computational.Proofs.WordRAM.Compile.CompIter (gsupp_bind' mid_upd framePre_push1
  JSpec_ofPointwise_guarded)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt repr_of_chain chain_keep
  drop_sub_succ take_sub_succ valFitsW_of_mem_take roundTime loopT_loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK loopX blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF wideSum_of_smallP
  wideSum_lit wideSum_branch wideSum_jump GenW offs_cons)

local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])

section Alg

private theorem mapML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → m β) :
    ∀ (xs : List α) (x : α),
      mapML f (xs ++ [x]) = (do let ys ← mapML f xs; let y ← f x; pure (ys ++ [y]))
  | [], _ => by simp [mapML]
  | _ :: xs, x => by
    simp only [List.cons_append, mapML, bind_assoc, pure_bind]
    exact bind_congr fun _ => by rw [mapML_append_singleton f xs x]; simp

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem gsupp_mapML_snoc (A : AnsPred I) {α β : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) β) {xs : List α} {x : α} {ys : List β} {y : β}
    (hys : ys ∈ gsupp I A (mapML f xs)) (hy : y ∈ gsupp I A (f x)) :
    ys ++ [y] ∈ gsupp I A (mapML f (xs ++ [x])) := by
  rw [mapML_append_singleton]; exact gsupp_bind' A hys (gsupp_bind' A hy (by simp [gsupp]))

private theorem guard_mapML_cons (A : AnsPred I) {α β : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) β) (x : α) (xs : List α) :
    (simulateQ (ansGuard I A) (mapML f (x :: xs))).run =
      obind (simulateQ (ansGuard I A) (f x)).run
        (fun y => Option.map (y :: ·) <$> (simulateQ (ansGuard I A) (mapML f xs)).run) := by
  simp only [mapML, simulateQ_bind, OptionT.run_bind, Option.elimM, obind, map_eq_bind_pure_comp]
  exact bind_congr fun o => by
    rcases o with _ | y
    · simp
    · simp only [Function.comp_def, simulateQ_pure, OptionT.run_pure]
      exact bind_congr fun o' => by rcases o' with _ | _ <;> simp

private theorem map_sum_add_const {α : Type} (f : α → Nat) (c : Nat) :
    ∀ L : List α, (L.map (fun x => f x + c)).sum = (L.map f).sum + L.length * c
  | [] => by simp
  | _ :: xs => by
    rw [List.map_cons, List.sum_cons, map_sum_add_const f c xs, List.map_cons, List.sum_cons,
      List.length_cons, Nat.succ_mul]; omega

theorem map_sum_le_add {α : Type} (f g : α → Nat) (C : Nat) (hf : ∀ x, f x ≤ C + g x) :
    ∀ L : List α, (L.map f).sum ≤ L.length * C + (L.map g).sum
  | [] => by simp
  | x :: xs => by
    have := hf x; have := map_sum_le_add f g C hf xs
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

end Alg

section MidLoop

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

@[expose] def midLoopN {σ : Type} (o lP lb : Nat) (gP : RAMCfg r → RAMCfg r)
    (FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))) :
    Nat → σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))
  | 0, s, c => pure (some (s, goto (gP c) (o + (lP + lb + 2))))
  | k + 1, s, c => obind (FB s (goto (gP c) (o + lP + 1))) (fun sc => midLoopN o lP lb gP FB k sc.1 (goto sc.2 o))

private theorem midLoop_core {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lP lb : Nat}
    {cnd : RAMCond r} {PreJ Inv : Nat → σ → RAMCfg r → Prop} {gP : RAMCfg r → RAMCfg r}
    {tB : Nat → Nat} {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hP : ∀ k s, BlockSpec (spec := spec) w M p o lP (PreJ k s)
      (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2))))
    (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ s' c' => PreJ k s' c') (tB k) (FB s)) :
    ∀ K s c, c.pc = o → PreJ K s c →
      (∀ T, c.time + (lP + loopT (fun k => tB k + lP) K) ≤ T →
        runIn (spec := spec) w M p o (o + (lP + lb + 2)) T c =
          Option.map Prod.snd <$> midLoopN o lP lb gP FB K s c) ∧
      (∀ v c', some (v, c') ∈ support (midLoopN o lP lb gP FB K s c) →
        c'.pc = o + (lP + lb + 2) ∧ c'.time ≤ c.time + (lP + loopT (fun k => tB k + lP) K) ∧
        ∃ c₁, Inv 0 v c₁ ∧ c' = goto c₁ (o + (lP + lb + 2))) := by
  have hbrS := spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o + lP) cnd (o + (lP + lb + 2)) hbr (by omega)
  have hjmpS := spec_jump (spec := spec) (w := w) (M := M) (p := p) (o := o + lP + 1 + lb) o hjmp (by omega)
  intro K; induction K with
  | zero =>
    intro s c hpc hPre; obtain ⟨⟨hpc1, -, hI⟩, ht1⟩ := (hP 0 s).post c ⟨hpc, hPre⟩ (gP c) (by simp)
    refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
    · simp only [loopT] at hT
      rw [runIn_sub (spec := spec) w M p (a := o) (b := o + lP) T ⟨le_rfl, by omega⟩ c,
        (hP 0 s).run c ⟨hpc, hPre⟩ T (by omega), obind_pure_some,
        runIn_sub (spec := spec) w M p (a := o + lP) (b := o + lP + 1) T ⟨by omega, by omega⟩,
        hbrS.run (gP c) hpc1 T (by omega), obind_pure_some]
      simp only [h0 s (gP c) hI, ↓reduceIte]
      rw [runIn_out w M p o (o + (lP + lb + 2)) T _ (by simp only [InR, goto_pc]; omega)]; simp [midLoopN]
    · simp only [midLoopN, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv; exact ⟨rfl, by simp only [goto_time, loopT]; omega, gP c, hI, rfl⟩
  | succ K ih =>
    intro s c hpc hPre; obtain ⟨⟨hpc1, -, hI⟩, ht1⟩ := (hP (K + 1) s).post c ⟨hpc, hPre⟩ (gP c) (by simp)
    have hcf := hcnd K s (gP c) hI
    have hpreB : Inv (K + 1) s (goto (gP c) (o + lP + 1)) ∧ condHolds (goto (gP c) (o + lP + 1)) cnd = false :=
      ⟨hInvData _ _ (gP c) _ rfl hI, by rw [condHolds_goto]; exact hcf⟩
    refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
    · simp only [loopT] at hT
      rw [runIn_sub (spec := spec) w M p (a := o) (b := o + lP) T ⟨le_rfl, by omega⟩ c,
        (hP (K + 1) s).run c ⟨hpc, hPre⟩ T (by omega), obind_pure_some,
        runIn_sub (spec := spec) w M p (a := o + lP) (b := o + lP + 1) T ⟨by omega, by omega⟩,
        hbrS.run (gP c) hpc1 T (by omega), obind_pure_some]
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, midLoopN, map_obind]
      rw [runIn_sub (spec := spec) w M p (a := o + lP + 1) (b := o + lP + 1 + lb) T ⟨by omega, by omega⟩,
        (hB K s).run _ rfl hpreB T (by simp only [goto_time]; omega), obind_map]
      refine obind_congr _ fun sc hsc => ?_
      obtain ⟨b1, b2, b3⟩ := (hB K s).post _ rfl hpreB sc.1 sc.2 hsc; simp only [goto_time] at b2
      rw [runIn_sub (spec := spec) w M p (a := o + lP + 1 + lb) (b := o + lP + 1 + lb + 1) T ⟨by omega, by omega⟩ sc.2,
        hjmpS.run sc.2 b1 T (by omega), obind_pure_some]
      exact (ih sc.1 (goto sc.2 o) rfl (hPreData _ _ sc.2 _ rfl b3)).1 T (by simp only [goto_time]; omega)
    · simp only [midLoopN] at hv; obtain ⟨sc, hsc, hv'⟩ := mem_support_obind hv
      obtain ⟨_, b2, b3⟩ := (hB K s).post _ rfl hpreB sc.1 sc.2 hsc; simp only [goto_time] at b2
      obtain ⟨g1, g2, g3⟩ := (ih sc.1 (goto sc.2 o) rfl (hPreData _ _ sc.2 _ rfl b3)).2 v c' hv'
      simp only [goto_time] at g2; exact ⟨g1, by simp only [loopT]; omega, g3⟩

theorem JSpec_midLoopN {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lP lb K : Nat}
    {cnd : RAMCond r} {PreJ Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ}
    {gP : RAMCfg r → RAMCfg r} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hP : ∀ k s, BlockSpec (spec := spec) w M p o lP (PreJ k s)
      (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2))))
    (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ s' c' => PreJ k s' c') (tB k) (FB s)) :
    JSpec (spec := spec) w M p o (lP + lb + 2) (fun c => PreJ K (s0 c) c)
      (fun _ v c' => ∃ c₁, Inv 0 v c₁ ∧ c' = goto c₁ (o + (lP + lb + 2)))
      (lP + loopT (fun k => tB k + lP) K) (fun c => midLoopN o lP lb gP FB K (s0 c) c) where
  run c hpc hc T hT := (midLoop_core hP hbr hjmp hPreData hInvData h0 hcnd hB K (s0 c) c hpc hc).1 T hT
  post c hpc hc v c' hv := (midLoop_core hP hbr hjmp hPreData hInvData h0 hcnd hB K (s0 c) c hpc hc).2 v c' hv

end MidLoop

section GuardMidLoop

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def mapStep {α β : Type}
    (Fb : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (β × RAMCfg numRegs)))
    (gPre gPost : RAMCfg numRegs → RAMCfg numRegs) :
    List β × List α → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option ((List β × List α) × RAMCfg numRegs))
  | (_, []), _ => pure none
  | (acc, x :: xs), c => obind (Fb x (gPre c)) (fun yc => pure (some ((yc.1 :: acc, xs), gPost yc.2)))

private theorem guard_midLoopN (A : AnsPred I) {α β : Type} (o lP lb : Nat)
    (gP gPre gPost : RAMCfg numRegs → RAMCfg numRegs)
    (f : α → OracleComp (unifSpec + wireSpec I) β)
    (Fb : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (β × RAMCfg numRegs)))
    (hFb : ∀ x c, Option.map Prod.fst <$> guardRun I A (Fb x c) = (simulateQ (ansGuard I A) (f x)).run) :
    ∀ (xs : List α) (acc : List β) (c : RAMCfg numRegs),
      Option.map (fun sc => sc.1.1.reverse) <$>
        guardRun I A (midLoopN (spec := wireSpec I) o lP lb gP (mapStep Fb gPre gPost) xs.length (acc, xs) c) =
      Option.map (acc.reverse ++ ·) <$> (simulateQ (ansGuard I A) (mapML f xs)).run
  | [], _, _ => by simp [midLoopN, mapML]
  | x :: xs, acc, c => by
    simp only [List.length_cons, midLoopN, mapStep]
    rw [guardRun_obind, guardRun_obind]; simp only [guardRun_pure, obind_pure_comp]; rw [obind_map, map_obind]
    have hstep : ∀ yc : β × RAMCfg numRegs,
        Option.map (fun sc => sc.1.1.reverse) <$>
          guardRun I A (midLoopN (spec := wireSpec I) o lP lb gP (mapStep Fb gPre gPost)
            xs.length (yc.1 :: acc, xs) (goto (gPost yc.2) o)) =
        Option.map (fun ys => acc.reverse ++ (yc.1 :: ys)) <$> (simulateQ (ansGuard I A) (mapML f xs)).run := fun yc => by
      rw [guard_midLoopN A o lP lb gP gPre gPost f Fb hFb xs (yc.1 :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [hstep]
    rw [← obind_map Prod.fst (guardRun I A (Fb x (gPre (goto (gP c) (o + lP + 1)))))
      (fun y => Option.map (fun ys => acc.reverse ++ (y :: ys)) <$> (simulateQ (ansGuard I A) (mapML f xs)).run),
      hFb, guard_mapML_cons, map_obind]
    exact obind_congr _ fun _ _ => by simp only [Functor.map_map, Option.map_map, Function.comp_def]

end GuardMidLoop

section RawChainSec

inductive RawChain (hb hp : Nat) (mem : Nat → Nat) : List Nat → Nat → Prop
  | nil : RawChain hb hp mem [] 0
  | cons {v p : Nat} {vs : List Nat} :
      hb ≤ p → p + 2 ≤ hp → mem p = v → RawChain hb hp mem vs (mem (p + 1)) → RawChain hb hp mem (v :: vs) p

theorem RawChain.transfer {hb hp hp' : Nat} {mem mem' : Nat → Nat} {vs : List Nat} {p : Nat}
    (hm : AgreeOn hb hp mem mem') (hhp : hp ≤ hp') (hc : RawChain hb hp mem vs p) :
    RawChain hb hp' mem' vs p := by
  induction hc with
  | nil => exact .nil
  | @cons v p vs hbp hphp hpv _ ih =>
    exact .cons hbp (by omega) ((hm p hbp (by omega)).trans hpv) (hm (p + 1) (by omega) (by omega) ▸ ih)

theorem RawChain.push {hb hp v p : Nat} {mem : Nat → Nat} {vs : List Nat}
    (hbh : hb ≤ hp) (hc : RawChain hb hp mem vs p) :
    RawChain hb (hp + 2) (Function.update (Function.update mem hp v) (hp + 1) p) (v :: vs) hp :=
  .cons hbh (by omega) (by rw [Function.update_of_ne (by omega), Function.update_self])
    (by rw [Function.update_self]; exact hc.transfer (fun a _ ha2 => by upd_ne) (by omega))

inductive ReprWords {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hb hp : Nat) (mem : Nat → Nat) (u : Ty S) : List u.denote → List Nat → Prop
  | nil : ReprWords w enc hb hp mem u [] []
  | cons {y : u.denote} {ys : List u.denote} {x : Nat} {xs : List Nat} :
      Repr w enc hb hp mem u y x → ReprWords w enc hb hp mem u ys xs →
      ReprWords w enc hb hp mem u (y :: ys) (x :: xs)

theorem ReprWords.length_eq {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {u : Ty S} {ys : List u.denote} {ws : List Nat}
    (h : ReprWords w enc hb hp mem u ys ws) : ys.length = ws.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]

theorem ReprWords.transfer {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp hp' : Nat} {mem mem' : Nat → Nat} {u : Ty S} {ys : List u.denote} {ws : List Nat}
    (hm : AgreeOn hb hp mem mem') (hhp : hp ≤ hp') (h : ReprWords w enc hb hp mem u ys ws) :
    ReprWords w enc hb hp' mem' u ys ws := by
  induction h with | nil => exact .nil | cons hr _ ih => exact .cons (Repr_transfer w enc hm hhp u _ _ hr) ih

theorem ReprWords.append {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {u : Ty S} {ys₁ ys₂ : List u.denote} {ws₁ ws₂ : List Nat}
    (h₁ : ReprWords w enc hb hp mem u ys₁ ws₁) (h₂ : ReprWords w enc hb hp mem u ys₂ ws₂) :
    ReprWords w enc hb hp mem u (ys₁ ++ ys₂) (ws₁ ++ ws₂) := by
  induction h₁ with | nil => exact h₂ | cons hr _ ih => exact .cons hr ih

theorem ReprWords.reverse {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {u : Ty S} {ys : List u.denote} {ws : List Nat}
    (h : ReprWords w enc hb hp mem u ys ws) : ReprWords w enc hb hp mem u ys.reverse ws.reverse := by
  induction h with | nil => exact .nil | cons hr _ ih => simp only [List.reverse_cons]; exact ih.append (.cons hr .nil)

private theorem chainAt_of_rawChain {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    {hb hp : Nat} {mem : Nat → Nat} {u : Ty S} {ys : List u.denote} {ws : List Nat}
    (hrw : ReprWords w enc hb hp mem u ys ws) :
    ∀ {q : Nat}, RawChain hb hp mem ws q → ChainAt w enc hb hp mem u ys q := by
  induction hrw with
  | nil => intro _ _; exact ChainAt.nil w enc
  | cons hry _ ih =>
    intro q hrc; cases hrc with
    | cons hbq hqhp hqx hrc' =>
      intro j hj; cases j with
      | zero => simpa [cellPtr, hqx] using ⟨hbq, hqhp, hry⟩
      | succ j => exact ih hrc' j (Nat.lt_of_succ_lt_succ hj)

end RawChainSec

section Straight

@[expose] def mapMInitPre (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const r11 dst, .bin .add r11 regFp r11, .const r6 1,
   .bin .add r12 r11 r6, .bin .add r13 r12 r6, .bin .add r4 r13 r6,
   .load r7 r11, .load r2 r7, .bin .add r7 r7 r6, .load r7 r7,
   .const r8 K, .bin .sub r5 r2 r8, .bin .sub r2 r2 r5, .copy r8 r2, .const r5 0]

@[simp] theorem mapMInitPre_length (K dst : Nat) : (mapMInitPre K dst).length = 15 := rfl

@[expose] def mapMPushTail : List (RAMInstr numRegs) :=
  [.store r11 r7, .store r12 regHp, .store r13 r2, .store regHp r8,
   .bin .add r9 regHp r6, .store r9 r5, .bin .add regHp r9 r6, .const r3 0]

@[simp] theorem mapMPushTail_length : mapMPushTail.length = 8 := rfl

@[expose] def mapMPre : List (RAMInstr numRegs) := [.load r8 r7, .store r4 r8]

@[simp] theorem mapMPre_length : mapMPre.length = 2 := rfl

@[expose] def mapMPostA (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r6 1, .const r11 dst, .bin .add r11 regFp r11, .load r7 r11, .bin .add r7 r7 r6, .load r7 r7,
   .bin .add r12 r11 r6, .load r5 r12, .bin .add r13 r12 r6, .load r2 r13, .bin .sub r2 r2 r6,
   .bin .add r4 r13 r6, .bin .add r8 r4 r6, .load r8 r8]

@[simp] theorem mapMPostA_length (dst : Nat) : (mapMPostA dst).length = 14 := rfl

@[expose] def mapMExitLoad : List (RAMInstr numRegs) := [.load r10 r12]
@[simp] theorem mapMExitLoad_length : mapMExitLoad.length = 1 := rfl
@[expose] def mapMRevBody : List (RAMInstr numRegs) :=
  [.load r7 r10, .bin .add r8 r10 r6, .load r10 r8, .store regHp r7, .bin .add r8 regHp r6,
   .store r8 r2, .copy r2 regHp, .bin .add regHp r8 r6]
@[simp] theorem mapMRevBody_length : mapMRevBody.length = 8 := rfl
@[expose] def mapMHdrFin : List (RAMInstr numRegs) := [.store r11 r2]
@[simp] theorem mapMHdrFin_length : mapMHdrFin.length = 1 := rfl

private theorem mapMInitPre_facts (K dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp; let xl := c.data.mem (fp + dst); let n := c.data.mem xl - (c.data.mem xl - K)
    (execs (mapMInitPre K dst) c).data.mem = c.data.mem ∧
    (execs (mapMInitPre K dst) c).data.regs regFp = fp ∧ (execs (mapMInitPre K dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (mapMInitPre K dst) c).data.regs r11 = fp + dst ∧ (execs (mapMInitPre K dst) c).data.regs r12 = fp + (dst + 1) ∧
    (execs (mapMInitPre K dst) c).data.regs r13 = fp + (dst + 2) ∧ (execs (mapMInitPre K dst) c).data.regs r4 = fp + (dst + 3) ∧
    (execs (mapMInitPre K dst) c).data.regs r6 = 1 ∧ (execs (mapMInitPre K dst) c).data.regs r7 = c.data.mem (xl + 1) ∧
    (execs (mapMInitPre K dst) c).data.regs r2 = n ∧ (execs (mapMInitPre K dst) c).data.regs r8 = n ∧
    (execs (mapMInitPre K dst) c).data.regs r5 = 0 := by
  simp [mapMInitPre, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r4, r5, r6, r7,
    r8, r11, r12, r13, regFp, regHp, Nat.add_assoc]

private theorem mapMInitPre_safe {w : Nat} (K dst : Nat) (c : RAMCfg numRegs)
    (hd : Fits w dst) (hK : Fits w K) (h1 : Fits w 1)
    (ha3 : Fits w (c.data.regs regFp + (dst + 3))) (hxl : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hlen : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst)))) : SafeAll w (mapMInitPre K dst) c := by
  simp only [Fits, regFp] at hd hK h1 ha3 hxl hlen; have hw0 : w ≠ 0 := by rintro rfl; simp at h1
  simp [mapMInitPre, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r4, r5, r6, r7, r8, r11, r12, r13, regFp, Fits, Nat.add_assoc, hw0]
  (repeat' apply And.intro) <;> omega

private theorem mapMPushTail_facts (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1) :
    let hp := c.data.regs regHp
    (execs mapMPushTail c).data.mem =
      Function.update (Function.update (Function.update (Function.update (Function.update
        c.data.mem (c.data.regs r11) (c.data.regs r7)) (c.data.regs r12) hp) (c.data.regs r13) (c.data.regs r2))
        hp (c.data.regs r8)) (hp + 1) (c.data.regs r5) ∧
    (execs mapMPushTail c).data.regs regFp = c.data.regs regFp ∧ (execs mapMPushTail c).data.regs regHp = hp + 2 ∧
    (execs mapMPushTail c).data.regs r2 = c.data.regs r2 ∧ (execs mapMPushTail c).data.regs r3 = 0 ∧
    (execs mapMPushTail c).data.regs r4 = c.data.regs r4 ∧ (execs mapMPushTail c).data.regs r6 = 1 ∧
    (execs mapMPushTail c).data.regs r7 = c.data.regs r7 ∧ (execs mapMPushTail c).data.regs r11 = c.data.regs r11 ∧
    (execs mapMPushTail c).data.regs r12 = c.data.regs r12 := by
  simp only [r6] at h6
  simp [mapMPushTail, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8, r9, r11,
    r12, r13, regFp, regHp, h6, Nat.add_assoc]

private theorem mapMPushTail_safe {w : Nat} (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (hhp : Fits w (c.data.regs regHp + 2)) : SafeAll w mapMPushTail c := by
  simp only [Fits, r6, regHp] at h6 hhp
  simp [mapMPushTail, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r3, r5, r6, r7, r8, r9, r11, r12, r13, regHp, Fits, h6, Nat.add_assoc]; omega

private theorem mapMPre_facts (c : RAMCfg numRegs) :
    (execs mapMPre c).data.mem = Function.update c.data.mem (c.data.regs r4) (c.data.mem (c.data.regs r7)) ∧
    (execs mapMPre c).data.regs regFp = c.data.regs regFp ∧ (execs mapMPre c).data.regs regHp = c.data.regs regHp := by
  simp [mapMPre, exec, RAMData.set, r4, r7, r8, regFp, regHp]

theorem mapMPre_safe {w : Nat} (c : RAMCfg numRegs) : SafeAll w mapMPre c := by simp [mapMPre, SafeAll, Safe]

private theorem mapMPostA_facts (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    (execs (mapMPostA dst) c).data.mem = c.data.mem ∧
    (execs (mapMPostA dst) c).data.regs regFp = fp ∧ (execs (mapMPostA dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (mapMPostA dst) c).data.regs r11 = fp + dst ∧ (execs (mapMPostA dst) c).data.regs r12 = fp + (dst + 1) ∧
    (execs (mapMPostA dst) c).data.regs r13 = fp + (dst + 2) ∧ (execs (mapMPostA dst) c).data.regs r4 = fp + (dst + 3) ∧
    (execs (mapMPostA dst) c).data.regs r6 = 1 ∧ (execs (mapMPostA dst) c).data.regs r7 = c.data.mem (c.data.mem (fp + dst) + 1) ∧
    (execs (mapMPostA dst) c).data.regs r5 = c.data.mem (fp + (dst + 1)) ∧
    (execs (mapMPostA dst) c).data.regs r2 = c.data.mem (fp + (dst + 2)) - 1 ∧
    (execs (mapMPostA dst) c).data.regs r8 = c.data.mem (fp + (dst + 4)) := by
  simp [mapMPostA, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r4, r5, r6, r7, r8,
    r11, r12, r13, regFp, regHp, Nat.add_assoc]

private theorem mapMPostA_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w 1)
    (hd : Fits w dst) (ha4 : Fits w (c.data.regs regFp + (dst + 4)))
    (hq : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hk : Fits w (c.data.mem (c.data.regs regFp + (dst + 2)))) : SafeAll w (mapMPostA dst) c := by
  simp only [Fits, regFp] at h1 hd ha4 hq hk; have hw0 : w ≠ 0 := by rintro rfl; simp at h1
  simp [mapMPostA, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r4, r5, r6, r7, r8, r11, r12, r13, regFp, Fits, Nat.add_assoc, hw0]
  (repeat' apply And.intro) <;> omega

theorem mapMExitLoad_facts (c : RAMCfg numRegs) :
    (execs mapMExitLoad c).data.mem = c.data.mem ∧
    (execs mapMExitLoad c).data.regs regFp = c.data.regs regFp ∧ (execs mapMExitLoad c).data.regs regHp = c.data.regs regHp ∧
    (execs mapMExitLoad c).data.regs r2 = c.data.regs r2 ∧ (execs mapMExitLoad c).data.regs r3 = c.data.regs r3 ∧
    (execs mapMExitLoad c).data.regs r6 = c.data.regs r6 ∧ (execs mapMExitLoad c).data.regs r10 = c.data.mem (c.data.regs r12) ∧
    (execs mapMExitLoad c).data.regs r11 = c.data.regs r11 := by
  simp [mapMExitLoad, exec, RAMData.set, Function.update, r2, r3, r6, r10, r11, r12, regFp, regHp]

theorem mapMRevBody_facts (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1) :
    let hp := c.data.regs regHp
    (execs mapMRevBody c).data.mem =
      Function.update (Function.update c.data.mem hp (c.data.mem (c.data.regs r10))) (hp + 1) (c.data.regs r2) ∧
    (execs mapMRevBody c).data.regs regFp = c.data.regs regFp ∧ (execs mapMRevBody c).data.regs regHp = hp + 2 ∧
    (execs mapMRevBody c).data.regs r2 = hp ∧ (execs mapMRevBody c).data.regs r3 = c.data.regs r3 ∧
    (execs mapMRevBody c).data.regs r6 = 1 ∧ (execs mapMRevBody c).data.regs r10 = c.data.mem (c.data.regs r10 + 1) ∧
    (execs mapMRevBody c).data.regs r11 = c.data.regs r11 := by
  simp only [r6] at h6
  simp [mapMRevBody, exec, RAMData.set, RAMBinOp.eval, r2, r3, r6, r7, r8, r10, r11, regFp, regHp, h6, Nat.add_assoc]

private theorem mapMRevBody_safe {w : Nat} (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (hr10 : Fits w (c.data.regs r10 + 1)) (hhp : Fits w (c.data.regs regHp + 2)) : SafeAll w mapMRevBody c := by
  simp only [Fits, r6, r10, regHp] at h6 hr10 hhp
  simp [mapMRevBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r6, r7, r8, r10, regHp, Fits, h6, Nat.add_assoc]; omega

private theorem mapMHdrFin_facts (c : RAMCfg numRegs) :
    (execs mapMHdrFin c).data.mem = Function.update c.data.mem (c.data.regs r11) (c.data.regs r2) ∧
    (execs mapMHdrFin c).data.regs regFp = c.data.regs regFp ∧ (execs mapMHdrFin c).data.regs regHp = c.data.regs regHp := by
  simp [mapMHdrFin, exec, r2, r11, regFp, regHp]

end Straight

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem fits_mapM {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {f : Comp O I (t :: Γ) u} {ρ : Env Γ} :
    compFitsW w enc A (Comp.mapM K l f) ρ ↔
      Fits w K ∧ exprFitsW w enc l ρ ∧ ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A f (.cons x ρ) := Iff.rfl

theorem wireEval_mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    wireEval (Comp.mapM K l f) ρ = mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K) := rfl

@[expose] def mapAlloc {α : Type} (L : List α) (tfM : α → Nat) (tL k : Nat) : Nat :=
  tL + ((L.take (L.length - k)).map (fun x => tfM x + 2)).sum

theorem mapAlloc_step {α : Type} (L : List α) (tfM : α → Nat) (tL k : Nat) (hk : k + 1 ≤ L.length) :
    mapAlloc L tfM tL (k + 1) + 2 + tfM (L[L.length - (k + 1)]'(by omega)) = mapAlloc L tfM tL k := by
  unfold mapAlloc
  rw [take_sub_succ L hk, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem mapAlloc_zero {α : Type} (L : List α) (tfM : α → Nat) (tL : Nat) :
    mapAlloc L tfM tL 0 = tL + (L.map tfM).sum + L.length * 2 := by
  unfold mapAlloc; simp only [Nat.sub_zero, List.take_length]; rw [map_sum_add_const]; omega

theorem mapAlloc_le {α : Type} (L : List α) (tfM : α → Nat) (tL k : Nat) :
    mapAlloc L tfM tL k ≤ tL + (L.map tfM).sum + L.length * 2 := by
  have h1 : ((L.take (L.length - k)).map (fun x => tfM x + 2)).sum ≤ (L.map (fun x => tfM x + 2)).sum := by
    conv_rhs => rw [← List.take_append_drop (L.length - k) L, List.map_append, List.sum_append]
    omega
  rw [map_sum_add_const tfM 2 L] at h1; unfold mapAlloc; omega

@[expose] def MapPreJ {t u : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    (L : List t.denote) (tfM : t.denote → Nat) (hb dst room tL : Nat) (c₀ : RAMCfg numRegs)
    (k : Nat) (s : List u.denote × List t.denote) (c : RAMCfg numRegs) : Prop :=
  let n := L.length; let fp := c.data.regs regFp; let hp := c.data.regs regHp; let mem := c.data.mem
  k ≤ n ∧ s.1.length = n - k ∧ s.2 = L.drop (n - k) ∧ Fits w n ∧
  s.1.reverse ∈ gsupp I A (mapML fM (L.take (n - k))) ∧
  c.data.regs r11 = fp + dst ∧ c.data.regs r12 = fp + (dst + 1) ∧
  c.data.regs r13 = fp + (dst + 2) ∧ c.data.regs r4 = fp + (dst + 3) ∧
  c.data.regs r6 = 1 ∧ c.data.regs r2 = k ∧ ChainAt w enc hb hp mem t s.2 (c.data.regs r7) ∧
  (∃ ws : List Nat, ReprWords w enc hb hp mem u s.1 ws ∧
    ∃ tl : List Nat, ws ++ [n] = c.data.regs r8 :: tl ∧ RawChain hb hp mem tl (c.data.regs r5)) ∧
  Mid dst room (mapAlloc L tfM tL k) c₀ c

theorem MapPreJ.data {t u : Ty S} {fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {tfM : t.denote → Nat} {hb dst room tL : Nat} {c₀ : RAMCfg numRegs}
    {k : Nat} {s : List u.denote × List t.denote} {c c' : RAMCfg numRegs}
    (hc : c.data = c'.data) (h : MapPreJ w enc A fM L tfM hb dst room tL c₀ k s c) :
    MapPreJ w enc A fM L tfM hb dst room tL c₀ k s c' := by unfold MapPreJ Mid at h ⊢; rw [← hc]; exact h

@[expose] def MapInv {t u : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    (L : List t.denote) (tfM : t.denote → Nat) (hb dst room tL : Nat) (c₀ : RAMCfg numRegs)
    (k : Nat) (s : List u.denote × List t.denote) (c : RAMCfg numRegs) : Prop :=
  let n := L.length; let fp := c.data.regs regFp; let hp := c.data.regs regHp; let mem := c.data.mem
  k ≤ n ∧ s.1.length = n - k ∧ s.2 = L.drop (n - k) ∧ Fits w n ∧
  s.1.reverse ∈ gsupp I A (mapML fM (L.take (n - k))) ∧
  c.data.regs r2 = k ∧ c.data.regs r3 = 0 ∧ c.data.regs r6 = 1 ∧
  c.data.regs r11 = fp + dst ∧ c.data.regs r12 = fp + (dst + 1) ∧ c.data.regs r4 = fp + (dst + 3) ∧
  c.data.regs r7 = mem (fp + dst) ∧ mem (fp + (dst + 2)) = k ∧
  ChainAt w enc hb hp mem t s.2 (mem (fp + dst)) ∧
  (∃ ws : List Nat, ReprWords w enc hb hp mem u s.1 ws ∧
    RawChain hb hp mem (ws ++ [n]) (mem (fp + (dst + 1)))) ∧
  Mid dst room (mapAlloc L tfM tL k + 2) c₀ c

theorem MapInv.data {t u : Ty S} {fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {tfM : t.denote → Nat} {hb dst room tL : Nat} {c₀ : RAMCfg numRegs}
    {k : Nat} {s : List u.denote × List t.denote} {c c' : RAMCfg numRegs}
    (hc : c.data = c'.data) (h : MapInv w enc A fM L tfM hb dst room tL c₀ k s c) :
    MapInv w enc A fM L tfM hb dst room tL c₀ k s c' := by unfold MapInv Mid at h ⊢; rw [← hc]; exact h

theorem mapM_init {Γ : List (Ty S)} {t u : Ty S}
    (fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote) (tfM : t.denote → Nat)
    {ρ : Env Γ} {offs : Slots} {lVal : List t.denote} {K hb dst room tL T : Nat}
    {c₀ c₁ : RAMCfg numRegs} (hroom : 4 ≤ room) (hT : tL ≤ T) (hK : Fits w K)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hd : FrameDiscipline w enc (.list t) hb dst room tL c₀ lVal c₁) :
    SafeAll w (mapMInitPre K dst) c₁ ∧
      MapPreJ w enc A fM (lVal.take K) tfM hb dst room tL c₀ (lVal.take K).length
        ([], lVal.take K) (execs (mapMInitPre K dst) c₁) := by
  have hm := Mid.ofDisc hd; have hP1 := pre_of_mid hP hm hT le_rfl le_rfl
  obtain ⟨hf, hh, -, -, -⟩ := pre_fits hP1
  obtain ⟨-, -, hxlp, hlen, hfitl, -⟩ := disc_repr hd; have hhp_fit := hh 0 (Nat.zero_le _)
  obtain ⟨f_mem, f_fp, f_hp, f_11, f_12, f_13, f_4, f_6, f_7, f_2, f_8, f_5⟩ := mapMInitPre_facts K dst c₁
  have hn_eq : c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + dst)) -
      (c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + dst)) - K) = (lVal.take K).length := by
    rw [hlen, List.length_take]; omega
  refine ⟨mapMInitPre_safe K dst c₁ (by simpa using (hf 0 (by omega)).1) hK (fits_one hP1) (hf 3 (by omega)).2
      (by unfold Fits at hhp_fit ⊢; omega) (by rw [hlen]; exact hfitl),
    le_rfl, by simp, by simp, by rw [List.length_take]; unfold Fits at hfitl ⊢; omega, by simp [gsupp, mapML],
    by rw [f_11, f_fp], by rw [f_12, f_fp], by rw [f_13, f_fp], by rw [f_4, f_fp], f_6, by rw [f_2, hn_eq],
    by rw [f_hp, f_mem, f_7]; exact ChainAt.of_repr_take w enc (disc_repr hd),
    ⟨[], .nil, [], by rw [f_8, hn_eq]; rfl, by rw [f_5]; exact .nil⟩, ?_⟩
  simp only [mapAlloc, Nat.sub_self, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
  obtain ⟨m1, m2, m3, m4⟩ := hm
  exact ⟨f_fp.trans m1, by rw [f_hp]; exact m2, by rw [f_hp]; exact m3, fun a ha hw => by rw [f_mem]; exact m4 a ha hw⟩

theorem mapM_push {Γ : List (Ty S)} {t u : Ty S}
    {fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {tfM : t.denote → Nat} {ρ : Env Γ} {offs : Slots}
    {hb dst room tL T k : Nat} {s : List u.denote × List t.denote} {c₀ c : RAMCfg numRegs}
    (hroom : 4 ≤ room) (hT : tL + (L.map tfM).sum + L.length * 2 + 2 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hPre : MapPreJ w enc A fM L tfM hb dst room tL c₀ k s c) :
    SafeAll w mapMPushTail c ∧ MapInv w enc A fM L tfM hb dst room tL c₀ k s (execs mapMPushTail c) := by
  obtain ⟨hk, hlen, hxs, hn_fit, hsupp, h11, h12, h13, h4, h6, h2, hch, ⟨ws, hrw, tl, hws_eq, hrc_tl⟩, hm⟩ := hPre
  have := mapAlloc_le L tfM tL k
  obtain ⟨-, hh, -, hw, hbh⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  obtain ⟨p_mem, p_fp, p_hp, p_2, p_3, p_4, p_6, p_7, p_11, p_12⟩ := mapMPushTail_facts c h6
  set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m1 := Function.update (Function.update (Function.update c.data.mem (fp + dst) (c.data.regs r7))
    (fp + (dst + 1)) hp) (fp + (dst + 2)) k
  have hp_mem' : (execs mapMPushTail c).data.mem =
      Function.update (Function.update m1 hp (c.data.regs r8)) (hp + 1) (c.data.regs r5) := by
    rw [p_mem, h11, h12, h13, h2]
  have hag_m1 : AgreeOn hb hp c.data.mem m1 := fun a _ _ => by simp only [m1]; upd_ne
  have hag_all : AgreeOn hb hp c.data.mem (execs mapMPushTail c).data.mem := fun a ha1 ha2 => by
    rw [hp_mem']; upd_ne; exact hag_m1 a ha1 ha2
  have hslot0 : (execs mapMPushTail c).data.mem (fp + dst) = c.data.regs r7 := by
    rw [hp_mem']; upd_ne; simp only [m1]; upd_ne; rw [Function.update_self]
  have hslot1 : (execs mapMPushTail c).data.mem (fp + (dst + 1)) = hp := by
    rw [hp_mem']; upd_ne; simp only [m1]; upd_ne; rw [Function.update_self]
  have hslot2 : (execs mapMPushTail c).data.mem (fp + (dst + 2)) = k := by
    rw [hp_mem']; upd_ne; simp only [m1, Function.update_self]
  refine ⟨mapMPushTail_safe c h6 (hh 2 (by omega)), hk, hlen, hxs, hn_fit, hsupp, p_2.trans h2, p_3, p_6,
    by rw [p_11, p_fp, h11], by rw [p_12, p_fp, h12], by rw [p_4, p_fp, h4], by rw [p_fp, hslot0, p_7],
    by rw [p_fp, hslot2], by rw [p_fp, p_hp, hslot0]; exact ChainAt.transfer w enc hag_all (by omega) hch,
    ⟨ws, by rw [p_hp]; exact hrw.transfer hag_all (by omega),
      by rw [p_fp, p_hp, hslot1, hws_eq, hp_mem']; exact RawChain.push hbh (hrc_tl.transfer hag_m1 le_rfl)⟩, ?_⟩
  obtain ⟨m_fp, m_hp1, m_hp2, m_out⟩ := hm
  refine ⟨p_fp.trans m_fp, by rw [p_hp]; omega, by rw [p_hp]; omega, fun a ha hwin => ?_⟩
  have : a < hp := Nat.lt_of_lt_of_le ha m_hp1
  rw [hp_mem']; upd_ne; simp only [m1]; have : fp = c₀.data.regs regFp := m_fp; upd_ne; exact m_out a ha hwin

theorem mapM_bodyPre {Γ : List (Ty S)} {t u : Ty S} {l : Expr O Γ (.list t)}
    {f : Comp O I (t :: Γ) u} {K : Nat} {ρ : Env Γ} {offs : Slots}
    {tfM : t.denote → Nat} {hb dst room tL T k : Nat} {acc : List u.denote} {x : t.denote}
    {xs : List t.denote} {c₀ c : RAMCfg numRegs} (hroom : 4 ≤ room)
    (hT : tL + (((l.eval ρ).take K).map tfM).sum + ((l.eval ρ).take K).length * 2 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hfit : compFitsW w enc A (Comp.mapM K l f) ρ)
    (hI : MapInv w enc A (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K) tfM hb dst room tL
      c₀ (k + 1) (acc, x :: xs) c) :
    let c₁ := execs mapMPre c
    x = ((l.eval ρ).take K)[((l.eval ρ).take K).length - (k + 1)]'(by have := hI.1; omega) ∧
    xs = ((l.eval ρ).take K).drop (((l.eval ρ).take K).length - k) ∧
    FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tfM x) c₁ ∧
    compFitsW w enc A f (.cons x ρ) ∧
    Mid dst room (mapAlloc ((l.eval ρ).take K) tfM tL (k + 1) + 2) c₀ c₁ ∧
    c₁.data.regs regFp = c.data.regs regFp ∧ c₁.data.mem (c₁.data.regs regFp + (dst + 2)) = k + 1 ∧
    ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (x :: xs) (c₁.data.mem (c₁.data.regs regFp + dst)) ∧
    (∃ ws : List Nat, ReprWords w enc hb (c₁.data.regs regHp) c₁.data.mem u acc ws ∧
      RawChain hb (c₁.data.regs regHp) c₁.data.mem (ws ++ [((l.eval ρ).take K).length])
        (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) := by
  set L := (l.eval ρ).take K
  obtain ⟨hk, _, hxs_eq, _, _, _, _, _, _, _, h4, h7, hcnt, hch, ⟨ws, hrw, hrc⟩, hm⟩ := hI
  rw [drop_sub_succ L hk] at hxs_eq; obtain ⟨hx_eq, hxs_tail⟩ := List.cons.inj hxs_eq
  have hx_mem : x ∈ L := hx_eq ▸ List.getElem_mem _
  obtain ⟨-, hfl, hff⟩ := fits_mapM.1 hfit
  have hvx : ValFitsW w enc t x := valFitsW_of_mem_take w enc hP.2.2.2.2.2.2 hfl hx_mem
  obtain ⟨pr_mem, pr_fp, pr_hp⟩ := mapMPre_facts c
  have := mapAlloc_step L tfM tL k hk; rw [← hx_eq] at this; have := mapAlloc_le L tfM tL k
  have hm1 := mid_upd (j := dst + 3) hm (by omega) (by omega) pr_fp pr_hp (by rw [pr_mem, h4])
  obtain ⟨-, -, -, hw1, -⟩ := pre_fits (pre_of_mid hP hm1 (by omega) le_rfl le_rfl)
  have hag : AgreeOn hb (c.data.regs regHp) c.data.mem (execs mapMPre c).data.mem := fun a _ _ => by
    rw [pr_mem, h4, Function.update_of_ne (by rw [← pr_fp]; omega)]
  have hslot3 : (execs mapMPre c).data.mem ((execs mapMPre c).data.regs regFp + (dst + 3)) =
      c.data.mem (c.data.mem (c.data.regs regFp + dst)) := by rw [pr_mem, pr_fp, h4, h7, Function.update_self]
  have hrx1 : Repr w enc hb ((execs mapMPre c).data.regs regHp) (execs mapMPre c).data.mem t x
      ((execs mapMPre c).data.mem ((execs mapMPre c).data.regs regFp + (dst + 3))) := by
    rw [pr_hp, hslot3]; exact Repr_transfer w enc hag le_rfl t x _ (ChainAt.uncons w enc hch).2.2.1
  refine ⟨hx_eq, hxs_tail, framePre_push1 hP hm1 (by omega) (by omega) (by omega) (by omega) hrx1 hvx,
    hff x hx_mem, hm1, pr_fp, by rw [pr_mem, pr_fp, h4, Function.update_of_ne (by omega), hcnt],
    by rw [pr_hp, show (execs mapMPre c).data.mem ((execs mapMPre c).data.regs regFp + dst) =
        c.data.mem (c.data.regs regFp + dst) by rw [pr_mem, pr_fp, h4, Function.update_of_ne (by omega)]]
       exact ChainAt.transfer w enc hag le_rfl hch,
    ⟨ws, by rw [pr_hp]; exact hrw.transfer hag le_rfl,
      by rw [pr_hp, show (execs mapMPre c).data.mem ((execs mapMPre c).data.regs regFp + (dst + 1)) =
          c.data.mem (c.data.regs regFp + (dst + 1)) by rw [pr_mem, pr_fp, h4, Function.update_of_ne (by omega)]]
         exact hrc.transfer hag le_rfl⟩⟩

theorem mapM_postA {Γ : List (Ty S)} {t u : Ty S}
    (fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    {L : List t.denote} {tfM : t.denote → Nat} {ρ : Env Γ} {offs : Slots}
    {hb dst room tL T k : Nat} {acc : List u.denote} {x : t.denote} {xs : List t.denote}
    {y : u.denote} {c₀ c c₁ c₂ : RAMCfg numRegs} (hroom : 4 ≤ room)
    (hT : tL + (L.map tfM).sum + L.length * 2 ≤ T) (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : MapInv w enc A fM L tfM hb dst room tL c₀ (k + 1) (acc, x :: xs) c)
    (hm1 : Mid dst room (mapAlloc L tfM tL (k + 1) + 2) c₀ c₁)
    (hcnt1 : c₁.data.mem (c₁.data.regs regFp + (dst + 2)) = k + 1)
    (hch1 : ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (x :: xs) (c₁.data.mem (c₁.data.regs regFp + dst)))
    (hws1 : ∃ ws : List Nat, ReprWords w enc hb (c₁.data.regs regHp) c₁.data.mem u acc ws ∧
      RawChain hb (c₁.data.regs regHp) c₁.data.mem (ws ++ [L.length]) (c₁.data.mem (c₁.data.regs regFp + (dst + 1))))
    (hd : FrameDiscipline w enc u hb (dst + 4) (room - 4) (tfM x) c₁ y c₂) (hy : y ∈ gsupp I A (fM x)) :
    SafeAll w (mapMPostA dst) c₂ ∧
      MapPreJ w enc A fM L tfM hb dst room tL c₀ k (y :: acc, xs) (execs (mapMPostA dst) c₂) := by
  obtain ⟨hk, hlen, hxs_eq, hn_fit, hsupp, -⟩ := hI
  rw [drop_sub_succ L hk] at hxs_eq; obtain ⟨hx_eq, hxs_tail⟩ := List.cons.inj hxs_eq
  obtain ⟨ws, hrw1, hrc1⟩ := hws1; have hmb := Mid.ofDisc hd
  have hstep_alloc : mapAlloc L tfM tL (k + 1) + 2 + tfM x = mapAlloc L tfM tL k := by rw [hx_eq]; exact mapAlloc_step L tfM tL k hk
  have hm2 : Mid dst room (mapAlloc L tfM tL k) c₀ c₂ :=
    hstep_alloc ▸ hm1.trans (hmb.widen (dst := dst) (room := room) (by omega) (by omega))
  have := mapAlloc_le L tfM tL k
  obtain ⟨-, -, -, hw1, hbh1⟩ := pre_fits (pre_of_mid hP hm1 (by omega) le_rfl le_rfl)
  have hP2 := pre_of_mid hP hm2 (by omega) le_rfl le_rfl
  obtain ⟨hf2, hh2, -, hw2, hbh2⟩ := pre_fits hP2; have hhp2_fit : Fits w (c₂.data.regs regHp) := by simpa using hh2 0 (Nat.zero_le _)
  have hch2 := chain_keep w enc (by omega) (by omega) hbh1 hmb hch1
  obtain ⟨_, hq2_hp, _, hch2_xs⟩ := ChainAt.uncons w enc hch2
  have hag12 : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem c₂.data.mem := fun a _ ha2 => hmb.2.2.2 a ha2 (Or.inr (by omega))
  have hslot1_2 : c₂.data.mem (c₂.data.regs regFp + (dst + 1)) = c₁.data.mem (c₁.data.regs regFp + (dst + 1)) := by
    rw [hmb.1]; exact hmb.2.2.2 _ (by omega) (Or.inl (by omega))
  have hslot2_2 : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = k + 1 := by
    rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt1]
  obtain ⟨po_mem, po_fp, po_hp, po_11, po_12, po_13, po_4, po_6, po_7, po_5, po_2, po_8⟩ := mapMPostA_facts dst c₂
  refine ⟨mapMPostA_safe dst c₂ (fits_one hP2) (by simpa using (hf2 0 (by omega)).1)
      (by unfold Fits at hhp2_fit ⊢; omega) (by unfold Fits at hhp2_fit ⊢; omega)
      (by rw [hslot2_2]; unfold Fits at hn_fit ⊢; omega),
    by omega, by simp [hlen]; omega, hxs_tail, hn_fit,
    by rw [List.reverse_cons, take_sub_succ L hk, ← hx_eq]; exact gsupp_mapML_snoc A fM hsupp hy,
    by rw [po_11, po_fp], by rw [po_12, po_fp], by rw [po_13, po_fp], by rw [po_4, po_fp], po_6,
    by rw [po_2, hslot2_2]; omega, by rw [po_hp, po_mem, po_7]; exact hch2_xs,
    ⟨c₂.data.mem (c₂.data.regs regFp + (dst + 4)) :: ws,
      by rw [po_hp, po_mem]; exact .cons (disc_repr hd) (hrw1.transfer hag12 hmb.2.1),
      ws ++ [L.length], by rw [po_8]; rfl, by rw [po_hp, po_mem, po_5, hslot1_2]; exact hrc1.transfer hag12 hmb.2.1⟩, ?_⟩
  obtain ⟨m_fp, m_hp1, m_hp2, m_out⟩ := hm2
  exact ⟨po_fp.trans m_fp, by rw [po_hp]; exact m_hp1, by rw [po_hp]; exact m_hp2,
    fun a ha hwin => by rw [po_mem]; exact m_out a ha hwin⟩

@[expose] def iterDw {r : Nat} (o e : Nat) (g : RAMCfg r → RAMCfg r) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto (g c) e
  | k + 1, c => iterDw o e g k (goto (g c) o)

private theorem dwFn_const {r : Nat} {α : Type} (o e : Nat) (g : RAMCfg r → RAMCfg r) :
    ∀ (ys : List α) (y : α) (c : RAMCfg r), dwFn o e (fun _ => g) y ys c = iterDw o e g ys.length c
  | [], _, _ => rfl
  | z :: zs, _, c => dwFn_const o e g zs z (goto (g c) o)

@[expose] def revItems (out : List Nat) (v : Nat) : List Nat → List (Nat × List Nat)
  | [] => []
  | z :: zs => (z, v :: out) :: revItems (v :: out) z zs

@[simp] theorem revItems_length (out : List Nat) (v : Nat) (vs : List Nat) :
    (revItems out v vs).length = vs.length := by
  induction vs generalizing out v with | nil => rfl | cons _ _ ih => simp [revItems, ih]

@[simp] theorem revItems_map_fst (out : List Nat) (v : Nat) (vs : List Nat) :
    (revItems out v vs).map Prod.fst = vs := by
  induction vs generalizing out v with | nil => rfl | cons _ _ ih => simp [revItems, ih]

@[expose] def RevTrace (target : List Nat) : (Nat × List Nat) → List (Nat × List Nat) → Prop
  | (v, out), [] => v :: out = target
  | (v, out), (z, out') :: items => out' = v :: out ∧ RevTrace target (z, out') items

theorem revTrace_revItems :
    ∀ (vs : List Nat) (v : Nat) (out : List Nat), RevTrace (vs.reverse ++ (v :: out)) (v, out) (revItems out v vs)
  | [], _, _ => by simp [revItems, RevTrace]
  | z :: zs, v, out => by
    simp only [revItems, RevTrace, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨trivial, revTrace_revItems zs z (v :: out)⟩

@[expose] def mapMExitCode (oE : Nat) : List (RAMInstr numRegs) :=
  mapMExitLoad ++ (mapMRevBody ++ [.branch (.lt r3 r10) (oE + 1)]) ++ mapMHdrFin
@[simp] theorem mapMExitCode_length (oE : Nat) : (mapMExitCode oE).length = 11 := rfl

@[expose] def execExit (oE n : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs mapMHdrFin (iterDw (oE + 1) ((oE + 1) + 9) (execs mapMRevBody) n (execs mapMExitLoad c))

@[expose] def RevInv {u : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (acc : List u.denote) (ws : List Nat) (n hb dst room s₀ : Nat) (c₀ : RAMCfg numRegs)
    (y : Nat × List Nat) (items : List (Nat × List Nat)) (c : RAMCfg numRegs) : Prop :=
  let fp := c.data.regs regFp; let hp := c.data.regs regHp; let mem := c.data.mem
  y.2.length + 1 + items.length = n + 1 ∧ RevTrace (n :: ws.reverse) y items ∧
  c.data.regs r3 = 0 ∧ c.data.regs r6 = 1 ∧ c.data.regs r11 = fp + dst ∧
  RawChain hb hp mem (y.1 :: items.map Prod.fst) (c.data.regs r10) ∧
  RawChain hb hp mem y.2 (c.data.regs r2) ∧ ReprWords w enc hb hp mem u acc ws ∧
  Mid dst room (s₀ + 2 * y.2.length) c₀ c

@[expose] def RevPost {u : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (acc : List u.denote) (ws : List Nat) (n hb dst room s₀ : Nat) (c₀ : RAMCfg numRegs)
    (y : Nat × List Nat) (items : List (Nat × List Nat)) (c : RAMCfg numRegs) : Prop :=
  let fp := c.data.regs regFp; let hp := c.data.regs regHp; let mem := c.data.mem
  y.2.length + 1 + items.length = n + 1 ∧ RevTrace (n :: ws.reverse) y items ∧
  c.data.regs r3 = 0 ∧ c.data.regs r6 = 1 ∧ c.data.regs r11 = fp + dst ∧
  RawChain hb hp mem (items.map Prod.fst) (c.data.regs r10) ∧
  RawChain hb hp mem (y.1 :: y.2) (c.data.regs r2) ∧ ReprWords w enc hb hp mem u acc ws ∧
  Mid dst room (s₀ + 2 * (y.2.length + 1)) c₀ c

theorem revBody_step {Γ : List (Ty S)} {u : Ty S} {ρ : Env Γ} {offs : Slots}
    {acc : List u.denote} {ws : List Nat} {n hb dst room s₀ T : Nat} {c₀ c : RAMCfg numRegs}
    {y : Nat × List Nat} {items : List (Nat × List Nat)}
    (hT : s₀ + 2 * (n + 1) ≤ T) (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : RevInv w enc acc ws n hb dst room s₀ c₀ y items c) :
    SafeAll w mapMRevBody c ∧ RevPost w enc acc ws n hb dst room s₀ c₀ y items (execs mapMRevBody c) := by
  obtain ⟨hlen, htr, h3, h6, h11, hrc_in, hrc_out, hrw, hm⟩ := hI
  obtain ⟨-, hh, -, -, hbh⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  have hhp0 : Fits w (c.data.regs regHp) := by simpa using hh 0 (Nat.zero_le _)
  cases hrc_in with
  | cons hbr10 hr10hp hr10v hrc_next =>
    obtain ⟨rb_mem, rb_fp, rb_hp, rb_2, rb_3, rb_6, rb_10, rb_11⟩ := mapMRevBody_facts c h6
    have hag : AgreeOn hb (c.data.regs regHp) c.data.mem (execs mapMRevBody c).data.mem := fun a _ ha2 => by rw [rb_mem]; upd_ne
    refine ⟨mapMRevBody_safe c h6 (by unfold Fits at hhp0 ⊢; omega) (hh 2 (by omega)),
      hlen, htr, rb_3.trans h3, rb_6, by rw [rb_11, rb_fp, h11],
      by rw [rb_hp, rb_10]; exact hrc_next.transfer hag (by omega),
      by rw [rb_hp, rb_2, rb_mem, hr10v]; exact RawChain.push hbh hrc_out,
      by rw [rb_hp]; exact hrw.transfer hag (by omega), ?_⟩
    obtain ⟨m_fp, m_hp1, m_hp2, m_out⟩ := hm
    refine ⟨rb_fp.trans m_fp, by rw [rb_hp]; omega, by rw [rb_hp]; omega, fun a ha hwin => ?_⟩
    have : a < c.data.regs regHp := Nat.lt_of_lt_of_le ha m_hp1
    rw [rb_mem]; upd_ne; exact m_out a ha hwin

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem mapM_exit_spec {Γ : List (Ty S)} {t u : Ty S}
    {fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {tfM : t.denote → Nat} {ρ : Env Γ} {offs : Slots}
    {hb dst room tL T oE : Nat} {acc : List u.denote} {xs : List t.denote} {c₀ : RAMCfg numRegs}
    (hroom : 4 ≤ room) (hT : tL + (L.map tfM).sum + L.length * 4 + 4 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hExit : BlockAt p oE (mapMExitCode oE)) :
    BlockSpec (spec := wireSpec I) w M p oE 11
      (fun c => MapInv w enc A fM L tfM hb dst room tL c₀ 0 (acc, xs) c)
      (fun c c' => c' = execExit oE L.length c ∧ FrameDiscipline w enc (.list u) hb dst room T c₀ acc.reverse c')
      (9 * L.length + 11) (fun c => pure (some (execExit oE L.length c))) := by
  set n := L.length; set s₀ := mapAlloc L tfM tL 0 + 2
  have hs₀ : s₀ = tL + (L.map tfM).sum + n * 2 + 2 := by simp only [s₀, n]; rw [mapAlloc_zero]
  have hb_gt0 : 0 < hb := hP.2.2.1; simp only [mapMExitCode] at hExit
  have hLoadS := straight_det (spec := wireSpec I) (w := w) (M := M) (p := p) mapMExitLoad (by blk_get hExit)
  have hRevRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (p := p) mapMRevBody (by blk_get hExit [mapMExitLoad])
  have hHdrS := straight_det (spec := wireSpec I) (w := w) (M := M) (p := p) mapMHdrFin (by blk_get hExit [mapMExitLoad, mapMRevBody])
  have hRevBr : p[(oE + 1) + 8]? = some (.branch (.lt r3 r10) (oE + 1)) := by blk_get hExit [mapMExitLoad, mapMRevBody]
  change BlockSpec _ _ _ _ 1 _ _ 1 _ at hLoadS
  change BlockSpec _ _ _ _ 8 _ _ 8 _ at hRevRaw
  change BlockSpec _ _ _ _ 1 _ _ 1 _ at hHdrS
  refine blockSpec_pointwise fun c_e _ hI0 => ?_
  obtain ⟨-, hacc_len, -, hn_fit, -, h2_0, h3_0, h6_0, h11_0, h12_0, -, -, -, -, ⟨ws, hrw0, hrc0⟩, hm0⟩ := hI0
  simp only [Nat.sub_zero] at hacc_len; have hws_len : ws.length = n := hrw0.length_eq.symm.trans hacc_len
  rcases hfull : ws ++ [n] with _ | ⟨v₀, vs₀⟩
  · simp at hfull
  have hvs₀_len : vs₀.length = n := by have := congrArg List.length hfull; simp [hws_len] at this; exact this.symm
  set y₀ : Nat × List Nat := (v₀, []); set ys₀ : List (Nat × List Nat) := revItems [] v₀ vs₀
  have hys₀_len : ys₀.length = n := by simp [ys₀, revItems_length, hvs₀_len]
  have htr₀ : RevTrace (n :: ws.reverse) y₀ ys₀ := by
    have hrev : (ws ++ [n]).reverse = n :: ws.reverse := by simp
    rw [hfull, List.reverse_cons] at hrev; simpa [y₀, ys₀, hrev] using revTrace_revItems vs₀ v₀ []
  let RevFin : RAMCfg numRegs → Prop := fun c =>
    c.data.regs r11 = c.data.regs regFp + dst ∧
    RawChain hb (c.data.regs regHp) c.data.mem (n :: ws.reverse) (c.data.regs r2) ∧
    ReprWords w enc hb (c.data.regs regHp) c.data.mem u acc ws ∧ Mid dst room (s₀ + 2 * (n + 1)) c₀ c
  have hDw := dw_det (spec := wireSpec I) (w := w) (M := M) (p := p) (o := oE + 1) (lb := 8)
    (.lt r3 r10) (fun _ => execs mapMRevBody) (fun _ => 8)
    (RevInv w enc acc ws n hb dst room s₀ c₀) (RevPost w enc acc ws n hb dst room s₀ c₀) RevFin hRevBr (by decide)
    (fun y items => hRevRaw.mono (fun c h => ⟨h.1, (revBody_step (by omega) hP h.2).1⟩)
      (fun _ _ h hq => ⟨hq.1, hq.2.1, hq.2.1 ▸ (revBody_step (by omega) hP h.2).2⟩) le_rfl)
    (fun y c ⟨hlen', htr', h3', _, h11', hrc_in', hrc_out', hrw', hm'⟩ => by
      simp only [List.map_nil] at hrc_in'
      have h0 : c.data.regs r10 = 0 := by
        generalize c.data.regs r10 = q at hrc_in' ⊢; cases hrc_in'; rfl
      simp only [RevTrace] at htr'; simp only [List.length_nil] at hlen'
      refine ⟨by simp [condHolds, h3', h0], ?_⟩
      dsimp only [RevFin]; unfold Mid; simp only [goto_data]
      exact ⟨h11', htr' ▸ hrc_out', hrw', (show s₀ + 2 * (y.2.length + 1) = s₀ + 2 * (n + 1) by omega) ▸ hm'⟩)
    (fun y z zs c ⟨hlen', htr', h3', h6', h11', hrc_in', hrc_out', hrw', hm'⟩ => by
      simp only [List.map_cons] at hrc_in'; cases hrc_in' with
      | cons hbr10 _ _ _ =>
        obtain ⟨hout_eq, htr_z⟩ := htr'
        refine ⟨by simp [condHolds, h3', show 0 < c.data.regs r10 by omega], ?_⟩
        unfold RevInv Mid; simp only [goto_data]
        exact ⟨by rw [hout_eq, List.length_cons]; simp only [List.length_cons] at hlen'; omega,
          htr_z, h3', h6', h11', .cons hbr10 ‹_› ‹_› ‹_›, hout_eq ▸ hrc_out', hrw',
          (show s₀ + 2 * (y.2.length + 1) = s₀ + 2 * z.2.length by rw [hout_eq, List.length_cons]) ▸ hm'⟩)
    ys₀ y₀
  have hfn : ∀ c, dwFn (oE + 1) ((oE + 1) + 9) (fun _ => execs mapMRevBody) y₀ ys₀ c =
      iterDw (oE + 1) ((oE + 1) + 9) (execs mapMRevBody) n c := fun c => by rw [dwFn_const, hys₀_len]
  have htime : dwTime (fun _ => 8) y₀ ys₀ = 9 * n + 9 := by
    rw [dwTime_eq, List.map_const', List.sum_replicate, smul_eq_mul]; simp only [List.length_cons, hys₀_len]; omega
  have hDw' : BlockSpec (spec := wireSpec I) w M p (oE + 1) 9 (RevInv w enc acc ws n hb dst room s₀ c₀ y₀ ys₀)
      (fun c c' => c' = iterDw (oE + 1) ((oE + 1) + 9) (execs mapMRevBody) n c ∧ RevFin c')
      (9 * n + 9) (fun c => pure (some (iterDw (oE + 1) ((oE + 1) + 9) (execs mapMRevBody) n c))) :=
    (hDw.congr_f (fun c _ => by rw [hfn])).mono (fun _ h => h)
      (by rintro c c' _ ⟨hpc', rfl, hF⟩; exact ⟨hpc', by rw [← hfn], hF⟩) (by omega)
  have hLoad' := hLoadS.mono (Pre' := fun c => c.pc = oE ∧ c = c_e)
    (fun c h => ⟨h.1, by simp [mapMExitLoad, SafeAll, Safe]⟩) (fun _ _ _ h => h) le_rfl
  have h12 := seq_det hLoad' hDw' fun c _ hce _ => by
    subst hce; obtain ⟨el_mem, el_fp, el_hp, el_2, el_3, el_6, el_10, el_11⟩ := mapMExitLoad_facts c
    refine ⟨by simp [y₀, hys₀_len]; omega, htr₀, el_3.trans h3_0, el_6.trans h6_0, by rw [el_11, el_fp, h11_0],
      by simp only [y₀, ys₀, revItems_map_fst]; rw [el_hp, el_mem, el_10, h12_0, ← hfull]; exact hrc0,
      by simp only [y₀]; rw [el_2, h2_0]; exact .nil, by rw [el_hp, el_mem]; exact hrw0, ?_⟩
    simp only [y₀, List.length_nil, Nat.mul_zero, Nat.add_zero]; obtain ⟨m_fp, m_hp1, m_hp2, m_out⟩ := hm0
    exact ⟨el_fp.trans m_fp, by rw [el_hp]; exact m_hp1, by rw [el_hp]; exact m_hp2,
      fun a ha hwin => by rw [el_mem]; exact m_out a ha hwin⟩
  have h123 := seq_det h12 (hHdrS.mono (Pre' := fun c => c.pc = oE + 1 + 9 ∧ RevFin c)
    (fun c h => ⟨h.1, by simp [mapMHdrFin, SafeAll, Safe]⟩) (fun _ _ _ h => h) le_rfl) (fun _ _ _ hq => hq.2)
  rw [show 1 + 9 + 1 = 11 by omega, show 1 + (9 * n + 9) + 1 = 9 * n + 11 by omega] at h123
  refine h123.mono (fun _ h => h) ?_ le_rfl
  rintro c _ ⟨_, rfl⟩ ⟨hpc', rfl, ⟨-, hf_11, hf_rc, hf_rw, hf_mid⟩, -⟩; refine ⟨hpc', rfl, ?_⟩
  set c_pre := iterDw (oE + 1) ((oE + 1) + 9) (execs mapMRevBody) n (execs mapMExitLoad c)
  obtain ⟨hd_mem, hd_fp, hd_hp⟩ := mapMHdrFin_facts c_pre
  have hm_fin := mid_upd (j := dst) hf_mid le_rfl (by omega) hd_fp hd_hp (by rw [hd_mem, hf_11])
  obtain ⟨-, -, -, hw_pre, -⟩ := pre_fits (pre_of_mid hP hf_mid (by omega) le_rfl le_rfl)
  have hag_fin : AgreeOn hb (c_pre.data.regs regHp) c_pre.data.mem (execs mapMHdrFin c_pre).data.mem :=
    fun a _ _ => by rw [hd_mem, hf_11, Function.update_of_ne (by omega)]
  cases hf_rc.transfer hag_fin (hp' := (execs mapMHdrFin c_pre).data.regs regHp) (by rw [hd_hp]) with
  | cons hbh_H hH_hp hH_len hrc_cells =>
    have hacc_rev_len : acc.reverse.length = n := by simp [hacc_len]; rfl
    have hslot_dst : (execs mapMHdrFin c_pre).data.mem (c₀.data.regs regFp + dst) = c_pre.data.regs r2 := by
      rw [← hf_mid.1, hd_mem, hf_11, Function.update_self]
    refine hm_fin.discipline (by omega) ?_
    rw [hslot_dst]
    exact repr_of_chain w enc (by omega) hbh_H hH_hp (by rw [hH_len, hacc_rev_len])
      (by rw [hacc_rev_len]; exact hn_fit)
      (chainAt_of_rawChain w enc (hf_rw.transfer hag_fin (hp' := (execs mapMHdrFin c_pre).data.regs regHp) (by rw [hd_hp])).reverse hrc_cells)

@[expose] def mapRound {t u : Ty S} (dst : Nat)
    (Fb : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))) :
    List u.denote × List t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option ((List u.denote × List t.denote) × RAMCfg numRegs)) :=
  mapStep Fb (execs mapMPre) (execs (mapMPostA dst))

@[expose] def mapMModel {t u : Ty S} (K dst o ll lf : Nat) (L : List t.denote)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (Fb : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)))
    (c : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (List u.denote × RAMCfg numRegs)) :=
  let oJ := o + (ll + 15); let lb := (2 + lf) + 14; let oE := oJ + (8 + lb + 2)
  obind (midLoopN (spec := wireSpec I) oJ 8 lb (execs mapMPushTail) (mapRound dst Fb) L.length
      ([], L) (execs (mapMInitPre K dst) (gL c)))
    (fun sc => pure (some (sc.1.1.reverse, execExit oE L.length sc.2)))

theorem mapMRound_JSpec {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat) (tl : Env Γ → Nat)
    (tf : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hpre : BlockAt p (o + (ll + 15) + 9) mapMPre)
    (hpost : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst))
    (ρ : Env Γ) (hb : Nat) (c₀ : RAMCfg numRegs)
    (hP : FramePre w enc ρ offs hb dst room
      (tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) c₀)
    (hfit : compFitsW w enc A (Comp.mapM K l f) ρ)
    {Fb : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hF : ∀ x, CompOKGAt w M enc A p (o + (ll + 15) + 11) lf f ((dst + 3) :: offs) (dst + 4)
      (room - 4) tf (.cons x ρ) hb (Fb x))
    (k : Nat) (s : List u.denote × List t.denote) :
    JSpec (spec := wireSpec I) w M p ((o + (ll + 15)) + 8 + 1) ((2 + lf) + 14)
      (fun c => MapInv w enc A (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
        (fun x => tf (.cons x ρ)) hb dst room (tl ρ) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ s' c' => MapPreJ w enc A (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
        (fun x => tf (.cons x ρ)) hb dst room (tl ρ) c₀ k s' c')
      (roundTime ((l.eval ρ).take K) (fun x => tf (.cons x ρ)) 16 k) (mapRound dst Fb s) := by
  set L := (l.eval ρ).take K; set n := L.length
  set fM := fun x : t.denote => wireEval f (.cons x ρ); set tfM := fun x : t.denote => tf (.cons x ρ)
  set Ttot := tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35; set oJ := o + (ll + 15)
  have hT_bound : tl ρ + (((l.eval ρ).take K).map tfM).sum + ((l.eval ρ).take K).length * 4 + 4 ≤ Ttot := by
    simp only [Ttot, n, L, loopX]; omega
  have hT_boundL : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot := hT_bound
  have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPre (blockAt_cast (oJ + 8 + 1) hpre (by simp only [oJ]))
  rw [mapMPre_length] at hPreRaw
  have hPostRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (mapMPostA dst)
    (blockAt_cast (oJ + 8 + 1 + (2 + lf)) hpost (by simp only [oJ]; omega))
  rw [mapMPostA_length] at hPostRaw
  rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
  · exact JSpec.vacuous fun _ h => by
      obtain ⟨hk, -, hxs_nil, -⟩ := h.1; have := drop_sub_succ L hk; rw [this] at hxs_nil; exact nomatch hxs_nil
  · have hPreS : BlockSpec (spec := wireSpec I) w M p (oJ + 8 + 1) 2
        (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c ∧ condHolds c (.eq r2 r3) = false)
        (fun c c' => c' = execs mapMPre c ∧ MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c)
        2 (fun c => pure (some (execs mapMPre c))) :=
      hPreRaw.mono (fun c h => ⟨h.1, mapMPre_safe c⟩) (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2.1⟩) le_rfl
    have hPF := JSpec_pre hPreS ((show o + (ll + 15) + 11 = (oJ + 8 + 1) + 2 by simp only [oJ]) ▸ (hF x).2)
      fun _ _ _ hI => let ⟨_, _, hFP_b, hcf_b, _⟩ := mapM_bodyPre hroom (by omega) hP hfit hI; ⟨hFP_b, hcf_b⟩
    let PostPre : u.denote → RAMCfg numRegs → Prop := fun y c₂ =>
      SafeAll w (mapMPostA dst) c₂ ∧ MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k (y :: acc, xs) (execs (mapMPostA dst) c₂)
    have hAllB := JSpec.bind hPF (fun y => JSpec.ofDet (y :: acc, xs) (execs (mapMPostA dst))
        (hPostRaw.mono (Pre' := fun c₂ => c₂.pc = (oJ + 8 + 1) + (2 + lf) ∧ PostPre y c₂)
          (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2⟩) le_rfl))
      fun _ _ _ _ _ _ ⟨hI, hd, hy⟩ =>
        let ⟨_, _, _, _, hm1, _, hslot2, hch1, hws1⟩ := mapM_bodyPre hroom (by omega) hP hfit hI
        mapM_postA fM hroom (by omega) hP hI hm1 hslot2 hch1 hws1 hd hy
    refine hAllB.mono' (fun _ h => h) ?_ fun _ h => ?_
    · rintro _ _ _ _ ⟨_, _, -, -, -, rfl, rfl, -, hPreJ'⟩; exact hPreJ'
    · obtain ⟨hk, -, hxs_eq, -⟩ := h.1; have hd_eq := drop_sub_succ L hk
      have hx_eq : x = L[L.length - (k + 1)] := by rw [hd_eq] at hxs_eq; exact (List.cons.inj hxs_eq).1
      simp only [roundTime, hd_eq, ← hx_eq, tfM]; omega

theorem CompOKG_mapM_of {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat) (tl : Env Γ → Nat)
    (tf : Env (t :: Γ) → Nat) (hroom : 4 ≤ room) (ρ : Env Γ) (hb : Nat)
    {gL : RAMCfg numRegs → RAMCfg numRegs}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb dst room (tl ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb dst room (tl ρ) c (l.eval ρ) c')
      (tl ρ) (fun c => pure (some (gL c))))
    (hinit : BlockAt p (o + ll) (mapMInitPre K dst))
    (hpush : BlockAt p (o + (ll + 15)) mapMPushTail)
    (hbr : p[o + (ll + 15) + 8]? = some (.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))))
    (hpre : BlockAt p (o + (ll + 15) + 9) mapMPre)
    {Fb : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hF : ∀ x, CompOKGAt w M enc A p (o + (ll + 15) + 11) lf f ((dst + 3) :: offs) (dst + 4)
      (room - 4) tf (.cons x ρ) hb (Fb x))
    (hpost : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst))
    (hjmp : p[o + (ll + 15) + 9 + (2 + lf + 14)]? = some (.jump (o + (ll + 15))))
    (hexit : BlockAt p (o + (ll + 15) + (lf + 26)) (mapMExitCode (o + (ll + 15) + (lf + 26)))) :
    CompOKGAt w M enc A p o (ll + lf + 52) (Comp.mapM K l f) offs dst room
      (fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) ρ hb
      (mapMModel K dst o ll lf ((l.eval ρ).take K) gL Fb) ∧
    ∀ c₀, c₀.pc = o →
      FramePre w enc ρ offs hb dst room
        (tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) c₀ →
      compFitsW w enc A (Comp.mapM K l f) ρ →
      MapPreJ w enc A (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
        (fun x => tf (.cons x ρ)) hb dst room (tl ρ) c₀ ((l.eval ρ).take K).length
        ([], (l.eval ρ).take K) (execs (mapMInitPre K dst) (gL c₀)) := by
  unfold CompOKGAt mapMModel mapRound; beta_reduce
  set L := (l.eval ρ).take K; set n := L.length
  set fM := fun x : t.denote => wireEval f (.cons x ρ); set tfM := fun x : t.denote => tf (.cons x ρ)
  set Ttot := tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35
  have hT_bound : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot := by simp only [Ttot, n, L, loopX]; omega
  set oJ := o + (ll + 15); set lb := (2 + lf) + 14; set oE := oJ + (8 + lb + 2)
  have hoE_eq : o + (ll + 15) + (lf + 26) = oE := by simp only [oE, oJ, lb]; omega
  refine ⟨⟨fun c => ?_, JSpec_ofPointwise_guarded fun c₀ ⟨hP, hfit⟩ => ?_⟩, fun c₀ hpc hP hfit => ?_⟩
  · rw [guardRun_obind]; simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    change Option.map (fun sc : (List u.denote × List t.denote) × RAMCfg numRegs => sc.1.1.reverse) <$> _ = _
    rw [guard_midLoopN A oJ 8 lb (execs mapMPushTail) (execs mapMPre) (execs (mapMPostA dst)) fM Fb (fun x c => (hF x).1 c) L []]
    simp [wireEvalA, wireEval_mapM, L, fM]
  · obtain ⟨hK_fit, hfl, _⟩ := fits_mapM.1 hfit
    have hInS := straight_det (spec := wireSpec I) (w := w) (M := M) (mapMInitPre K dst) hinit
    rw [mapMInitPre_length] at hInS
    have hLI := seq_det (hgL.mono (Pre' := fun c => c.pc = o ∧ (c = c₀ ∧
        FramePre w enc ρ offs hb dst room Ttot c ∧ compFitsW w enc A (Comp.mapM K l f) ρ))
        (fun _ h => ⟨h.1, FramePre.mono_head h.2.2.1 (by omega), hfl⟩) (fun _ _ _ h => h) le_rfl) hInS
      fun _ _ ⟨rfl, hP', _⟩ hq => (mapM_init (A := A) (u := u) fM tfM hroom (by omega) hK_fit hP' hq.2).1
    have hPushRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPushTail hpush
    rw [mapMPushTail_length] at hPushRaw
    have hLoop := JSpec_midLoopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := oJ) (lP := 8) (lb := lb)
      (K := n) (cnd := .eq r2 r3) (PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀)
      (Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀) (s0 := fun _ => ([], L))
      (gP := execs mapMPushTail) (tB := roundTime L tfM 16) (FB := mapStep Fb (execs mapMPre) (execs (mapMPostA dst)))
      (fun k s => hPushRaw.mono (Pre' := fun c => c.pc = oJ ∧ MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s c)
        (fun _ h => ⟨h.1, (mapM_push hroom (by omega) hP h.2).1⟩)
        (fun _ _ h hq => ⟨hq.1, hq.2.1, hq.2.1 ▸ (mapM_push hroom (by omega) hP h.2).2⟩) le_rfl)
      (by simpa only [oJ, oE, hoE_eq] using hbr)
      ((show o + (ll + 15) + 9 + (2 + lf + 14) = oJ + 8 + 1 + lb by simp only [oJ, lb]) ▸ hjmp)
      (fun _ _ _ _ hc h => MapPreJ.data hc h) (fun _ _ _ _ hc h => MapInv.data hc h)
      (fun _ _ ⟨_, _, _, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
      (fun _ _ _ ⟨_, _, _, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
      (mapMRound_JSpec K l f offs dst room o ll lf tl tf hroom hpre hpost ρ hb c₀ hP hfit hF)
    rw [show (fun k => roundTime L tfM 16 k + 8) = roundTime L tfM 24 by funext k; unfold roundTime; split <;> omega,
      loopT_loopX K (l.eval ρ) tfM 24] at hLoop
    have hexit' : BlockAt p oE (mapMExitCode oE) := by rw [← hoE_eq]; exact hexit
    have hAll := JSpec_pre hLI
      (JSpec.bind hLoop (fun s => JSpec.ofDet s.1.reverse (execExit oE n)
          (mapM_exit_spec hroom (by omega) hP hexit'))
        fun _ _ _ _ _ _ hx => by obtain ⟨c₁, hI0, rfl⟩ := hx; exact MapInv.data (goto_data c₁ oE).symm hI0)
      fun _ _ h hq => by obtain ⟨rfl, hP', -⟩ := h; exact (mapM_init (A := A) (u := u) fM tfM hroom (by omega) hK_fit hP' hq.1.2).2
    rw [show ll + 15 + (8 + lb + 2 + 11) = ll + lf + 52 by simp only [lb]; omega] at hAll
    refine hAll.mono (fun _ h => h) ?_ (by simp only [Ttot, n, L]; omega)
    rintro _ _ _ ⟨rfl, -, -⟩ ⟨-, _, _, -, ⟨_, hI0, rfl⟩, -, rfl, rfl, hd⟩
    have hsupp := hI0.2.2.2.2.1; simp only [Nat.sub_zero, List.take_length] at hsupp
    exact ⟨hd, hsupp⟩
  · obtain ⟨hK_fit, hfl, _⟩ := fits_mapM.1 hfit
    obtain ⟨⟨-, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc, FramePre.mono_head hP (by omega), hfl⟩ (gL c₀) (by simp)
    exact (mapM_init (A := A) (u := u) fM tfM hroom (by omega) hK_fit hP hdL).2

theorem CompOKG_mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat) (tl : Env Γ → Nat)
    (tf : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hL : ExprOK w M enc p o ll l offs dst room tl)
    (hinit : BlockAt p (o + ll) (mapMInitPre K dst))
    (hpush : BlockAt p (o + (ll + 15)) mapMPushTail)
    (hbr : p[o + (ll + 15) + 8]? = some (.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))))
    (hpre : BlockAt p (o + (ll + 15) + 9) mapMPre)
    (hF : CompOKG w M enc A p (o + (ll + 15) + 11) lf f ((dst + 3) :: offs) (dst + 4) (room - 4) tf)
    (hpost : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst))
    (hjmp : p[o + (ll + 15) + 9 + (2 + lf + 14)]? = some (.jump (o + (ll + 15))))
    (hexit : BlockAt p (o + (ll + 15) + (lf + 26)) (mapMExitCode (o + (ll + 15) + (lf + 26)))) :
    CompOKG w M enc A p o (ll + lf + 52) (Comp.mapM K l f) offs dst room
      (fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) := fun ρ hb => by
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I); choose Fb hF' using fun x : t.denote => hF (.cons x ρ) hb
  exact ⟨_, (CompOKG_mapM_of K l f offs dst room o ll lf tl tf hroom ρ hb hgL hinit hpush hbr hpre hF' hpost hjmp hexit).1⟩

end Template

section Gen

@[expose] def mapMLen (_K ll lf : Nat) : Nat := ll + lf + 52
@[expose] def mapMReq (_K rl rf : Nat) : Nat := max rl (rf + 4)

@[expose] def codeMapM (K : Nat) (gl : Gen) (ll : Nat) (gf : Gen) (lf : Nat) : Gen := fun offs dst o =>
  gl offs dst o ++ mapMInitPre K dst ++ mapMPushTail ++
  [.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))] ++ mapMPre ++
  gf ((dst + 3) :: offs) (dst + 4) (o + (ll + 15) + 11) ++ mapMPostA dst ++
  [.jump (o + (ll + 15))] ++ mapMExitCode (o + (ll + 15) + (lf + 26))

section GenOKCSec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

theorem genC_mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : Nat} {Xl : Env Γ → Nat}
    {Xf : Env (t :: Γ) → Nat} (hL : GenOK w M enc B gl ll rl Xl l)
    (hF : GenOKC w M enc A B gf lf rf Xf f) (hB35 : 35 ≤ B) :
    GenOKC w M enc A B (codeMapM K gl ll gf lf) (mapMLen K ll lf) (mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeMapM, mapMLen, mapMExitCode, mapMExitLoad, mapMRevBody, mapMHdrFin, hlL, hlF]; omega,
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35,
    fun ρ => ?_, ?_⟩
  · have := hbL ρ
    have := map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ)) (B * f.cost) (fun x => hbF (.cons x ρ)) ((l.eval ρ).take K)
    have : ((l.eval ρ).take K).length * (B * f.cost + 35) ≤ K * (B * f.cost + B) :=
      Nat.mul_le_mul (by rw [List.length_take]; omega) (by omega)
    have : ((l.eval ρ).take K).length * (B * f.cost + 35) =
        ((l.eval ρ).take K).length * (B * f.cost) + 35 * ((l.eval ρ).take K).length := by ring
    have : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
    change tl ρ + 35 * ((l.eval ρ).take K).length + (((l.eval ρ).take K).map (fun x => tf (.cons x ρ))).sum + 35 ≤
      B * (Comp.mapM K l f).cost + (Xl ρ + (((l.eval ρ).take K).map (fun x => Xf (.cons x ρ))).sum); omega
  intro p offs dst room o hr hblk; simp only [mapMReq, codeMapM] at hr hblk
  have hll := hlL offs dst o; have hlf := hlF ((dst + 3) :: offs) (dst + 4) (o + (ll + 15) + 11)
  exact CompOKG_mapM K l f offs dst room o ll lf tl tf (by omega)
    (okL p offs dst room o (by omega) (by blk_get hblk))
    (by blk_get hblk [hll]) (by blk_get hblk [hll, mapMInitPre_length])
    (by blk_get hblk [hll, mapMInitPre_length, mapMPushTail_length])
    (by blk_get hblk [hll, mapMInitPre_length, mapMPushTail_length])
    (okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + (ll + 15) + 11) (by omega)
      (by blk_get hblk [hll, mapMInitPre_length, mapMPushTail_length, mapMPre_length]))
    (by blk_get hblk [hll, hlf, mapMInitPre_length, mapMPushTail_length, mapMPre_length])
    (by blk_get hblk [hll, hlf, mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length])
    (by blk_get hblk [hll, hlf, mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length])

end GenOKCSec

theorem genW_mapM {N : Nat} (hN : 15 ≤ N) (K : Nat) (ga : Gen) (la ra La : Nat)
    (gb : Gen) (lb rb Lb : Nat) (hA : GenW N ga la ra La) (hB : GenW N gb lb rb Lb) :
    GenW N (codeMapM K ga la gb lb) (mapMLen K la lb) (mapMReq K ra rb) (2 * bits K + 2 + La + Lb) := by
  intro offs dst o ho hd hl; simp only [mapMReq, mapMLen] at hd hl
  obtain ⟨h1, h2⟩ := hA offs dst o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB ((dst + 3) :: offs) (dst + 4) (o + (la + 15) + 11) (offs_cons (by omega) ho) (by omega) (by omega)
  have eInit : wideSum N (mapMInitPre K dst) ≤ 2 * bits K + 2 := by
    change wideSum N ([.const r11 dst, .bin .add r11 regFp r11, .const r6 1,
        .bin .add r12 r11 r6, .bin .add r13 r12 r6, .bin .add r4 r13 r6,
        .load r7 r11, .load r2 r7, .bin .add r7 r7 r6, .load r7 r7] ++
        [RAMInstr.const r8 K, .bin .sub r5 r2 r8] ++ [.bin .sub r2 r2 r5, .copy r8 r2, .const r5 0]) ≤ _
    refine wideSum_lit hN r8 K ?_ trivial ?_ <;> (simp only [SmallP, SmallF, true_and, and_true]; omega)
  have hsp : ∀ is, SmallP N is → wideSum N is = 0 := fun _ => wideSum_of_smallP hN
  simp only [codeMapM, mapMLen, mapMExitCode, List.length_append, wideSum_append, mapMInitPre_length,
    mapMPushTail_length, mapMPre_length, mapMPostA_length, List.length_cons, List.length_nil,
    show mapMExitLoad.length = 1 from rfl, show mapMRevBody.length = 8 from rfl, show mapMHdrFin.length = 1 from rfl,
    hsp mapMPushTail (by simp [mapMPushTail, SmallP, SmallF]),
    wideSum_branch hN (.eq r2 r3) (t := o + (la + 15) + (lb + 26)) (by omega),
    hsp mapMPre (by simp [mapMPre, SmallP, SmallF]),
    hsp (mapMPostA dst) (by simp only [mapMPostA, SmallP, SmallF, and_true]; omega),
    wideSum_jump hN (t := o + (la + 15)) (by omega),
    hsp mapMExitLoad (by simp [mapMExitLoad, SmallP, SmallF]),
    hsp mapMRevBody (by simp [mapMRevBody, SmallP, SmallF]),
    wideSum_branch hN (.lt r3 r10) (t := o + (la + 15) + (lb + 26) + 1) (by omega),
    hsp mapMHdrFin (by simp [mapMHdrFin, SmallP, SmallF])]
  exact ⟨by omega, by omega⟩

theorem extLC_mapM {C : Nat} (hC52 : 52 ≤ C) (K la lb : Nat) : mapMLen K la lb ≤ la + lb + C := by
  simp only [mapMLen]; omega

theorem extRC_mapM {C : Nat} (hC4 : 4 ≤ C) (K ra rb : Nat) : mapMReq K ra rb ≤ ra + rb + C := by
  simp only [mapMReq]; omega

end Gen

end Computational.Proofs.WordRAM.Compile.CompMapM
