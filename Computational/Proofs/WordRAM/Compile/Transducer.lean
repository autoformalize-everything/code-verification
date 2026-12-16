/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PhaseSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec

/-! # Transducer phases from `CompOK` bodies (`PhaseOK`, `phaseOK_coup`, `transducer_eval_eq_phasesN`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Transducer

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  evalRAMPhase OracleRAMTransducer TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open RamLib.Run (obind obind_pure_some)
open RamLib.Spec (CodeSpec BlockSpec)
open Interface (numRegs Slots FrameDiscipline wireSpec wireEval wireBridge AnsPred)
open Spec (FramePre compFitsW CompOK)
open Guard (AnswersIn simulateQ_of_compOK_eq)
open Simulation (Coup liftImpl wireHandlerImpl transducer_eval_eq_liftN)
open PhaseSim (haltOut haltSnap ramLoad_pc phase_coup)
open OracleComp OracleSpec

section Generic

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
  {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem obind_map_det {α β γ : Type} (x : OracleComp spec (Option α)) (k : α → β) (g : β → γ) :
    obind (Option.map k <$> x) (fun c => pure (some (g c))) = Option.map (g ∘ k) <$> x := by
  unfold obind; rw [map_eq_bind_pure_comp, bind_assoc, map_eq_bind_pure_comp]
  exact bind_congr fun o => by rcases o with _ | _ <;> simp

theorem blockSpec_supp {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len t : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec w M p o len Pre Post t f) :
    BlockSpec w M p o len Pre (fun c c' => Post c c' ∧ some c' ∈ support (f c)) t f where
  run := h.run
  post c hc c' hc' := let ⟨⟨h1, h2⟩, h3⟩ := h.post c hc c' hc'; ⟨⟨h1, h2, hc'⟩, h3⟩

theorem phase3_coup (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : Nat} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := spec) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V β : Type} (Fz : OracleComp (unifSpec + spec) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := spec) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := spec) w M p (lP + lB) lS PreS PostS tS (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel) (Y : OracleComp (unifSpec + spec) V) (m : V → β)
    (hEq : Option.map Prod.fst <$> simulateQ impl Fz = some <$> simulateQ impl Y)
    (hfit : ∀ z, some z ∈ support Fz →
      MainSecurity.Fits w ((gS z.2).data.regs ptr + MainSecurity.wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → MainSecurity.wordsFor w ((gS z.2).data.regs len) ≤ hw)
    {R : List Bool × RAMSnapshot r → β → Prop}
    (hR : ∀ z, some z ∈ support Fz →
      R (haltOut w ptr len (gS z.2), haltSnap w ptr len (gS z.2)) (m z.1)) :
    Coup R (simulateQ (liftImpl impl) (evalRAMPhase (spec := spec) w M p fuel snap bs))
      (simulateQ (liftImpl impl) (m <$> Y)) := by
  have hB0 : BlockSpec (spec := spec) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0 (by rintro _ _ - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := spec) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro _ _ - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp; rcases o with _ | z; cases he; cases he
    exact hPreS z ho (by simpa using hc'))
  refine phase_coup impl w M p fuel snap bs hload
    (hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) ?_)
    rfl ptr len hhalt hF Fz (gS ∘ Prod.snd) Y m rfl hEq hfit hwords hR
  rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS

end Generic

section CompOKPhase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def PhaseOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (lP lB lS tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs)
    (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop) (ptr len : Fin numRegs),
    ramLoad w snap bs = some c0 ∧
    BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ offs hb dst room (time ρ) (gP c0) ∧ compFitsW w enc Ans cm ρ ∧
    CompOK w M enc Ans p lP lB cm offs dst room time ∧
    BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS (fun _ _ => True) tS
      (fun c => pure (some (gS c))) ∧
    p[lP + lB + lS]? = some (.halt ptr len) ∧ tP + time ρ + tS + 1 + hw ≤ fuel ∧
    ∀ v c', c'.pc = lP + lB → FrameDiscipline w enc t hb dst room (time ρ) (gP c0) v c' →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs ptr + MainSecurity.wordsFor w ((gS c').data.regs len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs len) ≤ hw ∧
      Rel (haltOut w ptr len (gS c'), haltSnap w ptr len (gS c')) (m v)

theorem phaseOK_coup (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl Ans) :
    Coup Rel (simulateQ (liftImpl impl) (evalRAMPhase (spec := wireSpec I) w M p fuel snap bs))
      (simulateQ (liftImpl impl) (m <$> wireEval cm ρ)) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ, hB⟩ := hok ρ hb
  have hP1 : (gP c0).pc = lP := by
    simpa using (hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp)).1.1
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hB.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 := fun z hz =>
    ⟨(hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2 (by rw [support_map]; exact ⟨some z, hz, rfl⟩)).1.1,
      hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz⟩
  refine phase3_coup impl w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2).1) hS ptr len hhalt hF
    (wireEval cm ρ) m (simulateQ_of_compOK_eq impl Ans hA cm ρ (F (gP c0)) (hEqA (gP c0)))
    (fun z hz => (hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2).2.1)
    (fun z hz => (hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2).2.2.1)
    (fun z hz => (hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2).2.2.2)

end CompOKPhase

section Reduction

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def mkTransducer (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat) :
    OracleRAMTransducer := ⟨numRegs, initP, handleP, finishP, tInit, tStep, tFin, []⟩

theorem transducer_eval_eq_phasesN (R : CostedReduction O I G C rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat)
    (hinit : PhaseOK w M enc Ans initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s →
      PhaseOK w M enc Ans handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (C.qenc t) .nil)) (fun p => (C.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s →
      PhaseOK w M enc Ans finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} (chal : QueryImpl T (OracleComp spec'))
    (hA : AnswersIn (chal ∘ₛ wireBridge I) Ans) :
    simulateQ chal ((mkTransducer initP handleP finishP tInit tStep tFin).eval w M ws A x qFuel) =
      simulateQ chal (R.eval A x) :=
  transducer_eval_eq_liftN R (mkTransducer initP handleP finishP tInit tStep tFin) w M ws
    hbr chal InvN x qFuel
    (by have := phaseOK_coup w M enc Ans _ _ _ _ _ _ _ _ hinit _ hA; rwa [id_map] at this)
    (fun n t snap s hn hs => phaseOK_coup w M enc Ans _ _ _ _ _ _ _ _ (hstep n t snap s hn hs) _ hA)
    (fun n snap s b hn hs => by
      have := phaseOK_coup w M enc Ans _ _ _ _ _ _ _ _ (hfin n snap s b hn hs) _ hA; rwa [id_map] at this)
    A hQ

end Reduction

end Computational.Proofs.WordRAM.Compile.Transducer
