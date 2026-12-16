/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.T2Time  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import

/-!
# Lift-and-compile over an arbitrary compile interface `J` (SC2)

Untrusted, proofs only. Generic compile/transport layer over any `J : Iface S T'`, specialization to
`Iface.addRest (withOpQ I Emb tbl stbl) Rt`, and 1x total two-stage time cap for `compileRed2B`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec LawfulBitCodec CanonBitCodec RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin RAMTransducerBounded TargetWireBridge TransducerWireSpec
  TwoStageWireSpec)
open MainSecurity.RAMBound (ramBudget ramTime adviceBudget RAMTwoStageTotalTime)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest TEmbed OpQTbl SampQTbl withOpQ liftRed
  AnsOK liftRed2 simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2 RestQ inlRed inlRed2 inlRed_eval
  inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB AllGameQueries
  compileRedB_time_le_ramTime phaseOverhead)
open _root_.MainSecurity (capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (compileRed2B_capQ_game_eq)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB
  compileRed2B_tInit compileRed2B_tPre compileRed2B_tCD compileRed2B_tRes compileRed2B_tPost
  compileRed2B_tFin)
open Computational.Proofs.WordRAM.Form1.T2Time (dsl_sum_le_two_totalCost)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval_transport
  ramTransducerBounded_transport eval1_transport eval2_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl
  compileSim_ramTime_le)

namespace Computational.Proofs.WordRAM.Session.LiftCompileJ

open OracleComp OracleSpec

/-! ## 1. Generic compile + transport over any `J` -/

section OneStage

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- Bridge compatibility of a trusted wire with the compile wire of `J`, along `e`. -/
@[expose] def BridgeCompatJ (e : WireIso (wireSpec J) S') (b' : TargetWireBridge S' T') : Prop :=
  ∀ q, simulateQ b'.toQueryImpl (e.impl q) = wireBridge J q

/-- **Trusted `eval` = compile-wire `eval`** of a compiled reduction over `J`. -/
theorem compileJ_eval_wire {B w : Nat} {M : RAMMacros} {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat) :
    (compileRedB B w E EC R rc).eval w M wt Adv x qFuel =
      (compileRedB B w E EC R rc).eval w M (wt.withBridge (wireBridgeT J)) Adv x qFuel :=
  eval_transport e _ w M wt _ Adv x qFuel fun q => by
    rw [hcompat q, wireBridgeT_toQueryImpl]

/-- **Generic bounded-ness** on the trusted wire at `ramBudget w n (ramTime c qFuel n)`. -/
theorem compileJ_bounded {B : Nat} (hB35 : B ≤ 35) (w : Nat) (M : RAMMacros) (E : ExtCode O)
    (EC : ExtCodeC O J) (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    {n qFuel c cX cW c0 : Nat}
    (hL : LawfulBitCodec S'.Domain) (hC : CanonBitCodec (Σ q : S'.Domain, S'.Range q))
    (hD : (compileRedB B w E EC R rc).descBits < 2 ^ 64)
    (hover : phaseOverhead rc.init + qFuel * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * c + cW * (qFuel + 1) * (n + 1) + c0)
    (hcost : R.totalCost qFuel ≤ c)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024)
    (hS : (compileRedB B w E EC R rc).tStep ≤ ramTime c qFuel n)
    (hCh : RAMHandleChainHaltsWithin (wt.withBridge (wireBridgeT J))
      (compileRedB B w E EC R rc) w M qFuel n (ramBudget w n (ramTime c qFuel n)).space) :
    RAMTransducerBounded wt (compileRedB B w E EC R rc) M qFuel
      (ramBudget w n (ramTime c qFuel n)) :=
  ramTransducerBounded_transport e wt _ _ M qFuel _ hL hC
    (by simp only [ramBudget, adviceBudget]; omega) hS
    ((compileRedB_time_le_ramTime hB35 w E EC _ rc hover hcost hcX hcW hc0).trans
      (compileSim_ramTime_le c qFuel n)) hCh

end OneStage

/-! ## 2. The `addRest` lift `J = addRest (withOpQ I Emb tbl stbl) Rt` -/

section Rest

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {Rt : RestQ S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

variable (I Emb tbl stbl Rt) in
/-- The `addRest` lift of a single-stage reduction. -/
@[expose, reducible] def liftRestRed (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O (Iface.addRest (withOpQ I Emb tbl stbl) Rt) G Cd rIn aIn aOut out :=
  inlRed (withOpQ I Emb tbl stbl) Rt (liftRed I Emb tbl stbl R)

variable (I Emb tbl stbl Rt) in
/-- The `addRest` lift of a two-stage reduction. -/
@[expose, reducible] def liftRestRed2 (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O (Iface.addRest (withOpQ I Emb tbl stbl) Rt) G Cd rIn aIn aOut ch
      rIn2 out :=
  inlRed2 (withOpQ I Emb tbl stbl) Rt (liftRed2 I Emb tbl stbl R)

theorem liftRestRed_eval (R : CostedReduction O I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftRestRed I Emb tbl stbl Rt R).eval A x = (liftRed I Emb tbl stbl R).eval A x :=
  inlRed_eval _ A x

variable [BitCodec (Σ g : (Iface.addRest (withOpQ I Emb tbl stbl) Rt).Tag,
    ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).dom g).denote)]
  [BitCodec (Σ q : (Σ g : (Iface.addRest (withOpQ I Emb tbl stbl) Rt).Tag,
    ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).dom g).denote),
    (wireSpec (Iface.addRest (withOpQ I Emb tbl stbl) Rt)).Range q)]
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

/-- **`addRest` lift-and-compile, two-stage capped game equality.** -/
theorem liftRest2_capQ_game_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred (Iface.addRest (withOpQ I Emb tbl stbl) Rt)}
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop} {E : ExtCode O}
    {EC : ExtCodeC O (Iface.addRest (withOpQ I Emb tbl stbl) Rt)}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (e₁ : WireIso (wireSpec (Iface.addRest (withOpQ I Emb tbl stbl) Rt)) S₁)
    (e₂ : WireIso (wireSpec (Iface.addRest (withOpQ I Emb tbl stbl) Rt)) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (hc₁ : BridgeCompatJ e₁ ws.bridge₁) (hc₂ : BridgeCompatJ e₂ ws.bridge₂)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (liftRestRed2 I Emb tbl stbl Rt R).π.denote →
      (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (ReachP : (liftRestRed2 I Emb tbl stbl Rt R).π.denote →
      (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC (liftRestRed2 I Emb tbl stbl Rt R) rc
      (ws.withBridges (wireBridgeT (Iface.addRest (withOpQ I Emb tbl stbl) Rt))
        (wireBridgeT (Iface.addRest (withOpQ I Emb tbl stbl) Rt)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    {ιo : Type} {spec' : OracleSpec ιo} (implT : QueryImpl T (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).dec g x
      (d ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).enc g x))))
    (himpl : ∀ g x u,
      u ∈ support ((implT ∘ₛ ans) ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).enc g x)) →
        A g x ((Iface.addRest (withOpQ I Emb tbl stbl) Rt).dec g x u))
    (hY₁ : ∀ j, IsQueryBoundP ((liftRestRed2 I Emb tbl stbl Rt R).eval1 Adv x q₁
      ws.cAOut.defaultVal) (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP
      ((liftRestRed2 I Emb tbl stbl Rt R).eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j))
    {β : Type} (Φ : ch.denote → (rIn2.denote → OracleComp T out.denote) → OracleComp spec' β)
    (hΦ : ∀ c f g, (∀ y, YOK y → simulateQ implT (f y) = simulateQ implT (g y)) →
      Φ c f = Φ c g) :
    (simulateQ (implT ∘ₛ ans)
        (capQ ps b₁ d ((compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval1 w M ws
          Adv x q₁)) >>= fun o =>
        Φ o.1 fun y => simulateQ ans
          (capQ ps b₂ d ((compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval2 w M
            ws o.2 y q₂))) =
      (simulateQ implT (R.eval1 Adv x q₁ ws.cAOut.defaultVal) >>= fun o =>
        Φ o.1 fun y => R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  let JR := Iface.addRest (withOpQ I Emb tbl stbl) Rt
  have h1 := eval1_transport e₁ (b₁ := wireBridgeT JR) (b₂ := wireBridgeT JR)
    (R := compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc) (wd := w) (M := M) (w := ws)
    (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) Adv x q₁
  have h2 : ∀ mid y,
      (compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval2 w M ws mid y q₂ =
      (compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval2 w M
        (ws.withBridges (wireBridgeT JR) (wireBridgeT JR)) mid y q₂ := fun mid y =>
    eval2_transport e₂ (b₁ := wireBridgeT JR) (b₂ := wireBridgeT JR)
      (R := compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc) (wd := w) (M := M) (w := ws)
      (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y q₂
  simp only [h1, h2]
  refine (compileRed2B_capQ_game_eq (liftRestRed2 I Emb tbl stbl Rt R) rc
    (ws.withBridges (wireBridgeT JR) (wireBridgeT JR))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
    (wireBridgeT_toQueryImpl _) (wireBridgeT_toQueryImpl _) Adv hAdv (implT ∘ₛ ans) ps b₁ b₂ d
    hd himpl hY₁ hY₂ (fun c f => Φ c fun y => simulateQ ans (f y))
    (fun c f g hfg => hΦ c _ _ fun y hy => by
      simpa only [QueryImpl.simulateQ_compose] using hfg y hy)).trans ?_
  simp only [liftRestRed2, inlRed2_eval1]
  rw [QueryImpl.simulateQ_compose, simulateQ_liftRed2_eval1 hA]
  exact bind_congr fun _ => by simp only [inlRed2_eval2, simulateQ_liftRed2_eval2 hA]; rfl

end Rest

/-! ## 3. The 1x total two-stage time cap for any `compileRed2B` -/

section TotalTime

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **`RAMTwoStageTotalTime` for any `compileRed2B B w E EC R rc`**. -/
theorem compileRed2B_totalTime_le (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    {q c V T : Nat} (hcost : R.totalCost q ≤ c)
    (hover : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤ V)
    (hT : 2 * B * c + V ≤ T) :
    RAMTwoStageTotalTime (compileRed2B B w E EC R rc) q T := by
  have hPre : (compileRed2B B w E EC R rc).tPre = B * R.handlePre.cost + phaseOverhead rc.pre := by
    simp only [compileRed2B_tPre, phaseOverhead]; omega
  have hPost : (compileRed2B B w E EC R rc).tPost =
      B * R.handlePost.cost + phaseOverhead rc.post := by
    simp only [compileRed2B_tPost, phaseOverhead]; omega
  have hmax : max (B * R.handlePre.cost + phaseOverhead rc.pre)
        (B * R.handlePost.cost + phaseOverhead rc.post) ≤
      B * max R.handlePre.cost R.handlePost.cost +
        max (phaseOverhead rc.pre) (phaseOverhead rc.post) :=
    Nat.max_le.2
      ⟨Nat.add_le_add (Nat.mul_le_mul_left B (Nat.le_max_left _ _)) (Nat.le_max_left _ _),
       Nat.add_le_add (Nat.mul_le_mul_left B (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩
  have hq := (Nat.mul_le_mul_left q hmax).trans_eq (Nat.mul_add q _ _)
  have hd := dsl_sum_le_two_totalCost B R q
  have hc : 2 * B * R.totalCost q ≤ 2 * B * c := Nat.mul_le_mul_left _ hcost
  unfold RAMTwoStageTotalTime
  rw [hPre, hPost]
  simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin,
    phaseOverhead] at hover hq ⊢
  omega

/-- **`RAMTwoStageTotalTime … (ramTime c q n)`** for any `compileRed2B` with `B ≤ 32768`. -/
theorem compileRed2B_totalTime_ramTime {B : Nat} (hB : B ≤ 32768) (w : Nat) (E : ExtCode O)
    (EC : ExtCodeC O I) (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) {q n c cW c0 : Nat} (hcost : R.totalCost q ≤ c)
    (hover : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
        cW * ((q + 1) * (n + 1)) + c0)
    (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024) :
    RAMTwoStageTotalTime (compileRed2B B w E EC R rc) q (ramTime c q n) := by
  refine compileRed2B_totalTime_le B w E EC R rc hcost hover ?_
  have h1 : 2 * B * c ≤ 65536 * c := Nat.mul_le_mul_right _ (by omega)
  have h2 : cW * ((q + 1) * (n + 1)) ≤ 1024 * ((q + 1) * (n + 1)) := Nat.mul_le_mul_right _ hcW
  simp only [ramTime, MainSecurity.RAMBound.ramTimeK, MainSecurity.RAMBound.ramQueryIOK,
    MainSecurity.RAMBound.ramTime0]
  omega

end TotalTime

end Computational.Proofs.WordRAM.Session.LiftCompileJ
