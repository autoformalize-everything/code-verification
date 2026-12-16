/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Bridge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
public import Computational.Proofs.E2E.UniformStartHop -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementComposed  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import

/-!
# Shared Infrastructure for Single-Session Costed Reductions

Provides the forward-encoding simulation bridge (`eval_eq_simulateQ_of_enc`), `e2eSessionCodec`
transport lemmas, the initial-state sampler (`initEpoch0GsC`), polynomial `ratchetCostBudget`
arithmetic, and dummy fallback reductions for single-session `CostedReduction` witnesses.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Var Env Ops Samplers Iface Expr Comp GameCodec CostedReduction
  UniformSamplerTag bits bits_mono bits_le_of_lt lt_two_pow_bits reductionSizeBudget
  isGameQuery handlerImpl bind_congr_of_mem_support'
  simulateQ_run_abs_of_bound atomicSig atomicSamplers atomicSessionOps coinOnlyIface
  e2eSessionCodec BV256 BV512 GhostStT PlainT B)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionSchemeFromEpoch0Keys)
open CryptoGames.SM (GameState initState oracleImplR MakesAtMostQueries)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes SampledSessionKey paramsIdsWithSpqr paramsV1
  sessionSchemeFixedSpk toU8 ofU8 fitVec u8Vec)
open CryptoVerification.E2E.HeadlineU (sample_prod_bindU)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp e2ePureOps E2ECurveCheckOp
  e2eCurveCheckOps E2ECryptoOp e2eSamplers E2EUnifBase IdKey smQenc smRT smRdec)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp cost_e2ePureOp
  e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (v eLet eCaseOpt)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded smReachBounded_initState)
open Computational.Proofs.E2E.Dsl.M2Interfaces (smRenc smRdec_smRenc_id e2eGsTy e2eGsEnc)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkAliceE
  initFixedSpkGsE eval_initFixedSpkGsE cost_initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp
  sessSymOp sessSpqrKemOp zeroPqxdhPrims
  liftTy liftVal liftPureOpExpr liftCurveOpExpr liftCryptoOpExpr liftOpExpr
  liftExpr emptyE2EIface liftCompEmpty
  coinE2EIface liftSampComp liftCompCoins liftCompCoins_queries_zero liftCompCoins_cost
  liftCompCoins_eval renExpr renComp wk1Expr wk1Comp)

/-! ## Structural stepping lemmas -/

section StepEval
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)}

theorem letE_eval {a b : Ty S} (e₁ : Expr O Γ a) (e₂ : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE e₁ e₂).eval ρ = e₂.eval (.cons (e₁.eval ρ) ρ) := rfl

theorem comp_eval_ret {a : Ty S} (e : Expr O Γ a) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

theorem comp_eval_bind {a b : Ty S} (c₁ : Comp O I Γ a) (c₂ : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind c₁ c₂).eval ρ = (c₁.eval ρ >>= fun v => c₂.eval (.cons v ρ)) := rfl

theorem comp_eval_bind_ret {a b : Ty S} (e : Expr O Γ a) (c₂ : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind (.ret e) c₂).eval ρ = c₂.eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun v => c₂.eval (.cons v ρ))

theorem comp_eval_ite {a : Ty S} (cond : Expr O Γ .bool) (t e : Comp O I Γ a) (ρ : Env Γ) :
    (Comp.ite cond t e).eval ρ = (if cond.eval ρ then t.eval ρ else e.eval ρ) := rfl

theorem comp_eval_caseOpt {a b : Ty S} (scrut : Expr O Γ (.opt a)) (noneArm : Comp O I Γ b)
    (someArm : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.caseOpt scrut noneArm someArm).eval ρ =
      match scrut.eval ρ with | none => noneArm.eval ρ | some v => someArm.eval (.cons v ρ) := rfl

theorem comp_eval_caseSum {a b c : Ty S} (scrut : Expr O Γ (.sum a b))
    (inlArm : Comp O I (a :: Γ) c) (inrArm : Comp O I (b :: Γ) c) (ρ : Env Γ) :
    (Comp.caseSum scrut inlArm inrArm).eval ρ =
      match scrut.eval ρ with | .inl va => inlArm.eval (.cons va ρ) | .inr vb => inrArm.eval (.cons vb ρ) := rfl

end StepEval

/-! ## Forward-encoding simulation bridge -/

/-- Connects `R.eval` to `simulateQ so` when `R` maintains the forward encoding `enc s` of a game
state satisfying a remaining-query invariant `Inv`. -/
theorem eval_eq_simulateQ_of_enc {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {GC : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G GC rIn aIn aOut out) {σ₁ : Type}
    (enc : σ₁ → R.σ.denote) (Inv : ℕ → σ₁ → Prop)
    (initImpl : rIn.denote → OracleComp T (aIn.denote × σ₁))
    (so : QueryImpl (unifSpec + G) (StateT σ₁ (OracleComp T)))
    (finishImpl : σ₁ → aOut.denote → OracleComp T out.denote)
    (qAdv : ℕ) (x : rIn.denote)
    (hinit : R.init.eval (.cons x .nil) = Prod.map id enc <$> initImpl x)
    (hinitInv : ∀ r ∈ support (initImpl x), Inv qAdv r.2)
    (hU : ∀ n s, (so (.inl n)).run s = (StateT.lift (I.fwdU n)).run s)
    (hstep : ∀ m t s, Inv (m + 1) s →
      (R.impl (.inr t)).run (enc s) = Prod.map id enc <$> (so (.inr t)).run s ∧
      ∀ r ∈ support ((so (.inr t)).run s), Inv m r.2)
    (hfin : ∀ s b, Inv 0 s → R.finish.eval (.cons (enc s) (.cons b .nil)) = finishImpl s b)
    (hmono : ∀ {m n} (s), m ≤ n → Inv n s → Inv m s)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hb : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := G)) qAdv) :
    R.eval A x = (do
      let (a, s₀) ← initImpl x
      let (b, s₁) ← (simulateQ so (A a)).run s₀
      finishImpl s₁ b) := by
  let Inv' : ℕ → σ₁ → Prop := fun q s => Inv q s ∧ Inv 0 s
  have hU' : ∀ q n s, Inv' q s →
      (Prod.map id enc <$> (so (.inl n)).run s) = (R.impl (.inl n)).run (enc s) ∧
      ∀ r ∈ support ((so (.inl n)).run s), Inv' q r.2 := fun q n s hs =>
    ⟨by simp [CostedReduction.impl, handlerImpl, hU, StateT.run_lift, Prod.map, map_eq_bind_pure_comp],
     fun r hr => by
       rw [hU] at hr
       simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
       obtain ⟨_, -, rfl⟩ := hr; exact hs⟩
  have hstep' : ∀ m t s, Inv' (m + 1) s →
      (Prod.map id enc <$> (so (.inr t)).run s) = (R.impl (.inr t)).run (enc s) ∧
      ∀ r ∈ support ((so (.inr t)).run s), Inv' m r.2 := fun m t s hs =>
    let ⟨heq, hinv⟩ := hstep m t s hs.1
    ⟨heq.symm, fun r hr => ⟨hinv r hr, hmono r.2 (Nat.zero_le m) (hinv r hr)⟩⟩
  have hpreserve : ∀ {α : Type} {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := G)) q →
      ∀ s, Inv' q s → ∀ r ∈ support ((simulateQ so oa).run s), Inv 0 r.2 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ hs _ hr; simp at hr; subst hr; exact hs.2
    | query_bind q _ ih =>
      intro qB hq s hs r hr
      rw [isQueryBoundP_query_bind_iff] at hq
      rw [run_simulateQ_query_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨u, s'⟩, hst, hr⟩ := hr
      rcases q with n | t
      · exact ih u (hq.2 u) s' ((hU' qB n s hs).2 (u, s') hst) r hr
      · have hpos : 0 < qB := hq.1.resolve_left (by simp [isGameQuery])
        obtain ⟨m, rfl⟩ : ∃ m, qB = m + 1 := ⟨qB - 1, by omega⟩
        exact ih u (by simpa [isGameQuery] using hq.2 u) s' ((hstep' m t s hs).2 (u, s') hst) r hr
  simp only [CostedReduction.eval, hinit, bind_map_left]
  refine bind_congr_of_mem_support' (initImpl x) fun ⟨a, s₀⟩ hr₀ => ?_
  have hs₀ : Inv' qAdv s₀ :=
    ⟨hinitInv (a, s₀) hr₀, hmono s₀ (Nat.zero_le qAdv) (hinitInv (a, s₀) hr₀)⟩
  have hsim := (simulateQ_run_abs_of_bound so R.impl enc Inv' hU' hstep' (hb a) s₀ hs₀).symm
  dsimp only [Prod.map, id_eq] at hsim ⊢
  rw [hsim, bind_map_left]
  exact bind_congr_of_mem_support' ((simulateQ so (A a)).run s₀) fun ⟨b, s₁⟩ hr₁ =>
    hfin s₁ b (hpreserve (hb a) s₀ hs₀ (b, s₁) hr₁)

theorem isQueryBoundP_of_makesAtMostQueries {St Msg Coins C : Type}
    {A : CryptoGames.SM.Adversary St Msg Coins C} {q : ℕ}
    (hA : MakesAtMostQueries A q) :
    A.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec St Msg Coins C)) q :=
  hA.of_imp (fun t ht => by cases t <;> simp_all [isGameQuery])

theorem liftP_unif_eq_self {S0 : Sig} (I0 : Iface S0 unifSpec)
    (hfwd : ∀ n, I0.fwdU n = query (spec := unifSpec) n)
    {α : Type} (p : ProbComp α) : I0.liftP p = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [Iface.liftP]
  | query_bind n mx ih =>
    dsimp only [Iface.liftP] at ih ⊢
    rw [simulateQ_bind, simulateQ_query, hfwd]
    exact bind_congr ih

/-! ## Codec transport -/

section CodecTransport

variable {ℓ : ℕ} (Pt : Type)

@[simp] theorem liftVal_smQenc
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    liftVal (Pt := Pt) (smQenc (ℓ := ℓ) sq) = (e2eSessionCodec ℓ Pt).qenc sq := by
  rcases sq with (((⟨p, _, r⟩ | ⟨p, _, _, r⟩) | ⟨p, _⟩) | ⟨p, _⟩) | p <;>
    cases p <;> (try cases r) <;> rfl

@[simp] theorem e2eSessionCodec_rdec_liftVal
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (r : (smRT (ℓ := ℓ) CryptoVerification.E2E.Costed.GhostStT).denote) :
    (e2eSessionCodec ℓ Pt).rdec sq (liftVal (Pt := Pt) r) =
      smRdec (stT := CryptoVerification.E2E.Costed.GhostStT) id sq r := by
  rcases sq with (((_ | _) | _) | _) | _ <;>
    rcases r with ⟨_ | _, _ | (_ | ⟨_, _, _ | _⟩), _ | _⟩ <;> rfl

@[simp] theorem e2eSessionCodec_rdec_liftVal_smRenc
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (ans : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq) :
    (e2eSessionCodec ℓ Pt).rdec sq
      (liftVal (Pt := Pt)
        (smRenc (ℓ := ℓ) (stT := CryptoVerification.E2E.Costed.GhostStT) id sq ans)) = ans := by
  rw [e2eSessionCodec_rdec_liftVal, smRdec_smRenc_id]

end CodecTransport

/-! ## Epoch-0 state initialization -/

section Epoch0Init

private theorem ofU8_toU8 (bs : Bytes) : ofU8 (toU8 bs) = bs := by
  simp [ofU8, toU8, List.map_map, Function.comp_def]

private theorem u8Vec_toU8_vec {n : ℕ} (v : List.Vector (BitVec 8) n) :
    u8Vec n (toU8 v.toList) = v := by
  rcases v with ⟨xs, hxs⟩
  apply List.Vector.eq
  dsimp only [u8Vec, fitVec]
  change List.take n (ofU8 (toU8 xs) ++ List.replicate n 0#8) = xs
  rw [ofU8_toU8, List.take_append_of_le_length (Nat.le_of_eq hxs.symm)]
  exact List.take_of_length_le (Nat.le_of_eq hxs)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl

omit [SampleableType Pt] in
set_option linter.unusedSimpArgs false in
private theorem liftOpExpr_size {Γ : List (Ty ASig)} (o : (EOps).Op)
    (a : Expr AOps Γ (liftTy (Pt := Pt) ((EOps).dom o))) :
    (liftOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a).size ≤ a.size + 9 * (EOps).opSize o + 9 := by
  rcases o with o | (cc | c)
  · dsimp only [liftOpExpr, e2eOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.Ops.dom,
      _root_.ReductionDsl.Ops.opSize, e2ePureOps, Sum.elim] at a ⊢
    have h : (liftPureOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a).size = a.size + o.opSize + 1 := by cases o <;> rfl
    omega
  · have h : (liftCurveOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) cc a).size = a.size + 1 := by cases cc <;> rfl
    exact h.le.trans (Nat.add_le_add_left (by change 1 ≤ 9 * 0 + 9; decide) _)
  · have hop : ∀ o : _root_.ReductionDsl.AtomicPureOp,
        (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
    have hsym : ∀ o : _root_.ReductionDsl.AtomicSymOp,
        (AOps).opSize (.inl (.inl (.inl (.inr (.inr o))))) = 0 := fun _ => rfl
    have hspqr : ∀ o : _root_.ReductionDsl.AtomicSpqrKemOp, (AOps).opSize (.inr o) = 0 := fun _ => rfl
    have h : (liftCryptoOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) c a).size ≤ a.size + 9 := by
      cases c <;>
        (simp only [liftCryptoOpExpr, sessPureOp, sessSymOp, sessSpqrKemOp, Expr.size,
          hop, hsym, hspqr, _root_.ReductionDsl.AtomicPureOp.opSize, List.length_nil, Nat.add_assoc]
         exact Nat.add_le_add_left (by decide) _)
    exact h.trans (Nat.add_le_add_left (by change 9 ≤ 9 * 0 + 9; decide) _)

omit [SampleableType Pt] in
theorem liftExpr_size_le {Γ : List (Ty ESig)} {t : Ty ESig} (e : Expr EOps Γ t) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) e).size ≤ 9 * e.size := by
  induction e with
  | op o a ha =>
    have ho := liftOpExpr_size (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o (liftExpr a)
    simp only [liftExpr, Expr.size] at ho ⊢; omega
  | _ => simp only [liftExpr, Expr.size]; omega

omit [SampleableType Pt] in
theorem liftCompEmpty_size_le {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    {Γ : List (Ty ESig)} {t : Ty ESig} (c : Comp EOps (emptyE2EIface I') Γ t) :
    (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) c).size ≤ 9 * c.size := by
  have hE : ∀ {Γ' t'} (e : Expr EOps Γ' t'), (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e).size ≤ 9 * e.size :=
    fun e => liftExpr_size_le e
  induction c with
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | consumeFirstM _ l _ mk _ => have := hE l; have := hE mk; simp only [liftCompEmpty, Comp.size]; omega
  | foldM _ l z _ _ => have := hE l; have := hE z; simp only [liftCompEmpty, Comp.size]; omega
  | _ => simp only [liftCompEmpty, Comp.size]; first | omega | (have := hE ‹_›; omega)

theorem liftCompCoins_size_le {ι : Type} {T : OracleSpec ι}
    {I' : Iface ASig T} (hsmp : I'.smp = atomicSamplers ℓ Pt)
    {Γ : List (Ty ESig)} {t : Ty ESig} (c : Comp EOps (coinE2EIface I') Γ t) :
    (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hsmp c).size ≤ 9 * c.size := by
  have hE : ∀ {Γ' t'} (e : Expr EOps Γ' t'), (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e).size ≤ 9 * e.size :=
    fun e => liftExpr_size_le e
  induction c with
  | sample s a =>
    have := hE a
    have hs : (liftSampComp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' hsmp s
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) a)).size =
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) a).size + 1 := by
      rcases I' with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp
      rcases s with _ | _ | (_ | _) <;> rfl
    dsimp only [liftCompCoins, Comp.size] at hs ⊢; omega
  | query g _ => exact g.elim
  | consumeFirstM _ l _ mk _ => have := hE l; have := hE mk; simp only [liftCompCoins, Comp.size]; omega
  | foldM _ l z _ _ => have := hE l; have := hE z; simp only [liftCompCoins, Comp.size]; omega
  | _ => simp only [liftCompCoins, Comp.size]; first | omega | (have := hE ‹_›; omega)

@[expose] def idKeyLitE {Γ : List (Ty ESig)} (ik : IdentityKey) : Expr EOps Γ IdKey :=
  e2ePureOp .idKeyOfPbytes (e2ePureOp (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) .unit)

local notation "mkIdLit" Γ:arg => idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem eval_idKeyLitE {Γ : List (Ty ESig)} (ik : IdentityKey) (ρ : Env Γ) :
    ((mkIdLit Γ) ik).eval ρ = ik := by
  rcases ik with ⟨⟨v⟩⟩; simp only [idKeyLitE, eval_e2ePureOp, E2EPureOp.eval, u8Vec_toU8_vec]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cost_idKeyLitE {Γ : List (Ty ESig)} (ik : IdentityKey) :
    ((mkIdLit Γ) ik).cost ≤ 100 := by
  have h32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  simp only [idKeyLitE, cost_e2ePureOp, E2EPureOp.cost, Expr.cost, h32, hlen]; omega

@[expose] def idKeyPairLitE {Γ : List (Ty ESig)} (idA idB : IdentityKey) :
    Expr EOps Γ (.prod IdKey IdKey) := .pair (idKeyLitE idA) (idKeyLitE idB)

local notation "mkIdPair" Γ:arg => idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem eval_idKeyPairLitE {Γ : List (Ty ESig)} (idA idB : IdentityKey) (ρ : Env Γ) :
    ((mkIdPair Γ) idA idB).eval ρ = (idA, idB) := by simp [idKeyPairLitE, Expr.eval]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_idKeyPairLitE {Γ : List (Ty ESig)} (idA idB : IdentityKey) :
    ((mkIdPair Γ) idA idB).cost ≤ 201 := by
  have := cost_idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) idA
  have := cost_idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) idB
  simp only [idKeyPairLitE, Expr.cost]; omega

/-- Samples `(b, k0, spk, ac, pqr)` and builds the encoded initial `SM.GameState` of
`libsignalSessionSchemeFromEpoch0Keys`. -/
@[expose] def initEpoch0GsE2EC (idA idB : IdentityKey) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt))
      [.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256]
      (.prod .unit (e2eGsTy ℓ)) :=
  .bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) UniformSamplerTag.bool .unit)
    (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
        (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
          (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair .unit
              (initFixedSpkGsE (idKeyPairLitE idA idB)
                (.pair (.var (.succ (.succ .zero)))
                  (.pair (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                      (.pair (.var (.succ .zero)) (.var .zero)))
                    (.var (.succ (.succ (.succ (.succ .zero))))))))))))))

local notation "mkInitE2E" => initEpoch0GsE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)

@[expose] def initEpoch0GsC (idA idB : IdentityKey) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 BV256] (.prod .unit (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCoins (mkInitE2E idA idB)

local notation "mkInitGs" => initEpoch0GsC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

theorem initEpoch0GsC_queries_zero (idA idB : IdentityKey) (w : Empty → ℕ) :
    (mkInitGs idA idB).queries w (fun _ => 0) = 0 :=
  liftCompCoins_queries_zero (I' := coinOnlyIface ℓ Pt) rfl _ w

theorem initEpoch0GsC_cost (idA idB : IdentityKey) :
    (mkInitGs idA idB).cost ≤ 32 * 94200 := by
  have h1 := liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (mkInitE2E idA idB)
  let EBV : Ty ESig := Ty.base CryptoVerification.E2E.Costed.E2EUnifBase.bv256.sort
  let Γ0 : List (Ty ESig) := [EBV, EBV, EBV, EBV, .bool,
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256]
  have hids := cost_idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ0) idA idB
  have hgs := cost_initFixedSpkGsE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ0) (idKeyPairLitE idA idB)
    (.pair (.var (.succ (.succ .zero))) (.pair (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.pair (.var (.succ .zero)) (.var .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))))
  dsimp only [initEpoch0GsC, initEpoch0GsE2EC, Γ0, EBV] at h1 hids hgs ⊢
  simp only [Comp.cost, Expr.cost, coinE2EIface, e2eSamplers, ReductionDsl.unifSamplers,
    E2EUnifBase.cost] at hgs h1 ⊢; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem size_e2ePureOp {Γ : List (Ty ESig)} (o : E2EPureOp) (e : Expr EOps Γ (o.dom ℓ)) :
    (e2ePureOp (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) o e).size =
      e.size + o.opSize + 1 := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem size_e2eCryptoOp {Γ : List (Ty ESig)} (c : E2ECryptoOp) (e : Expr EOps Γ (c.dom ℓ)) :
    (e2eCryptoOp (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) c e).size =
      e.size + 1 := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem size_idKeyLitE {Γ : List (Ty ESig)} (ik : IdentityKey) :
    ((mkIdLit Γ) ik).size = 35 := by
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  simp only [idKeyLitE, size_e2ePureOp, E2EPureOp.opSize, Expr.size, hlen]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem size_idKeyPairLitE {Γ : List (Ty ESig)} (idA idB : IdentityKey) :
    ((mkIdPair Γ) idA idB).size = 71 := by
  simp only [idKeyPairLitE, Expr.size, size_idKeyLitE]

theorem initEpoch0GsC_size_le (idA idB : IdentityKey) :
    (mkInitGs idA idB).size ≤ 5000 := by
  have := liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (mkInitE2E idA idB)
  have : (mkInitE2E idA idB).size ≤ 550 := by
    simp only [initEpoch0GsE2EC, initFixedSpkGsE, initFixedSpkAliceE, initFixedSpkBobE,
      eLet, eCaseOpt, v, size_e2ePureOp, size_e2eCryptoOp, E2EPureOp.opSize,
      size_idKeyPairLitE, Comp.size, Expr.size, show bits 0 = 1 from rfl]; omega
  dsimp only [initEpoch0GsC]; omega

@[expose] def epoch0InitImpl (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (rc : RootKey × BitVec 256) :
    ProbComp (Unit × GameState (GhostState Bytes) (Plain ℓ) Bytes) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let k ← ($ᵗ (RootKey × BitVec 256 × BitVec 256 × BitVec 256) : ProbComp _)
  return ((), initState
    (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2).sendPart k b)

theorem initEpoch0GsC_eval (idA idB : IdentityKey) (rc : RootKey × BitVec 256) :
    (mkInitGs idA idB).eval (.cons rc .nil) =
      Prod.map id (fun st => liftVal (Pt := Pt) (e2eGsEnc st)) <$>
        epoch0InitImpl C K idA idB ℓ rc := by
  rw [show (mkInitGs idA idB).eval (.cons rc .nil) =
    (liftCoins (mkInitE2E idA idB)).eval
      (AtomicSessionBridge.liftEnv (Pt := Pt) (.cons rc .nil)) from rfl, liftCompCoins_eval]
  unfold initEpoch0GsE2EC epoch0InitImpl
  simp only [Comp.eval, liftP_unif_eq_self (coinE2EIface (coinOnlyIface ℓ Pt)) (fun _ => rfl),
    e2eSamplers, ReductionDsl.unifSamplers, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_; rw [sample_prod_bindU]
  refine bind_congr fun k0 => ?_; rw [sample_prod_bindU]
  refine bind_congr fun spk => ?_; rw [sample_prod_bindU]
  refine bind_congr fun ac => bind_congr fun pqr => ?_
  have hgs := eval_initFixedSpkGsE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (idKeyPairLitE idA idB)
    (.pair (.var (.succ (.succ .zero))) (.pair (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.pair (.var (.succ .zero)) (.var .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.cons pqr (.cons ac (.cons spk (.cons k0 (.cons b (.cons rc .nil))))))
  simp only [Expr.eval, eval_idKeyPairLitE] at hgs
  exact congrArg (fun x => pure ((), liftVal (Pt := Pt) x)) hgs

theorem smReachBounded_epoch0InitImpl (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (rc : RootKey × BitVec 256)
    {r : Unit × GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hr : r ∈ support (epoch0InitImpl C K idA idB ℓ rc)) :
    SmReachBounded C K 0 r.2 := by
  unfold epoch0InitImpl at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨b, -, ⟨_, ⟨spk, ac, pqr⟩⟩, -, rfl⟩ := hr
  exact smReachBounded_initState C K idA idB ℓ spk ((rc.1, rc.2), (ac, pqr)) b

theorem oracleImplR_epoch0Keys_eq_fixedSpk (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (ℓ Δ qep : ℕ) (rc : RootKey × BitVec 256) (spk : BitVec 256)
    (cfg : CryptoGames.SM.ConfigR (GhostState Bytes) (Plain ℓ) Bytes) :
    oracleImplR (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2) Δ qep cfg =
      oracleImplR
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spk)
        Δ qep cfg := rfl

end Epoch0Init

/-! ## Step-cost budget and fallback reductions -/

theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  dsimp only [bits]
  exact Nat.succ_le_succ (Nat.log_le_self 2 n)

theorem bits_succ_le (n : ℕ) : bits (n + 1) ≤ bits n + 1 :=
  bits_le_of_lt (by have h := lt_two_pow_bits n; rw [pow_succ]; omega) (by omega)

theorem session_cost_le_ratchetCostBudget (q qep cInit cFin cStepBase cStepQ cStepQep : ℕ)
    (hInit : cInit ≤ 50000000) (hFin : cFin ≤ 50000000 + 2048 * q)
    (hBase : cStepBase ≤ 200000000) (hQ : cStepQ ≤ 100000000) (hQep : cStepQep ≤ 4096) :
    cInit + q * (cStepBase + cStepQ * q + cStepQep * bits qep) + cFin ≤
      ratchetCostBudget q qep := by
  unfold ratchetCostBudget maxForwardJumps
  have := Nat.mul_le_mul_left q hBase
  have := (Nat.mul_le_mul_left q (Nat.mul_le_mul_right q hQ)).trans_eq (by ring : q * (100000000 * q) = 100000000 * (q * q))
  have := (Nat.mul_le_mul_left q (Nat.mul_le_mul_right (bits qep) hQep)).trans_eq (by ring : q * (4096 * bits qep) = 4096 * (q * bits qep))
  have hlhs : q * (cStepBase + cStepQ * q + cStepQep * bits qep) =
      q * cStepBase + q * (cStepQ * q) + q * (cStepQep * bits qep) := by ring
  have hrhs : 2 ^ 12 * (q + 1) ^ 2 * (25000 + bits qep) =
      102400000 + 204800000 * q + 102400000 * (q * q) +
        4096 * bits qep + 8192 * (q * bits qep) + 4096 * (q * q * bits qep) := by ring
  rw [hlhs, hrhs]; omega

section DummyAndRen
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}

@[expose] def dummyBoolSessionRed (I : Iface (atomicSig ℓ Pt) T) (rIn : Ty (atomicSig ℓ Pt)) :
    CostedReduction O I
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool where
  σ := .unit
  init := .ret (.pair .unit .unit)
  handle := .ret (.pair (.pair .none (.pair .none .none)) .unit)
  finish := .ret (.bool false)

theorem dummyBoolSessionRed_totalQueries (I : Iface (atomicSig ℓ Pt) T) (rIn : Ty (atomicSig ℓ Pt))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (dummyBoolSessionRed (O := O) I rIn).totalQueries w ws q = 0 := by
  simp [dummyBoolSessionRed, CostedReduction.totalQueries, Comp.queries]

theorem dummyBoolSessionRed_totalCost_le (I : Iface (atomicSig ℓ Pt) T) (hU : I.uCost = 1)
    (rIn : Ty (atomicSig ℓ Pt)) (q qep : ℕ) :
    (dummyBoolSessionRed (O := O) I rIn).totalCost q ≤ ratchetCostBudget q qep := by
  have hcost : (dummyBoolSessionRed (O := O) I rIn).totalCost q = 6 + q * 24 := by
    simp [dummyBoolSessionRed, CostedReduction.totalCost, e2eSessionCodec, hU, Comp.cost, Expr.cost]; omega
  rw [hcost]
  simpa using session_cost_le_ratchetCostBudget q qep 6 0 24 0 0
    (by omega) (by omega) (by omega) (by omega) (by omega)

@[simp] theorem dummyBoolSessionRed_size (I : Iface (atomicSig ℓ Pt) T) (rIn : Ty (atomicSig ℓ Pt)) :
    (dummyBoolSessionRed (O := O) I rIn).size = 14 := rfl

theorem dummyBoolSessionRed_size_le (I : Iface (atomicSig ℓ Pt) T) (rIn : Ty (atomicSig ℓ Pt)) :
    (dummyBoolSessionRed (O := O) I rIn).size ≤ reductionSizeBudget := by
  rw [dummyBoolSessionRed_size]; decide

end DummyAndRen

section RenSize
variable {S0 : Sig} {O0 : Ops S0}

@[simp] theorem renExpr_size {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t) : (renExpr f e).size = e.size := by
  induction e generalizing Γ₂ <;> simp [renExpr, Expr.size, *]

@[simp] theorem renComp_size {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t) :
    (renComp f c).size = c.size := by
  induction c generalizing Γ₂ <;> simp [renComp, Comp.size, renExpr_size, *]

@[simp] theorem wk1Expr_size {a b : Ty S0} {Γ : List (Ty S0)} (e : Expr O0 [a] b) :
    (wk1Expr (Γ := Γ) e).size = e.size := renExpr_size _ e

@[simp] theorem wk1Comp_size {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {a b : Ty S0} {Γ : List (Ty S0)} (c : Comp O0 I0 [a] b) :
    (wk1Comp (Γ := Γ) c).size = c.size := renComp_size _ c

end RenSize

end Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
