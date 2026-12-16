/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
import ProofLib.Solvers

/-!
# Concrete `CanonComp` instantiations, `reSamp`/`RunEqD2` bridges, cost bounds, & `modelPrims` SPQR bound

Untrusted, proof-side only (L3). Supplies:
1. Unconditional `modelPrims_spqrOutBounded` (§1).
2. `reSampR`/`reSampR2` evaluation agreements and `RunEqD2` transport (§2).
3. `reSampC` invariance (`compSize`, `compNodes`, `compOpW`), `AuthPTagMax`/`PrfMkTagMax`, and
   `mapQueryComp_cost_le_add_queries` (§3).
4. Unconditional `RedQueriesIn` / `RedQueriesIn2` at `tightWidths` for hoisted PQXDH reductions (§4).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst

open OracleComp OracleSpec
open _root_.CryptoVerification.E2E (PEParams UnreachedPqxdhPrimitives modelPrims)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid pqAtomicSig pqAtomicOps PTag pqPrimIface pqSigAndDdhIface)
open _root_.SignalPqxdh (Setup QueryBudget PrimBaseSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfMkIface
  pqPrfHmacIface)
open Computational.Proofs.WordRAM.Compile.Interface (compSize)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  queriesIn_reSampC)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (SpqrOutBounded)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths AuthPTagInRange
  AuthSigDdhTagInRange PrfMkTagInRange PrfHmacTagInRange canonAuthPTagQuery
  canonAuthPTagQuery_prim_eval mapQueryComp mapQueryComp_eval mapQueryRed mapQueryRed_eval
  mapQueryRed2 mapQueryRed2_eval1 mapQueryRed2_eval2 canonAuthPrimR canonAuthPrimR2
  canonAuthSigDdhQuery canonAuthSigDdhC canonAuthSigDdhR canonPrfMkQuery canonPrfMkR
  canonPrfMkC_eval canonPrfHmacQuery canonPrfHmacR)

/-! ## 1. Unconditional `SpqrOutBounded` for `modelPrims` -/

/-- Unconditional `SpqrOutBounded` for the concrete E2E PQXDH primitives `modelPrims X W`. -/
theorem modelPrims_spqrOutBounded (X : UnreachedPqxdhPrimitives) (W : PEParams) (B : Nat) :
    SpqrOutBounded (modelPrims X W) B := by
  refine ⟨fun k r stA salt? pqMsg _ _ hs => ?_, fun k m stB salt? _ _ hr => ?_⟩
  · change some ([], none, []) = some (stA, salt?, pqMsg) at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, rfl⟩ := hs; exact ⟨Nat.zero_le B, Nat.zero_le B⟩
  · change some ([], none) = some (stB, salt?) at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr; exact Nat.zero_le B

/-! ## 2. `reSampC` / `reSampR` / `reSampR2` commutation and `RunEqD2` equivalence -/

section ReSampEval

@[reducible] private def NoSample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .sample _ _ => False
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      NoSample c ∧ NoSample k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => NoSample b

private theorem reSampC_eval_of_noSample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoSample c → ∀ (ρ : Env Γ), (reSampC f c).eval ρ = c.eval ρ := by
  intro Γ t c; induction c with
  | ret _ | query _ _ => intro _ _; rfl
  | sample _ _ => intro h; exact False.elim h
  | bind _ _ ih1 ih2 =>
      intro h ρ; simp only [reSampC, Comp.eval, ih1 h.1 ρ]
      exact bind_congr fun x => ih2 h.2 (.cons x ρ)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h ρ; simp only [reSampC, Comp.eval]; split <;> [exact ih1 h.1 _; exact ih2 h.2 _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro h ρ; simp only [reSampC, Comp.eval]; congr 1; funext x; exact ih h (.cons x ρ)
  | foldM _ _ _ _ ih =>
      intro h ρ; simp only [reSampC, Comp.eval]
      congr 1; funext x acc; exact ih h (.cons x (.cons acc ρ))

private theorem reSampC_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      reSampC f (mapQueryComp @fQ c) =
        mapQueryComp (I := reSampI I f) (fun g e => reSampC f (fQ g e)) (reSampC f c) := by
  intro Γ t c; induction c <;> simp_all [mapQueryComp, reSampC] <;> rfl

private theorem reSampR_mapQueryRed {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    reSampR f (mapQueryRed @fQ R) =
      mapQueryRed (I := reSampI I f) (fun g e => reSampC f (fQ g e)) (reSampR f R) := by
  simp only [reSampR, mapQueryRed, reSampC_mapQueryComp]

private theorem redQueriesIn_reSampR {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I) {U : I.Tag → Prop}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) :
    RedQueriesIn (I := reSampI I f) U (reSampR f R) :=
  ⟨(queriesIn_reSampC f U R.init).mpr h.init, (queriesIn_reSampC f U R.handle).mpr h.handle,
   (queriesIn_reSampC f U R.finish).mpr h.finish⟩

private theorem redQueriesIn2_reSampR2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (f : SampFn I) {U : I.Tag → Prop}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    (h : RedQueriesIn2 U R) :
    RedQueriesIn2 (I := reSampI I f) U (reSampR2 f R) :=
  ⟨(queriesIn_reSampC f U R.init).mpr h.init, (queriesIn_reSampC f U R.handlePre).mpr h.handlePre,
   (queriesIn_reSampC f U R.chDone).mpr h.chDone, (queriesIn_reSampC f U R.resume).mpr h.resume,
   (queriesIn_reSampC f U R.handlePost).mpr h.handlePost,
   (queriesIn_reSampC f U R.finish).mpr h.finish⟩

private theorem noSample_canonAuthPTagQuery {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, NoSample (inj t e)) (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    NoSample (canonAuthPTagQuery W inj t e) := by
  rcases t with t | t
  · cases t <;> exact hinj _ _
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact hinj _ _
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _
        · exact ⟨hinj _ _, trivial⟩
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · subst h; exact hinj _ _
        · exact ⟨hinj _ _, trivial⟩

private theorem reSampR_mapQuery_eval_of_noSample {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop} (hns : ∀ {Γ} g (e : Expr pqAtomicOps Γ (I.dom g)), NoSample (fQ g e))
    (hev : ∀ {Γ} g, Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) ρ,
      (fQ g e).eval ρ = (Comp.query g e).eval ρ)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (hR : RedQueriesIn Rng R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (mapQueryRed @fQ R)).eval Adv x = (reSampR f R).eval Adv x := by
  rw [reSampR_mapQueryRed]
  exact mapQueryRed_eval (I := reSampI I f) _
    (fun g hg e ρ => (reSampC_eval_of_noSample f _ (hns g e) ρ).trans (hev g hg e ρ))
    (reSampR f R) (redQueriesIn_reSampR f hR) Adv x

/-- `reSampR` evaluation agreement for `canonAuthPrimR`. -/
theorem reSampR_canonAuthPrimR_eval {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonAuthPrimR W R)).eval Adv x = (reSampR f R).eval Adv x :=
  reSampR_mapQuery_eval_of_noSample f _
    (fun g e => noSample_canonAuthPTagQuery W _ (fun _ _ => trivial) g e)
    (fun g hg e ρ => canonAuthPTagQuery_prim_eval W g hg e ρ) R hR Adv x

private theorem reSampR2_canonAuthPrimR2_eval1 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (reSampR2 f (canonAuthPrimR2 W R)).eval1 Adv x fuel dflt =
      (reSampR2 f R).eval1 Adv x fuel dflt := by
  dsimp only [canonAuthPrimR2, reSampR2, mapQueryRed2]
  rw [reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp,
    reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp]
  exact mapQueryRed2_eval1 (I := reSampI pqAuthPrimIface f) _
    (fun g hg e ρ => (reSampC_eval_of_noSample f _
      (noSample_canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
        (fun _ _ => trivial) g e) ρ).trans
      (canonAuthPTagQuery_prim_eval W g hg e ρ))
    (reSampR2 f R) (redQueriesIn2_reSampR2 f hR) Adv x fuel dflt

private theorem reSampR2_canonAuthPrimR2_eval2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel dflt =
      (reSampR2 f R).eval2 m y fuel dflt := by
  dsimp only [canonAuthPrimR2, reSampR2, mapQueryRed2]
  rw [reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp,
    reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp]
  exact mapQueryRed2_eval2 (I := reSampI pqAuthPrimIface f) _
    (fun g hg e ρ => (reSampC_eval_of_noSample f _
      (noSample_canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
        (fun _ _ => trivial) g e) ρ).trans
      (canonAuthPTagQuery_prim_eval W g hg e ρ))
    (reSampR2 f R) (redQueriesIn2_reSampR2 f hR) m y fuel dflt

/-- `reSampC` evaluation agreement for `canonAuthSigDdhC`. -/
theorem reSampC_canonAuthSigDdhC_eval (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    (reSampC f (canonAuthSigDdhC W c)).eval ρ = (reSampC f c).eval ρ := by
  unfold canonAuthSigDdhC; rw [reSampC_mapQueryComp]
  refine mapQueryComp_eval (I := reSampI pqAuthSigAndDdhIface f) _ (fun g hg e ρ' => ?_)
    (reSampC f c) ((queriesIn_reSampC f _ c).mpr hR) ρ
  have hns : NoSample (canonAuthSigDdhQuery W g e) := by
    rcases g with t0 | (_ | ⟨⟩)
    · exact noSample_canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ => trivial) t0 e
    · trivial
    · trivial
  exact (reSampC_eval_of_noSample f _ hns ρ').trans
    (CanonComp.canonAuthSigDdhC_eval W (Comp.query (I := pqAuthSigAndDdhIface) g e) hg ρ')

/-- `reSampR` evaluation agreement for `canonAuthSigDdhR`. -/
theorem reSampR_canonAuthSigDdhR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonAuthSigDdhR W R)).eval Adv x = (reSampR f R).eval Adv x :=
  reSampR_mapQuery_eval_of_noSample f _
    (fun g e => by
      rcases g with t0 | (_ | ⟨⟩)
      · exact noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
          (fun _ _ => trivial) t0 e
      · trivial
      · trivial)
    (fun g hg e ρ =>
      CanonComp.canonAuthSigDdhC_eval W (Comp.query (I := pqAuthSigAndDdhIface) g e) hg ρ)
    R hR Adv x

/-- `reSampR` evaluation agreement for `canonPrfMkR` (`32 ≤ W.prfMk.val`). -/
theorem reSampR_canonPrfMkR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val) (f : SampFn pqPrfMkIface)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (PrfMkTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonPrfMkR W R)).eval Adv x = (reSampR f R).eval Adv x :=
  reSampR_mapQuery_eval_of_noSample f _
    (fun g e => by
      rcases g with t0 | _
      · exact noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
          (fun _ _ => trivial) t0 e
      · trivial)
    (fun g hg e ρ => canonPrfMkC_eval W hMk (Comp.query (I := pqPrfMkIface) g e) hg ρ)
    R hR Adv x

/-- `reSampR` evaluation agreement for `canonPrfHmacR`. -/
theorem reSampR_canonPrfHmacR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqPrfHmacIface)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (PrfHmacTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonPrfHmacR W R)).eval Adv x = (reSampR f R).eval Adv x :=
  reSampR_mapQuery_eval_of_noSample f _
    (fun g e => by
      rcases g with t0 | _
      · exact noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
          (fun _ _ => trivial) t0 e
      · trivial)
    (fun g hg e ρ => CanonComp.canonPrfHmacC_eval W (Comp.query (I := pqPrfHmacIface) g e) hg ρ)
    R hR Adv x

theorem reSampR2_canonAuthPrimR2_runEqD2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {Good₁ : QueryImpl PrimBaseSpec ProbComp → Prop} {Good₂ : ImplClass PrimBaseSpec}
    {YOK : rIn2.denote → Prop} (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (fuel₁ fuel₂ : Nat) (dflt : aOut.denote) :
    RunEqD2 Good₁ Good₂ YOK
      ((reSampR2 f (canonAuthPrimR2 W R)).eval1 Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel₂ dflt)
      ((reSampR2 f R).eval1 Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f R).eval2 m y fuel₂ dflt) := by
  have h1 := reSampR2_canonAuthPrimR2_eval1 W f R hR Adv x fuel₁ dflt
  have h2 : (fun m y => (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel₂ dflt) =
      (fun m y => (reSampR2 f R).eval2 m y fuel₂ dflt) :=
    funext fun m => funext fun y => reSampR2_canonAuthPrimR2_eval2 W f R hR m y fuel₂ dflt
  dsimp only [reSampR2, canonAuthPrimR2, mapQueryRed2] at h1 h2 ⊢
  rw [h1, h2]; exact RunEqD2.refl _ _

end ReSampEval

/-! ## 3. `reSampC` invariance, tag width caps, and additive query-overhead cost bound -/

section SizeAndCost

@[simp] theorem compSize_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSize (reSampC f c) = compSize c := by
  induction c <;> simp_all [reSampC, compSize] <;> rfl

@[simp] theorem compNodes_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by
  induction c <;> simp_all [reSampC, compNodes] <;> rfl

@[simp] theorem compOpW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    compOpW opW (reSampC f c) = compOpW opW c := by
  induction c <;> simp_all [reSampC, compOpW] <;> rfl

/-- Upper bound `B` on every `ℕ+` parameter of an `AuthPTag`. -/
@[expose] def AuthPTagMax (B : Nat) : AuthPTag → Prop
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => True
  | .inl (.sigSign m) | .inl (.sigVerify m) | .inl (.hkdfDerive96 m) => m.val ≤ B
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => True
  | .inr (.spqrInitSend p c) | .inr (.spqrInitRecv p c) => p.val ≤ B ∧ c.val ≤ B
  | .inr (.deriveMsgKeys s) => s.val ≤ B
  | .inr (.aeadEnc a m c) | .inr (.aeadDec a m c) => a.val ≤ B ∧ m.val ≤ B ∧ c.val ≤ B

@[expose] def PrfMkTagMax (B : Nat) : pqPrfMkIface.Tag → Prop
  | .inl t => AuthPTagMax B t
  | .inr s => s.val ≤ B

/-- Generic additive query-overhead bound on `Comp`. -/
theorem mapQueryComp_cost_le_add_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} (δ : I.Tag → Nat)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)), (fQ g e).cost ≤ (Comp.query g e).cost + δ g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c →
      (mapQueryComp (fun g e => fQ g e) c).cost ≤ c.cost + c.queries δ (fun _ => 0) := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _; simp only [mapQueryComp, Comp.queries]; bound_solve
  | query g e => intro hg; exact hfQ g hg e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; have := ih1 h.1; have := ih2 h.2
      simp only [mapQueryComp, Comp.cost, Comp.queries]; bound_solve
  | iter m _ body ih | findM m _ body ih | anyM m _ body ih | mapM m _ body ih
  | foldM m _ _ body ih =>
      intro hb; have h1 := ih hb
      have hm : m * ((mapQueryComp (fun g e => fQ g e) body).cost + 1) ≤
          m * (body.cost + 1) + m * body.queries δ (fun _ => 0) := by
        have := Nat.mul_le_mul_left m (show (mapQueryComp (fun g e => fQ g e) body).cost + 1 ≤
          body.cost + body.queries δ (fun _ => 0) + 1 by bound_solve)
        have hEq : m * (body.cost + body.queries δ (fun _ => 0) + 1) =
            m * (body.cost + 1) + m * body.queries δ (fun _ => 0) := by nat_ring
        rw [hEq] at this; exact this
      simp only [mapQueryComp, Comp.cost, Comp.queries]; bound_solve
  | consumeFirstM K _ p mk ih =>
      intro hp; have h1 := ih hp
      have hm : K * ((mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1) ≤
          K * (p.cost + mk.cost + 1) + K * p.queries δ (fun _ => 0) := by
        have := Nat.mul_le_mul_left K (show (mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1 ≤
          p.cost + p.queries δ (fun _ => 0) + mk.cost + 1 by bound_solve)
        have hEq : K * (p.cost + p.queries δ (fun _ => 0) + mk.cost + 1) =
            K * (p.cost + mk.cost + 1) + K * p.queries δ (fun _ => 0) := by nat_ring
        rw [hEq] at this; exact this
      simp only [mapQueryComp, Comp.cost, Comp.queries]; bound_solve

end SizeAndCost

/-! ## 4. Unconditional `RedQueriesIn` / `RedQueriesIn2` at `tightWidths` -/

section PqxdhTightQueriesIn

def tightAuthPTagB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) =>
      decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

private def tightPTagB (t : PTag) : Bool := tightAuthPTagB (.inl t)

private def tightSigDdhTagB : pqSigAndDdhIface.Tag → Bool
  | .inl t => tightAuthPTagB (.inl t)
  | .inr (.inl m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inr (.inr ()) => true

private def tightAuthSigDdhTagB : pqAuthSigAndDdhIface.Tag → Bool
  | .inl t => tightAuthPTagB t
  | .inr (.inl m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inr (.inr ()) => true

def tightPrfMkTagB : pqPrfMkIface.Tag → Bool
  | .inl t => tightAuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

private def TightAuthPTag (t : AuthPTag) : Prop := tightAuthPTagB t = true
private def TightPTag (t : PTag) : Prop := tightPTagB t = true
private def TightSigDdhTag (g : pqSigAndDdhIface.Tag) : Prop := tightSigDdhTagB g = true
private def TightAuthSigDdhTag (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  tightAuthSigDdhTagB g = true
@[expose] def TightPrfMkTag (g : pqPrfMkIface.Tag) : Prop := tightPrfMkTagB g = true

private instance (t : AuthPTag) : Decidable (TightAuthPTag t) :=
  inferInstanceAs (Decidable (tightAuthPTagB t = true))
private instance (t : PTag) : Decidable (TightPTag t) :=
  inferInstanceAs (Decidable (tightPTagB t = true))
private instance (g : pqSigAndDdhIface.Tag) : Decidable (TightSigDdhTag g) :=
  inferInstanceAs (Decidable (tightSigDdhTagB g = true))
private instance (g : pqAuthSigAndDdhIface.Tag) : Decidable (TightAuthSigDdhTag g) :=
  inferInstanceAs (Decidable (tightAuthSigDdhTagB g = true))
instance (g : pqPrfMkIface.Tag) : Decidable (TightPrfMkTag g) :=
  inferInstanceAs (Decidable (tightPrfMkTagB g = true))

private theorem tightAuthPTag_inRange {t : AuthPTag} (h : TightAuthPTag t) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagInRange] at h ⊢ <;> first | trivial | exact h.1
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagInRange] at h ⊢ <;>
      first | trivial | exact h.1 | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tightAuthPTag_max32768 {t : AuthPTag} (h : TightAuthPTag t) :
    AuthPTagMax 32768 t := by
  rcases t with t | t
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagMax] at h ⊢ <;> first | trivial | exact h.2
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagMax] at h ⊢ <;>
      first | trivial | exact h.2 | exact ⟨h.2.2.1, h.2.2.2⟩ |
        exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem tightAuthSigDdhTag_inRange {g : pqAuthSigAndDdhIface.Tag}
    (h : TightAuthSigDdhTag g) : AuthSigDdhTagInRange tightWidths g := by
  rcases g with t | (m | ⟨⟩)
  · exact tightAuthPTag_inRange h
  · simp only [TightAuthSigDdhTag, tightAuthSigDdhTagB, decide_eq_true_eq] at h; exact h.1
  · trivial

theorem TightPrfMkTag.inRange {g : pqPrfMkIface.Tag} (h : TightPrfMkTag g) :
    PrfMkTagInRange tightWidths g := by
  rcases g with t | _ <;> [exact tightAuthPTag_inRange h; trivial]

theorem TightPrfMkTag.max32768 {g : pqPrfMkIface.Tag} (h : TightPrfMkTag g) :
    PrfMkTagMax 32768 g := by
  rcases g with t | s
  · exact tightAuthPTag_max32768 h
  · simp only [TightPrfMkTag, tightPrfMkTagB, decide_eq_true_eq] at h; exact h

private theorem redQueriesIn_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : CostedReduction O I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) :
    RedQueriesIn V R :=
  ⟨QueriesIn.mono hUV _ h.init, QueriesIn.mono hUV _ h.handle, QueriesIn.mono hUV _ h.finish⟩

private theorem redQueriesIn2_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out} (h : RedQueriesIn2 U R) :
    RedQueriesIn2 V R :=
  ⟨QueriesIn.mono hUV _ h.init, QueriesIn.mono hUV _ h.handlePre, QueriesIn.mono hUV _ h.chDone,
   QueriesIn.mono hUV _ h.resume, QueriesIn.mono hUV _ h.handlePost, QueriesIn.mono hUV _ h.finish⟩

private theorem queriesIn_pqPrimToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface Γ t} (h : QueriesIn TightPTag c) :
    QueriesIn TightAuthPTag (pqPrimToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem queriesIn_pqSigDdhToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t} (h : QueriesIn TightSigDdhTag c) :
    QueriesIn TightAuthSigDdhTag (pqSigDdhToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

macro "qin_tight" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals decide))

syntax "qin_tight_h" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| qin_tight_h [$ls,*]) => `(tactic| (
    qin_tac [$ls,*, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
    all_goals decide))

/-! ### 4a. `KeyInd` hoisted reductions (`sig`, `gdh`, `shcr`) -/

section KeyInd

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)

variable (S : Setup) (b : QueryBudget)

theorem sigKH_toAuth_inRange :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (sigKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn_mono (fun _ => tightAuthSigDdhTag_inRange)
    ⟨queriesIn_pqSigDdhToAuthC (by qin_tight), queriesIn_pqSigDdhToAuthC (by qin_tight),
     queriesIn_pqSigDdhToAuthC (by qin_tight)⟩

private theorem gdhKH_init_tight : QueriesIn TightSigDdhTag (fgKeyInd1KeyGapDhKindAtomicProgH S b).init := by
  qin_tight
private theorem gdhKH_handle_tight : QueriesIn TightSigDdhTag (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle := by
  qin_tight
private theorem gdhKH_finish_tight : QueriesIn TightSigDdhTag (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish := by
  qin_tight

theorem gdhKH_toAuth_inRange :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (fgKeyInd1KeyGapDhKindAtomicProgH S b)) :=
  redQueriesIn_mono (fun _ => tightAuthSigDdhTag_inRange)
    ⟨queriesIn_pqSigDdhToAuthC (gdhKH_init_tight S b),
     queriesIn_pqSigDdhToAuthC (gdhKH_handle_tight S b),
     queriesIn_pqSigDdhToAuthC (gdhKH_finish_tight S b)⟩

private theorem shcrKH_init_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).init := by qin_tight
private theorem shcrKH_pre_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).handlePre := by qin_tight
private theorem shcrKH_cd_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).chDone := by qin_tight
private theorem shcrKH_res_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).resume := by qin_tight
private theorem shcrKH_post_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).handlePost := by qin_tight
private theorem shcrKH_fin_tight : QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).finish := by qin_tight

theorem shcrKH_toAuth_inRange :
    RedQueriesIn2 (AuthPTagInRange tightWidths)
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn2_mono (fun _ => tightAuthPTag_inRange)
    ⟨queriesIn_pqPrimToAuthC (shcrKH_init_tight S b), queriesIn_pqPrimToAuthC (shcrKH_pre_tight S b),
     queriesIn_pqPrimToAuthC (shcrKH_cd_tight S b), queriesIn_pqPrimToAuthC (shcrKH_res_tight S b),
     queriesIn_pqPrimToAuthC (shcrKH_post_tight S b), queriesIn_pqPrimToAuthC (shcrKH_fin_tight S b)⟩

end KeyInd

/-! ### 4b. `Auth` hoisted `sig`, `gdh`, `shcr`, and `cpa` reductions -/

section AuthSigGdhShcrCpa

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH shcrAuth1KeyKindProgH)

variable (S : Setup) (b : QueryBudget)

theorem a1s2H_inRange : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1s2KindProgH S b) :=
  redQueriesIn_mono (fun _ => tightAuthSigDdhTag_inRange) ⟨by qin_tight, by qin_tight, by qin_tight⟩

theorem a1g2H_inRange : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2KindProgH S b) :=
  redQueriesIn_mono (fun _ => tightAuthSigDdhTag_inRange) ⟨by qin_tight, by qin_tight, by qin_tight⟩

private theorem shcrAH_pre_tight : QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).handlePre := by qin_tight
private theorem shcrAH_res_tight : QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).resume := by qin_tight
private theorem shcrAH_post_tight : QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).handlePost := by qin_tight

private theorem shcrAH_tight : RedQueriesIn2 TightAuthPTag (shcrAuth1KeyKindProgH S b) :=
  ⟨by qin_tight, shcrAH_pre_tight S b, by qin_tight, shcrAH_res_tight S b,
   shcrAH_post_tight S b, by qin_tight⟩

theorem shcrAH_inRange : RedQueriesIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => tightAuthPTag_inRange) (shcrAH_tight S b)

theorem shcrAH_max32768 : RedQueriesIn2 (AuthPTagMax 32768) (shcrAuth1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => tightAuthPTag_max32768) (shcrAH_tight S b)

private theorem cpaH_pre_tight : QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).handlePre := by qin_tight
private theorem cpaH_post_tight : QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).handlePost := by qin_tight

theorem cpaH_inRange : RedQueriesIn2 (AuthPTagInRange tightWidths) (aeadCpa1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => tightAuthPTag_inRange)
    ⟨by qin_tight, cpaH_pre_tight S b, by qin_tight, by qin_tight, cpaH_post_tight S b, by qin_tight⟩

end AuthSigGdhShcrCpa

/-! ### 4c. `Auth` hoisted PRF reductions (`ck`, `mk`) -/

section AuthPrf

open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext recvQTy authHybridStateTy idealShadowTy recvFinishTagTy recvFinishResTy preKeyMsgTy
   preparedAuthRecvTy drKeyTy prfMkCoreTy authMkSaltCacheTy msgKeysTy prepareAuthHybridRecvHC
   recvFinishTagRunC finishAuthRecvCkC finishAuthRecvMkC finishRecvUnmatchedMkPreC v bindV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (authMkRecvPreKB authMkSendPreKB prfCk1KeyKindProgH prfCkKindHandleC prfMkKindHandleC
   prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
  (ckRecvArm ckSendArm mkOnlineArm)

private abbrev PAuTight : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e, QueriesIn TightAuthPTag (tlAuthPrim.mapQuery (Γ := Γ') g e)

private abbrev PMkTight : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e, QueriesIn TightPrfMkTag
    (tlPrfMk.mapQuery (Γ := Γ') (Sum.inl g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) e)

section RecvTightHelpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

private theorem auH_prep_tight (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PAuTight (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem mkH_prep_tight (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkTight (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem au_rft_tight (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PAuTight (recvFinishTagRunC S K tag res?) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem mk_rft_tight (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PMkTight (recvFinishTagRunC S K tag res?) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem au_finCk_tight (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PAuTight (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p) := by
  qin_tight_h [au_rft_tight]

private theorem mk_finMk_tight (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PMkTight (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks) := by
  qin_tight_h [mk_rft_tight]

private theorem mk_finUnm_tight (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy)
    (prep : Var Γ₃ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rSlot rc' : Expr pqxdhOps Δ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkTight
      (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc') := by
  qin_tight_h [mk_rft_tight]

end RecvTightHelpers

variable (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

private theorem ckH_send_tight (opk : Bool) : QueriesIn TightAuthPTag (ckSendArm S F opk) := by
  qin_tight

private theorem ckH_recv_tight (opk : Bool) : QueriesIn TightAuthPTag (ckRecvArm S F opk) := by
  qin_tight_h [auH_prep_tight, au_rft_tight, au_finCk_tight]

theorem ckH_inRange : RedQueriesIn (AuthPTagInRange tightWidths) (prfCk1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => tightAuthPTag_inRange)
    ⟨by qin_tight, by
      unfold prfCk1KeyKindProgH prfCkKindHandleC
      refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (ckH_send_tight S _ true) (ckH_send_tight S _ false)
        (ckH_recv_tight S _ true) (ckH_recv_tight S _ false) ?_ ?_ ?_ ?_ <;> qin_tight,
     by qin_tight⟩

private theorem mkH_send_tight (opk : Bool) :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro opk core x sh)) := by
  qin_tight

private theorem mkH_recv_tight (opk : Bool) :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh =>
        bindV (authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r =>
        .ret (.pair (v r) (v sh)))) := by
  qin_tight_h [mkH_prep_tight, mk_rft_tight, mk_finUnm_tight, mk_finMk_tight]

theorem mkH_tight : RedQueriesIn TightPrfMkTag (prfMsgKeys1KeyKindProgH S b) :=
  ⟨by qin_tight, by
    unfold prfMsgKeys1KeyKindProgH prfMkKindHandleC
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (mkH_send_tight S _ true) (mkH_send_tight S _ false)
      (mkH_recv_tight S _ true) (mkH_recv_tight S _ false) ?_ ?_ ?_ ?_ <;> qin_tight,
   by qin_tight⟩

end AuthPrf

end PqxdhTightQueriesIn

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
