/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryCost  -- proof-setup: allow-public-import liftRed_totalCost_le_add/ovC appear in pureToSessOps cost bounds
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import reSampI/reSampR/unifSampR/atomicBaseRand appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSess  -- proof-setup: allow-public-import WireBijIso/LiftCompileJ/OpQuerySessBij/HeadlineRAM appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq appears in public ReSamp theorem signatures

/-!
# Lift-and-compile onto Session wires with `ptStbl`, `noStbl` (`atomicPureOps`), and 1-stage `runCoin`

Untrusted, proofs only. Provides:
1. Zero-overhead `Ops.inl` and `atomicPureOps → atomicSessionOps` embedding (`inlOpsRed`,
   `pureToSessOps`, `liftRed_pureToSessOps_totalCost_le`).
2. Assumption target (`unifSpec + W`) with `sessTblL` + `ptStbl` (`sessPtIface`, `sessPtWireBij`,
   `ansOK_sessPt_simAdv`) and `noStbl` (`ansOK_sessBase_simAdv`).
3. Coin target (`coinOnlyIface ℓ Pt → unifSpec + sessPrimSpec ℓ Pt`) with `ptStblC`.
4. Base-sampler narrowing (`withBaseSmp`, `dropSamplePtC`, `liftSessBaseRed`,
   `liftSessCoinBaseRed`) and macro-free `reSampR` `WireBij` / `ExtCodeC` bridges.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (AdvRedOK SessPrimArgs advWire)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec CanonBitCodec GameWireCodec LawfulBitCodec RAMHandleChainHaltsWithin
  RAMMacros)
open MainSecurity.RAMBound (ramBudget ramTime)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicSpqrKemOp AtomicSymOp AtomicUnifBase Comp
  CostedReduction Env Expr GameCodec Iface Ops Sig Ty UniformSamplerTag Var atomicBaseSamplers
  atomicCurveCheckOps atomicFig8Ops atomicFsOps atomicGroupOps atomicPtDecOps atomicPtEncOps
  atomicPureOps atomicSamplers atomicSessionOps atomicSig atomicSpqrKemOps atomicSymOps
  coinOnlyIface handlerImpl unifSamplers)
open SessionPrim (SessPrimQuery isSessPrimSample sessPrimImpl sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (AnsOK OpQTbl SampQTbl TEmbed WireBij guardQ
  liftC liftE liftRed liftRed_totalCost_le_add ovC ovE ovE_of_qFree ovG qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (PrimDet TblOK grpIn grpInv grpInv_grpIn
  grpOut grpOutInv grpOutInv_grpOut grpOut_grpOutInv grpIn_grpInv noStbl sessIface
  sessTbl sessTblL sessTbl_ok sessWireBij spqrIn spqrInv spqrIn_spqrInv spqrInv_spqrIn
  spqrOut spqrOutInv spqrOutInv_spqrOut spqrOut_spqrOutInv symIn symIn_symInv symInv symInv_symIn
  symOut symOutInv symOutInv_symOut symOut_symOutInv)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_bounded)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij)

namespace Computational.Proofs.WordRAM.Session.LiftCompileSessPt

/-! ## 1. Zero-overhead `Ops.inl` and `atomicPureOps → atomicSessionOps` embedding -/

section InlOps

variable {S : Sig} {O₁ O₂ : Ops S}

/-- Embed a pure expression over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsE : {Γ : List (Ty S)} → {t : Ty S} → Expr O₁ Γ t → Expr (Ops.sum O₁ O₂) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (inlOpsE a) (inlOpsE b)
  | _, _, .sub a b => .sub (inlOpsE a) (inlOpsE b)
  | _, _, .mulK k a => .mulK k (inlOpsE a)
  | _, _, .divK k a => .divK k (inlOpsE a)
  | _, _, .modK k a => .modK k (inlOpsE a)
  | _, _, .lt a b => .lt (inlOpsE a) (inlOpsE b)
  | _, _, .eqN a b => .eqN (inlOpsE a) (inlOpsE b)
  | _, _, .not a => .not (inlOpsE a)
  | _, _, .and a b => .and (inlOpsE a) (inlOpsE b)
  | _, _, .ite c a b => .ite (inlOpsE c) (inlOpsE a) (inlOpsE b)
  | _, _, .pair a b => .pair (inlOpsE a) (inlOpsE b)
  | _, _, .fst a => .fst (inlOpsE a)
  | _, _, .snd a => .snd (inlOpsE a)
  | _, _, .inl a => .inl (inlOpsE a)
  | _, _, .inr a => .inr (inlOpsE a)
  | _, _, .none => .none
  | _, _, .some a => .some (inlOpsE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsE e) (inlOpsE n) (inlOpsE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsE e) (inlOpsE l) (inlOpsE r)
  | _, _, .letE e b => .letE (inlOpsE e) (inlOpsE b)
  | _, _, .op o a => .op (Sum.inl o) (inlOpsE a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (inlOpsE x) (inlOpsE l)
  | _, _, .len l => .len (inlOpsE l)
  | _, _, .take n l => .take (inlOpsE n) (inlOpsE l)
  | _, _, .appendL K a b => .appendL K (inlOpsE a) (inlOpsE b)
  | _, _, .findB K l p => .findB K (inlOpsE l) (inlOpsE p)
  | _, _, .anyB K l p => .anyB K (inlOpsE l) (inlOpsE p)
  | _, _, .mapB K l f => .mapB K (inlOpsE l) (inlOpsE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsE l) (inlOpsE z) (inlOpsE f)
  | _, _, .tconst a => .tconst (inlOpsE a)
  | _, _, .tget m i => .tget (inlOpsE m) (inlOpsE i)
  | _, _, .tset m i a => .tset (inlOpsE m) (inlOpsE i) (inlOpsE a)

theorem inlOpsE_eval {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    (inlOpsE (O₂ := O₂) e).eval ρ = e.eval ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [inlOpsE, Expr.eval, ih ρ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => simp only [inlOpsE, Expr.eval, iha ρ, ihb ρ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [inlOpsE, Expr.eval, ihc ρ, iha ρ, ihb ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [inlOpsE, Expr.eval, ihe ρ]
    cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [inlOpsE, Expr.eval, ihe ρ]
    cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | letE e _ ihe ihb => simp only [inlOpsE, Expr.eval, ihe ρ, ihb (.cons (e.eval ρ) ρ)]
  | op o _ ih => exact congrArg (O₁.eval o) (ih ρ)
  | findB _ _ p ihl ihp | anyB _ _ p ihl ihp | mapB _ _ p ihl ihp =>
    have hp : (fun x => (inlOpsE (O₂ := O₂) p).eval (.cons x ρ)) = fun x => p.eval (.cons x ρ) :=
      funext fun x => ihp (.cons x ρ)
    simp only [inlOpsE, Expr.eval, ihl ρ, hp]
  | foldrB _ _ _ f ihl ihz ihf =>
    have hf : (fun x acc => (inlOpsE (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
        fun x acc => f.eval (.cons x (.cons acc ρ)) :=
      funext fun x => funext fun acc => ihf (.cons x (.cons acc ρ))
    simp only [inlOpsE, Expr.eval, ihl ρ, ihz ρ, hf]

theorem inlOpsE_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    (inlOpsE (O₂ := O₂) e).cost = e.cost := by
  induction e <;> simp_all [inlOpsE, Expr.cost, Ops.sum]

/-- Embed a computation over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsC {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O₁ I Γ t → Comp (Ops.sum O₁ O₂) I Γ t
  | _, _, .ret e => .ret (inlOpsE e)
  | _, _, .bind c k => .bind (inlOpsC c) (inlOpsC k)
  | _, _, .ite b c d => .ite (inlOpsE b) (inlOpsC c) (inlOpsC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsE e) (inlOpsC n) (inlOpsC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsE e) (inlOpsC l) (inlOpsC r)
  | _, _, .sample s e => .sample s (inlOpsE e)
  | _, _, .query g e => .query g (inlOpsE e)
  | _, _, .iter n e body => .iter n (inlOpsE e) (inlOpsC body)
  | _, _, .findM K l p => .findM K (inlOpsE l) (inlOpsC p)
  | _, _, .anyM K l p => .anyM K (inlOpsE l) (inlOpsC p)
  | _, _, .mapM K l f => .mapM K (inlOpsE l) (inlOpsC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsE l) (inlOpsC p) (inlOpsE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsE l) (inlOpsE z) (inlOpsC f)

theorem inlOpsC_eval {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O₁ I Γ t) (ρ : Env Γ) :
    (inlOpsC (O₂ := O₂) c).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | sample _ _ => simp only [inlOpsC, Comp.eval, inlOpsE_eval]
  | query _ e => dsimp only [inlOpsC, Comp.eval]; rw [inlOpsE_eval e ρ]
  | bind _ _ ihc ihk => simp only [inlOpsC, Comp.eval, ihc ρ]; exact bind_congr fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]
    cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihl ihr =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]
    cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih | mapM _ _ b ih | consumeFirstM _ _ b _ ih =>
    have hb : (fun x => (inlOpsC (O₂ := O₂) b).eval (.cons x ρ)) = fun x => b.eval (.cons x ρ) :=
      funext fun x => ih (.cons x ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hb]
  | foldM _ _ _ f ih =>
    have hf : (fun x acc => (inlOpsC (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
        fun x acc => f.eval (.cons x (.cons acc ρ)) :=
      funext fun x => funext fun acc => ih (.cons x (.cons acc ρ))
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hf]

theorem inlOpsC_cost {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O₁ I Γ t) :
    (inlOpsC (O₂ := O₂) c).cost = c.cost := by
  induction c <;> simp_all [inlOpsC, Comp.cost, inlOpsE_cost]

/-- Embed a single-stage `CostedReduction` over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsRed {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) :
    CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out where
  σ := R.σ
  init := inlOpsC R.init
  handle := inlOpsC R.handle
  finish := inlOpsC R.finish

theorem inlOpsRed_eval {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (inlOpsRed (O₂ := O₂) R).eval A x = R.eval A x := by
  have himpl : (inlOpsRed (O₂ := O₂) R).impl = R.impl := by
    funext q
    cases q with
    | inl _ => rfl
    | inr _ => ext s; simp only [CostedReduction.impl, handlerImpl, inlOpsRed, inlOpsC_eval]
  rw [CostedReduction.eval, CostedReduction.eval, himpl]
  dsimp only [inlOpsRed]
  rw [inlOpsC_eval]
  exact bind_congr fun _ => bind_congr fun _ => inlOpsC_eval R.finish _

theorem inlOpsRed_totalCost {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) (q : ℕ) :
    (inlOpsRed (O₂ := O₂) R).totalCost q = R.totalCost q := by
  simp only [CostedReduction.totalCost, inlOpsRed, inlOpsC_cost]

/-- Embed an `atomicPureOps` reduction into `atomicSessionOps` (four left-injections). -/
@[expose] def pureToSessOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out :=
  inlOpsRed (inlOpsRed (inlOpsRed (inlOpsRed R)))

theorem pureToSessOps_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (pureToSessOps C K Dh encPt encT decT lam R).eval A x = R.eval A x := by
  simp only [pureToSessOps, inlOpsRed_eval]

theorem pureToSessOps_totalCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) (q : ℕ) :
    (pureToSessOps C K Dh encPt encT decT lam R).totalCost q = R.totalCost q := by
  simp only [pureToSessOps, inlOpsRed_totalCost]

/-- Lifting `pureToSessOps R` under `sessTbl` adds **zero** `totalCost` overhead. -/
theorem liftRed_pureToSessOps_totalCost_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} {stbl : SampQTbl I T'}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
        (pureToSessOps C K Dh encPt encT decT lam R)).totalCost q ≤
      R.totalCost q := by
  let tbl := sessTbl ℓ Pt pe C K Dh encPt encT decT lam
  have h0 : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicPureOps ℓ Pt) I Δ u),
      ovC tbl (inlOpsC (inlOpsC (inlOpsC (inlOpsC c)))) = 0 := fun c => by
    have hq : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} {u' : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicPureOps ℓ Pt) Δ' u'),
        qFree tbl (inlOpsE (inlOpsE (inlOpsE (inlOpsE e)))) = true := by
      intro Δ' u' e
      induction e with
      | op _ _ ih => exact ih
      | _ => simp_all [inlOpsE, qFree]
    have hoe : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} {u' : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicPureOps ℓ Pt) Δ' u'),
        ovE tbl (inlOpsE (inlOpsE (inlOpsE (inlOpsE e)))) = 0 := fun e => ovE_of_qFree _ (hq e)
    induction c <;> simp_all [inlOpsC, ovC, ovG]
  refine (liftRed_totalCost_le_add (I := I) (E := Emb) (tbl := tbl) (stbl := stbl)
    (pureToSessOps C K Dh encPt encT decT lam R) q).trans ?_
  rw [pureToSessOps_totalCost]
  dsimp only [pureToSessOps, inlOpsRed]
  rw [h0 R.init, h0 R.handle, h0 R.finish]
  omega

end InlOps

/-! ## 2. Shared helpers and `atomicSessionOps` tabled-op positivity -/

section Helpers

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ
      (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

/-- Every operator tabled by `sessTbl` has positive `atomicSessionOps` step cost (`≥ 1`). -/
theorem atomicSessionOps_tabled_cost_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (ho : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true) :
    1 ≤ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o := by
  rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch ho
  · simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicPtEncOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicSymOps, AtomicSymOp.cost, Ops.sum]
    all_goals omega
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicGroupOps, AtomicGroupOp.cost, Ops.sum]
  · simp [atomicSessionOps, atomicPtDecOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicSpqrKemOps, AtomicSpqrKemOp.cost, Ops.sum]

theorem primDet_simAdv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) :
    PrimDet ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam (P.simAdv W) := by
  rintro ⟨o, x⟩ hq
  cases o <;>
    simp_all [TEmbed.primL, SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl, isSessPrimSample]

end Helpers

/-! ## 3. Assumption target (`unifSpec + W`) with `sessTblL` + `ptStbl` -/

section SessPtAdv

/-- View an interface over `atomicSig ℓ Pt` with sampler table fixed to `atomicSamplers ℓ Pt`. -/
@[expose, reducible] def withAtomicSmp {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicSamplers ℓ Pt }

/-- Sampler-as-query table routing `.base .pt` on `atomicSamplers ℓ Pt` to `⟨.samplePt, ()⟩`. -/
@[expose] def ptStbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    SampQTbl (withAtomicSmp I) (unifSpec + (sessPrimSpec ℓ Pt + W))
  | UniformSamplerTag.base .pt => some
      { q := fun _ => .inr (.inl ⟨.samplePt, ()⟩), dec := fun _ a => a }
  | .bool | .index _ | .base .bv128 | .base .bv256 | .base .bv512 => none

private theorem ptStbl_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {s : UniformSamplerTag AtomicUnifBase}
    (h : (ptStbl ℓ Pt W I s).isSome = true) : s = .base .pt := by
  rcases s with _ | _ | (_ | _ | _ | _)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rfl

/-- The lifted Session interface with `sessTblL` and `ptStbl`. -/
abbrev sessPtIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)

section Bij

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireBij W I)

@[expose] def sessPtToQ : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote →
    SessPrimQuery ℓ Pt ⊕ ιW
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, x => .inl ⟨.ptEnc, x⟩
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, x => .inl ⟨.sym o, symIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, x => .inl ⟨.grp o, grpIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, x => .inl ⟨.ptDec, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, x => .inl ⟨.curve .decEncCheck, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, x =>
      .inl ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | Sum.inl ⟨.inr o, _⟩, x => .inl ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => .inl ⟨.samplePt, ()⟩
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => .inr (hI.toQ g x)

@[expose] def sessPtOfQ : SessPrimQuery ℓ Pt ⊕ ιW →
    Σ g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote
  | .inl ⟨.sym o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩, symInv ℓ Pt o x⟩
  | .inl ⟨.grp o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inr o)), rfl⟩, grpInv ℓ Pt o x⟩
  | .inl ⟨.spqr o, x⟩ => ⟨Sum.inl ⟨.inr o, rfl⟩, spqrInv ℓ Pt o x⟩
  | .inl ⟨.ptEnc, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩, x⟩
  | .inl ⟨.ptDec, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩, x⟩
  | .inl ⟨.curve .decEncCheck, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩, x⟩
  | .inl ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
      ⟨Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩, x⟩
  | .inl ⟨.samplePt, ()⟩ => ⟨Sum.inr (Sum.inl ⟨.base .pt, rfl⟩), ()⟩
  | .inr w => ⟨Sum.inr (Sum.inr (hI.ofQ w).1), (hI.ofQ w).2⟩

@[expose] def sessPtAnsBack : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    (x : ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) →
    (sessPrimSpec ℓ Pt + W) (sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI g x) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => id
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => symOut ℓ Pt o
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => grpOut ℓ Pt o
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => id
  | Sum.inl ⟨.inr o, _⟩, _ => spqrOut ℓ Pt o
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => id
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => hI.ansBack g x

@[expose] def sessPtAnsFwd : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    (x : ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote →
    (sessPrimSpec ℓ Pt + W) (sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI g x)
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => id
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => symOutInv ℓ Pt o
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => grpOutInv ℓ Pt o
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => id
  | Sum.inl ⟨.inr o, _⟩, _ => spqrOutInv ℓ Pt o
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => id
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => hI.ansFwd g x

set_option hygiene false in
local macro "sessPt_split" : tactic =>
  `(tactic| rintro (⟨(((_ | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨s, h⟩ | g))

/-- **`WireBij (sessPrimSpec ℓ Pt + W)` for `sessPtIface`.** -/
@[expose] def sessPtWireBij :
    WireBij (sessPrimSpec ℓ Pt + W) (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) where
  toQ := sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI
  enc_eq := by
    sessPt_split <;> try (intro _; rfl)
    · exact fun _ => nomatch h
    · obtain rfl := ptStbl_eq h; intro _; rfl
    · intro x
      change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g x) = _
      rw [hI.enc_eq g x]; rfl
  ofQ := sessPtOfQ ℓ Pt W C K Dh encPt encT decT lam I hI
  ofQ_toQ := by
    sessPt_split <;> try (intro _; rfl)
    · exact fun _ => nomatch h
    · intro x; exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
    · obtain rfl := ptStbl_eq h; rintro ⟨⟩; rfl
    · intro x
      exact congrArg
        (fun p : Σ g₀ : I.Tag, (I.dom g₀).denote =>
          (⟨Sum.inr (Sum.inr p.1), p.2⟩ :
            Σ g' : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
              ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g').denote))
        (hI.ofQ_toQ g x)
  toQ_ofQ := by
    rintro (⟨(o | o | o | _ | _ | (_ | _) | _), x⟩ | w) <;> try rfl
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x))
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x))
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (spqrIn_spqrInv ℓ Pt o x))
    · exact congrArg Sum.inr (hI.toQ_ofQ w)
  ansBack := sessPtAnsBack ℓ Pt W C K Dh encPt encT decT lam I hI
  dec_heq := by
    sessPt_split <;> try (intro _; exact HEq.rfl)
    · exact fun _ => nomatch h
    · obtain rfl := ptStbl_eq h; intro _; exact HEq.rfl
    · intro x
      exact TEmbed.mid_heq (I.enc g x) (hI.toQ g x) (hI.enc_eq g x) (I.dec g x)
        (hI.ansBack g x) (hI.dec_heq g x)
  ansFwd := sessPtAnsFwd ℓ Pt W C K Dh encPt encT decT lam I hI
  back_fwd := by
    sessPt_split <;> try (intro _ _; rfl)
    · exact fun _ _ => nomatch h
    · intro _ b; exact symOut_symOutInv ℓ Pt o b
    · intro _ b; exact grpOut_grpOutInv ℓ Pt o b
    · intro _ b; exact spqrOut_spqrOutInv ℓ Pt o b
    · obtain rfl := ptStbl_eq h; intro _ _; rfl
    · intro x b; exact hI.back_fwd g x b
  fwd_back := by
    sessPt_split <;> try (intro _ _; rfl)
    · exact fun _ _ => nomatch h
    · intro _ a; exact symOutInv_symOut ℓ Pt o a
    · intro _ a; exact grpOutInv_grpOut ℓ Pt o a
    · intro _ a; exact spqrOutInv_spqrOut ℓ Pt o a
    · obtain rfl := ptStbl_eq h; intro _ _; rfl
    · intro x a; exact hI.fwd_back g x a

end Bij

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblL` + `ptStbl` under `P.simAdv W`**. -/
theorem ansOK_sessPt_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    AnsOK (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I)
      (P.simAdv W) where
  emb i := by rcases i with _ | _ <;> simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := TblOK.ansOp (sessTbl_ok (primDet_simAdv P W))
  samp s hs _ := by
    obtain rfl := ptStbl_eq hs
    dsimp only [ptStbl, Option.get, SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl,
      Iface.liftP, withAtomicSmp, atomicSamplers, unifSamplers, AtomicUnifBase.sort]
    have hf : (fun n => I.fwdU n : QueryImpl unifSpec (OracleComp (unifSpec + W))) =
        fun n => (liftM ((unifSpec + W).query (.inl n)) :
          OracleComp (unifSpec + W) (unifSpec.Range n)) := funext hIU
    rw [hf, simulateQ_inl_eq_liftM]
    simp

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblL` + `noStbl` under `P.simAdv W`**. -/
theorem ansOK_sessBase_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (noStbl I)
      (P.simAdv W) where
  emb i := by rcases i with _ | _ <;> simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := TblOK.ansOp (sessTbl_ok (primDet_simAdv P W))
  samp _ hs := nomatch hs

end SessPtAdv

/-! ## 4. 1-Stage coin target (`coinOnlyIface ℓ Pt` → `unifSpec + sessPrimSpec ℓ Pt`) -/

section SessPtCoin

/-- Coins as the left summand of `unifSpec + P`. -/
@[expose] def coinEmb {ιP : Type} (P : OracleSpec ιP) : TEmbed unifSpec (unifSpec + P) where
  emb u := .inl u
  cast _ a := a

/-- `P` as the right summand of `unifSpec + P`. -/
@[expose] def primEmbR {ιP : Type} (P : OracleSpec ιP) : TEmbed P (unifSpec + P) where
  emb q := .inr q
  cast _ a := a

/-- `sessTbl` through `primEmbR (sessPrimSpec ℓ Pt)`. -/
abbrev sessTblC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) :
    OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (unifSpec + sessPrimSpec ℓ Pt) :=
  sessTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C K Dh encPt encT decT lam

/-- Sampler-as-query table on `coinOnlyIface ℓ Pt` routing `.base .pt` to `.inr ⟨.samplePt, ()⟩`. -/
@[expose] def ptStblC (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampQTbl (coinOnlyIface ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt)
  | UniformSamplerTag.base .pt => some { q := fun _ => .inr ⟨.samplePt, ()⟩, dec := fun _ a => a }
  | .bool | .index _ | .base .bv128 | .base .bv256 | .base .bv512 => none

private theorem ptStblC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {s : UniformSamplerTag AtomicUnifBase}
    (h : (ptStblC ℓ Pt s).isSome = true) : s = .base .pt := by
  rcases s with _ | _ | (_ | _ | _ | _)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rfl

/-- The lifted coin-target interface over `unifSpec + sessPrimSpec ℓ Pt`. -/
abbrev sessCoinPtIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  withOpQ (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)

section CoinBij

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

@[expose] def sessCoinPtToQ :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote →
    SessPrimQuery ℓ Pt
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, x => ⟨.ptEnc, x⟩
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, x => ⟨.sym o, symIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, x => ⟨.grp o, grpIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, x => ⟨.ptDec, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, x => ⟨.curve .decEncCheck, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, x => ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | Sum.inl ⟨.inr o, _⟩, x => ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => ⟨.samplePt, ()⟩
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

@[expose] def sessCoinPtOfQ : SessPrimQuery ℓ Pt →
    Σ g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag,
      ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote
  | ⟨.sym o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩, symInv ℓ Pt o x⟩
  | ⟨.grp o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inr o)), rfl⟩, grpInv ℓ Pt o x⟩
  | ⟨.spqr o, x⟩ => ⟨Sum.inl ⟨.inr o, rfl⟩, spqrInv ℓ Pt o x⟩
  | ⟨.ptEnc, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩, x⟩
  | ⟨.ptDec, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩, x⟩
  | ⟨.curve .decEncCheck, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩, x⟩
  | ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
      ⟨Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩, x⟩
  | ⟨.samplePt, ()⟩ => ⟨Sum.inr (Sum.inl ⟨.base .pt, rfl⟩), ()⟩

@[expose] def sessCoinPtAnsBack :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    (x : ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote) →
    sessPrimSpec ℓ Pt (sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam g x) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).cod g).denote
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => id
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => symOut ℓ Pt o
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => grpOut ℓ Pt o
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => id
  | Sum.inl ⟨.inr o, _⟩, _ => spqrOut ℓ Pt o
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => id
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

@[expose] def sessCoinPtAnsFwd :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    (x : ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).cod g).denote →
    sessPrimSpec ℓ Pt (sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam g x)
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => id
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => symOutInv ℓ Pt o
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => grpOutInv ℓ Pt o
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => id
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => id
  | Sum.inl ⟨.inr o, _⟩, _ => spqrOutInv ℓ Pt o
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => id
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ | Sum.inr (Sum.inl ⟨.index _, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

set_option hygiene false in
local macro "sessCoinPt_split" : tactic =>
  `(tactic| rintro (⟨(((_ | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨s, h⟩ | g))

/-- **`WireBij (sessPrimSpec ℓ Pt)` for `sessCoinPtIface`.** -/
@[expose] def sessCoinPtWireBij :
    WireBij (sessPrimSpec ℓ Pt) (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) where
  toQ := sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam
  enc_eq := by
    sessCoinPt_split <;> try (intro _; rfl)
    · exact fun _ => nomatch h
    · obtain rfl := ptStblC_eq h; intro _; rfl
    · exact nomatch g
  ofQ := sessCoinPtOfQ ℓ Pt C K Dh encPt encT decT lam
  ofQ_toQ := by
    sessCoinPt_split <;> try (intro _; rfl)
    · exact fun _ => nomatch h
    · intro x; exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
    · obtain rfl := ptStblC_eq h; rintro ⟨⟩; rfl
    · exact nomatch g
  toQ_ofQ := by
    rintro ⟨(o | o | o | _ | _ | (_ | _) | _), x⟩ <;> try rfl
    · exact congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (spqrIn_spqrInv ℓ Pt o x)
  ansBack := sessCoinPtAnsBack ℓ Pt C K Dh encPt encT decT lam
  dec_heq := by
    sessCoinPt_split <;> try (intro _; exact HEq.rfl)
    · exact fun _ => nomatch h
    · obtain rfl := ptStblC_eq h; intro _; exact HEq.rfl
    · exact nomatch g
  ansFwd := sessCoinPtAnsFwd ℓ Pt C K Dh encPt encT decT lam
  back_fwd := by
    sessCoinPt_split <;> try (intro _ _; rfl)
    · exact fun _ _ => nomatch h
    · intro _ b; exact symOut_symOutInv ℓ Pt o b
    · intro _ b; exact grpOut_grpOutInv ℓ Pt o b
    · intro _ b; exact spqrOut_spqrOutInv ℓ Pt o b
    · obtain rfl := ptStblC_eq h; intro _ _; rfl
    · exact nomatch g
  fwd_back := by
    sessCoinPt_split <;> try (intro _ _; rfl)
    · exact fun _ _ => nomatch h
    · intro _ a; exact symOutInv_symOut ℓ Pt o a
    · intro _ a; exact grpOutInv_grpOut ℓ Pt o a
    · intro _ a; exact spqrOutInv_spqrOut ℓ Pt o a
    · obtain rfl := ptStblC_eq h; intro _ _; rfl
    · exact nomatch g

end CoinBij

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

omit [BitCodec Pt] [Inhabited Pt] in
theorem primDet_simCoin (P : SessPrimArgs ℓ Pt) :
    PrimDet ℓ Pt (primEmbR (sessPrimSpec ℓ Pt))
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam P.simCoin := by
  rintro ⟨o, x⟩ hq
  cases o <;>
    simp_all [primEmbR, SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl, isSessPrimSample]

private theorem simulateQ_coinOnly_fwdU_eq (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    {α : Type} (p : ProbComp α) :
    simulateQ (fun n => (coinOnlyIface ℓ Pt).fwdU n) p = p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblC` + `ptStblC` under `P.simCoin`**. -/
theorem ansOK_sessCoinPt_simCoin (P : SessPrimArgs ℓ Pt) :
    AnsOK (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStblC ℓ Pt)
      P.simCoin where
  emb _ := by simp [coinEmb, SessPrimArgs.simCoin]
  op := TblOK.ansOp (sessTbl_ok (primDet_simCoin P))
  samp s hs _ := by
    obtain rfl := ptStblC_eq hs
    dsimp only [ptStblC, Option.get, SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl,
      Iface.liftP, coinOnlyIface, atomicSamplers, unifSamplers, AtomicUnifBase.sort]
    rw [simulateQ_coinOnly_fwdU_eq ℓ Pt]
    simp

end SessPtCoin

/-! ## 5. Base-sampler narrowing (`withBaseSmp`) and macro-free `reSampR` bridges -/

section ReSampBridges

/-- View an interface over `atomicSig ℓ Pt` with sampler table narrowed to `atomicBaseSamplers`. -/
@[expose, reducible] def withBaseSmp {ℓ : ℕ} {Pt : Type} {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicBaseSamplers ℓ Pt }

/-- `true` iff `c` contains no `.sample s` node with `bad s = true`. -/
@[expose] def noSamp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    (bad : J.smp.Samp → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O J Γ t → Bool
  | _, _, .ret _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noSamp bad c && noSamp bad k
  | _, _, .sample s _ => !bad s
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noSamp bad b

private theorem noSamp_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O J Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp_all [Comp.renameM, noSamp]

private theorem noSamp_guardQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {ι' : Type} {T' : OracleSpec ι'} (bad : J.smp.Samp → Bool)
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O J Γ t)
    (hc : noSamp bad c = true) :
    noSamp bad (guardQ tbl e c) = true := by
  unfold guardQ; split_ifs <;> [rfl; exact hc]

private theorem noSamp_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftE I Emb tbl stbl e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true h)]; simp only [noSamp, ih, Bool.and_self]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact noSamp_guardQ bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
  | _ =>
    exact noSamp_guardQ bad tbl _ _
      (by simp_all only [noSamp, Comp.wk1, Comp.wk2, noSamp_renameM, Bool.and_self])

private theorem noSamp_liftC {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    (hbad : ∀ s : I.smp.Samp, bad s = true → (stbl s).isSome = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftC I Emb tbl stbl c) = true := by
  induction c with
  | ret e => exact noSamp_liftE I Emb tbl stbl bad e
  | bind _ _ ih1 ih2 => simp only [liftC, noSamp, ih1, ih2, Bool.and_self]
  | sample s e =>
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;> simp [hq, noSamp, noSamp_liftE]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      have hb : bad s = false := Bool.eq_false_iff.mpr fun h => hs (hbad s h)
      by_cases hq : qFree tbl e = true <;> simp [hq, noSamp, noSamp_liftE, hb]
  | query _ e =>
    simp only [liftC]
    by_cases hq : qFree tbl e = true <;> simp [hq, noSamp, noSamp_liftE]
  | _ =>
    simp only [liftC]
    split_ifs <;>
      simp_all only [noSamp, Comp.wk1, noSamp_renameM, noSamp_liftE, Bool.and_self]

/-- Predicate selecting the `.base .pt` tag of `atomicSamplers`. -/
@[expose] def isSamplePt : UniformSamplerTag AtomicUnifBase → Bool
  | .base .pt => true
  | .bool | .index _ | .base .bv128 | .base .bv256 | .base .bv512 => false

/-- Map a non-`.pt` `.sample` node from `withAtomicSmp J` onto `withBaseSmp J`. -/
@[expose] def dropSamplePtSamp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} :
    (s : UniformSamplerTag AtomicUnifBase) →
      Expr O Γ ((withAtomicSmp J).smp.sDom s) → (!isSamplePt s) = true →
      Comp O (withBaseSmp J) Γ ((withAtomicSmp J).smp.sTy s)
  | .bool, e, _ => .sample (I := withBaseSmp J) .bool e
  | .index n, e, _ => .sample (I := withBaseSmp J) (.index n) e
  | .base .bv128, e, _ => .sample (I := withBaseSmp J) (.base .bv128) e
  | .base .bv256, e, _ => .sample (I := withBaseSmp J) (.base .bv256) e
  | .base .bv512, e, _ => .sample (I := withBaseSmp J) (.base .bv512) e
  | .base .pt, _, h => nomatch h

/-- Narrow a `noSamp isSamplePt` computation from `withAtomicSmp J` to `withBaseSmp J`. -/
@[expose] def dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      (c : Comp O (withAtomicSmp J) Γ t) → noSamp isSamplePt c = true →
      Comp O (withBaseSmp J) Γ t
  | _, _, .ret e, _ => .ret e
  | _, _, .bind c k, h =>
    .bind (dropSamplePtC c (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC k (Bool.and_eq_true_iff.mp h).2)
  | _, _, .ite b c d, h =>
    .ite b (dropSamplePtC c (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC d (Bool.and_eq_true_iff.mp h).2)
  | _, _, .caseOpt e n s, h =>
    .caseOpt e (dropSamplePtC n (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC s (Bool.and_eq_true_iff.mp h).2)
  | _, _, .caseSum e l r, h =>
    .caseSum e (dropSamplePtC l (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC r (Bool.and_eq_true_iff.mp h).2)
  | _, _, .sample s e, h => dropSamplePtSamp s e h
  | _, _, .query g e, _ => .query (I := withBaseSmp J) g e
  | _, _, .iter n e body, h => .iter n e (dropSamplePtC body h)
  | _, _, .findM K l p, h => .findM K l (dropSamplePtC p h)
  | _, _, .anyM K l p, h => .anyM K l (dropSamplePtC p h)
  | _, _, .mapM K l f, h => .mapM K l (dropSamplePtC f h)
  | _, _, .consumeFirstM K l p mk, h => .consumeFirstM K l (dropSamplePtC p h) mk
  | _, _, .foldM K l z f, h => .foldM K l z (dropSamplePtC f h)

theorem dropSamplePtC_eval {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ) :
    (dropSamplePtC c h).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (simp [noSamp, isSamplePt] at h)
  | bind _ _ ihc ihk =>
    simp only [dropSamplePtC, Comp.eval, ihc _ ρ]; exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd => simp only [dropSamplePtC, Comp.eval, ihc _ ρ, ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [dropSamplePtC, Comp.eval]
    cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ (.cons _ ρ)]
  | caseSum e _ _ ihl ihr =>
    simp only [dropSamplePtC, Comp.eval]
    cases e.eval ρ <;> [exact ihl _ (.cons _ ρ); exact ihr _ (.cons _ ρ)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    have hb := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, Comp.eval, hb]
  | foldM _ _ _ _ ih =>
    have hf := funext fun x => funext fun acc => ih h (.cons x (.cons acc ρ))
    simp only [dropSamplePtC, Comp.eval, hf]

theorem dropSamplePtC_cost {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    (dropSamplePtC c h).cost = c.cost := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (simp [noSamp, isSamplePt] at h)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, Comp.cost, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => simp only [dropSamplePtC, Comp.cost, ih h]

theorem dropSamplePtC_queries {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (wTag : J.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    (dropSamplePtC c h).queries (I := withBaseSmp J) wTag (fun _ => 0) =
      c.queries (I := withAtomicSmp J) wTag (fun _ => 0) := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (simp [noSamp, isSamplePt] at h)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, Comp.queries, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => simp only [dropSamplePtC, Comp.queries, ih h]

/-- View `EC : ExtCodeC O J` over `reSampI J f`. -/
@[expose] def reSampEC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (EC : ExtCodeC O J) : ExtCodeC O (reSampI J f) :=
  { EC with }

private theorem compLen_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compLen E (reSampEC f EC) (reSampC f cm) = compLen E EC cm := by
  induction cm <;> simp_all [reSampC, compLen, compileComp.compLen] <;> rfl

private theorem compileComp_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compileComp w E (reSampEC f EC) (reSampC f cm) = compileComp w E EC cm := by
  have hlen : ∀ {Γ' : List (Ty S)} {t' : Ty S} (c : Comp O J Γ' t'),
      compileComp.compLen E (reSampEC f EC) (reSampC f c) = compileComp.compLen E EC c :=
    fun c => compLen_reSampC f E EC c
  induction cm <;> simp_all [reSampC, compileComp] <;> rfl

/-- Re-implementing samplers (`reSampR`) leaves the compiled `OracleRAMTransducer` unchanged. -/
theorem compileRedB_reSampR {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) :
    compileRedB B w E (reSampEC f EC) (reSampR f R) rc = compileRedB B w E EC R rc := by
  simp only [compileRedB, reSampR, compilePhase, compileComp_reSampC, phaseFuel, cost_reSampC]

/-- Weight counting only original base-interface (`I.Tag`) queries in `withOpQ`. -/
@[expose] def wBaseQ {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) w₀)

private theorem liftE_queries_wBaseQ_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) = 0 := by
  induction e with
  | op o _ iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.queries, iha]; rfl
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals simp [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]

/-- `liftC` with arbitrary `stbl` preserves base-interface query counts under zero sampler weight. -/
theorem liftC_queries_wBaseQ_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) =
      c.queries w₀ (fun _ => 0) := by
  induction c with
  | ret e => simpa only [liftC, Comp.queries] using liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
  | bind _ _ ihc ihk => simp only [liftC, Comp.queries, ihc, ihk]
  | sample s e =>
    have he := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, he]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true
      · simp [hq, Comp.queries]
      · simp [hq, Comp.queries, he]
  | query _ e =>
    have he := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries]; rfl
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, he]; exact Nat.zero_add _
  | _ =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, liftE_queries_wBaseQ_zero, *]

theorem liftRed_totalQueries_wBaseQ_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl R).totalQueries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) q =
      R.totalQueries w₀ (fun _ => 0) q := by
  dsimp only [CostedReduction.totalQueries, liftRed]
  rw [liftC_queries_wBaseQ_eq, liftC_queries_wBaseQ_eq, liftC_queries_wBaseQ_eq]

/-! ### 5.1 Shared `dropSamplePtRed` functor + Assumption & Coin instantiations -/

section DropRed

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type}
  {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

private def dropSamplePtRed
    (R : CostedReduction O (withAtomicSmp J) G Cd rIn aIn aOut out)
    (hi : noSamp isSamplePt R.init = true) (hh : noSamp isSamplePt R.handle = true)
    (hf : noSamp isSamplePt R.finish = true) :
    CostedReduction O (withBaseSmp J) G Cd rIn aIn aOut out where
  σ := R.σ
  init := dropSamplePtC (J := J) R.init hi
  handle := dropSamplePtC (J := J) R.handle hh
  finish := dropSamplePtC (J := J) R.finish hf

private theorem dropSamplePtRed_eval (R : CostedReduction O (withAtomicSmp J) G Cd rIn aIn aOut out)
    (hi : noSamp isSamplePt R.init = true) (hh : noSamp isSamplePt R.handle = true)
    (hf : noSamp isSamplePt R.finish = true)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (dropSamplePtRed R hi hh hf).eval Adv x = R.eval Adv x := by
  have himpl : (dropSamplePtRed R hi hh hf).impl = R.impl := by
    funext q
    cases q with
    | inl _ => rfl
    | inr _ => ext s; simp only [CostedReduction.impl, handlerImpl, dropSamplePtRed, dropSamplePtC_eval]
  rw [CostedReduction.eval, CostedReduction.eval, himpl]
  simp only [dropSamplePtRed, dropSamplePtC_eval]; rfl

private theorem dropSamplePtRed_totalCost
    (R : CostedReduction O (withAtomicSmp J) G Cd rIn aIn aOut out)
    (hi : noSamp isSamplePt R.init = true) (hh : noSamp isSamplePt R.handle = true)
    (hf : noSamp isSamplePt R.finish = true) (q : ℕ) :
    (dropSamplePtRed R hi hh hf).totalCost q = R.totalCost q := by
  dsimp only [CostedReduction.totalCost, dropSamplePtRed]
  rw [dropSamplePtC_cost (J := J), dropSamplePtC_cost (J := J), dropSamplePtC_cost (J := J)]

private theorem dropSamplePtRed_totalQueries (wTag : J.Tag → ℕ)
    (R : CostedReduction O (withAtomicSmp J) G Cd rIn aIn aOut out)
    (hi : noSamp isSamplePt R.init = true) (hh : noSamp isSamplePt R.handle = true)
    (hf : noSamp isSamplePt R.finish = true) (q : ℕ) :
    (dropSamplePtRed R hi hh hf).totalQueries (I := withBaseSmp J) wTag (fun _ => 0) q =
      R.totalQueries (I := withAtomicSmp J) wTag (fun _ => 0) q := by
  dsimp only [CostedReduction.totalQueries, dropSamplePtRed]
  rw [dropSamplePtC_queries (J := J), dropSamplePtC_queries (J := J),
    dropSamplePtC_queries (J := J)]

end DropRed

theorem noSamplePt_sessPt_liftC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    noSamp (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) isSamplePt
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) = true :=
  noSamp_liftC (withAtomicSmp I) _ _ (ptStbl ℓ Pt W I) isSamplePt
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> simp [isSamplePt, ptStbl] at h ⊢) c

section BaseAdvDefs

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- `sessPtIface` with `.smp` narrowed from `atomicSamplers ℓ Pt` to `atomicBaseSamplers ℓ Pt`. -/
abbrev sessBaseIface : Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)

/-- `WireBij` for `sessBaseIface`. -/
@[expose] def sessBaseWireBij (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W) (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  { sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI with }

/-- Lift a single-stage reduction over `withAtomicSmp I` onto `sessBaseIface`. -/
@[expose] def liftSessBaseRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) G Cd rIn aIn aOut out where
  σ := R.σ
  init := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R.init)
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.init)
  handle := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R.handle)
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.handle)
  finish := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R.finish)
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.finish)

end BaseAdvDefs

section BaseAdvThms

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

theorem liftSessBaseRed_eval {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).eval Adv x =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).eval Adv x :=
  dropSamplePtRed_eval (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R) _ _ _ Adv x

theorem liftSessBaseRed_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).totalCost q =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost q :=
  dropSamplePtRed_totalCost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R) _ _ _ q

theorem liftSessBaseRed_totalQueries
    (wTag : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).totalQueries wTag (fun _ => 0) q =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          wTag (fun _ => 0) q :=
  dropSamplePtRed_totalQueries (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) wTag
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R) _ _ _ q

end BaseAdvThms

section BaseAdvReSamp

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w)

/-- Word-by-word uniform sampler function on `sessBaseIface` for `0 < w`. -/
@[expose] def sessBaseReSampFn :
    SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessBaseIface …) (sessBaseReSampFn … w hw0)`. -/
@[expose] def sessBaseReSampWireBij (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
  { sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI with }

end BaseAdvReSamp

/-- **`AdvRedOK` for `compileRedB` on `liftSessBaseRed`** (`RAMMacros.none`). -/
theorem advRedOK_sessBaseCompileB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {B : ℕ} (hB35 : B ≤ 35) (w : ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [iD : BitCodec (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)]
    [iP : BitCodec (Σ q : (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote),
      (wireSpec (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)).Range q)]
    (hI : WireBij W I)
    (hiD : iD = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec)
    (hiP : iP = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool)
    (rc : RedCode) {n qF c cX cW c0 : ℕ}
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hC : CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q))
    (hD : (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).descBits <
      2 ^ 64)
    (hover : phaseOverhead rc.init + qF * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0)
    (hcost : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤ c)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024)
    (hS : (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).tStep ≤
      ramTime c qF n)
    (hCh : RAMHandleChainHaltsWithin
      ((advWire ℓ Pt W g dIn dA).withBridge
        (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc)
      w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space) :
    AdvRedOK (ℓ := ℓ) (Pt := Pt) W g dIn dA w n qF c
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc) := by
  subst hiD hiP
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
  exact compileJ_bounded hB35 w RAMMacros.none E EC
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc
    (ofBij (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI))
    (advWire ℓ Pt W g dIn dA) hL hC hD hover
    ((liftSessBaseRed_totalCost R qF).trans_le hcost) hcX hcW hc0 hS hCh

section RestReSamp

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w)

/-- Word-by-word uniform sampler function on `sessIface … (withBaseSmp I)` for `0 < w`. -/
@[expose] def sessRestReSampFn :
    SampFn (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessIface … (withBaseSmp I)) (sessRestReSampFn … w hw0)`. -/
@[expose] def sessRestReSampWireBij (hI : WireBij W (withBaseSmp I)) :
    WireBij (sessPrimSpec ℓ Pt + W)
      (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
  { sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI with }

end RestReSamp

theorem noSamplePt_sessCoinPt_liftC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    noSamp (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) isSamplePt
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c) = true :=
  noSamp_liftC (coinOnlyIface ℓ Pt) _ _ (ptStblC ℓ Pt) isSamplePt
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> simp [isSamplePt, ptStblC] at h ⊢) c

section BaseCoinDefs

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- `sessCoinPtIface` with `.smp` narrowed to `atomicBaseSamplers ℓ Pt`. -/
abbrev sessCoinBaseIface : Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  withBaseSmp (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)

/-- `WireBij (sessPrimSpec ℓ Pt)` for `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseWireBij :
    WireBij (sessPrimSpec ℓ Pt) (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  { sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam with }

/-- Lift a single-stage `coinOnlyIface ℓ Pt` reduction onto `sessCoinBaseIface`. -/
@[expose] def liftSessCoinBaseRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) G Cd rIn aIn aOut out where
  σ := R.σ
  init := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R.init)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.init)
  handle := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R.handle)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.handle)
  finish := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R.finish)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.finish)

end BaseCoinDefs

section BaseCoinThms

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem liftSessCoinBaseRed_eval {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).eval Adv x =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).eval Adv x :=
  dropSamplePtRed_eval (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R) _ _ _ Adv x

theorem liftSessCoinBaseRed_totalQueries
    (wTag : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries wTag (fun _ => 0) q =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).totalQueries
          wTag (fun _ => 0) q :=
  dropSamplePtRed_totalQueries (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) wTag
    (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R) _ _ _ q

end BaseCoinThms

section BaseCoinReSamp

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (w : ℕ) (hw0 : 0 < w)

/-- Word-by-word uniform sampler function on `sessCoinBaseIface` for `0 < w`. -/
@[expose] def sessCoinBaseReSampFn : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessCoinBaseIface …) (sessCoinBaseReSampFn … w hw0)`. -/
@[expose] def sessCoinBaseReSampWireBij :
    WireBij (sessPrimSpec ℓ Pt)
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  { sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam with }

end BaseCoinReSamp

end ReSampBridges

end Computational.Proofs.WordRAM.Session.LiftCompileSessPt
