/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmulH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine -- proof-setup: allow-public-import

/-!
# Shadow-writing hoisted `Auth` helpers refine the originals (E8 Auth refine)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup authMaxMsgLen authMaxWireLen)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext v bindV letV caseOptV queryPrim
  idealAuthSessionTy idealShadowTy authHybridStateTy ahsIdealSessions RSH finishSendArgsTy
  finishAuthHybridSendHC finishAuthHybridSendC finishAuthSendMkHC finishAuthSendMkC
  authHybridStateFixedTy ahsfHybrid RSF sessionIdTy principalEntryTy preKeyBundleTy keys6Ty drKeyTy
  msgKeysTy prfMkStepPostHC prfMkStepPostC prfMkChalContTy authRespTy prfMkCoreTy)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim el_letEq el_letEqH el_let el_letL
  el_bindEq el_bindL el_bindLH el_ret el_bind el_ite el_caseSum eh_letEq eh_letEqH eh_let eh_letL
  eh_bindEq eh_bindL eh_ret eh_bind eh_ite eh_caseSum)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (qPow8_eval_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine (pow8Q
  skipOnly_pow8)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine
  (checkBundleProvenanceExact_crel checkBundleProvenanceExact_celim checkBundleSpkHonIdeal_crel
    checkBundleSpkHonIdeal_celim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (finishCpaHC finishCpaC cpaPayloadTy
  cpaResumeHC cpaResumeC cpaStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (finishIntHC finishIntC intFinArgsTy
  hmPostHC hmPostC hmSendContTy hmResTy hmSendTailHC hmSendTailC hmPreTy hmPreHTy muStTy intPrepTy)

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## `pow8` atoms -/

section Atoms
variable {Γ : List (Ty pqSig)}

theorem pow8_elim' (P : Primitives) (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    simulateQ (primElim0 P) ((queryPrim (Γ := Γ) PTag.pow8 e).eval env) = pure (P.pow8 (e.eval env)) :=
      qPow8_eval_elim P e env
theorem skipOnly_pow8' (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    Emul.SkipOnly pow8Q ((queryPrim (Γ := Γ) PTag.pow8 e).eval env) := skipOnly_pow8 e env

variable {α : Ty pqSig}

theorem opkP8_elim (P : Primitives) (e : Expr pqxdhOps Γ (.opt (.prod α (B 32)))) (env : Env Γ) :
    simulateQ (primElim0 P) ((caseOptV e (.ret .none) fun o => bindV (queryPrim .pow8 (.snd (v o)))
      fun q => .ret (.some (v q))).eval env) =
      pure ((e.eval env).map fun o => P.pow8 o.2) := by
  unfold_vhelpers
  simp only [Comp.eval]
  cases e.eval env with
  | none =>
    simp only [simulateQ_pure, Option.map_none]
    rfl
  | some _ =>
    simp only [simulateQ_bind, Option.map_some]
    rw [pow8_elim']
    simp only [pure_bind, simulateQ_pure]
    rfl

theorem optSnd_eval {β : Ty pqSig} (e : Expr pqxdhOps Γ (.opt (.prod α β))) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd e).eval env = (e.eval env).map Prod.snd := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, Expr.eval]
  cases e.eval env <;> rfl
theorem optFst_eval {β : Ty pqSig} (e : Expr pqxdhOps Γ (.opt (.prod α β))) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst e).eval env = (e.eval env).map Prod.fst := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, Expr.eval]
  cases e.eval env <;> rfl
theorem isSomeE_eval {α : Ty pqSig} (e : Expr pqxdhOps Γ (.opt α)) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE e).eval env = (e.eval env).isSome := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE
  simp only [Expr.eval]
  cases e.eval env <;> rfl

theorem eh_bindL_opk {Γ' : List (Ty pqSig)} {t' t : Ty pqSig} {R : t.denote → t'.denote → Prop}
    (e : Expr pqxdhOps Γ (.opt (.prod α (B 32)))) (env : Env Γ)
    {k : Comp pqxdhOps pqPrimIface (.opt (B 32) :: Γ) t} {c : Comp pqxdhOps pqPrimIface Γ' t'} {ρ' : Env Γ'}
    (hk : ∀ o, o.isSome = (e.eval env).isSome → Emul pow8Q R (k.eval (.cons o env)) (c.eval ρ')) :
    Emul pow8Q R
    ((Comp.bind (caseOptV e (.ret .none) fun o => bindV (queryPrim .pow8 (.snd (v o))) fun q => .ret (.some (v q)))
    k).eval env)
    (c.eval ρ') := by
  unfold_vhelpers
  simp only [Comp.eval]
  cases he : e.eval env with
  | none =>
    simp only [pure_bind]
    exact hk none (by rw [he]; rfl)
  | some _ =>
    simp only [bind_assoc, pure_bind]
    exact Emul.left_bind (skipOnly_pow8' _ _) fun q => hk (some q) (by rw [he]; rfl)

end Atoms

/-! ## Values -/

/-- The shadow determined by an ideal-session list. -/
@[expose] def shOf (P : Primitives) (idealS : (Ty.list idealAuthSessionTy : Ty pqSig).denote) :
    idealShadowTy.denote :=
  idealS.map (p8e P)

/-- The writer's output map on the advantage side. -/
@[expose] def withSh (P : Primitives) (r : RSH.denote) : (Ty.prod RSH idealShadowTy).denote :=
  (r, shOf P r.2.2.2.2)

local macro "norm_eval" : tactic => `(tactic| simp only [v, Expr.eval,
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk, ext_refl_wk,
    get_cons_succ, get_cons_zero,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache, optSnd_eval, ↓reduceIte])

local macro "unfold_ehelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfUpd
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdMk
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pmMk
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.seMk
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrMk
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB))

local macro "resp_eval" : tactic => `(tactic| simp only [isSomeE_eval,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
  Expr.eval, v, ext_refl_wk, get_cons_succ, get_cons_zero,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk])

local macro "let_eval2" : tactic => `(tactic| ((try simp only [optFst_eval, isSomeE_eval]); try norm_eval))
local macro "let_eval" : tactic =>
  `(tactic| (unfold_ehelpers; (try simp only [isSomeE_eval]); (try norm_eval); all_goals let_eval2))

local macro "sh_elim_tail" hP:ident "," hB:Lean.Parser.Tactic.elimTarget "," hI:ident : tactic => `(tactic| (
  refine el_bindLH _ _ (pow8_elim' $hP _ _) fun _ hik8 => el_bindLH _ _ (pow8_elim' $hP _ _) fun _ hspk8 =>
    el_bindLH _ _ (opkP8_elim $hP _ _) fun _ ho8 => el_letEqH _ rfl fun i hi =>
      el_letL _ (el_letEqH _ (by norm_eval) fun _ hh =>
    el_letEq _ (by norm_eval) fun _ => el_ret _ (Prod.ext rfl ?_))
  (conv_rhs => rw [hh]); change _ = shOf $hP i; (conv_rhs => rw [hi]); clear hi hh
  cases $hB
  · exact $hI
  · refine congrArg₂ List.cons ?_ $hI
    revert hik8 hspk8 ho8
    try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB
    norm_eval
    intro h1 h2 h3
    rw [h1, h2, h3]
    simp only [p8e, Option.map_map]
    rfl))

local macro "sh_emul_tail" hB:Lean.Parser.Tactic.elimTarget "," hI:ident : tactic => `(tactic| (
  refine eh_bindL (skipOnly_pow8' _ _) fun _ => eh_bindL (skipOnly_pow8' _ _) fun _ =>
    eh_bindL_opk _ _ fun _ ho8 => eh_letEqH rfl fun i hi => eh_letL (eh_letEqH (by norm_eval) fun _ hh => eh_letEq (by
      norm_eval) fun _ => eh_ret ⟨rfl, ?_⟩)
  subst hh; change ShEmulInv _ i; subst hi
  cases $hB
  · exact $hI
  · refine .cons ⟨by (try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB); norm_eval; try rfl, ?_⟩ $hI
    revert ho8; norm_eval; intro ho8; rw [ho8, Option.isSome_map]))

section Send
variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem finishSend_elim (P : Primitives) (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (v hst)).eval ρ)) :
    simulateQ (primElim0 P) ((finishAuthHybridSendHC S K hst sh args).eval ρ) =
      withSh P <$> simulateQ (primElim0 P) ((finishAuthHybridSendC S K hst args).eval ρ) := by
  unfold finishAuthHybridSendHC finishAuthHybridSendC
  unfold_vhelpers
  repeat' first
    | refine el_letEq _ rfl fun _ => ?_
    | refine el_bindEq _ ((checkBundleProvenanceExact_celim S K P _ _).eval _) fun _ => ?_
    | refine el_bindEq _ ((checkBundleSpkHonIdeal_celim S K P _ _).eval _) fun _ => ?_
  refine el_bindL _ _ (pow8_elim' P _ _) (el_bindL _ _ (pow8_elim' P _ _) (el_bindL _ _ (opkP8_elim P _ _)
    (el_letEqH _ rfl fun i hi =>
      el_letL _ (el_letEqH _ (by norm_eval) fun _ hh => el_letEq _ (by norm_eval) fun r =>
      el_ret _ (Prod.ext rfl ?_)))))
  subst hh
  change _ = shOf P i
  subst hi
  rename_i b
  cases b
  · exact hI
  · refine congrArg₂ List.cons ?_ hI
    norm_eval
    simp only [p8e, Option.map_map]
    rfl

theorem finishSend_elim_inv (P : Primitives) (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (v hst)).eval ρ))
    (x : (Ty.prod RSH idealShadowTy).denote)
    (hx : x ∈ support (simulateQ (primElim0 P) ((finishAuthHybridSendHC S K hst sh args).eval ρ))) :
    ShElimInv P x.2 x.1.2.2.2.2 := by
  rw [finishSend_elim S K P hst sh args ρ hI, support_map] at hx
  obtain ⟨_, -, rfl⟩ := hx
  rfl

/-- Query-side output relation of the send-finish writer. -/
@[expose] def SendOutRel (x : (Ty.prod RSH idealShadowTy).denote) (r : RSH.denote) : Prop :=
  x.1 = r ∧ ShEmulInv x.2 r.2.2.2.2

theorem finishSend_emul (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI : ShEmulInv ((v sh).eval ρ) ((ahsIdealSessions (v hst)).eval ρ)) :
    Emul pow8Q SendOutRel ((finishAuthHybridSendHC S K hst sh args).eval ρ)
    ((finishAuthHybridSendC S K hst args).eval ρ) := by
  unfold finishAuthHybridSendHC finishAuthHybridSendC
  unfold_vhelpers
  repeat' first
    | refine eh_letEq rfl fun _ => ?_
    | refine eh_bindEq ((checkBundleProvenanceExact_crel S K _ _).eval _) fun _ => ?_
    | refine eh_bindEq ((checkBundleSpkHonIdeal_crel S K _ _).eval _) fun _ => ?_
  rename_i b
  sh_emul_tail b, hI

end Send

/-! ## `finishAuthSendMk` -/

/-- The fixed-state writer's output map on the advantage side. -/
@[expose] def withShF (P : Primitives) (r : RSF.denote) : (Ty.prod RSF idealShadowTy).denote :=
  (r, shOf P r.2.1.2.2.2)

/-- Query-side output relation of the fixed-state send writers. -/
@[expose] def SendOutRelF (x : (Ty.prod RSF idealShadowTy).denote) (r : RSF.denote) : Prop :=
  x.1 = r ∧ ShEmulInv x.2 r.2.1.2.2.2

section Mk
variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem finishSendMk_elim (P : Primitives) (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
      (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy)))
    (isFresh : Expr pqxdhOps Δ .bool) (bu : Expr pqxdhOps Δ preKeyBundleTy)
      (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen))
      (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
      ((finishAuthSendMkHC S K fhst sh sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain
      mks).eval ρ) =
      withShF P <$> simulateQ (primElim0 P)
    ((finishAuthSendMkC S K fhst sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain
    mks).eval ρ) := by
  unfold finishAuthSendMkHC finishAuthSendMkC
  unfold_vhelpers
  refine el_letEq _ rfl fun _ => el_letEqH _ rfl fun _ hhst => ?_
  repeat' refine el_letEq _ rfl fun _ => ?_
  refine el_bindEq _ rfl fun _ => el_bind _ (withSh P) (finishSend_elim S K P _ _ _ _ ?_) fun _ => el_ret _ rfl
  subst hhst
  revert hI
  norm_eval
  exact id

theorem finishSendMk_emul (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
      (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy)))
    (isFresh : Expr pqxdhOps Δ .bool) (bu : Expr pqxdhOps Δ preKeyBundleTy)
      (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen))
      (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI : ShEmulInv ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    Emul pow8Q SendOutRelF
      ((finishAuthSendMkHC S K fhst sh sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain
      mks).eval ρ)
      ((finishAuthSendMkC S K fhst sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain
    mks).eval ρ) := by
  unfold finishAuthSendMkHC finishAuthSendMkC
  unfold_vhelpers
  refine eh_letEq rfl fun _ => eh_letEqH rfl fun _ hhst => ?_
  repeat' refine eh_letEq rfl fun _ => ?_
  refine eh_bindEq (Emul.refl (fun _ => rfl) _) fun _ =>
    eh_bind SendOutRel (finishSend_emul S K _ _ _ _ ?_) fun _ _ ⟨rfl, h⟩ => eh_ret ⟨rfl, h⟩
  subst hhst
  revert hI
  norm_eval
  exact id

end Mk

/-! ## `finishCpa` -/

section Cpa
variable {Γ₁ Γ₂ Γ₃ Δ Δ' : List (Ty pqSig)}

theorem finishCpa_elim (P : Primitives) (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool) (p : Expr pqxdhOps Δ cpaPayloadTy)
      (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
      (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P) ((finishCpaHC fhst sh fresh isIdeal p aeadCt).eval ρ) =
      withShF P <$> simulateQ (primElim0 P) ((finishCpaC fhst fresh isIdeal p aeadCt).eval ρ) := by
  unfold finishCpaHC finishCpaC
  unfold_vhelpers
  refine el_letEq _ rfl fun _ => el_letEq _ rfl fun _ => el_letEq _ rfl fun b => el_letEq _ rfl fun _ =>
    el_letEq _ rfl fun _ => el_letEqH _ rfl fun hst hhst => ?_
  have hI' : ShElimInv P ((v sh).eval ρ) hst.2.2.2 := by
    subst hhst
    exact hI
  (repeat' refine el_letEq _ rfl fun _ => ?_)
  sh_elim_tail P, b, hI'

theorem finishCpa_emul (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool) (p : Expr pqxdhOps Δ cpaPayloadTy)
      (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
      (hI : ShEmulInv ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    Emul pow8Q SendOutRelF ((finishCpaHC fhst sh fresh isIdeal p aeadCt).eval ρ)
    ((finishCpaC fhst fresh isIdeal p aeadCt).eval ρ) := by
  unfold finishCpaHC finishCpaC
  unfold_vhelpers
  refine eh_letEq rfl fun _ => eh_letEq rfl fun _ => eh_letEq rfl fun b => eh_letEq rfl fun _ => eh_letEq rfl fun _ =>
    eh_letEqH rfl fun hst hhst => ?_
  have hI' : ShEmulInv ((v sh).eval ρ) hst.2.2.2 := by
    subst hhst
    exact hI
  (repeat' refine eh_letEq rfl fun _ => ?_)
  sh_emul_tail b, hI'

private theorem ceq_letEq {Γ' Γ : List (Ty pqSig)} {a t : Ty pqSig} {e' : Expr pqxdhOps Γ' a} {e : Expr pqxdhOps Γ a}
    {k' : Comp pqxdhOps pqPrimIface (a :: Γ') t} {k : Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ) (hk : ∀ x, k'.eval (.cons x ρ') = k.eval (.cons x ρ)) :
    (Comp.bind (.ret e') k').eval ρ' = (Comp.bind (.ret e) k).eval ρ := by
  simp only [Comp.eval, pure_bind, he]
  exact hk _

theorem finishCpaC_eval2 (fhst' : Var Γ₁ authHybridStateFixedTy) (fresh' isIdeal' : Expr pqxdhOps Δ' .bool)
    (p' : Expr pqxdhOps Δ' cpaPayloadTy) (aeadCt' : Expr pqxdhOps Δ' (B authMaxWireLen))
    (fhst : Var Γ₃ authHybridStateFixedTy) (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ'] [Ext Γ₃ Δ] (ρ' : Env Δ') (ρ : Env Δ)
    (ha : (Expr.pair fresh' (.pair isIdeal' (.pair p' aeadCt'))).eval ρ' =
      (Expr.pair fresh (.pair isIdeal (.pair p aeadCt))).eval ρ)
    (hf : (v fhst').eval ρ' = (v fhst).eval ρ) :
    (finishCpaC fhst' fresh' isIdeal' p' aeadCt').eval ρ' = (finishCpaC fhst fresh isIdeal p aeadCt).eval ρ := by
  have hf' := hf
  simp only [v, Expr.eval] at hf'
  unfold finishCpaC
  unfold_vhelpers
  refine ceq_letEq ha fun _ => ?_
  iterate 4 refine ceq_letEq rfl fun _ => ?_
  refine ceq_letEq (congrArg (fun x => x.1) hf) fun _ => ceq_letEq (by let_eval) fun _ => ?_
  (iterate 24 refine ceq_letEq (by norm_eval) fun _ => ?_)
  (iterate 6 refine ceq_letEq (by let_eval) fun _ => ?_)
  refine ceq_letEq (by resp_eval) fun _ => ?_
  simp only [Comp.eval]
  congr 1
  unfold_ehelpers
  norm_eval
  simp only [hf']

theorem finishCpa_elim2 (P : Primitives) (fhst' : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh' isIdeal' : Expr pqxdhOps Δ' .bool) (p' : Expr pqxdhOps Δ' cpaPayloadTy)
      (aeadCt' : Expr pqxdhOps Δ' (B authMaxWireLen))
    (fhst : Var Γ₃ authHybridStateFixedTy) (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ] (ρ' : Env Δ') (ρ : Env Δ)
    (ha : (Expr.pair fresh' (.pair isIdeal' (.pair p' aeadCt'))).eval ρ' =
      (Expr.pair fresh (.pair isIdeal (.pair p aeadCt))).eval ρ)
    (hf : (v fhst').eval ρ' = (v fhst).eval ρ)
    (hI : ShElimInv P ((v sh).eval ρ') ((ahsIdealSessions (ahsfHybrid (v fhst'))).eval ρ')) :
    simulateQ (primElim0 P) ((finishCpaHC fhst' sh fresh' isIdeal' p' aeadCt').eval ρ') =
      withShF P <$> simulateQ (primElim0 P) ((finishCpaC fhst fresh isIdeal p aeadCt).eval ρ) := by
  rw [← finishCpaC_eval2 fhst' fresh' isIdeal' p' aeadCt' fhst fresh isIdeal p aeadCt ρ' ρ ha hf]
  exact finishCpa_elim P fhst' sh fresh' isIdeal' p' aeadCt' ρ' hI

theorem finishCpa_emul2 (fhst' : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh' isIdeal' : Expr pqxdhOps Δ' .bool) (p' : Expr pqxdhOps Δ' cpaPayloadTy)
      (aeadCt' : Expr pqxdhOps Δ' (B authMaxWireLen))
    (fhst : Var Γ₃ authHybridStateFixedTy) (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ] (ρ' : Env Δ') (ρ : Env Δ)
    (ha : (Expr.pair fresh' (.pair isIdeal' (.pair p' aeadCt'))).eval ρ' =
      (Expr.pair fresh (.pair isIdeal (.pair p aeadCt))).eval ρ)
    (hf : (v fhst').eval ρ' = (v fhst).eval ρ)
    (hI : ShEmulInv ((v sh).eval ρ') ((ahsIdealSessions (ahsfHybrid (v fhst'))).eval ρ')) :
    Emul pow8Q SendOutRelF ((finishCpaHC fhst' sh fresh' isIdeal' p' aeadCt').eval ρ')
    ((finishCpaC fhst fresh isIdeal p aeadCt).eval ρ) := by
  rw [← finishCpaC_eval2 fhst' fresh' isIdeal' p' aeadCt' fhst fresh isIdeal p aeadCt ρ' ρ ha hf]
  exact finishCpa_emul fhst' sh fresh' isIdeal' p' aeadCt' ρ' hI

end Cpa

/-! ## `finishInt` (HMAC lane) -/

section Int
variable {Γ₁ Δ : List (Ty pqSig)}

theorem finishInt_elim (P : Primitives) (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ intFinArgsTy) [Ext Γ₁ Δ]
    (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) (a.eval ρ).1.1.2.2.2) :
    simulateQ (primElim0 P) ((finishIntHC sh a).eval ρ) = withShF P <$> simulateQ (primElim0 P)
    ((finishIntC a).eval ρ) := by
  unfold finishIntHC finishIntC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => el_letEqH _ rfl fun _ hf => ?_
  iterate 6 refine el_letEq _ rfl fun _ => ?_
  refine el_letEqH _ rfl fun hst hhst => ?_
  have hI' : ShElimInv P ((v sh).eval ρ) hst.2.2.2 := by
    subst hhst hf ha
    exact hI
  clear hhst hf ha
  (iterate 4 refine el_letEq _ rfl fun _ => ?_)
  refine el_letEq _ rfl fun b => ?_
  (repeat' refine el_letEq _ rfl fun _ => ?_)
  sh_elim_tail P, b, hI'

theorem finishInt_emul (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ intFinArgsTy) [Ext Γ₁ Δ] (ρ : Env Δ)
    (hI : ShEmulInv ((v sh).eval ρ) (a.eval ρ).1.1.2.2.2) :
    Emul pow8Q SendOutRelF ((finishIntHC sh a).eval ρ) ((finishIntC a).eval ρ) := by
  unfold finishIntHC finishIntC
  unfold_vhelpers
  refine eh_letEqH rfl fun _ ha => eh_letEqH rfl fun _ hf => ?_
  iterate 6 refine eh_letEq rfl fun _ => ?_
  refine eh_letEqH rfl fun hst hhst => ?_
  have hI' : ShEmulInv ((v sh).eval ρ) hst.2.2.2 := by
    subst hhst hf ha
    exact hI
  clear hhst hf ha
  (iterate 4 refine eh_letEq rfl fun _ => ?_)
  refine eh_letEq rfl fun b => ?_
  (repeat' refine eh_letEq rfl fun _ => ?_)
  sh_emul_tail b, hI'

end Int

/-! ## `hmPost` (HMAC lane, post-tag continuation) -/

section HmPost
variable {Γ₁ Δ : List (Ty pqSig)}

/-- The HMAC-result output map on the advantage side. -/
@[expose] def withShH (P : Primitives) (r : hmResTy.denote) : (Ty.prod hmResTy idealShadowTy).denote :=
  (r, shOf P r.1.2.1.2.2.2)

/-- The HMAC-result output relation on the query side. -/
@[expose] def HmOutRelF (x : (Ty.prod hmResTy idealShadowTy).denote) (r : hmResTy.denote) : Prop :=
  x.1 = r ∧ ShEmulInv x.2 r.1.2.1.2.2.2

theorem hmPost_elim (P : Primitives) (K : Nat) (sh : Var Γ₁ idealShadowTy)
    (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) [Ext Γ₁ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) (a.eval ρ).1.2.2.2.2.1.1.2.2.2) :
    simulateQ (primElim0 P) ((hmPostHC K sh a).eval ρ) = withShH P <$> simulateQ (primElim0 P)
    ((hmPostC K a).eval ρ) := by
  unfold hmPostHC hmPostC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => el_letEqH _ rfl fun _ hc => ?_
  iterate 5 refine el_letEq _ rfl fun _ => ?_
  refine el_letEqH _ rfl fun f hf => ?_
  have hI' : ShElimInv P ((v sh).eval ρ) f.1.2.2.2 := by
    subst hf hc ha
    exact hI
  clear hf hc ha
  exact el_letEq _ rfl fun _ => el_bindEq _ rfl fun _ => el_bind _ (withShF P) (finishInt_elim P sh _ _ (by
    norm_eval
    exact hI')) fun _ => el_ret _ rfl

theorem hmPost_emul (K : Nat) (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) [Ext Γ₁ Δ]
    (ρ : Env Δ)
    (hI : ShEmulInv ((v sh).eval ρ) (a.eval ρ).1.2.2.2.2.1.1.2.2.2) :
    Emul pow8Q HmOutRelF ((hmPostHC K sh a).eval ρ) ((hmPostC K a).eval ρ) := by
  unfold hmPostHC hmPostC
  unfold_vhelpers
  refine eh_letEqH rfl fun _ ha => eh_letEqH rfl fun _ hc => ?_
  iterate 5 refine eh_letEq rfl fun _ => ?_
  refine eh_letEqH rfl fun f hf => ?_
  have hI' : ShEmulInv ((v sh).eval ρ) f.1.2.2.2 := by
    subst hf hc ha
    exact hI
  clear hf hc ha
  exact eh_letEq rfl fun _ => eh_bindEq (Emul.rfl' _) fun _ => eh_bind SendOutRelF (finishInt_emul sh _ _ (by
    norm_eval
    exact hI')) fun _ _ ⟨h1, h2⟩ =>
    eh_ret ⟨by norm_eval; rw [h1], by norm_eval; exact h2⟩

end HmPost

/-! ## `hmSendTail` (HMAC lane, send tail) -/

section HmSendTail
variable {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)}

/-- The `hmPreTy` output map on the advantage side; continuations are unchanged. -/
@[expose] def withShP (P : Primitives) : hmPreTy.denote → hmPreHTy.denote := Sum.map (withShH P) id

/-- The `hmPreTy` output relation on the query side. -/
@[expose] def HmPreRelF : hmPreHTy.denote → hmPreTy.denote → Prop
  | .inl x, .inl r => HmOutRelF x r
  | .inr c, .inr d => c = d
  | _, _ => False

theorem hmSendTail_elim (P : Primitives) (S : Setup) (K : Nat) (opk : Bool) (jt : Var Γ₁ .nat)
    (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ _) (p : Var Γ₅ intPrepTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((v fhst).eval ρ).1.2.2.2) :
    simulateQ (primElim0 P) ((hmSendTailHC S K opk jt fhst mst x p sh).eval ρ) =
      withShP P <$> simulateQ (primElim0 P) ((hmSendTailC S K opk jt fhst mst x p).eval ρ) := by
  unfold hmSendTailHC hmSendTailC
  unfold_vhelpers
  iterate 5 refine el_letEq _ rfl fun _ => ?_
  refine el_ite _ rfl (el_bindEq _ rfl fun _ => el_caseSum _ rfl
      (fun _ => el_bind _ (withShF P) (finishInt_elim P sh _ _ (by norm_eval; exact hI)) fun _ =>
        el_ret _ rfl) (fun _ => el_ret _ rfl))
    (el_bindEq _ rfl fun _ => el_bindEq _ rfl fun _ => el_bind _ (withShF P) (finishInt_elim P sh _ _ (by
      norm_eval
      exact hI)) fun _ => el_ret _ rfl)

theorem hmSendTail_emul (S : Setup) (K : Nat) (opk : Bool) (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ _) (p : Var Γ₅ intPrepTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] (ρ : Env Δ)
    (hI : ShEmulInv ((v sh).eval ρ) ((v fhst).eval ρ).1.2.2.2) :
    Emul pow8Q HmPreRelF ((hmSendTailHC S K opk jt fhst mst x p sh).eval ρ)
    ((hmSendTailC S K opk jt fhst mst x p).eval ρ) := by
  unfold hmSendTailHC hmSendTailC
  unfold_vhelpers
  iterate 5 refine eh_letEq rfl fun _ => ?_
  refine eh_ite rfl (eh_bindEq (Emul.rfl' _) fun _ => eh_caseSum rfl
      (fun _ => eh_bind SendOutRelF (finishInt_emul sh _ _ (by norm_eval; exact hI)) fun _ _ ⟨h1, h2⟩ =>
        eh_ret ⟨by norm_eval; rw [h1], by norm_eval; exact h2⟩)
      (fun _ => eh_ret rfl))
    (eh_bindEq (Emul.rfl' _) fun _ => eh_bindEq (Emul.rfl' _) fun _ =>
      eh_bind SendOutRelF (finishInt_emul sh _ _ (by norm_eval; exact hI)) fun _ _ ⟨h1, h2⟩ =>
        eh_ret ⟨by norm_eval; rw [h1], by norm_eval; exact h2⟩)

end HmSendTail

/-! ## `prfMkStepPost` (PRF mk lane, post-challenge continuation) -/

section MkPost
variable {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ τ : Ty pqSig}

theorem caseSum_eval_inl {e : Expr pqxdhOps Γ₀ (.sum τ₁ τ₂)} {l : Comp pqxdhOps pqPrimIface (τ₁ :: Γ₀) τ}
    {r : Comp pqxdhOps pqPrimIface (τ₂ :: Γ₀) τ} {ρ : Env Γ₀} {x : τ₁.denote} (h : e.eval ρ = .inl x) :
    (Comp.caseSum e l r).eval ρ = l.eval (.cons x ρ) := by simp only [Comp.eval, h]
theorem caseSum_eval_inr {e : Expr pqxdhOps Γ₀ (.sum τ₁ τ₂)} {l : Comp pqxdhOps pqPrimIface (τ₁ :: Γ₀) τ}
    {r : Comp pqxdhOps pqPrimIface (τ₂ :: Γ₀) τ} {ρ : Env Γ₀} {y : τ₂.denote} (h : e.eval ρ = .inr y) :
    (Comp.caseSum e l r).eval ρ = r.eval (.cons y ρ) := by simp only [Comp.eval, h]

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

/-- The `prfMkStepPost` output map on the send branch. -/
@[expose] def withShM (P : Primitives) (r : (Ty.prod authRespTy prfMkCoreTy).denote) :
    (Ty.prod (.prod authRespTy prfMkCoreTy) idealShadowTy).denote :=
  (r, shOf P r.2.2.2.2.1.2.2.2)

/-- The `prfMkStepPost` output relation on the send branch. -/
@[expose] def MkPostRelF (x : (Ty.prod (.prod authRespTy prfMkCoreTy) idealShadowTy).denote)
    (r : (Ty.prod authRespTy prfMkCoreTy).denote) : Prop :=
  x.1 = r ∧ ShEmulInv x.2 r.2.2.2.2.1.2.2.2

theorem prfMkStepPost_elim_send (P : Primitives) (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy)
    (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (s : _) (hc : (v cont).eval ρ =
      .inl s) (hI : ShElimInv P ((v sh).eval ρ) s.2.2.1.1.2.2.2) :
    simulateQ (primElim0 P) ((prfMkStepPostHC S K cont mk sh).eval ρ) = withShM P <$> simulateQ (primElim0 P)
    ((prfMkStepPostC S K cont mk).eval ρ) := by
  unfold prfMkStepPostHC prfMkStepPostC
  unfold_vhelpers
  rw [caseSum_eval_inl hc, caseSum_eval_inl hc]
  (iterate 2 refine el_letEq _ rfl fun _ => ?_)
  refine el_letEqH _ rfl fun f hf => ?_
  have hI' : ShElimInv P ((v sh).eval ρ) f.1.2.2.2 := by
    subst hf
    exact hI
  clear hf
  (repeat' refine el_letEq _ rfl fun _ => ?_)
  exact el_bind _ (withShF P) (finishSendMk_elim S K P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_eval; exact hI'))
    fun _ => el_ret _ rfl

theorem prfMkStepPost_elim_recv (P : Primitives) (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy)
    (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (y : _) (hc : (v cont).eval ρ = .inr y) :
    simulateQ (primElim0 P) ((prfMkStepPostHC S K cont mk sh).eval ρ) = (·, (v sh).eval ρ) <$> simulateQ (primElim0 P)
    ((prfMkStepPostC S K cont mk).eval ρ) := by
  unfold prfMkStepPostHC prfMkStepPostC
  unfold_vhelpers
  rw [caseSum_eval_inr hc, caseSum_eval_inr hc]
  (repeat' refine el_letEq _ rfl fun _ => ?_)
  exact el_bindEq _ rfl fun _ => el_ret _ (by norm_eval)

theorem prfMkStepPost_emul_send (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (s : _) (hc : (v cont).eval ρ =
      .inl s) (hI : ShEmulInv ((v sh).eval ρ) s.2.2.1.1.2.2.2) :
    Emul pow8Q MkPostRelF ((prfMkStepPostHC S K cont mk sh).eval ρ) ((prfMkStepPostC S K cont mk).eval ρ) := by
  unfold prfMkStepPostHC prfMkStepPostC
  unfold_vhelpers
  rw [caseSum_eval_inl hc, caseSum_eval_inl hc]
  (iterate 2 refine eh_letEq rfl fun _ => ?_)
  refine eh_letEqH rfl fun f hf => ?_
  have hI' : ShEmulInv ((v sh).eval ρ) f.1.2.2.2 := by
    subst hf
    exact hI
  clear hf
  (repeat' refine eh_letEq rfl fun _ => ?_)
  exact eh_bind SendOutRelF (finishSendMk_emul S K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_eval; exact hI'))
    fun _ _ ⟨h1, h2⟩ =>
    eh_ret ⟨by norm_eval; rw [h1], by norm_eval; exact h2⟩

theorem prfMkStepPost_emul_recv (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (y : _) (hc : (v cont).eval ρ = .inr y) :
    Emul pow8Q (fun x r => x.1 = r ∧ x.2 = (v sh).eval ρ) ((prfMkStepPostHC S K cont mk sh).eval ρ)
    ((prfMkStepPostC S K cont mk).eval ρ) := by
  unfold prfMkStepPostHC prfMkStepPostC
  unfold_vhelpers
  rw [caseSum_eval_inr hc, caseSum_eval_inr hc]
  (repeat' refine eh_letEq rfl fun _ => ?_)
  exact eh_bindEq (Emul.rfl' _) fun _ => eh_ret ⟨rfl, by norm_eval⟩

end MkPost

/-! ## `cpaResume` (AEAD lane, stage-2 resume) -/

section CpaResume

/-- The `cpaResume` output map on the advantage side. -/
@[expose] def withShR (P : Primitives) (r : (Ty.prod authRespTy cpaStTy).denote) :
    (Ty.prod authRespTy (.prod cpaStTy idealShadowTy)).denote :=
  (r.1, (r.2, shOf P r.2.2.2.1.2.2.2))

/-- The `cpaResume` output relation on the query side. -/
@[expose] def CpaResumeRelF (x : (Ty.prod authRespTy (.prod cpaStTy idealShadowTy)).denote)
    (r : (Ty.prod authRespTy cpaStTy).denote) : Prop :=
  x.1 = r.1 ∧ x.2.1 = r.2 ∧ ShEmulInv x.2.2 r.2.2.2.1.2.2.2

theorem cpaResume_elim (P : Primitives) (cs : cpaStTy.denote) (sh : idealShadowTy.denote) (pl : cpaPayloadTy.denote)
    (t : (Ty.opt (B authMaxWireLen) : Ty pqSig).denote) (hI : ShElimInv P sh cs.2.2.1.2.2.2) :
    simulateQ (primElim0 P) (cpaResumeHC.eval (.cons (cs, sh) (.cons pl (.cons t .nil)))) =
      withShR P <$> simulateQ (primElim0 P) (cpaResumeC.eval (.cons cs (.cons pl (.cons t .nil)))) := by
  unfold cpaResumeHC cpaResumeC
  unfold_vhelpers
  exact el_letL _ (el_letL _ (el_letEq _ rfl fun _ => el_letEqH _ rfl fun _ hf => by
    subst hf; exact el_bind _ (withShF P) (finishCpa_elim2 P _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hI) fun _ =>
      el_ret _ rfl))

theorem cpaResume_emul (cs : cpaStTy.denote) (sh : idealShadowTy.denote) (pl : cpaPayloadTy.denote)
    (t : (Ty.opt (B authMaxWireLen) : Ty pqSig).denote) (hI : ShEmulInv sh cs.2.2.1.2.2.2) :
    Emul pow8Q CpaResumeRelF (cpaResumeHC.eval (.cons (cs, sh) (.cons pl (.cons t .nil))))
    (cpaResumeC.eval (.cons cs (.cons pl (.cons t .nil)))) := by
  unfold cpaResumeHC cpaResumeC
  unfold_vhelpers
  exact eh_letL (eh_letL (eh_letEq rfl fun _ => eh_letEqH rfl fun _ hf => by
    subst hf
    exact eh_bind SendOutRelF (finishCpa_emul2 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hI) fun _ _ ⟨h1, h2⟩ =>
      eh_ret ⟨by norm_eval; rw [h1], by norm_eval; rw [h1], by norm_eval; exact h2⟩))

end CpaResume

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine
