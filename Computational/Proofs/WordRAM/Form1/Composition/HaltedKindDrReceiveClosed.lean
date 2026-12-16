/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrReceiveSemNF` and the stage defs in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
-- proof-setup: allow-public-import (`DrRecvTailReachNF` in exported signatures)
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Closing the DR receive semantics (`HaltedKindDrReceiveClosed`, P3b-3, `#66` Track B)

Untrusted, proofs only. Discharges all five DR-receive semantic stages (`Pre`, `SpqrRecv`,
`ChainSetup`, `Consume`, `Finish`) directly via `CompRegimeKindSupp*` and exports
`drReceiveSemNF_full`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Costed (B BV256 E2EPureOp GhostStT PK U32 drRecvChainT e2eSig
  ghostPartsT spqrStatePartsT)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Ty Var atomicE2EOps atomicSig
  ghostSplitEval spqrJoinEval)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC drop1BE
  eval_takeSkippedFromListE findChainWithIdx5E getDZero5E gpCEps gpEp gpPrevCtr gpRcs gpRemId
  gpRk gpSc gpVer pushEvict5E replaceFirstChain5E sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRecvAfterAdvE
  drRecvChainSetupE drRecvConsumeC drRecvDhStepE drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_eval)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp spqrRecvV1BodyComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrMidWFK DrReceiveSemNF
  DrRecvChainSetupSemNF DrRecvConsumeSemNF DrRecvFinishSemNF DrRecvPreSemNF DrSpqrRecvSemNF
  PqTightK bLen drIe drOO drRcShpK drRecvJoin_wfW liftDrC sat_bv256_anyK sat_u32_anyK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (CSuppNF.iter_inv KESuppNF
  KSuppNF kSuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC_iter_pure
  pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.caseOpt
  KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.letE
  KESuppNF.letE_qFreeBody KESuppNF.none KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostSnapPartsShpW ghostSnapWFW_sat_parts)

section Helpers

private def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote := cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem unliftVal_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq _ _).trans (liftVal_heq x))

private theorem unliftVal_some_of {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    {a : (liftTy (Pt := Pt) (.opt t)).denote} {v : (liftTy (Pt := Pt) t).denote}
    (h : some v = a) : unliftVal a = some (unliftVal v) := by
  rw [← h]; obtain ⟨v', rfl⟩ : ∃ x, liftVal (Pt := Pt) x = v := ⟨_, liftVal_unliftVal v⟩
  rw [unliftVal_liftVal]; exact unliftVal_liftVal (t := .opt t) (some v')

private def unliftEnvK {ℓ : ℕ} {Pt : Type} :
    {Γ : List (Ty (e2eSig ℓ))} → Env (liftCtx (Pt := Pt) Γ) → Env Γ
  | [], _ => .nil
  | _ :: _, .cons x ρ => .cons (unliftVal x) (unliftEnvK ρ)

private theorem liftEnv_unliftEnvK {ℓ : ℕ} {Pt : Type} : {Γ : List (Ty (e2eSig ℓ))} →
    (ρ : Env (liftCtx (Pt := Pt) Γ)) → liftEnv (Pt := Pt) (unliftEnvK ρ) = ρ
  | [], .nil => rfl
  | _ :: _, .cons _ ρ => by simp only [unliftEnvK, liftEnv, liftVal_unliftVal, liftEnv_unliftEnvK ρ]

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "liftDrE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "KE" => KESuppNF S ℓ MP w hw A
local notation "KS" => KSuppNF S ℓ MP w hw A
local notation "LC" => liftDrC S ℓ MP
local notation "drE" => Expr (drOO ℓ MP)
local notation "drC" => Comp (drOO ℓ MP) (drIe ℓ)
local notation "LE" => fun Γ => Env (liftCtx (Pt := Pt) Γ)

omit [BitCodec Pt] in
private theorem liftDrE_evalU {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (ρ : LE Γ) (e : drE Γ t) : (liftDrE e).eval ρ = liftVal (e.eval (unliftEnvK ρ)) := by
  conv_lhs => rw [← liftEnv_unliftEnvK ρ]
  exact liftE2EExpr_eval _ _

private theorem kETrue {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ t) : KE P e fun _ _ => True := fun _ _ _ _ => trivial

private theorem kENone {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} :
    KE P (.none : Expr KO Γ (.opt t)) fun ρ y => ∀ v, y = some v → Q ρ v :=
  KESuppNF.none fun _ _ _ hv => nomatch hv

private theorem kEPair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    (ha : KE P ea Ra) (hb : KE P eb Rb) : KE P (.pair ea eb) fun ρ x => Ra ρ x.1 ∧ Rb ρ x.2 :=
  KESuppNF.pair ha hb fun _ _ _ _ hx hy => ⟨hx, hy⟩

private theorem kEVar0 {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env (a :: Γ) → Prop} : KE P (.var .zero : Expr KO (a :: Γ) a) fun ρ y => y = envHd ρ :=
  KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl

private theorem sat_drRcK_of_len (rc : (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.drRecvChainT (drRcShpK ℓ Pt) rc :=
  ⟨⟨le_rfl, by change (BitCodec.encode rc.1).length ≤ 256; rw [pk_len]⟩,
   by cases rc.2.1 with
     | none => exact trivial
     | some ck => exact ⟨sat_bv256_anyK ck.1, sat_u32_anyK ck.2⟩,
   h, fun mk _ => ⟨sat_bv256_anyK mk.1, sat_u32_anyK mk.2⟩⟩

private theorem get_zero_hd {S0} {Γ0 : List (Ty S0)} {t0} (ρ : Env (t0 :: Γ0)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

private theorem get_succ_tl {S0} {Γ0 : List (Ty S0)} {t0 u0} (ρ : Env (u0 :: Γ0)) (v : Var Γ0 t0) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

/-! ### Stage 1: `Pre` & `Finish` -/

private theorem drRecvPreSemNF : DrRecvPreSemNF S ℓ Pt MP w hw A := by
  intro epMax W_c _ Γ P gE cE hg hc
  refine KESuppNF.letE_qFreeBody (kEPair hg hc) rfl ?_
  rintro ρ ⟨g, c⟩ _ ⟨hg', hc'⟩ v hv
  rw [liftDrE_evalU] at hv
  have hunl : unliftEnvK (Γ := .prod GhostStT (B 32) :: Γ) (.cons (g, c) ρ) =
      .cons (g, c) (unliftEnvK ρ) :=
    congrArg (Env.cons · _) (unliftVal_liftVal (Pt := Pt) (t := .prod GhostStT (B 32)) (g, c))
  rw [hunl] at hv
  simp only [Expr.eval, eval_e2ePureOp, gpVer, gpRemId, sessionVersionEffE, Expr.v0, Expr.v1,
    Expr.v2, Env.get] at hv
  change _ = some v at hv
  rcases hpx : AtomicPureOp.eval ℓ Pt .signalMsgParse c with _ | ⟨hdr, ct, pq, addr⟩
  · have hpx' : E2EPureOp.eval (ℓ := ℓ) .signalMsgParse c = none := hpx
    simp only [hpx'] at hv; cases hv
  · have hpx' : E2EPureOp.eval (ℓ := ℓ) .signalMsgParse c = some (hdr, ct, pq, addr) := hpx
    have hsum := signalMsgParse_eval_sum_le ℓ Pt c hpx
    have h1 := aEnc_bytes_length ℓ Pt 32 c
    have hB : ∀ x : (B 32 : Ty (e2eSig ℓ)).denote, x.length ≤ c.length →
        bLen ℓ Pt (liftVal (Pt := Pt) (t := B 32) x) ≤ W_c := fun x hx => by
      have hx' := aEnc_bytes_length ℓ Pt 32 x
      rw [show liftVal (Pt := Pt) (t := B 32) x = x from eq_of_heq (liftVal_heq (t := B 32) x)]
      simp only [bLen] at hc' ⊢; omega
    simp only [hpx'] at hv
    split_ifs at hv <;> (try split at hv) <;> cases hv <;>
      exact ⟨by
          have hgs : liftVal (Pt := Pt) (t := ghostPartsT) (E2EPureOp.eval (ℓ := ℓ) .ghostStateSplit g) =
              ghostSplitEval g := eq_of_heq (liftVal_heq (t := ghostPartsT) _)
          change Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax)
            (liftVal (Pt := Pt) (t := ghostPartsT) (E2EPureOp.eval (ℓ := ℓ) .ghostStateSplit g))
          rw [hgs]; exact ghostSnapWFW_sat_parts hg',
        hB ct (by omega), hB pq (by omega)⟩

private theorem drRecvFinishSemNF : DrRecvFinishSemNF S ℓ Pt MP w hw A := by
  intro epMax _ hep _ _ _ _ remIdE msgCtrE _ _ _ _ hc hp hct hmid hco hpq
  have hpair := kEPair (kEPair hc hp)
    (kEPair (kEPair (kETrue (liftDrE remIdE)) (kEPair (kETrue (liftDrE msgCtrE)) hct))
      (kEPair hmid (kEPair hco hpq)))
  refine KESuppNF.letE hpair (KESuppNF.letE (Ra := fun _ _ => True) (kETrue _)
    (KESuppNF.ite (kETrue _)
      (KESuppNF.caseOpt (kETrue _) kENone (KESuppNF.of_qFree rfl fun ρ hP => ?_)) kENone))
  match ρ, hP with
  | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, ⟨⟨_, hp'⟩, ⟨_, hmid', hco', hpq'⟩⟩⟩, _⟩, _⟩, _⟩ =>
    intro v hv; obtain rfl := Option.some.inj hv
    exact ⟨drRecvJoin_wfW hep _ hp' _ hmid' _ hco' _ hpq', hmid'.2.2.1,
      Nat.succ_le_of_lt (BitVec.isLt _)⟩

/-! ### Stage 2: `SpqrRecv` -/

private abbrev RPq (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (y : (liftTy (Pt := Pt) (.opt (.prod (B 32) (.opt BV256)) : Ty (e2eSig ℓ))).denote) : Prop :=
  ∀ v, y = some v → PqTightK ℓ Pt v.1

private theorem spqr_bind {Γ a t} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (m : drC Γ a) (k : drC (a :: Γ) t) (hk : KS (fun _ => True) (LC k) fun _ y => R y) :
    KS (fun _ => True) (LC (.bind m k)) fun _ y => R y :=
  KSuppNF.bind (fun _ _ _ _ => trivial) (hk.conseq (fun _ _ => trivial) fun _ _ _ h => h)

private theorem spqr_ite {Γ t} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (b : drE Γ .bool) (c d : drC Γ t)
    (hc : KS (fun _ => True) (LC c) fun _ y => R y)
    (hd : KS (fun _ => True) (LC d) fun _ y => R y) :
    KS (fun _ => True) (LC (.ite b c d)) fun _ y => R y :=
  KSuppNF.ite (kETrue _) (hc.conseq (fun _ _ => trivial) fun _ _ _ h => h)
    (hd.conseq (fun _ _ => trivial) fun _ _ _ h => h)

private theorem spqr_caseOpt {Γ a t} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (e : drE Γ (.opt a)) (n : drC Γ t) (s : drC (a :: Γ) t)
    (hn : KS (fun _ => True) (LC n) fun _ y => R y)
    (hs : KS (fun _ => True) (LC s) fun _ y => R y) :
    KS (fun _ => True) (LC (.caseOpt e n s)) fun _ y => R y :=
  KSuppNF.caseOpt (kETrue _) (hn.conseq (fun _ _ => trivial) fun _ _ _ h => h)
    (hs.conseq (fun _ _ => trivial) fun _ _ _ h => h)

private theorem spqr_none {Γ} :
    KS (fun _ => True) (LC (.ret (Γ := Γ) (.none : drE Γ (.opt (.prod (B 32) (.opt BV256))))))
      fun _ y => RPq ℓ Pt y := KSuppNF.ret kENone

private theorem pqTight_of_len (bs : (Ty.base (.bytes 32) : Ty (atomicSig ℓ Pt)).denote)
    (h : bs.length ≤ 352000) : PqTightK ℓ Pt bs :=
  ⟨by show (bs.length + 31) / 32 ≤ 11000; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length]; omega⟩

private theorem spqr_lit {Γ} :
    KS (fun _ => True) (LC (.ret (.some (.pair (e2ePureOp (Γ := Γ) (.bytesLit 32 []) .unit)
        (.none : drE Γ (.opt BV256)))))) fun _ y => RPq ℓ Pt y := by
  refine KSuppNF.ret_pure _ (isPure_liftE2E _ (by dsimp only [ExprOps, IsInlE2EOp, e2ePureOp]; repeat constructor))
    fun ρ _ v hv => ?_
  obtain rfl := Option.some.inj (hv : some ((liftDrE
    (e2ePureOp (Γ := Γ) (.bytesLit 32 []) .unit)).eval ρ, (none : Option (BitVec 256))) = some v)
  exact pqTight_of_len (bs := []) (Nat.zero_le _)

private theorem spqr_join {Γ} (X : drE Γ spqrStatePartsT) (Y : drE Γ (.opt BV256))
    (hX : ExprOps IsInlE2EOp X) (hY : ExprOps IsInlE2EOp Y) :
    KS (fun _ => True) (LC (.ret (.some (.pair (e2ePureOp .spqrStateJoin X) Y))))
      fun _ y => RPq ℓ Pt y := by
  refine KSuppNF.ret_pure _ (isPure_liftE2E (.some (.pair (e2ePureOp .spqrStateJoin X) Y))
    ⟨⟨trivial, hX⟩, hY⟩) fun ρ _ v hv => ?_
  obtain rfl := Option.some.inj hv
  exact pqTight_of_len (bs := spqrJoinEval (ℓ := ℓ) (Pt := Pt) _) (List.length_take_le (32 * 11000) _)

private theorem drSpqrRecvSemNF : DrSpqrRecvSemNF S ℓ Pt MP w hw A := by
  intro Γ P e _
  have hMain : KS (fun _ => True) (LC (spqrRecvComp (drIe ℓ) e)) fun _ y => RPq ℓ Pt y := by
    unfold spqrRecvComp
    refine spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none (spqr_caseOpt _ _ _ spqr_none
      (spqr_bind _ _ (spqr_ite _ _ _ spqr_none (spqr_ite _ _ _ spqr_none
        (spqr_ite _ _ _ spqr_lit (spqr_ite _ _ _ ?_
          (spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none ?_)))))))))
    · unfold spqrRecvGreaterComp
      refine spqr_bind _ _ (spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none
        (spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none (spqr_join _ _ ?_ ?_)))))
      all_goals (dsimp only [ExprOps, Expr.v0, Expr.v4]; repeat constructor)
    · unfold spqrRecvV1BodyComp
      refine spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_lit
        (spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none
          (spqr_bind _ _ (spqr_caseOpt _ _ _ spqr_none (spqr_join _ _ ?_ ?_))))))
      all_goals (dsimp only [ExprOps, Expr.v0, Expr.v2]; repeat constructor)
  exact hMain.conseq (fun _ _ => trivial) fun _ _ _ h => h

/-! ### Stage 3: `ChainSetup` -/

private theorem foldr_drop1 {α : Type} :
    ∀ l : List α, l.foldr (fun x (acc : List α × List α) => (x :: acc.1, acc.1)) ([], []) = (l, l.drop 1)
  | [] => rfl
  | _ :: xs => by rw [List.foldr_cons, foldr_drop1 xs]; rfl

private theorem foldr_slot_mem {α β : Type} (g : α → β × α → β × α)
    (hg : ∀ x acc, (g x acc).2 = x ∨ (g x acc).2 = acc.2) (z : β × α) :
    ∀ (l M : List α), (∀ y ∈ l, y ∈ M) → (l.foldr g z).2 = z.2 ∨ (l.foldr g z).2 ∈ M
  | [], _, _ => .inl rfl
  | x :: xs, M, hM => by
    rw [List.foldr_cons]
    rcases hg x (xs.foldr g z) with h | h
    · rw [h]; exact .inr (hM x List.mem_cons_self)
    · rw [h]; exact foldr_slot_mem g hg z xs M fun y hy => hM y (List.mem_cons_of_mem x hy)

private theorem foldr_optSlot_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ x acc, (g x acc).2 = some x ∨ (g x acc).2 = acc.2) (z : β × Option α) (hz : z.2 = none) :
    ∀ (l M : List α), (∀ y ∈ l, y ∈ M) → ∀ r, (l.foldr g z).2 = some r → r ∈ M
  | [], _, _, _, h => by rw [List.foldr_nil, hz] at h; cases h
  | x :: xs, M, hM, r, h => by
    rw [List.foldr_cons] at h
    rcases hg x (xs.foldr g z) with h' | h'
    · rw [h'] at h; cases h; exact hM x List.mem_cons_self
    · rw [h'] at h
      exact foldr_optSlot_mem g hg z hz xs M (fun y hy => hM y (List.mem_cons_of_mem x hy)) r h

omit [BitCodec Pt] in
private theorem lift_pushEvict5E_spec {Γ t} (xs : drE Γ (.list t)) (x : drE Γ t) (ρ : LE Γ) :
    ((liftDrE (pushEvict5E xs x)).eval ρ).length ≤ 5 ∧
      ∀ z ∈ (liftDrE (pushEvict5E xs x)).eval ρ,
        z ∈ (liftDrE xs).eval ρ ∨ z = (liftDrE x).eval ρ := by
  simp only [pushEvict5E, drop1BE, Expr.v0, Expr.v1, liftE2EExpr, Expr.eval, liftVar, Env.get]
  refine ⟨List.length_take_le _ _, fun z hz => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hz) with h | h
  · left; split at h
    · exact h
    · rw [foldr_drop1] at h; exact List.mem_of_mem_take (List.mem_of_mem_drop h)
  · right; simpa using h

private theorem dhStep_kESuppNF {Γ} {P : LE Γ → Prop} (epMax : ℕ)
    (partsE : drE Γ ghostPartsT) (theirE : drE Γ PK) (rcCoinsE : drE Γ BV256)
    (hparts : KE P (liftDrE partsE)
      fun _ p => Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p) :
    KE P (liftDrE (drRecvDhStepE partsE theirE rcCoinsE))
      fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000 := by
  unfold drRecvDhStepE
  refine KESuppNF.letE (kEPair hparts (kEPair (kETrue _) (kETrue _)))
    (KESuppNF.caseOpt (kETrue _) kENone (KESuppNF.caseOpt (kETrue _) kENone
      (KESuppNF.letE (kETrue _) (KESuppNF.caseOpt (kETrue _) kENone (KESuppNF.pure _ ?_ ?_)))))
  · exact isPure_liftE2E _ (by
      dsimp only [ExprOps, IsInlE2EOp, e2ePureOp, pushEvict5E, drop1BE, gpRcs, gpEp, gpCEps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3]; repeat constructor)
  intro ρ hP v hv
  match ρ, hP with
  | .cons p2 (.cons kp (.cons p1 (.cons sc (.cons x ρ)))), ⟨⟨⟨⟨⟨_, hsat, _⟩, _⟩, _⟩, _⟩, _⟩ =>
    obtain rfl := Option.some.inj hv
    have hrcs := hsat.2.2.2.2.2.2.2.2.2.2.1
    have hep := hsat.2.2.2.2.2.2.2.1
    have hcEps := hsat.2.2.2.2.2.2.2.2.1
    let ρ' := Env.cons p2 (.cons kp (.cons p1 (.cons sc (.cons x ρ))))
    refine ⟨⟨?_, Nat.succ_le_succ hep, Nat.succ_le_succ hep, ?_⟩, Nat.zero_le _⟩
    · have hs := lift_pushEvict5E_spec (Pt := Pt) (MP := MP)
        (gpRcs (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst)
        (.pair (Expr.var (.succ (.succ (.succ (.succ .zero))))).snd.fst
          (.pair (.some (.pair Expr.v2.snd (e2ePureOp (.u32Lit 0#32) .unit))) .nil)) ρ'
      simp only [liftE2EExpr, Expr.eval] at hs ⊢
      exact ⟨hs.1, fun z hz => (hs.2 z hz).elim (hrcs.2 z) fun h => h ▸ sat_drRcK_of_len _ (Nat.zero_le _)⟩
    · have hs := lift_pushEvict5E_spec (Pt := Pt) (MP := MP)
        (gpCEps (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst)
        ((gpEp (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst).add (.nat 1)) ρ'
      simp only [liftE2EExpr, Expr.eval] at hs ⊢
      exact ⟨hs.1, fun z hz =>
        (hs.2 z hz).elim (fun h => Nat.le_succ_of_le (hcEps.2 z h)) fun h => h ▸ Nat.succ_le_succ hep⟩

private theorem drRecvChainSetupSemNF : DrRecvChainSetupSemNF S ℓ Pt MP w hw A := by
  intro epMax _ Γ P partsE theirE rcCoinsE hparts _ _
  unfold drRecvChainSetupE
  refine KESuppNF.letE (kEPair hparts (kEPair (kETrue _) (kETrue _)))
    (KESuppNF.letE (Ra := fun ρ f => f = (liftDrE
        (findChainWithIdx5E (gpRcs Expr.v0.fst) Expr.v0.snd.fst)).eval ρ)
      (KESuppNF.pure _ (isPure_liftE2E _ (by
        dsimp only [ExprOps, IsInlE2EOp, e2ePureOp, findChainWithIdx5E, gpRcs, Expr.v0, Expr.v1, Expr.v2]
        repeat constructor)) fun _ _ => rfl)
      (KESuppNF.caseOpt
        (Re := fun (ρ : LE (.prod .nat (.opt drRecvChainT) :: .prod ghostPartsT (.prod PK BV256) :: Γ)) o =>
          o = (envHd ρ).2)
        (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
        (dhStep_kESuppNF epMax _ _ _ (KESuppNF.of_qFree rfl fun
          | .cons _ (.cons _ _), ⟨⟨⟨_, hsat, _⟩, _⟩, _⟩ => hsat))
        (KESuppNF.caseOpt (kETrue _) kENone (KESuppNF.pure _ ?_ ?_))))
  · exact isPure_liftE2E _ (by
      dsimp only [ExprOps, getDZero5E, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3]; repeat constructor)
  intro ρ hP v hv
  match ρ, hP with
  | .cons _ (.cons rc (.cons _ (.cons x ρ))), ⟨⟨⟨⟨_, hsat, _⟩, hf⟩, horc⟩, _⟩ =>
    obtain rfl := Option.some.inj hv
    have hrc : rc ∈ (liftDrE (gpRcs Expr.v0.fst)).eval (.cons x ρ) := by
      have h' : ((liftDrE (findChainWithIdx5E (gpRcs Expr.v0.fst) Expr.v0.snd.fst)).eval (.cons x ρ)).2 = some rc :=
        hf ▸ horc.symm
      simp only [findChainWithIdx5E, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, Expr.eval, liftVar, Env.get] at h'
      exact foldr_optSlot_mem _ (fun _ _ => by split <;> simp) _ rfl _ _
        (fun y hy => List.mem_of_mem_take hy) rc h'
    have hrcs := hsat.2.2.2.2.2.2.2.2.2.2.1
    have hep := hsat.2.2.2.2.2.2.2.1
    have hcEps := hsat.2.2.2.2.2.2.2.2.1
    refine ⟨⟨hrcs, Nat.le_succ_of_le hep, ?_,
      sat_mono (aEnc ℓ Pt) (.list .nat) (5, epMax) (5, epMax + 1) _ ⟨le_rfl, Nat.le_succ epMax⟩ hcEps⟩,
      (hrcs.2 rc hrc).2.2.1⟩
    simp only [getDZero5E, Expr.v0, Expr.v1, liftE2EExpr, Expr.eval, liftVar, Env.get]
    split
    · rcases foldr_slot_mem (fun x (acc : Bool × ℕ) => if acc.1 then acc else (true, x))
        (fun _ _ => by split <;> simp) (false, 0) _ _ (fun _ h => h) with h | h
      · rw [h]; exact Nat.zero_le _
      · exact Nat.le_succ_of_le (hcEps.2 _ (List.mem_of_mem_take (List.mem_of_mem_take h)))
    · exact Nat.zero_le _

/-! ### Stage 4: `Consume` -/

private def RcsOK {α β γ : Type} (l : List (α × β × List γ)) : Prop :=
  l.length ≤ 5 ∧ ∀ c ∈ l, c.2.2.length ≤ 2000

omit [BitCodec Pt] in
private theorem rcsOK_liftVal (l : (Ty.list (drRecvChainT (ℓ := ℓ))).denote) :
    RcsOK (liftVal (Pt := Pt) l) ↔ RcsOK l := by
  have hl : ∀ c : (drRecvChainT (ℓ := ℓ)).denote, (liftVal (Pt := Pt) c).2.2.length = c.2.2.length :=
    fun ⟨_, _, _⟩ => by simp [liftVal]
  change (l.map liftVal).length ≤ 5 ∧ (∀ c ∈ l.map (liftVal (Pt := Pt)), c.2.2.length ≤ 2000) ↔ _
  simp only [RcsOK, List.length_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hl]

private theorem foldr_replace_inv {α : Type} (p : α → Bool) (n : α) :
    ∀ l : List α,
      let r := l.foldr (fun x acc => (x :: acc.1, if p x = true then n :: acc.1 else x :: acc.2)) ([], [])
      r.1 = l ∧ r.2.length = l.length ∧ ∀ y ∈ r.2, y ∈ l ∨ y = n
  | [] => ⟨rfl, rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := foldr_replace_inv p n xs
    simp only [List.foldr_cons]
    refine ⟨by rw [h1], by split <;> simp [h1, h2], fun y hy => ?_⟩
    split at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr rfl
      · rw [h1] at hy; exact .inl (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl List.mem_cons_self
      · exact (h3 y hy).imp (List.mem_cons_of_mem _) id

omit [BitCodec Pt] in
private theorem replace_core {Γ} (σ : Env Γ) (rcs : drE Γ (.list drRecvChainT))
    (their : drE Γ PK) (newRc : drE Γ drRecvChainT)
    (hr : RcsOK (rcs.eval σ)) (hn : (newRc.eval σ).2.2.length ≤ 2000) :
    RcsOK ((replaceFirstChain5E rcs their newRc).eval σ) := by
  simp only [replaceFirstChain5E, Expr.eval, eval_e2ePureOp, E2EPureOp.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
  rw [List.take_of_length_le hr.1]
  obtain ⟨_, h2, h3⟩ := foldr_replace_inv _ (newRc.eval σ) (rcs.eval σ)
  exact ⟨h2 ▸ hr.1, fun c hc => (h3 c hc).elim (hr.2 c) fun h => h ▸ hn⟩

omit [BitCodec Pt] in
private theorem takeSkipped_core {Γ} (σ : Env Γ) (theirE : drE Γ PK) (msgCtrE : drE Γ U32)
    (rcs1E : drE Γ (.list drRecvChainT)) (activeE : drE Γ (drChainActiveT ℓ))
    (hr : RcsOK (rcs1E.eval σ)) (ha : (activeE.eval σ).2.length ≤ 2000) :
    ∀ p, (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE).eval σ = some p → RcsOK p.2 := by
  intro p hp
  simp only [drRecvTakeSkippedE, Expr.eval] at hp
  let σ' : Env (.prod (.prod PK U32) (.prod (.list drRecvChainT) (drChainActiveT ℓ)) :: Γ) :=
    .cons ((theirE.eval σ, msgCtrE.eval σ), (rcs1E.eval σ, activeE.eval σ)) σ
  have htk := eval_takeSkippedFromListE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
    (Expr.snd (Expr.fst Expr.v0)) σ' (by simpa [σ', Expr.eval, Expr.v0] using ha)
  have hr2 : ((takeSkippedFromListE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
      (Expr.snd (Expr.fst Expr.v0))).eval σ').2.length ≤ 2000 := by
    split at htk <;> rw [htk]
    · exact ha
    · exact le_trans (List.length_eraseIdx_le _ _) ha
  revert hp hr2
  generalize (takeSkippedFromListE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
      (Expr.snd (Expr.fst Expr.v0))).eval σ' = r
  rcases r with ⟨_ | _, _⟩
  · intro hp _; simp [Expr.eval, Expr.v0] at hp
  · intro hp hr2
    simp only [Expr.eval, Expr.v0, Env.get, Option.some.injEq] at hp; subst hp
    exact replace_core _ _ _ _ hr hr2

private theorem kENoneU {Γ t} {P : LE Γ → Prop} {Q : t.denote → Prop} :
    KE P (liftDrE (.none : drE Γ (.opt t))) fun _ y => ∀ v, unliftVal (t := .opt t) y = some v → Q v :=
  KESuppNF.none fun _ _ _ hv => by
    rw [show (none : Option (liftTy (Pt := Pt) t).denote) = liftVal (t := .opt t) none from rfl,
      unliftVal_liftVal] at hv; cases hv

private theorem kELiftPure {Γ t} {P : LE Γ → Prop} {e : drE Γ t} (hp : ExprOps IsInlE2EOp e)
    {R : LE Γ → (liftTy (Pt := Pt) t).denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (liftVal (Pt := Pt) (e.eval (unliftEnvK ρ)))) :
    KE P (liftDrE e) R :=
  KESuppNF.pure _ (isPure_liftE2E e hp) fun ρ hP => by rw [liftDrE_evalU]; exact h ρ hP

private theorem drRet {Γ t} {P : LE Γ → Prop} {e : drE Γ t} {R}
    (he : KE P (liftDrE e) R) : KS P (LC (.ret e)) R := KSuppNF.ret he

private theorem drBind {Γ a t} {P : LE Γ → Prop} {c : drC Γ a} {k : drC (a :: Γ) t} {Ra R}
    (hc : KS P (LC c) Ra)
    (hk : KS (fun ρ' : LE (a :: Γ) => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ'))
      (LC k) (fun ρ' y => R (envTl ρ') y)) : KS P (LC (.bind c k)) R := KSuppNF.bind hc hk

private theorem drIte {Γ t} {P : LE Γ → Prop} {b : drE Γ .bool} {c d : drC Γ t} {R}
    (hc : KS P (LC c) R) (hd : KS P (LC d) R) : KS P (LC (.ite b c d)) R :=
  KSuppNF.ite (kETrue _) (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

private theorem drCaseOptV0 {Γ a t} {P : LE (.opt a :: Γ) → Prop} {n : drC (.opt a :: Γ) t}
    {s : drC (a :: .opt a :: Γ) t} {R} (hn : KS P (LC n) R)
    (hs : KS (fun ρ' : LE (a :: .opt a :: Γ) => P (envTl ρ') ∧ some (envHd ρ') = envHd (envTl ρ'))
      (LC s) (fun ρ' y => R (envTl ρ') y)) : KS P (LC (.caseOpt .v0 n s)) R :=
  KSuppNF.caseOpt kEVar0 (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) hs

private theorem drIterInv {Γ t} {P : LE Γ → Prop} (n : ℕ) {e : drE Γ t} {body : drC (t :: Γ) t}
    (hp : ExprOps IsInlE2EOp e) (Inv : LE Γ → (liftTy (Pt := Pt) t).denote → Prop)
    (he : ∀ ρ, P ρ → Inv ρ (liftVal (Pt := Pt) (e.eval (unliftEnvK ρ))))
    (hb : KS (fun ρ' : LE (t :: Γ) => P (envTl ρ') ∧ Inv (envTl ρ') (envHd ρ'))
      (LC body) (fun ρ' y => Inv (envTl ρ') y)) : KS P (LC (.iter n e body)) Inv := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  change CompRegimeKindSupp.CSuppNF A P
    (HaltedKindSimBase.lowerKindC S ℓ MP w hw (.iter n (liftDrE e) (LC body))) Inv
  rw [lowerKindC_iter_pure S ℓ MP w hw n _ _ (isPure_liftE2E e hp)]
  exact CSuppNF.iter_inv n Inv (fun ρ hP => by rw [pureifyExpr_eval, liftDrE_evalU]; exact he ρ hP)
    (kSuppNF_iff_cSuppNF.1 hb)

private theorem drELetE {Γ a b} {P : LE Γ → Prop} {ea : drE Γ a} {eb : drE (a :: Γ) b} {Ra R}
    (ha : KE P (liftDrE ea) Ra)
    (hb : KE (fun ρ' : LE (a :: Γ) => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ'))
      (liftDrE eb) (fun ρ' y => R (envTl ρ') y)) : KE P (liftDrE (.letE ea eb)) R :=
  KESuppNF.letE ha hb

private theorem drEIte {Γ t} {P : LE Γ → Prop} {b : drE Γ .bool} {c d : drE Γ t} {R}
    (hc : KE P (liftDrE c) R) (hd : KE P (liftDrE d) R) : KE P (liftDrE (.ite b c d)) R :=
  KESuppNF.ite (kETrue _) (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

private theorem drECaseOpt {Γ a t} {P : LE Γ → Prop} {e : drE Γ (.opt a)} {n : drE Γ t}
    {s : drE (a :: Γ) t} {R} (hn : KE P (liftDrE n) R)
    (hs : KE (fun ρ' : LE (a :: Γ) => P (envTl ρ')) (liftDrE s) (fun ρ' y => R (envTl ρ') y)) :
    KE P (liftDrE (.caseOpt e n s)) R :=
  KESuppNF.caseOpt (kETrue _) (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

private theorem drECaseOptV0 {Γ a t} {P : LE (.opt a :: Γ) → Prop} {n : drE (.opt a :: Γ) t}
    {s : drE (a :: .opt a :: Γ) t} {R} (hn : KE P (liftDrE n) R)
    (hs : KE (fun ρ' : LE (a :: .opt a :: Γ) => P (envTl ρ') ∧ some (envHd ρ') = envHd (envTl ρ'))
      (liftDrE s) (fun ρ' y => R (envTl ρ') y)) : KE P (liftDrE (.caseOpt .v0 n s)) R :=
  KESuppNF.caseOpt kEVar0 (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) hs

private theorem drRecvConsumeSemNF : DrRecvConsumeSemNF S ℓ Pt MP w hw A := by
  intro Γ P theirE msgCtrE rcs1E activeE _ _ hR hA
  have hPair : KE P (liftDrE (.pair (.pair theirE msgCtrE) (.pair rcs1E activeE)))
      fun _ x => RcsOK (unliftVal x).2.1 ∧ (unliftVal x).2.2.2.length ≤ 2000 := by
    refine (kEPair (kEPair (kETrue _) (kETrue _)) (kEPair hR hA)).conseq (fun _ h => h)
      fun _ y _ ⟨_, hr, ha⟩ => ?_
    let tPair : Ty (e2eSig ℓ) := .prod (.prod PK U32) (.prod (.list drRecvChainT) (drChainActiveT ℓ))
    obtain ⟨⟨⟨t, m⟩, ⟨r, a⟩⟩, rfl⟩ : ∃ x : tPair.denote, liftVal (Pt := Pt) (t := tPair) x = y :=
      ⟨unliftVal (t := tPair) y, liftVal_unliftVal (t := tPair) y⟩
    rw [unliftVal_liftVal]
    exact ⟨(rcsOK_liftVal r).1 ⟨hr.1, fun c hc => (hr.2 c hc).2.2.1⟩,
      by dsimp only [tPair, liftVal] at ha; simpa [drChainActiveT] using ha⟩
  have hMid : KS P (LC (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      fun _ y => ∀ p, unliftVal y = some p → RcsOK p.2 := by
    unfold drRecvConsumeC
    refine drBind (drRet hPair) (drIte (drRet (kELiftPure ?_ fun ρ hP => by
        rw [unliftVal_liftVal]
        match ρ, hP with | .cons _ _, ⟨_, hIn⟩ => exact takeSkipped_core _ _ _ _ _ hIn.1 hIn.2))
      (drIte (drRet kENoneU) ?_))
    · dsimp only [ExprOps, IsInlE2EOp, Expr.v0, e2ePureOp, drRecvTakeSkippedE, takeSkippedFromListE, replaceFirstChain5E]
      repeat constructor
    · unfold advanceSingleChainC
      refine drBind (Ra := fun _ a => ∀ v, unliftVal a = some v → v.2.length ≤ 2000) ?_
        (drCaseOptV0 (drRet kENoneU) ?_)
      · refine drBind (drRet (kELiftPure (R := fun ρ x => unliftVal x =
            Expr.eval (.pair (.nat 2000) (.pair (.snd (.fst .v0))
              (.some (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))))) (unliftEnvK ρ))
          (by dsimp only [ExprOps, Expr.v0]; repeat constructor) fun _ _ => unliftVal_liftVal _)) ?_
        refine drIterInv 25000 (by trivial) _
          (fun ρ ⟨⟨_, hIn⟩, hx⟩ => by
            rw [unliftVal_liftVal]; intro v hv
            have hv' : (unliftVal (envHd ρ)).2.2 = some v := by cases ρ; exact hv
            rw [hx] at hv'; obtain rfl := Option.some.inj hv'
            cases ρ with | cons _ ρ' => cases ρ' with | cons _ _ => exact hIn.2)
          (drRet (drECaseOptV0 kENoneU (drEIte
            (drECaseOpt kENoneU (kELiftPure (by dsimp only [ExprOps, Expr.v0, Expr.v1, Expr.v3]; repeat constructor)
              fun ρ hP => by
                rw [unliftVal_liftVal]; intro u hu; obtain rfl := Option.some.inj (hu : some _ = some u)
                match ρ, hP with
                | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
                  exact (List.length_take_le _ _).trans_eq (congrArg Prod.fst hx)))
            (kELiftPure (by trivial) fun ρ hP => by
              rw [unliftVal_liftVal]; intro u hu; obtain rfl := Option.some.inj (hu : some _ = some u)
              match ρ, hP with | .cons _ (.cons _ _), ⟨⟨_, ha⟩, hv⟩ => exact ha _ (unliftVal_some_of hv)))))
      · unfold drRecvAfterAdvE
        refine drRet (drELetE (a := .prod PK (.prod (.list drRecvChainT) (drChainActiveT ℓ)))
          (Ra := fun _ u => RcsOK (unliftVal u).2.1 ∧ (unliftVal u).2.2.2.length ≤ 2000)
          (kELiftPure (by dsimp only [ExprOps, Expr.v0, Expr.v2]; repeat constructor)
            fun ρ hP => by
              rw [unliftVal_liftVal]
              match ρ, hP with
              | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hIn⟩, hb⟩, hv⟩ => exact ⟨hIn.1, hb _ (unliftVal_some_of hv)⟩)
          (drECaseOpt kENoneU (kELiftPure
            (by dsimp only [ExprOps, IsInlE2EOp, Expr.v0, Expr.v1, e2ePureOp, replaceFirstChain5E]; repeat constructor)
            fun ρ hP => by
              rw [unliftVal_liftVal]; intro p hp; obtain rfl := Option.some.inj (hp : some _ = some p)
              match ρ, hP with | .cons _ (.cons _ _), ⟨_, hAft⟩ => exact replace_core _ _ _ _ hAft.1 hAft.2)))
  refine hMid.conseq (fun _ h => h) fun _ y _ hOut => ?_
  obtain ⟨y', rfl⟩ : ∃ x, liftVal (Pt := Pt) x = y := ⟨_, liftVal_unliftVal y⟩
  rw [unliftVal_liftVal] at hOut
  intro p hp
  cases y' with
  | none => exact absurd hp (by simp [liftVal])
  | some q =>
    obtain ⟨a, l⟩ := q
    obtain rfl := Option.some.inj (hp : some (liftVal (Pt := Pt) (a, l)) = some p)
    have hl := (rcsOK_liftVal (Pt := Pt) l).2 (hOut _ rfl)
    exact ⟨hl.1, fun c hc => sat_drRcK_of_len c (hl.2 c hc)⟩

end Helpers

/-! ## Closed DR-receive semantics (`drReceiveSemNF_full`) -/

/-- **`DrReceiveSemNF`, fully closed** (`hRecv`): all five receive stages discharged, for every
word size and answer predicate. -/
theorem drReceiveSemNF_full {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} :
    DrReceiveSemNF S ℓ Pt MP w hw A := by
  intro epMax W_c hep Γ P e he
  refine KSuppNF.bind he (KSuppNF.caseOpt
    (drRecvPreSemNF epMax W_c (by omega) (_ :: Γ) _ (.fst .v0) (.fst (.snd .v0))
      (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx, _⟩ => hx)
      (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, _, hx⟩ => hx))
    kENone (KSuppNF.caseOpt
    (drRecvChainSetupSemNF epMax hep (_ :: _ :: Γ) _ (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1))
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), ⟨_, hpre⟩ => (hpre _ rfl).1)
      (kETrue _) (kETrue _))
    kENone (KSuppNF.bind
    (drRecvConsumeSemNF (_ :: _ :: _ :: Γ) _ (.fst (.snd (.snd .v1)))
      (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0)
      (kETrue _) (kETrue _)
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨_, hch⟩ => (hch _ rfl).1.1)
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨_, hch⟩ => (hch _ rfl).2))
    (KSuppNF.caseOpt kEVar0 kENone (KSuppNF.bind
    (drSpqrRecvSemNF (_ :: _ :: _ :: _ :: _ :: Γ) _ _
      (KESuppNF.of_qFree rfl fun
        | .cons _ (.cons _ (.cons _ (.cons pre (.cons _ _)))), ⟨⟨⟨⟨_, hpre⟩, _⟩, _⟩, _⟩ =>
          (hpre pre rfl).1.2.2.2.2.2.2.2.2.2.2.2.2))
    (KSuppNF.caseOpt kEVar0 kENone (KSuppNF.ret (drRecvFinishSemNF epMax W_c hep _ _
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      .v2 .v0
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [liftE2EExpr, Expr.eval, liftVar, get_succ_tl, get_zero_hd]; exact h.1.1.1.1.1.1.2.2)
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [liftE2EExpr, Expr.eval, liftVar, get_succ_tl, get_zero_hd]; exact (h.1.1.1.1.1.2 _ rfl).1)
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [liftE2EExpr, Expr.eval, liftVar, get_succ_tl, get_zero_hd]; exact (h.1.1.1.1.1.2 _ rfl).2.1)
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [liftE2EExpr, Expr.eval, liftVar, get_succ_tl, get_zero_hd]; exact (h.1.1.1.1.2 _ rfl).1)
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [Expr.v2, liftE2EExpr, Expr.eval, liftVar, get_succ_tl, get_zero_hd]; exact h.1.1.1.2 _ h.1.1.2.symm)
      (KESuppNF.of_qFree rfl fun ρ h => by
        simp only [Expr.v0, liftE2EExpr, Expr.eval, liftVar, get_zero_hd]; exact h.1.2 _ h.2.symm)))))))))

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
