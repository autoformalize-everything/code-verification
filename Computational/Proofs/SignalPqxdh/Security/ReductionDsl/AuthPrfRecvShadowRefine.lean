/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine -- proof-setup: allow-public-import

/-!
# Shadow recv-prep refines the original recv-prep (E8 Auth refine)

`prepareAuthHybridRecvHC opk hst x sh` (lane A2) differs from `prepareAuthHybridRecvC opk hst x`
only at the ideal-session scan: it scans the shadow `sh` with `matchIdealHC` and projects the hit
with `.fst`. Everything before the scan is syntactically shared; everything after it is shared up
to the extra binder of the shadow hit.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext v bindV letV caseOptV findMV eCaseOpt
  idealAuthSessionTy handshakeHdrTy matchIdealHC matchIdealAuthHandshakeC p8PeerTy idealShadowTy
  authHybridStateTy recvQTy ahsIdealSessions prepareAuthHybridRecvHC prepareAuthHybridRecvC)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim CRelP CElimP Env.get_succ
  Env.get_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine (pow8Q)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine

section Seg

variable {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γs : List (Ty pqSig)} {u : Ty pqSig}

/-- The `.fst` projection of the shadow hit. -/
theorem fstProj_eval (ρ : Env Γs) (m : (Ty.opt (.prod idealAuthSessionTy p8PeerTy) : Ty pqSig).denote) :
    (eCaseOpt (v (Var.zero : Var (.opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _)) .none
        fun p => .some (.fst (v p))).eval (.cons m ρ) = m.map Prod.fst := by
  cases m <;> rfl

/-- **Query side, scan segment.** -/
theorem scanSeg_emul (n : Nat) (LH : Expr pqxdhOps Γs idealShadowTy)
    (LO : Expr pqxdhOps Γs (.list idealAuthSessionTy))
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Γs] [Ext Γ₂ Γs] [Ext Γ₃ Γs] [Ext Γ₄ Γs] [Ext Γ₅ Γs]
    (k' : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) u)
    (k : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: Γs) u)
    (ρ : Env Γs) (hl : ShEmulInv (LH.eval ρ) (LO.eval ρ))
    (hk : ∀ a b, k'.eval (.cons a (.cons b ρ)) = k.eval (.cons a ρ)) :
    Emul pow8Q (· = ·)
      ((bindV (findMV n LH fun s => matchIdealHC ikB spkB opkB? pqspkB hdr s) fun m2 =>
          letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun _ => k').eval ρ)
      ((bindV (findMV n LO fun s => matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s)
          fun _ => k).eval ρ) := by
  simp only [bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind]
  rw [scanHC_eval, scanO_eval]
  refine Emul.bind (scan_emul n _ _ _ _ _ hl) fun _ _ hx => ?_
  rw [hk, fstProj_eval]
  cases hx with
  | none => exact Emul.rfl' _
  | some h =>
    obtain ⟨rfl, _⟩ := h
    exact Emul.rfl' _

/-- **Advantage side, scan segment.** -/
theorem scanSeg_elim (P : Primitives) (n : Nat) (LH : Expr pqxdhOps Γs idealShadowTy)
    (LO : Expr pqxdhOps Γs (.list idealAuthSessionTy))
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Γs] [Ext Γ₂ Γs] [Ext Γ₃ Γs] [Ext Γ₄ Γs] [Ext Γ₅ Γs]
    (k' : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) u)
    (k : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: Γs) u)
    (ρ : Env Γs) (hl : ShElimInv P (LH.eval ρ) (LO.eval ρ))
    (hk : ∀ a b, k'.eval (.cons a (.cons b ρ)) = k.eval (.cons a ρ)) :
    simulateQ (primElim0 P)
      ((bindV (findMV n LH fun s => matchIdealHC ikB spkB opkB? pqspkB hdr s) fun m2 =>
          letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun _ => k').eval ρ) =
    simulateQ (primElim0 P)
      ((bindV (findMV n LO fun s => matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s)
          fun _ => k).eval ρ) := by
  simp only [bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind]
  rw [scanHC_eval, scanO_eval, simulateQ_bind, simulateQ_bind, scan_elim P n _ _ _ _ _ hl, bind_map_left]
  refine congrArg _ (funext fun m => ?_)
  rw [hk, fstProj_eval, Option.map_map]
  congr
  cases m <;> rfl

end Seg

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

section Recv

theorem ext_step_wk {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

/-- **Query side.** The shadow recv-prep is `CRelP`-related to the original under any
precondition implying `ShEmulInv (sh, ahsIdealSessions hst)`. -/
theorem prepRecv_crelP (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShEmulInv ((v sh).eval ρ) ((ahsIdealSessions (v hst)).eval ρ)) :
    CRelP pow8Q Pre (prepareAuthHybridRecvHC S K opk hst x sh) (prepareAuthHybridRecvC S K opk hst x) := by
  cases opk <;> unfold prepareAuthHybridRecvHC prepareAuthHybridRecvC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true]
  all_goals repeat' (first
    | exact CRelP.refl _
    | apply CRelP.letRet (t := authHybridStateTy)
    | apply CRelP.bind
    | apply CRelP.ite
    | apply CRelP.caseOpt)
  all_goals
    refine CRelP.atom fun ρ ⟨h0, hdec⟩ => scanSeg_emul _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [v, Expr.eval, ahsIdealSessions, ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hdec h1 ⊢
    rwa [hdec]

/-- **Advantage side.** The shadow recv-prep is `CElimP (primElim0 P)`-related to the original
under any precondition implying `ShElimInv P (sh, ahsIdealSessions hst)`. -/
theorem prepRecv_celimP (P : Primitives) (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (v hst)).eval ρ)) :
    CElimP (primElim0 P) Pre (prepareAuthHybridRecvHC S K opk hst x sh) (prepareAuthHybridRecvC S K opk hst x) := by
  cases opk <;> unfold prepareAuthHybridRecvHC prepareAuthHybridRecvC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true]
  all_goals repeat' (first
    | exact CElimP.refl _
    | apply CElimP.letRet (t := authHybridStateTy)
    | apply CElimP.bind
    | apply CElimP.ite
    | apply CElimP.caseOpt)
  all_goals
    refine CElimP.atom fun ρ ⟨h0, hdec⟩ => scanSeg_elim P _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [v, Expr.eval, ahsIdealSessions, ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hdec h1 ⊢
    rwa [hdec]

end Recv

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine
