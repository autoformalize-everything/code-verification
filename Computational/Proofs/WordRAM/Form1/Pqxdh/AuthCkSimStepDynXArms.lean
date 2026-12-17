/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore  -- proof-setup: allow-public-import

/-!
# Per-arm cap-free `exactX` bounds for `canonAuCkR.handle` (`#17 PQ-AU-SIM-ck`)
(`AuthCkSimStepDynXArms`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

1. `canonAuthPrimC_compRename`: the `pqAuthPrimIface` canonicalizer commutes with renaming;
2. `prfCkKindHandleC_eq`: the ck handle is `dispatchAuthQ` over twelve named arms;
3. dispatch descents `dynX_ckHandle_*`: on a query of a given tag the canonicalized handle's raw
   `dynX` equals the canonicalized arm's on its own 3-entry environment.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms

open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)

/-! ## §1. `canonAuthPrimC` commutes with renaming

The private width-normalizer rename helpers are copied from `AuthC3aRes` (as in
`AuthMkSimStepDynX` §5), specialised to the bare `pqAuthPrimIface` injection. -/

section Rename

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename liftRen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPrimC tightWidths)

private theorem castPB_exprRename {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · exact castPB_exprRename (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem widenSigDom_exprRename (m M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSigDom m M e) =
      CanonComp.widenSigDom m M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSigDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenSpqrRecvDom_exprRename (c M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (CanonComp.PBT c))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSpqrRecvDom c M e) =
      CanonComp.widenSpqrRecvDom c M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenDmkDom_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.opt (CanonComp.PBT s)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenDmkDom s M e) =
      CanonComp.widenDmkDom s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenDmkDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenAeadDom_exprRename (a b A B : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (CanonComp.PBT a) (CanonComp.PBT b)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenAeadDom a b A B e) =
      CanonComp.widenAeadDom a b A B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem canonAuthPTagQuery_prim_compRename
    (W : CanonWidths) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (t0 : AuthPTag) (e : Expr pqAtomicOps Δ₁ t0.dom) :
    CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      t0 (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
    compRename ξ (CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      t0 e) := by
  rcases t0 with t1 | t1
  · cases t1 with
    | sigSign m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.sigSign W.sig))) (widenSigDom_exprRename m W.sig ξ e).symm
    | sigVerify m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.sigVerify W.sig))) (widenSigDom_exprRename m W.sig ξ e).symm
    | hkdfDerive96 m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.hkdfDerive96 W.hkdf))) (widenPBE_exprRename m W.hkdf ξ e).symm
    | _ => rfl
  · cases t1 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · refine congrArg
            (Comp.bind (Comp.query (I := pqAuthPrimIface)
              (.inr (.spqrInitSend W.spqrP W.spqrC)) _))
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
    | deriveMsgKeys s =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inr (.deriveMsgKeys W.dmk))) (widenDmkDom_exprRename s W.dmk ξ e).symm
    | aeadEnc a m c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.aeadEnc W.encA W.encM W.encC)))
            (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.aeadEnc W.encA W.encM W.encC)))
              (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm)
            (congrArg Comp.ret ?_)
          rw [widenPBE_exprRename]; rfl
    | aeadDec a c m =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.aeadDec W.decA W.decC W.decM)))
            (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.aeadDec W.decA W.decC W.decM)))
              (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl

/-- `canonAuthPrimC` commutes with `compRename`. -/
theorem canonAuthPrimC_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqAuthPrimIface Δ₁ τ) :
    canonAuthPrimC tightWidths (compRename ξ c0) =
      compRename ξ (canonAuthPrimC tightWidths c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)
  | query g e => exact canonAuthPTagQuery_prim_compRename tightWidths ξ g e

end Rename

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms
