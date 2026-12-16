/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import dfStepHaltedC, simDeliverForgeInitHaltedC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC  -- proof-setup: allow-public-import liftSessReC appears in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres

/-!
# `HonestSerLe` preservation for the lifted `#52` (`simDeliverForge`) init/step comps

**Not trusted.** Instantiates the shared `G`/`OKE`/`OKC` engine from
`OuterDFSimHonestSerF8Pres` on `dfHaltedT` and exports `simDeliverForgeInitHaltedC_honestSerLe`
and `dfStepHaltedC_honestSerLe`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp B Env Expr PK Ty atomicSessionOps atomicSig fig8CtT
  fig8SmIfaceDF smQT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC simDeliverForgeInitHaltedC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdEvictC fwdHookC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfPostSendStateE dfSendCorrStateT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eval_eLet eval_sOpPure scMk
  ssMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (toWireAtomicE)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres (G GEnv G_of_noHB G_simBase_of
  H22 OKC OKE P22 hAt_of_ne honest_of_G ne_of_tyEqB okc_renameM suppC_G suppE_G)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF honestSerLe_cons)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (suppE_eq_eval_of_qFree
  suppE_eval_of_qFree)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF

section DFCert

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "dfOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "dfOKE" e:arg => OKE (H22 ℓ Pt) P22 (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e
local notation "dfOKC" c:arg => OKC (H22 ℓ Pt) P22 (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c
local notation:max "withP" f:arg =>
  f (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem oke_dfPostSendStateE {Γ} (stE s1E : Expr dfOps Γ _) (qE : Expr dfOps Γ .bool)
    (m0E : Expr dfOps Γ _) (isChallE : Expr dfOps Γ .bool) (pq'E pnE cE : Expr dfOps Γ _)
    (htup : dfOKE (.pair stE (.pair s1E (.pair qE (.pair m0E (.pair isChallE
      (.pair pq'E (.pair pnE cE)))))))) :
    dfOKE ((withP dfPostSendStateE) idA idB stE s1E qE m0E isChallE pq'E pnE cE) := by
  dsimp only [dfPostSendStateE, eLet]
  refine .letE htup (.sem fun ρ1 v hρ1 hv => ?_)
  obtain ⟨va, ha, hb⟩ := hv
  have hva := suppE_eq_eval_of_qFree _ _ ρ1 rfl ha; subst hva
  obtain ⟨_, _, -, ⟨_, _, hS, -, rfl⟩, rfl⟩ := hb; dsimp only [scMk] at hS
  obtain ⟨_, _, hB, -, rfl⟩ := hS; dsimp only [ssMk] at hB
  obtain ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, hH, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hB
  have hH' := suppE_eq_eval_of_qFree _ _ _ rfl hH; subst hH'
  refine ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl, hAt_of_ne _ (ne_of_tyEqB rfl),
    ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_simBase_of ?_, G_of_noHB _ rfl⟩, G_of_noHB _ rfl⟩
  apply honestSerLe_cons
  · simp only [toWireAtomicE, eval_eLet, Expr.eval, eval_sOpPure, AtomicPureOp.eval,
      Expr.v0, Expr.v1, Env.get]
    exact (List.prefix_append _ _).length_le
  · refine honest_of_G (suppE_G (sessTblL ℓ Pt W C K Dh encPt encT decT lam) ?_ _ _
      (.cons (G_of_noHB _ rfl) hρ1) (suppE_eval_of_qFree _ _ _ rfl))
    gok

local macro "gokd" : tactic =>
  `(tactic| repeat' (first | assumption | apply oke_dfPostSendStateE | gok_step | (dsimp only)))

private theorem okc_fwdEvictC (qep q : ℕ) [SampleableType Pt] {Γ}
    {stE : Expr dfOps Γ (dfStepT ℓ Pt)} {qBE isDelE : Expr dfOps Γ .bool}
    {wE pq'E : Expr dfOps Γ (B 32)} {pkE : Expr dfOps Γ PK}
    {c'E : Expr dfOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} (hst : dfOKE stE) :
    dfOKC (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) := by
  unfold fwdEvictC; gokd

private theorem okc_fwdHookC (qep q : ℕ) [SampleableType Pt] {Γ}
    {stE : Expr dfOps Γ (dfStepT ℓ Pt)} {qBE isDelE : Expr dfOps Γ .bool}
    {wE pq'E : Expr dfOps Γ (B 32)} {ci?E : Expr dfOps Γ (.opt .nat)}
    {pkE : Expr dfOps Γ PK} {honestCE : Expr dfOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {c'E : Expr dfOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} (hst : dfOKE stE) :
    dfOKC (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E
      honestCE c'E) := by
  unfold fwdHookC; gokd

attribute [local irreducible] fwdEvictC fwdHookC

private theorem okc_dfRecvHookC (qep q : ℕ) [SampleableType Pt] :
    dfOKC (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) := by
  have hNew : dfOKC (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q) := by
    unfold fwdRecvNewC; repeat' (first | apply okc_fwdEvictC | apply okc_fwdHookC | gok_step)
  have hSame : dfOKC (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q) := by
    unfold fwdRecvSameC; repeat' (first | apply okc_fwdHookC | gok_step)
  unfold dfRecvHookC fwdRecvDispatchC; simp only [renComp_eq_renameM]
  repeat' (first | exact hNew | exact hSame | gok_step)

attribute [local irreducible] dfRecvHookC

private theorem okc_dfStepHaltedC (qep q : ℕ) [SampleableType Pt] :
    dfOKC (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  have hRecv := okc_dfRecvHookC (ℓ := ℓ) (W := W) C K idA idB Dh encPt encT decT lam qep q
  have hCorr : ∀ {Γ} (stE : Expr dfOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr dfOps Γ .bool),
      dfOKE stE → dfOKC ((withP dfCorrStepC) idA idB q stE qE) := fun _ _ _ => by
    unfold dfCorrStepC; gokd
  unfold dfStepHaltedC; dsimp only
  refine .caseSum (by gok) (by gokd) (.caseSum (by gok)
    (.bind (by gok) (.bind (.bind (by gok) (by unfold wkTop1CompH; exact okc_renameM _ _ hRecv)) (by gok)))
    (.bind (by dsimp only [simDeliverForgeSendCorrSpec]; exact hCorr _ _ (by gok)) (by gok)))

end DFCert

private theorem honestDF_of_G {ℓ : ℕ} {Pt : Type} {s : (dfHaltedT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (dfHaltedT ℓ Pt) s) : HonestSerLeDF s :=
  honest_of_G h.2.1.2.1.2.1.2.2.2.2.2.2.2.2.2.1

private theorem G_dfHalted_of {ℓ : ℕ} {Pt : Type} {s : (dfHaltedT ℓ Pt).denote}
    (h : HonestSerLeDF s) : G (H22 ℓ Pt) P22 (dfHaltedT ℓ Pt) s :=
  ⟨hAt_of_ne _ (ne_of_tyEqB rfl),
    ⟨hAt_of_ne _ (ne_of_tyEqB rfl),
      ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_simBase_of h, G_of_noHB _ rfl⟩,
      G_of_noHB _ rfl⟩, G_of_noHB _ rfl⟩

section Exports

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hw0 : 0 < w) (C : Crypto) (K : MlKem)

local notation "dfReI" Dh:arg encPt:arg encT:arg decT:arg lam:arg =>
  reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)

set_option linter.unusedSectionVars false in
/-- **#52 init.** -/
theorem simDeliverForgeInitHaltedC_honestSerLe (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (dfReI Dh encPt encT decT lam)) (ρ : Env [.unit]) :
    ∀ y ∈ gsupp _ A (wireEval
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (simDeliverForgeInitHaltedC (ℓ := ℓ) C K Dh encPt encT decT lam)) ρ),
      HonestSerLeDF y.2 := by
  intro y hy
  have hS := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hy
  have hρ : GEnv (H22 ℓ Pt) P22 ρ := match ρ with | .cons x .nil => ⟨G_of_noHB x rfl, trivial⟩
  have hok : OKC (H22 ℓ Pt) P22 (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (simDeliverForgeInitHaltedC (ℓ := ℓ) C K Dh encPt encT decT lam) := by
    unfold simDeliverForgeInitHaltedC
      Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost.initSimCE; gok
  exact honestDF_of_G (suppC_G _ hok ρ y hρ hS).2.2

attribute [local irreducible] dfStepHaltedC wireEval

set_option linter.unusedSectionVars false in
/-- **#52 step.** -/
theorem dfStepHaltedC_honestSerLe (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (A : AnsPred (dfReI Dh encPt encT decT lam))
    (ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (hρ : HonestSerLeDF (envHd ρ)) :
    ∀ y ∈ gsupp _ A (wireEval
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)) ρ),
      HonestSerLeDF y.2 := by
  intro y hy
  have hS := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hy
  have hG : GEnv (H22 ℓ Pt) P22 ρ := match ρ, hρ with
    | .cons _ (.cons qv .nil), h => ⟨G_dfHalted_of h, G_of_noHB qv rfl, trivial⟩
  exact honestDF_of_G (suppC_G _ (okc_dfStepHaltedC C K idA idB Dh encPt encT decT lam qep q) ρ y hG hS).2.2

end Exports

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF
