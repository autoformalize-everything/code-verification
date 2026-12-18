/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.SpkWidthCapOps  -- proof-setup: allow-public-import spkPureCapB appears in exported simCapOpB
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sessSmallHmacOpB appears in exported implication lemma
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
import Computational.Proofs.WordRAM.Session.AutoSessRestOps
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.Fig8Atomic

/-!
# Width-Capped `RedOps` for `simFig8` / `simDeliverForge` (`SimLiftedCaps`, `#22`)

**Not trusted.** Proves width-capped `RedOps (fun o => simCapOpB o = true)` on
`(v1SessionRedsHaltedClamped …).simFig8` and `.simDeliverForge`, plus the
`sessSmallHmacOpB` implication bridge.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes toU8 v1SessionRedsHaltedClamped)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp AtomicSymOp Comp Expr Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (drReceiveAtomicC drSendAtomicC emptyE2EIface liftCompEmpty liftExpr
  spqrRecvAtomicC spqrSendAtomicC zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (idKeyAtomLitE
  liftFig8Expr pkLitE sOpPure)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
  (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
  (compOps_atomicDraw256 compOps_drReceiveC compOps_drSendC
  compOps_liftCompEmpty_of compOps_renComp compOps_spqrRecvComp
  compOps_spqrSendComp compOps_wk1Comp e2eCapOpB exprOps_expectedAddrsE
  exprOps_liftExpr_of_spkPure exprOps_renExpr exprOps_sendAddrsE
  exprOps_wk1Expr)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (fig8CodeCapOpB
  pureCodeCapB)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq
  v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkPureCapB)

namespace Computational.Proofs.WordRAM.Session.SimLiftedCaps

/-! ## §1. `simSymCapB` / `simCapOpB` & Implication Bridge -/

/-- `AtomicSymOp` filter bounding `.hmacSha256Op w` to `w.1 < 2 ^ 32`. -/
@[expose] def simSymCapB : AtomicSymOp → Bool
  | .hmacSha256Op w => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Width-capped operator predicate on `atomicSessionOps`: `spkPureCapB` on pure
operators, `simSymCapB` on symmetric operators, `true` elsewhere. -/
@[expose] def simCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => spkPureCapB p
  | .inl (.inl (.inl (.inr (.inr s)))) => simSymCapB s
  | _ => true

theorem simCapOpB_imp_sessSmallHmacOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : simCapOpB o = true) : sessSmallHmacOpB o = true := by
  rcases o with ((((p | (_ | s)) | _) | _) | _)
  · rfl
  · rfl
  · cases s <;> first | rfl | exact h
  all_goals rfl

section SimHooks

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SimP" => fun o => simCapOpB (ℓ := ℓ) (Pt := Pt) (C := C)
  (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
  (lam := lam) o = true

private theorem pureCodeCapB_imp_spkPureCapB (p : AtomicPureOp)
    (h : pureCodeCapB p = true) : spkPureCapB p = true := by
  cases p <;> simp only [pureCodeCapB, spkPureCapB, decide_eq_true_eq] at h ⊢ <;>
    first | exact h | omega

omit [SampleableType Pt] in
private theorem exprOps_liftExpr_sim {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    ExprOps SimP (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) :=
  exprOps_liftExpr_of_spkPure SimP (fun _ h => h)
    (fun s hs => by cases s <;> first | rfl | exact decide_eq_true hs)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ e he

omit [SampleableType Pt] in
private theorem compOps_liftCompEmpty_sim {ι : Type} {T : OracleSpec ι}
    {I' : Iface ASig T} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t)
    (hc : CompOps (fun o => e2eCapOpB o = true) c) :
    CompOps SimP (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := I') c) :=
  compOps_liftCompEmpty_of SimP exprOps_liftExpr_sim c hc

omit [SampleableType Pt] in
private theorem compOps_spqrSendAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (spqrSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) :=
  ⟨h, compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_spqrSendComp _ _ trivial))⟩

omit [SampleableType Pt] in
private theorem compOps_spqrRecvAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) :=
  ⟨h, compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_spqrRecvComp _ _ trivial))⟩

omit [SampleableType Pt] in
private theorem compOps_drSendAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) :=
  ⟨h, compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_drSendC _ _ trivial))⟩

omit [SampleableType Pt] in
private theorem compOps_drReceiveAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) :=
  ⟨h, compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_drReceiveC _ _ trivial))⟩

omit [SampleableType Pt] in
private theorem exprOps_pkLitE {Γ : List (Ty ASig)} (pk : PublicKey) :
    ExprOps SimP (pkLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ) pk) := by
  simp [pkLitE, ExprOps, sOpPure, simCapOpB, spkPureCapB, compMFOpB, compLitK, toU8]

omit [SampleableType Pt] in
private theorem exprOps_idKeyAtomLitE {Γ : List (Ty ASig)} (ik : IdentityKey) :
    ExprOps SimP (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ) ik) := by
  simp [idKeyAtomLitE, ExprOps, sOpPure, simCapOpB, spkPureCapB, compMFOpB, compLitK, toU8]

omit [SampleableType Pt] in
private theorem exprOps_liftFig8Expr :
    ∀ {Γ : List (Ty ASig)} {a : Ty ASig} (e : Expr FOps Γ a),
      ExprOps (fun o => fig8CodeCapOpB o = true) e →
      ExprOps SimP (liftFig8Expr (K := K) (decT := decT) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => by
      refine ⟨?_, exprOps_liftFig8Expr a h.2⟩
      rcases o with (p | (_ | s)) | _
      · exact pureCodeCapB_imp_spkPureCapB p h.1
      · rfl
      · cases s <;> first | rfl | exact h.1
      · rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h
  | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_liftFig8Expr a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .tget a b, h
  | _, _, .letE a b, h => ⟨exprOps_liftFig8Expr a h.1, exprOps_liftFig8Expr b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h =>
      ⟨exprOps_liftFig8Expr c h.1, exprOps_liftFig8Expr a h.2.1, exprOps_liftFig8Expr b h.2.2⟩

omit [SampleableType Pt] in
private theorem exprOps_fsRecvExpr (B0 B : ℕ) :
    ExprOps (fun o => fig8CodeCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (Computational.Proofs.ReductionDsl.Fig8Atomic.fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  auto_ops

omit [SampleableType Pt] in
private theorem exprOps_fsSendExpr :
    ExprOps (fun o => fig8CodeCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (Computational.Proofs.ReductionDsl.Fig8Atomic.fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  auto_ops

omit [SampleableType Pt] in
private theorem exprOps_optBytesLitE_addrAB {Γ : List (Ty ASig)}
    (idA idB : IdentityKey) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB) := by
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

omit [SampleableType Pt] in
private theorem exprOps_optBytesLitE_addrBA {Γ : List (Ty ASig)}
    (idA idB : IdentityKey) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA) := by
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .B .A
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

omit [SampleableType Pt] in
private theorem exprOps_wireSnap_optBytesLitE_addrAB {Γ : List (Ty ASig)}
    (idA idB : IdentityKey) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB) :=
  exprOps_optBytesLitE_addrAB idA idB

omit [SampleableType Pt] in
private theorem exprOps_wireSnap_optBytesLitE_addrBA {Γ : List (Ty ASig)}
    (idA idB : IdentityKey) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA) :=
  exprOps_optBytesLitE_addrBA idA idB

omit [SampleableType Pt] in
private theorem exprOps_keptSendAtomicE (idA idB : IdentityKey) {Γ : List (Ty ASig)} (kE)
    (hk : ExprOps SimP kE) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.keptSendAtomicE
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB (Γ := Γ) kE) := by
  auto_ops [hk, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    exprOps_renExpr, exprOps_wk1Expr, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem exprOps_keptRecvAtomicE (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (kE cE) (hk : ExprOps SimP kE) (hc : ExprOps SimP cE) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.keptRecvAtomicE
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T (Γ := Γ) kE cE) := by
  auto_ops [hk, hc, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    exprOps_renExpr, exprOps_wk1Expr, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem exprOps_keptEvalAtomicE (idA idB : IdentityKey) (T B : ℕ) {Γ : List (Ty ASig)}
    (kE cE) (hk : ExprOps SimP kE) (hc : ExprOps SimP cE) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.keptEvalAtomicE
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T B (Γ := Γ) kE cE) := by
  auto_ops [hk, hc, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    exprOps_renExpr, exprOps_wk1Expr, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem exprOps_sentEvalAtomicE (idA idB : IdentityKey) (L B : ℕ) {Γ : List (Ty ASig)}
    (sE cE c'E) (hs : ExprOps SimP sE) (hc : ExprOps SimP cE) (hc' : ExprOps SimP c'E) :
    ExprOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.sentEvalAtomicE
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L B (Γ := Γ) sE cE c'E) := by
  auto_ops [hs, hc, hc', exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    exprOps_renExpr, exprOps_wk1Expr, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem compOps_knownSeedDecryptAtomicFastC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) (idA idB : IdentityKey) (L Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (snapsE qBE tE wE c'E) (h1 : ExprOps SimP snapsE) (h2 : ExprOps SimP qBE)
    (h3 : ExprOps SimP tE) (h4 : ExprOps SimP wE) (h5 : ExprOps SimP c'E) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.knownSeedDecryptAtomicFastC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L Kc B_cap I' (Γ := Γ) snapsE qBE tE wE c'E) := by
  auto_ops [h1, h2, h3, h4, h5, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem compOps_parseRecvRawAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.parseRecvRawAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' idA idB Bc (Γ := Γ) inpE) := by
  auto_ops [h, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

omit [SampleableType Pt] in
private theorem compOps_wireSnap_parseRecvAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.parseRecvAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB Bc I' (Γ := Γ) inpE) := by
  auto_ops [h, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_onAcceptPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.onAcceptPureAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L qep (Γ := Γ) inpE) := by
  auto_ops [h, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_onAnswerPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.onAnswerPureAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L qep (Γ := Γ) inpE) := by
  auto_ops [h, compOps_onAcceptPureAtomicC]

private theorem compOps_evalCKSAtomicC (idA idB : IdentityKey) (L B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.evalCKSAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L B_cap T Kc (Γ := Γ) inpE) := by
  auto_ops [h, exprOps_keptEvalAtomicE, exprOps_sentEvalAtomicE, compOps_knownSeedDecryptAtomicFastC]

private theorem compOps_semResyncAtomicC (idA idB : IdentityKey) (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semResyncAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L qep T (Γ := Γ) inpE) := by
  auto_ops [h, compOps_onAcceptPureAtomicC, exprOps_keptRecvAtomicE]

private theorem compOps_semFwdAnswerAtomicC (idA idB : IdentityKey) (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semFwdAnswerAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L qep T (Γ := Γ) inpE) := by
  auto_ops [h, compOps_onAnswerPureAtomicC, exprOps_keptRecvAtomicE, exprOps_liftFig8Expr]

private theorem compOps_semFwdHookAtomicC (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE) (h : ExprOps SimP inpE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semFwdHookAtomicC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L qep B_cap T Kc (Γ := Γ) inpE) := by
  auto_ops [h, compOps_semFwdAnswerAtomicC, compOps_evalCKSAtomicC, compOps_semResyncAtomicC]

private theorem compOps_fwdResyncC (idA idB : IdentityKey) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE qBE wE ci?E pkE pq'E cE rE)
    (h1 : ExprOps SimP stE) (h2 : ExprOps SimP qBE) (h3 : ExprOps SimP wE)
    (h4 : ExprOps SimP ci?E) (h5 : ExprOps SimP pkE) (h6 : ExprOps SimP pq'E)
    (h7 : ExprOps SimP cE) (h8 : ExprOps SimP rE) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdResyncC
      (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep Lq T (Γ := Γ)
      stE qBE wE ci?E pkE pq'E cE rE) := by
  auto_ops [h1, h2, h3, h4, h5, h6, h7, h8, exprOps_keptRecvAtomicE,
    exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_fwdAnswerC (idA idB : IdentityKey) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE qBE wE isDelE ci?E pkE pq'E c'E)
    (h1 : ExprOps SimP stE) (h2 : ExprOps SimP qBE) (h3 : ExprOps SimP wE)
    (h4 : ExprOps SimP isDelE) (h5 : ExprOps SimP ci?E) (h6 : ExprOps SimP pkE)
    (h7 : ExprOps SimP pq'E) (h8 : ExprOps SimP c'E) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdAnswerC
      (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep Lq T (Γ := Γ)
      stE qBE wE isDelE ci?E pkE pq'E c'E) := by
  auto_ops [h1, h2, h3, h4, h5, h6, h7, h8, exprOps_keptRecvAtomicE,
    exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_fwdHookC (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE qBE wE isDelE ci?E pkE pq'E honestCE c'E)
    (h1 : ExprOps SimP stE) (h2 : ExprOps SimP qBE) (h3 : ExprOps SimP wE)
    (h4 : ExprOps SimP isDelE) (h5 : ExprOps SimP ci?E) (h6 : ExprOps SimP pkE)
    (h7 : ExprOps SimP pq'E) (h8 : ExprOps SimP honestCE) (h9 : ExprOps SimP c'E) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdHookC
      (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q (Γ := Γ)
      stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) := by
  auto_ops [h1, h2, h3, h4, h5, h6, h7, h8, h9, compOps_fwdAnswerC, compOps_fwdResyncC,
    exprOps_keptEvalAtomicE, exprOps_sentEvalAtomicE, compOps_knownSeedDecryptAtomicFastC]

private theorem compOps_fwdEvictC (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE qBE wE isDelE pkE pq'E c'E)
    (h1 : ExprOps SimP stE) (h2 : ExprOps SimP qBE) (h3 : ExprOps SimP wE)
    (h4 : ExprOps SimP isDelE) (h5 : ExprOps SimP pkE) (h6 : ExprOps SimP pq'E)
    (h7 : ExprOps SimP c'E) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdEvictC
      (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q (Γ := Γ)
      stE qBE wE isDelE pkE pq'E c'E) := by
  auto_ops [h1, h2, h3, h4, h5, h6, h7, compOps_fwdAnswerC, exprOps_keptRecvAtomicE,
    exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_dfRecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC
      (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q) := by
  auto_ops [compOps_fwdHookC, compOps_fwdEvictC, compOps_parseRecvRawAtomicC,
    compOps_wireSnap_parseRecvAtomicC, exprOps_renExpr, compOps_renComp,
    exprOps_liftFig8Expr]

private theorem compOps_simFig8StepSend (idA idB : IdentityKey) (qep q : ℕ) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8HaltedStepSendC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB qep q) := by
  auto_ops [exprOps_keptSendAtomicE, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_simFig8StepCorr (idA idB : IdentityKey) (q : ℕ) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrC
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q) := by
  auto_ops [exprOps_liftExpr_sim, compOps_liftCompEmpty_sim, exprOps_liftFig8Expr,
    exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
    exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
    compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
    compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
    exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
    compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
    exprOps_fsRecvExpr, exprOps_fsSendExpr]

private theorem compOps_simFig8FwdHook (idA idB : IdentityKey) (qep q : ℕ) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp :=
  compOps_semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 trivial

private theorem compOps_simFig8RecvSame (idA idB : IdentityKey) (qep q : ℕ) :
    CompOps SimP (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp := by
  auto_ops [compOps_semFwdHookAtomicC]

/-! ## §2. Top-level `RedOps simCapOpB` Closers -/

/-- **Unconditional width-capped `RedOps simCapOpB` on `R.simFig8`**. -/
theorem v1SessionRedsHaltedClamped_simFig8_redOps_simCap
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs <;>
    auto_ops [compOps_simFig8StepSend, compOps_simFig8StepCorr, compOps_simFig8FwdHook,
      compOps_simFig8RecvSame, compOps_semFwdHookAtomicC, compOps_parseRecvRawAtomicC,
      compOps_wireSnap_parseRecvAtomicC, exprOps_liftExpr_sim, compOps_liftCompEmpty_sim,
      exprOps_liftFig8Expr, exprOps_pkLitE, exprOps_idKeyAtomLitE, exprOps_optBytesLitE_addrAB,
      exprOps_optBytesLitE_addrBA, exprOps_wireSnap_optBytesLitE_addrAB,
      exprOps_wireSnap_optBytesLitE_addrBA, compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC,
      compOps_drSendAtomicC, compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr,
      compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
      compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
      exprOps_fsRecvExpr, exprOps_fsSendExpr]

/-- **Unconditional width-capped `RedOps simCapOpB` on `R.simDeliverForge`**. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redOps_simCap
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted]
  split_ifs <;>
    auto_ops [compOps_dfRecvHookC, exprOps_keptSendAtomicE, exprOps_liftExpr_sim,
      compOps_liftCompEmpty_sim, exprOps_liftFig8Expr, exprOps_pkLitE, exprOps_idKeyAtomLitE,
      exprOps_optBytesLitE_addrAB, exprOps_optBytesLitE_addrBA,
      exprOps_wireSnap_optBytesLitE_addrAB, exprOps_wireSnap_optBytesLitE_addrBA,
      compOps_spqrSendAtomicC, compOps_spqrRecvAtomicC, compOps_drSendAtomicC,
      compOps_drReceiveAtomicC, compOps_atomicDraw256, exprOps_renExpr, compOps_renComp,
      exprOps_wk1Expr, compOps_wk1Comp, exprOps_sendAddrsE, exprOps_expectedAddrsE,
      compOps_spqrSendComp, compOps_spqrRecvComp, compOps_drSendC, compOps_drReceiveC,
      exprOps_fsRecvExpr, exprOps_fsSendExpr]

end SimHooks

end Computational.Proofs.WordRAM.Session.SimLiftedCaps
