/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, classifySmQEH appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess and RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionWireMin and sessionRAMTimeMax appear in exported signatures
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble

/-!
# #52 DF `hStepQPred` glue (`OuterDFSimQPredDF`)

**Not trusted** (`Computational/Proofs/` only). Generic glue for the #52 DF split of `hStepQFit`:
`dfStepHaltedC_compQFit_minQep`, `compQFit_and`, `compQFit_liftSessReC_of_queriesIn_gen`, and
`compQFit_liftSessReC_caseSum2`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicSig atomicSessionOps e2eSessionCodec
  fig8SmIfaceDF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI queriesIn_reSampC)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  withAtomicSmp withBaseSmp sessBaseIface sessReSampFn sessPtIface ptStbl noSamplePt_liftC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC
  liftSessReC_caseSum_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF

/-! ## §1. Length-only `hStepQFit` at the clamped `min qep (q + 4)` -/

/-- `RAMWidthOK w (2 * sessionRAMTimeMax ℓ · q n) n` is antitone in `qep`. -/
theorem ramWidthOK_mono_qep' {ℓ w n q qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₂ q n) n) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₁ q n) n := by
  have hlog0 : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hle
  have hlog1 : Nat.log 2 (qep₁ + 1) ≤ Nat.log 2 (qep₂ + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hle 1)
  have hm : sessionRAMTimeMax ℓ qep₁ q n ≤ sessionRAMTimeMax ℓ qep₂ q n := by
    unfold sessionRAMTimeMax MainSecurity.ramTime CryptoVerification.E2E.fsRatchetCostBudgetN
      CryptoVerification.E2E.ratchetCostBudgetN CryptoVerification.E2E.ratchetFsAdapterBudgetN
      CryptoVerification.E2E.spkHopBudgetN
    gcongr
  unfold RAMWidthOK at hW ⊢
  have hlog : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep₁ q n + n + 1) * (w + 1)) ≤
      Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep₂ q n + n + 1) * (w + 1)) := by
    apply Nat.log_mono_right; gcongr
  omega

/-- **#52 `hStepQFit` (length-only) at the clamped `min qep (q + 4)`.** -/
theorem dfStepHaltedC_compQFit_minQep {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J) (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) :=
  Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble.dfStepHaltedC_compQFit
    hWin hLawfulPt hPtF hnMin hℓ hq32 hk (ramWidthOK_mono_qep' (Nat.min_le_left _ _) hW)
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hqep)
    C K idA idB Dh encPt encT decT lam inp hQ s hReach hHon

/-! ## §2. Conjunction of `compQFit` & `liftSessReC` Tag-Set / Dispatcher Combinators -/

/-- `compQFit` for two query predicates gives `compQFit` for any predicate implied by both. -/
theorem compQFit_and {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Q₁ Q₂ Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x → Q g x) {Γ t} (c : Comp O I Γ t) (ρ : Env Γ)
    (h₁ : compQFit A Q₁ c ρ) (h₂ : compQFit A Q₂ c ρ) : compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hQ _ _ h₁ h₂
  | bind _ _ i1 i2 => exact ⟨i1 ρ h₁.1 h₂.1, fun x hx => i2 _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | ite b _ _ i1 i2 =>
      simp only [compQFit] at h₁ h₂ ⊢
      cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
      · exact i2 ρ h₁ h₂
      · exact i1 ρ h₁ h₂
  | caseOpt e _ _ i1 i2 =>
      simp only [compQFit] at h₁ h₂ ⊢
      cases hx : e.eval ρ <;> rw [hx] at h₁ h₂ <;> [exact i1 ρ h₁ h₂; exact i2 _ h₁ h₂]
  | caseSum e _ _ i1 i2 =>
      simp only [compQFit] at h₁ h₂ ⊢
      cases hx : e.eval ρ <;> rw [hx] at h₁ h₂ <;> [exact i1 _ h₁ h₂; exact i2 _ h₁ h₂]
  | iter _ _ _ ih => exact fun j hj a ha => ih _ (h₁ j hj a ha) (h₂ j hj a ha)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      exact fun x hx => ih _ (h₁ x hx) (h₂ x hx)
  | foldM _ _ _ _ ih => exact fun j hj x hx a ha => ih _ (h₁ j hj x hx a ha) (h₂ j hj x hx a ha)

/-- Lift of a challenger tag set `V` to the base interface: `True` off challenger tags. -/
@[expose] def liftTagSet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (V : I.Tag → Prop) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop
  | .inr (.inr g₀) => V g₀
  | _ => True

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "sSig" => atomicSig ℓ Pt
local notation "sOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam
local notation "sReI" J:arg hw0:arg =>
  reSampI (sBaseI J) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam J w hw0)
local notation "lSess" => liftSessReC C K Dh encPt encT decT lam

/-- **`compQFit` across `liftSessReC` for any pointwise query predicate** that is `True` on
primitive/sampler tags and holds (for every argument) on a static challenger tag set `V` of `c`. -/
theorem compQFit_liftSessReC_of_queriesIn_gen {I : Iface sSig (unifSpec + W)} (hw0 : 0 < w)
    (A : AnsPred (sReI I hw0)) (Qd : ∀ g : (sBaseI I).Tag, ((sBaseI I).dom g).denote → Prop)
    (V : I.Tag → Prop)
    (hOff : ∀ g x, liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) V g → Qd g x)
    {Γ t} (c : Comp sOps (withAtomicSmp I) Γ t) (hc : QueriesIn (I := withAtomicSmp I) V c)
    (ρ : Env Γ) : compQFit A Qd (lSess I hw0 c) ρ := by
  have hDrop : ∀ {ιW' : Type} {W' : OracleSpec ιW'} {J : Iface sSig (unifSpec + W')}
      (U : J.Tag → Prop) {Γ t} (c : Comp sOps (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h) := by
    intro _ _ J U Γ t c; induction c with
    | sample s _ => intro _ _; rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
    | _ => intro h hc; simp only [noSamp, dropSamplePtC, QueriesIn] at h hc ⊢; try simp_all
  have hOps : CompOps (fun _ => True) c := by
    have he : ∀ {Γ t} (e : Expr sOps Γ t), ExprOps (fun _ => True) e := fun e => by
      induction e <;> simp_all [ExprOps]
    clear hc ρ; induction c <;> simp_all [CompOps]
  let U := liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) V
  have hlift : QueriesIn (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) U
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) :=
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_liftC (U := U) (fun _ _ => trivial) c
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono
        (Q := fun o => ∀ (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
          U (.inl ⟨o, h⟩)) (fun _ _ _ => trivial) c hOps) hc
  have hq : QueriesIn (I := sReI I hw0) U (lSess I hw0 c) :=
    (queriesIn_reSampC _ U _).mpr
      (hDrop (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) U _
        (noSamplePt_liftC W I _ c) hlift)
  exact Computational.Proofs.WordRAM.Form1.LeafAllWalk.compQFit_mono A hOff _ ρ
    (Computational.Proofs.WordRAM.Compile.CanonQueries.compQFit_of_queriesIn _ (A := A) _ ρ hq)

/-- **Tag-wise arm combinator** for `.caseSum e l (.caseSum (.var .zero) r cr)`. -/
theorem compQFit_liftSessReC_caseSum2 {I : Iface sSig (unifSpec + W)} (hw0 : 0 < w)
    (A : AnsPred (sReI I hw0)) (Qd : ∀ g : (sBaseI I).Tag, ((sBaseI I).dom g).denote → Prop)
    {Γ a b d t} (e : Expr sOps Γ (.sum a (.sum b d))) (l : Comp sOps (withAtomicSmp I) (a :: Γ) t)
    (r : Comp sOps (withAtomicSmp I) (b :: .sum b d :: Γ) t)
    (cr : Comp sOps (withAtomicSmp I) (d :: .sum b d :: Γ) t)
    (he : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) (ρ : Env Γ)
    (hl : ∀ x, e.eval ρ = .inl x → compQFit A Qd (lSess I hw0 l) (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr (.inl y) → compQFit A Qd (lSess I hw0 r) (.cons y (.cons (.inl y) ρ)))
    (hcr : ∀ z, e.eval ρ = .inr (.inr z) → compQFit A Qd (lSess I hw0 cr) (.cons z (.cons (.inr z) ρ))) :
    compQFit A Qd (lSess I hw0 (.caseSum e l (.caseSum (.var .zero) r cr))) ρ := by
  rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 e _ _ he]; dsimp only [compQFit]
  rcases hx : e.eval ρ with x | (y | z)
  · exact hl x hx
  · rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 (.var .zero) _ _ rfl]
    exact hr y hx
  · rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 (.var .zero) _ _ rfl]
    exact hcr z hx

end AutoVars

end Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
