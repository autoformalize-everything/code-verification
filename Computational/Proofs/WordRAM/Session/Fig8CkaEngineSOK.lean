/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fSortCKA, ckaOpMacro, fig8CkaOpsShallow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK  -- proof-setup: allow-public-import exprHasNoOps, fits_small_of_hw64, and zero-cost liftReE helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift  -- proof-setup: allow-public-import SessOK, aeadDecExpr/fsRecvExpr, eqE/eqM asym, optPtBitsLe appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.Engine  -- proof-setup: allow-public-import SM/Engine defs appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK

/-!
# Shared Parametric `SessOK` Lifting for `SM/Engine` (`Fig8CkaEngineSOK`)

**Not trusted.** Shared `PureAuxBundle` / `compilePureAuxExpr` / `compilePureAuxComp` `SessOK`
certificates for `CryptoGames.SM.Engine`, delegating pure sugar/engine `exprFitsW` and `hdrCtEqE`
proofs to `OuterDFEnginePureSOK`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.SM (posTy orE boolEq leN maxN minN otherE sendsInE pGet pSet maxAccGet maxAccSet
  posSender posEpoch posIdx posEq healedByE maxOptE receiverOfE ltOptE validGuessE optNatEqE)
open CryptoGames.SM.Engine (Policy cRecTy cRecPos cRecCt cGsTy cGsSt cGsB cGsWin cGsEpoch cGsIdx
  cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsMk cGsSetWin cGsSetStP esTy
  optNatLit cSafeChE cSafeInjE cLeakE cEpMgmtE cCompInsertE cCompDeleteE cRecordE cInTransitE
  cDeleteE cAcceptE cChallContainsE cMustBeCorrectE cTrivialE cCorrAllowedE cAfterCorrE cAuthOKE
  leakDoomE corrDoomE privValidE privOutC)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicFig8Ops atomicSessionOps atomicSig IdKey
  PlainT PtT fig8HdrT lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro fSortCKA fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_ite liftReE_and liftReE_bool
  liftReE_findB liftReE_fst liftReE_ite liftReE_ite_u liftReE_letE liftReE_not liftReE_pair
  liftReE_snd liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (eqEExpr_sessOK_asym)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (
  exprFitsW_boolEq exprFitsW_cCanonE exprFitsW_healedByE exprFitsW_leN exprFitsW_ltOptE
  exprFitsW_maxN exprFitsW_maxOptE exprFitsW_minN exprFitsW_optNatEqE exprFitsW_pGet exprFitsW_pSet
  exprFitsW_posEq exprFitsW_receiverOfE foldr_filter_length_le foldr_filter_mem
)

/-! ## §0. Re-exports & `cpaE` / `cpaC` Combinators -/

/-- Decidable predicate: `e` contains no `.op` nodes. -/
abbrev exprHasNoOps := @AutoSessFig8FsDynSessOK.exprHasNoOps

theorem compilePureAuxExpr_hasNoOps {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {W : OracleSpec ι} {I₁ : Iface S₁ W} {I₂ : Iface S₂ W} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprHasNoOps e = true → exprHasNoOps (compilePureAuxExpr M e) = true :=
  AutoSessFig8FsDynSessOK.compilePureAuxExpr_hasNoOps M

theorem liftQFree_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprHasNoOps e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e :=
  AutoSessFig8FsDynSessOK.liftQFree_of_hasNoOps C K Dh encPt encT decT lam

section Helpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd

theorem liftReE_of_hasNoOps
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SOK P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0 :=
  AutoSessFig8FsDynSessOK.liftReE_of_hasNoOps e hno hfits hpost

section BundleHelpers

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT}

theorem liftReE_cpa_noOp
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SOK P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 :=
  AutoSessFig8FsDynSessOK.liftReE_cpa_noOp M e hno hfits hpost

/-- `cpa` shorthand compiling `Expr O₁ Γ t` to `liftReE` `Comp`. -/
abbrev cpaE
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :=
  liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)

/-- `cpa` `Comp` shorthand. -/
abbrev cpaC
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :=
  liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)

private theorem cpaE_boolEq {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ}
    {a b : Expr O₁ Γ .bool}
    (ha : SOK P (cpaE M a) Qa Ba) (hb : SOK P (cpaE M b) Qb Bb) :
    SOK P (cpaE M (boolEq a b)) (fun _ _ => True) (Ba + Bb) :=
  liftReE_ite_u (ha.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (hb.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_not hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)

theorem cpaE_orE {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Ba Bb : ℕ} {a b : Expr O₁ Γ .bool}
    (ha : SOK P (cpaE M a) (fun _ _ => True) Ba) (hb : SOK P (cpaE M b) (fun _ _ => True) Bb) :
    SOK P (cpaE M (orE a b)) (fun _ _ => True) (Ba + Bb) :=
  liftReE_ite_u ha
    ((liftReE_bool P true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Bb)) hb

theorem cpaE_orE_eq {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {a b : Expr O₁ Γ .bool} {fa fb : Env (mapCtx M.fSort auxT Γ) → Bool} {Ba Bb : ℕ}
    (ha : SOK P (cpaE M a) (fun ρ x => x = fa ρ) Ba)
    (hb : SOK P (cpaE M b) (fun ρ y => y = fb ρ) Bb) :
    SOK P (cpaE M (orE a b)) (fun ρ r => (r = true ↔ fa ρ = true ∨ fb ρ = true)) (Ba + Bb) :=
  liftReE_ite ha
    ((liftReE_bool _ true).conseq (fun _ h => h)
      (fun ρ r h hr => by simp [hr, h.2.symm]) (Nat.zero_le Bb))
    (hb.conseq (fun _ h => h.1) (fun ρ r h hr => by
      have h1 : fa ρ = false := by
        cases hfa : fa ρ <;> [rfl; exact absurd (hfa.symm.trans h.2.symm) (by decide)]
      simp [hr, h1]) le_rfl)
    (fun _ _ _ _ => Nat.zero_le _)
    (fun hq ρ hp hρ => by
      simp only [LiftQFree, Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX,
        Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
        Computational.Proofs.ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at hq
      exact (Computational.Proofs.WordRAM.Session.Fig8CkaLiftE.expr_of_liftReE_qFree
        (compilePureAuxExpr M b) hq.2 hb hp hρ).2.2)

end BundleHelpers

theorem fits_small_of_hw64 {k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  AutoSessFig8FsDynSessOK.fits_small_of_hw64 hw hk

end Helpers

section ExprFitsHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "AEx" => Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "EF" => exprFitsW w (aEnc ℓ Pt)

theorem exprFitsW_pGet_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (m : AEx Γ (.prod t t)) (p : AEx Γ .bool) (ρ : Env Γ) (hm : EF m ρ) (hp : EF p ρ) :
    EF (pGet m p) ρ :=
  exprFitsW_pGet hm hp

theorem exprFitsW_sendsInE (hw : 64 ≤ w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (p : AEx Γ .bool) (t : AEx Γ .nat) (ρ : Env Γ) (hp : EF p ρ) (ht : EF t ρ) :
    EF (sendsInE p t) ρ :=
  OuterDFEnginePureSOK.exprFitsW_sendsInE (fits_small_of_hw64 hw (by norm_num)) hp ht

theorem exprFitsW_validGuessE {Γ : List (Ty (atomicSig ℓ Pt))} (Δ : ℕ)
    (tL : AEx Γ (.opt .nat)) (t : AEx Γ .nat) (ρ : Env Γ) (htL : EF tL ρ) (ht : EF t ρ)
    (hΔ : Fits w Δ) (hAdd : ∀ l, tL.eval ρ = some l → Fits w (l + Δ)) :
    EF (validGuessE Δ tL t) ρ :=
  OuterDFEnginePureSOK.exprFitsW_validGuessE htL ht fun l hl => ⟨hΔ, hAdd l hl⟩

end ExprFitsHelpers

/-! ## §1. Record & `cGsTy` State Invariants (`RecInv`, `CgsInv`) and `Engine` Bookkeeping Certs -/

section CkaEngine

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {B0 : ℕ}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Abbrev for the shallow `ckaSig` signature used by `redCKA*`, `redPRNG*`, and `redFS*`. -/
abbrev Fig8CkaSig (ℓ : ℕ) (Pt : Type) :=
  ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Compiled message type `mapTy (fSortCKA ℓ Pt) (.base .msg)` = `lpubT × PlainT`. -/
abbrev CM (ℓ : ℕ) (Pt : Type) := (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote

/-- Compiled header+ciphertext type `mapTy (fSortCKA ℓ Pt) hdrCtTy` = `fig8HdrT × lctT`. -/
abbrev CHdrCt (ℓ : ℕ) (Pt : Type) := (Ty.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) lctT).denote

/-- Compiled record type `mapTy (fSortCKA ℓ Pt) cRecTy` = `(Bool × ℕ × ℕ) × (CM × CHdrCt)`. -/
abbrev CRec (ℓ : ℕ) (Pt : Type) := (Bool × ℕ × ℕ) × (CM ℓ Pt × CHdrCt ℓ Pt)

/-- Per-record invariant stored in `cGsTrans`. -/
@[expose] def RecInv (qep k rawCap mCap ptCap : ℕ) (r : CRec ℓ Pt) : Prop :=
  r.1.2.1 ≤ qep + 1 ∧ r.1.2.2 ≤ k ∧ r.2.1.1.2.1.length ≤ mCap ∧
  optBytesLen r.2.1.1.2.2.2 ≤ mCap ∧ optPtBitsLe ptCap r.2.2.1.2 ∧
  r.2.2.2.2.1.1.length ≤ rawCap

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem RecInv.mono {qep k k' rawCap mCap ptCap : ℕ} (hk : k ≤ k') {r : CRec ℓ Pt}
    (h : RecInv qep k rawCap mCap ptCap r) : RecInv qep k' rawCap mCap ptCap r :=
  ⟨h.1, le_trans h.2.1 hk, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Compiled `cGsTy` denote shape for an arbitrary mapped virtual-party type `vpT'`. -/
abbrev CGs (ℓ : ℕ) (Pt : Type) (vpT' : Type) :=
  (vpT' × vpT') × Bool × Bool × (ℕ × ℕ) × (ℕ × ℕ) × Option ℕ ×
    List (CRec ℓ Pt) × List (Bool × ℕ × ℕ) ×
    ((ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)) ×
    List ℕ × List (Bool × ℕ)

/-- Step-indexed invariant for `cGsTy vpT` across `k ≤ q` handle calls. -/
@[expose] def CgsInv {vpT' : Type} (vpOK : vpT' → Prop)
    (qep k rawCap mCap ptCap Bmax : ℕ) (s : CGs ℓ Pt vpT') : Prop :=
  let (st, (_, (_, (ep, (idx, (tL, (trList, (chall, (_, (maxAcc, (leaks, corrs))))))))))) := s
  vpOK st.1 ∧ vpOK st.2 ∧ ep.1 ≤ qep + 1 ∧ ep.2 ≤ qep + 1 ∧ idx.1 ≤ k ∧ idx.2 ≤ k ∧
  (∀ l, tL = some l → l ≤ qep + 1) ∧
  trList.length ≤ k ∧ (∀ r ∈ trList, RecInv qep k rawCap mCap ptCap r) ∧
  chall.length ≤ k ∧ (∀ e, maxAcc.1 e ≤ Bmax ∧ maxAcc.2 e ≤ Bmax) ∧
  leaks.length ≤ k ∧ (∀ l ∈ leaks, l ≤ qep + 1) ∧
  corrs.length ≤ k ∧ (∀ c ∈ corrs, c.2 ≤ qep + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem CgsInv.mono_vp {vpT' : Type} {vpOK vpOK' : vpT' → Prop} (hvp : ∀ v, vpOK v → vpOK' v)
    {qep k k' rawCap mCap ptCap Bmax : ℕ} (hk : k ≤ k') {s : CGs ℓ Pt vpT'}
    (h : CgsInv vpOK qep k rawCap mCap ptCap Bmax s) :
    CgsInv vpOK' qep k' rawCap mCap ptCap Bmax s := by
  rcases s with ⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨hvp _ h1, hvp _ h2, h3, h4, le_trans h5 hk, le_trans h6 hk, h7, le_trans h8 hk,
    fun r hr => (h9 r hr).mono hk, le_trans h10 hk, h11, le_trans h12 hk, h13,
    le_trans h14 hk, h15⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem CgsInv.mono {vpT' : Type} {vpOK : vpT' → Prop}
    {qep k k' rawCap mCap ptCap Bmax : ℕ} (hk : k ≤ k') {s : CGs ℓ Pt vpT'}
    (h : CgsInv vpOK qep k rawCap mCap ptCap Bmax s) :
    CgsInv vpOK qep k' rawCap mCap ptCap Bmax s :=
  h.mono_vp (fun _ h => h) hk

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Initial `cGsInitE` satisfies `CgsInv` at `k = 0`. -/
theorem CgsInv.init {vpT' : Type} {vpOK : vpT' → Prop} {vA vB : vpT'} (b : Bool)
    (hA : vpOK vA) (hB : vpOK vB) (qep rawCap mCap ptCap Bmax : ℕ) :
    CgsInv (ℓ := ℓ) (Pt := Pt) vpOK qep 0 rawCap mCap ptCap Bmax
      ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
        ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []) :=
  ⟨hA, hB, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => nomatch h),
    le_rfl, (fun _ h => nomatch h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
    le_rfl, (fun _ h => nomatch h), le_rfl, (fun _ h => nomatch h)⟩

/-- Concrete `PureAuxBundle` for any `ckaSig` reduction (`fSort = fSortCKA`, `opMacro = ckaOpMacro`). -/
@[expose, reducible] def mkCkaBundle {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    (sMac : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (qMac : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := sMac
  queryMacro := qMac

/-- Pure word-size arithmetic hypotheses for `SM/Engine` bookkeeping. -/
structure EngineFits (w L Δ qep k maxSkip Bmax : ℕ) (π : Policy) : Prop where
  hw64 : 64 ≤ w
  hL : Fits w (L + 1)
  hk : Fits w (k + 1)
  hEpΔ : Fits w (qep + Δ + 2)
  hMaxAcc : Fits w (Bmax + maxSkip + 1)
  htStar : Fits w π.tStar
  htL : ∀ l, π.tL = some l → Fits w (l + Δ)

theorem EngineFits.fits_L {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w L :=
  lt_of_le_of_lt (Nat.le_succ L) hf.hL

theorem EngineFits.fits_Δ {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w Δ :=
  lt_of_le_of_lt (by omega) hf.hEpΔ

theorem EngineFits.fits_qep1 {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w (qep + 1) :=
  lt_of_le_of_lt (by omega) hf.hEpΔ

theorem EngineFits.fits_tL {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : ∀ l, π.tL = some l → Fits w l :=
  fun l hl => lt_of_le_of_lt (Nat.le_add_right l Δ) (hf.htL l hl)

/-! ### Generic `B = 0` `SM/Engine` bookkeeping certs (`mkCkaBundle sMac qMac`) -/

section OpFreeBookkeeping

variable {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {sMac : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qMac : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "MB" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "CTX" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "MTy" => mapTy (fSortCKA ℓ Pt)
local notation "EF" => exprFitsW w (aEnc ℓ Pt)
local notation "CKAHdrCt" => CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _

/-- Shorthand for `letE arg body` where `body` is op-free (`exprHasNoOps body = true`). -/
theorem cpaE_let_noOp {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {P : Env (CTX Γ) → Prop} {Qa : Env (CTX Γ) → (MTy a).denote → Prop}
    {Q : Env (CTX Γ) → (MTy b).denote → Prop}
    {Ba : ℕ} {arg : Expr OO Γ a} {body : Expr OO (a :: Γ) b}
    (ha : SOK P (cpaE MB arg) Qa Ba) (hno : exprHasNoOps body = true)
    (hfits : ∀ ρ, P (envTl ρ) ∧ Qa (envTl ρ) (envHd ρ) → EnvFitsW w (aEnc ℓ Pt) ρ →
      EF (compilePureAuxExpr MB body) ρ)
    (hpost : ∀ ρ, P (envTl ρ) ∧ Qa (envTl ρ) (envHd ρ) → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q (envTl ρ) ((compilePureAuxExpr MB body).eval ρ)) :
    SOK P (cpaE MB (.letE arg body)) Q Ba :=
  (liftReE_letE ha (liftReE_cpa_noOp MB body hno hfits hpost)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem sok_b {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {c} {B B' : ℕ}
    (h : SOK P c Q B) (hB : B ≤ B') : SOK P c Q B' :=
  h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem sok_triv {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {c} {B B' : ℕ}
    (h : SOK P c Q B) (hB : B ≤ B') : SOK P c (fun _ _ => True) B' :=
  h.conseq (fun _ h => h) (fun _ _ _ _ => trivial) hB

theorem exprFitsW_optNatLit_cpa {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {sMac qMac} {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (o : Option ℕ)
    (ρ : Env (CTX Γ)) (ho : ∀ l, o = some l → Fits w l) :
    EF (compilePureAuxExpr
      (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac)
      (optNatLit (Γ' := Γ) o)) ρ := by
  cases o with | none => exact trivial | some l => exact ho l rfl

/-- `cGsSetWin` (`B = Bs + Bw`, preserves `CgsInv`). -/
theorem cGsSetWin_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {qep k rawCap mCap ptCap Bmax : ℕ}
    {P : Env (CTX Γ) → Prop} {s : Expr OO Γ (cGsTy vpT)} {wb : Expr OO Γ .bool} {Bs Bw : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hwb : SOK P (cpaE MB wb) (fun _ _ => True) Bw) :
    SOK P (cpaE MB (cGsSetWin s wb))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bw) :=
  cpaE_let_noOp (liftReE_pair hs hwb) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩)
    (fun ρ hp _ => by rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩; exact hp.2.1)

/-- `cGsSetStP` (`B = Bs + Bp + Bst`, preserves `CgsInv`). -/
theorem cGsSetStP_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {qep k rawCap mCap ptCap Bmax : ℕ}
    {P : Env (CTX Γ) → Prop} {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {st' : Expr OO Γ vpT} {Bs Bp Bst : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SOK P (cpaE MB st') (fun _ v => vpOK v) Bst) :
    SOK P (cpaE MB (cGsSetStP s p st'))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bp + Bst) :=
  sok_b (cpaE_let_noOp (liftReE_pair hs (liftReE_pair hp hst)) rfl
    (fun _ _ _ => ⟨exprFitsW_pSet trivial trivial trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, _, _, _, _, _, _, _, _, _, _, _⟩, pb, nv⟩, _⟩
      obtain ⟨hA, hB, hr⟩ := hP.2.1
      cases pb <;> exact ⟨by first | exact hP.2.2.2 | exact hA,
        by first | exact hP.2.2.2 | exact hB, hr⟩)) (by omega)

/-- `cSafeChE` (`B = Bs + Bp`). -/
theorem cSafeChE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hEpΔ : Fits w (qep + Δ + 2)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp) :
    SOK P (cpaE MB (cSafeChE Δ s p)) (fun _ _ => True) (Bs + Bp) := by
  refine cpaE_let_noOp (liftReE_pair hs hp) rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)
  refine exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial) fun l hl => ?_
  rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  have htl := hP.2.1.2.2.2.2.2.2.1 l hl
  exact ⟨lt_of_le_of_lt (by omega) hEpΔ, lt_of_le_of_lt (by omega) hEpΔ⟩

/-- `cSafeInjE` (`B = Bs`). -/
theorem cSafeInjE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hEpΔ : Fits w (qep + Δ + 2)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {Bs : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs) :
    SOK P (cpaE MB (cSafeInjE Δ s)) (fun _ _ => True) Bs := by
  refine cpaE_let_noOp hs rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)
  refine exprFitsW_healedByE trivial (exprFitsW_minN trivial trivial) fun l hl => ?_
  rcases ρ with _ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  have htl := hP.2.2.2.2.2.2.2.1 l hl
  exact ⟨lt_of_le_of_lt (by omega) hEpΔ, lt_of_le_of_lt (by omega) hEpΔ⟩

/-- `cEpMgmtE`: bumps `leaks.length ≤ k + 1` while keeping `idx`, `trList`, `chall`, `corrs ≤ k`. -/
theorem cEpMgmtE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1)) (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p bad : Expr OO Γ .bool} {Bs Bp Bb : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hbad : SOK P (cpaE MB bad) (fun _ _ => True) Bb) :
    SOK P (cpaE MB (cEpMgmtE Δ qep s p bad))
      (fun _ o => ∀ g', o = some g' →
        CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g' ∧
        g'.2.2.2.2.1.1 ≤ k ∧ g'.2.2.2.2.1.2 ≤ k ∧
        g'.2.2.2.2.2.2.1.length ≤ k ∧
        (∀ r ∈ g'.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
        g'.2.2.2.2.2.2.2.1.length ≤ k ∧
        g'.2.2.2.2.2.2.2.2.2.2.2.length ≤ k) (Bs + Bp + Bb) := by
  dsimp only [cEpMgmtE]
  refine sok_b (cpaE_let_noOp (liftReE_pair hs (liftReE_pair hp hbad)) rfl ?_ ?_) (by omega)
  · intro ρ hP _
    have h2 : Fits w 2 := fits_small_of_hw64 hw64 (by norm_num)
    have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by norm_num)
    have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
    have hqep : Fits w qep := lt_of_le_of_lt (by omega) hEpΔ
    have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
    rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩,
      pb, badv⟩, ρ_rest⟩
    obtain ⟨_, _, hepA, hepB, _, _, htL, _, _, _, _, hlen, _⟩ := hP.2.1
    have hEpFit : Fits w ((if pb = true then epB else epA) + 1) := by
      cases pb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact lt_of_le_of_lt (by omega) hEpΔ
    have hEpAdd : EF (compilePureAuxExpr MB (.add (pGet
          (cGsEpoch (Γ' := .prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (.fst .v0))
          (.fst (.snd .v0))) (.nat 1)))
        (.cons (((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs),
          pb, badv)) ρ_rest) :=
      ⟨exprFitsW_pGet trivial trivial, h1, by cases pb <;> exact hEpFit⟩
    refine ⟨OuterDFEnginePureSOK.exprFitsW_sendsInE h2 trivial hEpAdd, ?_⟩
    split_ifs
    · refine ⟨⟨hqep, hEpAdd⟩, ?_⟩
      split_ifs
      · exact trivial
      · refine ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩,
            exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
              (fun l hl => ⟨hΔ, lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ⟩)⟩⟩, ?_⟩, ?_⟩
        · split_ifs
          · exact ⟨⟨trivial, hEpAdd⟩, trivial, trivial, trivial, trivial, trivial,
              exprFitsW_maxOptE trivial trivial, trivial, trivial, trivial, trivial,
              ⟨exprFitsW_maxOptE trivial trivial, trivial,
                lt_of_le_of_lt (Nat.add_le_add_right hlen 1) hk1⟩, trivial⟩
          · exact trivial
        · have hEp1 : ∀ (g1 : CGs ℓ Pt (MTy vpT).denote), g1.2.2.2.1 = (epA, epB) →
              EF (compilePureAuxExpr MB (.some (cGsMk
                (cGsSt (Γ' := cGsTy vpT :: .prod (cGsTy vpT) (.prod .bool .bool) :: Γ) .v0)
                (cGsB .v0) (cGsWin .v0)
                (pSet (cGsEpoch .v0) (.fst (.snd .v1))
                  (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
                (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
                (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0)
                (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0))))
                (.cons g1 (.cons (((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc,
                  leaks, corrs), pb, badv)) ρ_rest)) := by
            rintro ⟨_, _, _, ⟨eA', eB'⟩, _⟩ heq; injection heq with hA' hB'; subst eA' eB'
            exact ⟨trivial, trivial, trivial,
              exprFitsW_pSet trivial trivial
                ⟨exprFitsW_pGet trivial trivial, h1, by cases pb <;> exact hEpFit⟩,
              exprFitsW_pSet trivial trivial h0,
              trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          have hite : ∀ (c : Bool) (x y : CGs ℓ Pt (MTy vpT).denote),
              x.2.2.2.1 = (epA, epB) → y.2.2.2.1 = (epA, epB) →
              (if c = true then x else y).2.2.2.1 = (epA, epB) :=
            fun c x y hx hy => by cases c <;> assumption
          exact hEp1 _ (hite _ _ _ rfl rfl)
    · refine ⟨⟨hqep, exprFitsW_pGet trivial trivial⟩, ?_⟩; split_ifs <;> exact trivial
  · intro ρ hP _ g' hg'
    rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, ⟨idxA, idxB⟩, tL, trList, chall, comp, maxAcc,
      leaks, corrs⟩, pb, badv⟩, _⟩
    change ℕ at epA epB idxA idxB; change Option ℕ at tL; change Bool at pb badv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hP.2.1
    have hpack : ∀ {ep' idx' : ℕ × ℕ} {tL' : Option ℕ} {lks' : List ℕ},
        ep'.1 ≤ qep + 1 → ep'.2 ≤ qep + 1 → idx'.1 ≤ k → idx'.2 ≤ k →
        (∀ l, tL' = some l → l ≤ qep + 1) → lks'.length ≤ k + 1 → (∀ l ∈ lks', l ≤ qep + 1) →
        CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax
          (st, b, win, ep', idx', tL', trList, chall, comp, maxAcc, lks', corrs) ∧
        idx'.1 ≤ k ∧ idx'.2 ≤ k ∧ trList.length ≤ k ∧
        (∀ r ∈ trList, RecInv qep k rawCap mCap ptCap r) ∧ chall.length ≤ k ∧ corrs.length ≤ k :=
      fun he1 he2 hi1 hi2 ht hl1 hl2 =>
        ⟨⟨h1, h2, he1, he2, le_trans hi1 (Nat.le_succ k), le_trans hi2 (Nat.le_succ k), ht,
          le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
          le_trans h10 (Nat.le_succ k), h11, hl1, hl2, le_trans h14 (Nat.le_succ k), h15⟩,
          hi1, hi2, h8, h9, h10, h14⟩
    cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsMk, cGsSt, cGsB,
      cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
      cLeakE, cSafeChE, healedByE, pGet, pSet, maxOptE, maxN, leN, sendsInE, Expr.v0, Expr.v1,
      Bool.false_eq_true, ite_true, ite_false] at hg' <;>
      split_ifs at hg' with hsnd hlt hlk <;> cases hg'
    · have hq : epA + 1 ≤ qep := by have : ¬(qep < epA + 1) := (by simpa using hlt); omega
      exact hpack (by dsimp only; omega) h4 (Nat.zero_le k) h6
        (fun z hz => by
          injection hz with hz; subst hz
          cases tL with
          | none => dsimp only; omega
          | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega)
        (Nat.add_le_add_right h12 1)
        (fun x hx => (List.mem_cons.mp hx).elim (fun h => by
          subst h; cases tL with
          | none => dsimp only; omega
          | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega)
          (h13 x))
    · have hq : epA + 1 ≤ qep := by have : ¬(qep < epA + 1) := (by simpa using hlt); omega
      exact hpack (by dsimp only; omega) h4 (Nat.zero_le k) h6 h7 (le_trans h12 (Nat.le_succ k)) h13
    · exact hpack h3 h4 h5 h6 h7 (le_trans h12 (Nat.le_succ k)) h13
    · have hq : epB + 1 ≤ qep := by have : ¬(qep < epB + 1) := (by simpa using hlt); omega
      exact hpack h3 (by dsimp only; omega) h5 (Nat.zero_le k)
        (fun z hz => by
          injection hz with hz; subst hz
          cases tL with
          | none => dsimp only; omega
          | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega)
        (Nat.add_le_add_right h12 1)
        (fun x hx => (List.mem_cons.mp hx).elim (fun h => by
          subst h; cases tL with
          | none => dsimp only; omega
          | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega)
          (h13 x))
    · have hq : epB + 1 ≤ qep := by have : ¬(qep < epB + 1) := (by simpa using hlt); omega
      exact hpack h3 (by dsimp only; omega) h5 (Nat.zero_le k) h7 (le_trans h12 (Nat.le_succ k)) h13
    · exact hpack h3 h4 h5 h6 h7 (le_trans h12 (Nat.le_succ k)) h13

private theorem efCompSet {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {comp : Expr OO Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))}
    {pos : Expr OO Γ posTy} {v : Expr OO Γ .bool} {ρ : Env (CTX Γ)}
    (hc : EF (compilePureAuxExpr MB comp) ρ) (hp : EF (compilePureAuxExpr MB pos) ρ)
    (hv : EF (compilePureAuxExpr MB v) ρ) :
    EF (compilePureAuxExpr MB (CryptoGames.SM.Engine.cCompSetE comp pos v)) ρ :=
  ⟨⟨hc, hp, hv⟩, exprFitsW_pSet trivial trivial
    ⟨exprFitsW_pGet trivial trivial, trivial,
      ⟨⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩⟩

/-- `cRecordE` (`B = Bs + Bp + Bst + Br + Bch`). Prepends 1 record (`trList.length ≤ k → k + 1`). -/
theorem cRecordE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hk1 : Fits w (k + 1)) (hEpΔ : Fits w (qep + Δ + 2)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {st' : Expr OO Γ vpT}
    {r : Expr OO Γ cRecTy} {isChall : Expr OO Γ .bool} {Bs Bp Bst Br Bch : ℕ}
    (hs : SOK P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g ∧
        g.2.2.2.2.2.2.1.length ≤ k ∧
        (∀ x ∈ g.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap x) ∧
        g.2.2.2.2.2.2.2.1.length ≤ k) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SOK P (cpaE MB st') (fun _ v => vpOK v) Bst)
    (hr : SOK P (cpaE MB r) (fun _ rec_ => RecInv qep (k + 1) rawCap mCap ptCap rec_) Br)
    (hch : SOK P (cpaE MB isChall) (fun _ _ => True) Bch) :
    SOK P (cpaE MB (cRecordE L Δ s p st' r isChall))
      (fun _ g' => CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g')
      (Bs + Bp + Bst + Br + Bch) := by
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
  dsimp only [cRecordE]
  refine sok_b (cpaE_let_noOp
    (liftReE_pair hs (liftReE_pair hp (liftReE_pair hst (liftReE_pair hr hch)))) rfl ?_ ?_) (by omega)
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, chv⟩, _⟩
    obtain ⟨⟨_, _, _, _, _, _, htL, _⟩, htr, _, hchL⟩ := hP.2.1
    refine ⟨exprFitsW_pSet trivial trivial trivial, trivial, trivial, trivial,
      exprFitsW_pSet trivial trivial trivial, trivial,
      ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right htr 1) hk1⟩,
      ⟨trivial, by cases chv <;>
        [exact trivial; exact ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right hchL 1) hk1⟩]⟩,
      ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
          (fun l hl => ⟨hΔ, lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ⟩)⟩,
        by split_ifs <;> [exact trivial; exact efCompSet trivial trivial trivial]⟩,
      trivial, trivial, trivial⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, _, _, _, _, _, trList, chall, _, _, _, _⟩, pb, nv, rv, chv⟩, _⟩
    obtain ⟨⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, _, _, _, hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩,
      htrLen, htrMem, hchLen⟩ := hP.2.1
    have hmem : ∀ x ∈ rv :: trList, RecInv qep (k + 1) rawCap mCap ptCap x := fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hP.2.2.2.2.1) (fun hx' => (htrMem x hx').mono (Nat.le_succ k))
    have hch' : (if chv = true then rv.1 :: chall else chall).length ≤ k + 1 := by
      cases chv <;> [exact le_trans hchLen (Nat.le_succ k); exact Nat.add_le_add_right hchLen 1]
    cases pb <;> exact ⟨by first | exact hP.2.2.2.1 | exact hA,
      by first | exact hP.2.2.2.1 | exact hB, hepA, hepB,
      by first | exact hP.2.2.2.2.1.2.1 | exact hidxA,
      by first | exact hP.2.2.2.2.1.2.1 | exact hidxB, htL,
      Nat.add_le_add_right htrLen 1, hmem, hch', hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩

private theorem cDeleteE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w (L + 1)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hpos : SOK P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SOK P (cpaE MB (cDeleteE L s pos))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bpos) := by
  have hLF : Fits w L := lt_of_le_of_lt (Nat.le_succ L) hL
  dsimp only [cDeleteE]
  refine cpaE_let_noOp (liftReE_pair hs hpos) rfl ?_ ?_
  · intro ρ _ _
    rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, trList, chall, _, _, _, _⟩, posv⟩, _⟩
    dsimp only [compilePureAuxExpr, exprFitsW, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
      cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cCompDeleteE]
    let pPos (x : Bool × ℕ × ℕ) : Bool :=
      !((if x.1 = true then posv.1 else !posv.1) &&
        (decide (x.2.1 = posv.2.1) && decide (x.2.2 = posv.2.2)))
    have hfitF : ∀ {α : Type} (p : α → Bool) (xs : List α) (j : ℕ),
        Fits w ((List.foldr (fun x acc => if p x = true then x :: acc else acc) []
          ((xs.take L).drop (j + 1))).length + 1) := fun p xs j => by
      have h1 := foldr_filter_length_le (fun x _ => p x) ((xs.take L).drop (j + 1))
      have h2 := List.length_drop (l := xs.take L) (i := j + 1)
      have h3 := List.length_take_le L xs
      exact lt_of_le_of_lt (by omega) hL
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨hLF, trivial, trivial, fun j _ _ => ⟨exprFitsW_posEq trivial trivial,
        by split_ifs <;> [exact ⟨trivial, trivial, hfitF (fun r0 : CRec ℓ Pt => pPos r0.1) trList j⟩;
          exact trivial]⟩⟩,
      ⟨hLF, trivial, trivial, fun j _ _ => ⟨exprFitsW_posEq trivial trivial,
        by split_ifs <;> [exact ⟨trivial, trivial, hfitF pPos chall j⟩; exact trivial]⟩⟩,
      efCompSet trivial trivial trivial, trivial, trivial, trivial⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, trList, chall, _, _, _, _⟩, posv⟩, _⟩
    obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, htrLen, htrMem, hchLen, hmax, hlkLen,
      hlkMem, hcrLen, hcrMem⟩ := hP.2.1
    let pTr : CRec ℓ Pt → List (CRec ℓ Pt) → Bool := fun r0 _ =>
      !((if r0.1.1 = true then posv.1 else !posv.1) &&
        (decide (r0.1.2.1 = posv.2.1) && decide (r0.1.2.2 = posv.2.2)))
    let pCh : Bool × ℕ × ℕ → List (Bool × ℕ × ℕ) → Bool := fun x _ =>
      !((if x.1 = true then posv.1 else !posv.1) &&
        (decide (x.2.1 = posv.2.1) && decide (x.2.2 = posv.2.2)))
    have htr1 := (foldr_filter_length_le pTr (trList.take L)).trans
      (le_trans (List.length_take_le' L trList) htrLen)
    have htr2 : ∀ r ∈ List.foldr (fun x acc => if pTr x acc = true then x :: acc else acc) []
        (trList.take L), RecInv qep k rawCap mCap ptCap r :=
      fun r hr => htrMem r (List.mem_of_mem_take (foldr_filter_mem pTr (trList.take L) hr))
    have hch1 := (foldr_filter_length_le pCh (chall.take L)).trans
      (le_trans (List.length_take_le' L chall) hchLen)
    exact ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, htr1, htr2, hch1, hmax, hlkLen, hlkMem,
      hcrLen, hcrMem⟩

/-- `cAcceptE` (`B = Bs + Bpos + (Bp + Bst + Bpos)`, updates `st`, `epoch`, `maxAcc`, deletes `pos`). -/
theorem cAcceptE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w (L + 1)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {st' : Expr OO Γ vpT}
    {pos : Expr OO Γ posTy} {Bs Bp Bst Bpos : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SOK P (cpaE MB st') (fun _ v => vpOK v) Bst)
    (hpos : SOK P (cpaE MB pos)
      (fun _ (ps : Bool × ℕ × ℕ) => ps.2.1 ≤ qep + 1 ∧ ps.2.2 ≤ Bmax) Bpos) :
    SOK P (cpaE MB (cAcceptE L s p st' pos))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g')
      (Bs + Bpos + (Bp + Bst + Bpos)) := by
  have hdel := cDeleteE_sessOK (vpOK := vpOK) (qep := qep) (k := k) (rawCap := rawCap)
    (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax) hL hs (sok_triv hpos le_rfl)
  dsimp only [cAcceptE]
  refine sok_b (cpaE_let_noOp (liftReE_pair hdel (liftReE_pair hp (liftReE_pair hst hpos))) rfl
    (fun _ _ _ => ⟨exprFitsW_pSet trivial trivial trivial, trivial, trivial,
      exprFitsW_pSet trivial trivial (exprFitsW_maxN (exprFitsW_pGet trivial trivial) trivial),
      trivial, trivial, trivial, trivial, trivial,
      OuterDFEnginePureSOK.exprFitsW_maxAccSet trivial trivial trivial
        (exprFitsW_maxN ⟨exprFitsW_pGet trivial trivial, trivial⟩ trivial),
      trivial, trivial⟩) ?_) (by omega)
  intro ρ hP _
  rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, _, _, ⟨epA, epB⟩, _, _, _, _, _, ⟨maA, maB⟩, _, _⟩, pb, nv, ps⟩, _⟩
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, htrLen, htrMem, hchLen, hmax, hlkLen,
    hlkMem, hcrLen, hcrMem⟩ := hP.2.1
  have hnv : vpOK nv := hP.2.2.2.1
  have hpEp : ps.2.1 ≤ qep + 1 := hP.2.2.2.2.1
  have hpIdx : ps.2.2 ≤ Bmax := hP.2.2.2.2.2
  have h2 : ∀ {Γ'} (a b : Expr OO Γ' .nat) (ρ'),
      (compilePureAuxExpr MB (maxN a b)).eval ρ' =
        max ((compilePureAuxExpr MB a).eval ρ') ((compilePureAuxExpr MB b).eval ρ') :=
    fun _ _ ρ' => OuterDFEnginePureSOK.eval_maxN _ _ ρ'
  have h3 : ∀ {Γ'} (ma : Expr OO Γ' (.prod (.tbl .nat) (.tbl .nat))) (p : Expr OO Γ' .bool)
      (ep : Expr OO Γ' .nat) (ρ'),
      (compilePureAuxExpr MB (maxAccGet ma p ep)).eval ρ' =
        (if (compilePureAuxExpr MB p).eval ρ' then ((compilePureAuxExpr MB ma).eval ρ').2
         else ((compilePureAuxExpr MB ma).eval ρ').1) ((compilePureAuxExpr MB ep).eval ρ') :=
    fun _ _ _ ρ' => OuterDFEnginePureSOK.eval_maxAccGet _ _ _ ρ'
  refine ⟨?_, ?_, ?_, ?_, hidxA, hidxB, htL, htrLen, htrMem, hchLen, fun e' => ⟨?_, ?_⟩,
    hlkLen, hlkMem, hcrLen, hcrMem⟩
  · cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsSt, pSet,
      Expr.v0, Bool.false_eq_true, ite_true, ite_false] <;> assumption
  · cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsSt, pSet,
      Expr.v0, Bool.false_eq_true, ite_true, ite_false] <;> assumption
  · cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsEpoch, pSet, pGet,
      maxN, leN, posEpoch, Expr.v0, Bool.false_eq_true, ite_true, ite_false] <;>
      (try split_ifs) <;> omega
  · cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsEpoch, pSet, pGet,
      maxN, leN, posEpoch, Expr.v0, Bool.false_eq_true, ite_true, ite_false] <;>
      (try split_ifs) <;> omega
  · have h1 : ∀ {Γ'} (ma : Expr OO Γ' (.prod (.tbl .nat) (.tbl .nat))) (p : Expr OO Γ' .bool)
        (ep val : Expr OO Γ' .nat) (ρ') (t : ℕ),
        ((compilePureAuxExpr MB (maxAccSet ma p ep val)).eval ρ').1 t =
          if !(compilePureAuxExpr MB p).eval ρ' ∧ t = (compilePureAuxExpr MB ep).eval ρ'
          then (compilePureAuxExpr MB val).eval ρ' else ((compilePureAuxExpr MB ma).eval ρ').1 t :=
      fun _ _ _ _ ρ' t => OuterDFEnginePureSOK.eval_maxAccSet_fst _ _ _ _ ρ' t
    dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsMaxAcc]; rw [h1, h2, h3]
    cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, posEpoch, posIdx,
      Expr.v0, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, true_and,
      false_and]
    · split_ifs <;> [exact max_le (hmax ps.2.1).1 hpIdx; exact (hmax e').1]
    · exact (hmax e').1
  · have h1 : ∀ {Γ'} (ma : Expr OO Γ' (.prod (.tbl .nat) (.tbl .nat))) (p : Expr OO Γ' .bool)
        (ep val : Expr OO Γ' .nat) (ρ') (t : ℕ),
        ((compilePureAuxExpr MB (maxAccSet ma p ep val)).eval ρ').2 t =
          if (compilePureAuxExpr MB p).eval ρ' ∧ t = (compilePureAuxExpr MB ep).eval ρ'
          then (compilePureAuxExpr MB val).eval ρ' else ((compilePureAuxExpr MB ma).eval ρ').2 t :=
      fun _ _ _ _ ρ' t => OuterDFEnginePureSOK.eval_maxAccSet_snd _ _ _ _ ρ' t
    dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsMaxAcc]; rw [h1, h2, h3]
    cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, posEpoch, posIdx,
      Expr.v0, Bool.false_eq_true, ite_true, ite_false, true_and, false_and]
    · exact (hmax e').2
    · split_ifs <;> [exact max_le (hmax ps.2.1).2 hpIdx; exact (hmax e').2]

/-- `cChallContainsE` (`B = Bs + Bpos`). -/
theorem cChallContainsE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    (L : ℕ) (hL : Fits w L) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ _ => True) Bs)
    (hpos : SOK P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SOK P (cpaE MB (cChallContainsE L s pos)) (fun _ _ => True) (Bs + Bpos) :=
  cpaE_let_noOp (liftReE_pair hs hpos) rfl
    (fun _ _ _ => ⟨hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩) (fun _ _ _ => trivial)

/-- `cMustBeCorrectE` (`B = Bs + Bp + Br`). -/
theorem cMustBeCorrectE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L maxSkip qep k rawCap mCap ptCap Bmax : ℕ}
    (hw64 : 64 ≤ w) (hMax : Fits w (Bmax + maxSkip + 1)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {r : Expr OO Γ cRecTy} {Bs Bp Br : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hr : SOK P (cpaE MB r) (fun _ _ => True) Br) :
    SOK P (cpaE MB (cMustBeCorrectE L maxSkip s p r)) (fun _ _ => True) (Bs + Bp + Br) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  have hms : Fits w maxSkip := lt_of_le_of_lt (by omega) hMax
  dsimp only [cMustBeCorrectE]
  refine sok_triv (cpaE_let_noOp (Q := fun _ _ => True)
    (liftReE_pair hs (liftReE_pair hp hr)) rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)) (by omega)
  rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, pb, rv⟩, _⟩
  have hma := hP.2.1.2.2.2.2.2.2.2.2.2.2.1 rv.1.2.1
  cases pb <;> exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩⟩,
    exprFitsW_leN trivial ⟨⟨⟨exprFitsW_pGet trivial trivial, trivial⟩, hms,
      lt_of_le_of_lt (Nat.le_succ_of_le (Nat.add_le_add_right
        (by first | exact hma.1 | exact hma.2) maxSkip)) hMax⟩,
      h1, lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
        (by first | exact hma.1 | exact hma.2) maxSkip) 1) hMax⟩⟩

/-- `cTrivialE` (`B = Bs + Bpos`). -/
theorem cTrivialE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w L) (hEpΔ : Fits w (qep + Δ + 2)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hpos : SOK P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SOK P (cpaE MB (cTrivialE L Δ s pos)) (fun _ _ => True) (Bs + Bpos) := by
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
  dsimp only [cTrivialE]
  refine cpaE_let_noOp (liftReE_pair hs hpos) rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)
  rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  have htL := hP.2.1.2.2.2.2.2.2.1
  refine ⟨⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩⟩, ?_⟩
  split_ifs
  · exact trivial
  · exact ⟨⟨hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩,
      exprFitsW_healedByE trivial trivial
        (fun l hl => ⟨hΔ, lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ⟩)⟩

/-- `cCorrAllowedE` (`B = Bs + Bp`). -/
theorem cCorrAllowedE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    (L : ℕ) (hL : Fits w L) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ _ => True) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp) :
    SOK P (cpaE MB (cCorrAllowedE L s p)) (fun _ _ => True) (Bs + Bp) :=
  cpaE_let_noOp (liftReE_pair hs hp) rfl
    (fun _ _ _ => ⟨⟨hL, trivial, fun _ _ => exprFitsW_boolEq trivial trivial⟩,
      ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial trivial,
        ⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩⟩⟩⟩⟩)
    (fun _ _ _ => trivial)

/-- `cAfterCorrE` (`B = Bs + Bp`, bumps `leaks.length` and `corrs.length` to `≤ k + 1`). -/
theorem cAfterCorrE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (MTy vpT).denote → Prop} {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w L) (hk1 : Fits w (k + 1)) {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp) :
    SOK P (cpaE MB (cAfterCorrE L s p))
      (fun _ g' => CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g') (Bs + Bp) := by
  dsimp only [cAfterCorrE]
  refine cpaE_let_noOp (liftReE_pair hs hp) rfl ?_ ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩,
      pb⟩, ρ_rest⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlkLen, _, hcrLen, _⟩ := hP.2.1
    let eComp : Expr OO (.prod (cGsTy vpT) .bool :: Γ) _ :=
      .foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
          (cCompInsertE .v1 (cRecPos .v0)) .v1)
    let es1 : Expr OO (.prod (cGsTy vpT) .bool :: Γ) (cGsTy vpT) :=
      cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
        (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
        (cGsTrans (.fst .v0)) (cGsChall (.fst .v0)) eComp
        (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0))
    have hcompF : EF (compilePureAuxExpr MB eComp)
        (.cons ((st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb) ρ_rest) :=
      ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq trivial trivial,
        by split_ifs <;> [exact efCompSet trivial trivial trivial; exact trivial]⟩⟩
    have hs1F : EF (compilePureAuxExpr MB es1)
        (.cons ((st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb) ρ_rest) :=
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcompF, trivial,
        trivial, trivial⟩
    have hs2F : EF (compilePureAuxExpr MB
          (cLeakE es1 (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))))
        (.cons ((st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb) ρ_rest) :=
      ⟨⟨hs1F, exprFitsW_maxN trivial trivial⟩, trivial, trivial, trivial, trivial, trivial,
        exprFitsW_maxOptE trivial trivial, trivial, trivial, trivial, trivial,
        ⟨exprFitsW_maxOptE trivial trivial, trivial,
          lt_of_le_of_lt (Nat.add_le_add_right hlkLen 1) hk1⟩, trivial⟩
    exact ⟨hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F,
      ⟨⟨trivial, exprFitsW_pGet trivial trivial⟩, hs2F,
        lt_of_le_of_lt (Nat.add_le_add_right hcrLen 1) hk1⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, idx, tL, trList, chall, comp, maxAcc, leaks,
      corrs⟩, pb⟩, ρ_rest⟩
    obtain ⟨hA, hB, hepA, hepB, hi1, hi2, htL, htrL, htrM, hchL, hma, hlkL, hlkM, hcrL, hcrM⟩ :=
      hP.2.1
    have hmx : (compilePureAuxExpr MB (maxN (.fst (cGsEpoch
          (Γ' := .prod (cGsTy vpT) .bool :: Γ) (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval
        (.cons ((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs),
          pb) ρ_rest) ≤ qep + 1 := by
      simp only [maxN, leN, compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsEpoch, Expr.v0]
      split_ifs <;> omega
    have hmv : ∀ (comp' : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (m1 : ℕ), m1 ≤ qep + 1 →
        (compilePureAuxExpr MB (maxOptE (Γ := .prod (cGsTy vpT) .nat :: .prod (cGsTy vpT) .bool :: Γ)
          (cGsTL (.fst .v0)) (.snd .v0))).eval
          (.cons ((st, b, win, (epA, epB), idx, tL, trList, chall, comp', maxAcc, leaks, corrs), m1)
            (.cons ((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs),
              pb) ρ_rest)) ≤ qep + 1 := by
      intro comp' m1 hm1
      cases tL with
      | none => exact hm1
      | some x =>
          have := htL x rfl
          simp only [maxOptE, maxN, leN, compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsTL,
            Expr.v0, Expr.v1]
          split_ifs <;> omega
    dsimp only [CgsInv, compilePureAuxExpr, Expr.eval, mapVarAux, cGsMk, cGsSt, cGsB, cGsWin,
      cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
      cLeakE, pGet, Expr.v0, Env.get_cons_zero]
    exact ⟨hA, hB, hepA, hepB, le_trans hi1 (Nat.le_succ k), le_trans hi2 (Nat.le_succ k),
      (fun l hl => by injection hl with hl; subst hl; exact hmv _ _ hmx),
      le_trans htrL (Nat.le_succ k), fun r hr => (htrM r hr).mono (Nat.le_succ k),
      le_trans hchL (Nat.le_succ k), hma, Nat.add_le_add_right hlkL 1,
      (fun l hl => (List.mem_cons.mp hl).elim (· ▸ hmv _ _ hmx) (hlkM l)),
      Nat.add_le_add_right hcrL 1,
      fun c hc => (List.mem_cons.mp hc).elim (fun h => by
        subst h
        cases pb <;> simp only [eq_self, Bool.false_eq_true, ite_true, ite_false] <;>
          assumption) (hcrM c)⟩

/-- `cAuthOKE` (`B = BtL + Bt + Bs`). -/
theorem cAuthOKE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    (L Δ : ℕ) (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w Δ) {P : Env (CTX Γ) → Prop}
    {tLStar : Expr OO Γ (.opt .nat)} {tStar : Expr OO Γ .nat}
    {s : Expr OO Γ (cGsTy vpT)} {BtL Bt Bs : ℕ}
    (htL : SOK P (cpaE MB tLStar) (fun _ o => ∀ l, o = some l → Fits w (l + Δ)) BtL)
    (ht : SOK P (cpaE MB tStar) (fun _ _ => True) Bt)
    (hs : SOK P (cpaE MB s) (fun _ _ => True) Bs) :
    SOK P (cpaE MB (cAuthOKE L Δ tLStar tStar s)) (fun _ _ => True) (BtL + Bt + Bs) := by
  dsimp only [cAuthOKE]
  refine sok_triv (cpaE_let_noOp (Q := fun _ _ => True)
    (liftReE_pair htL (liftReE_pair ht hs)) rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)) (by omega)
  rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩
  exact ⟨⟨⟨OuterDFEnginePureSOK.exprFitsW_validGuessE trivial trivial (fun l hl => ⟨hΔ, hP.2.1 l hl⟩),
      exprFitsW_optNatEqE (exprFitsW_cCanonE MB L hL _ _ _ trivial trivial) trivial⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE trivial trivial, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial
      (exprFitsW_receiverOfE (fits_small_of_hw64 hw64 (by norm_num)) trivial),
      exprFitsW_ltOptE trivial trivial⟩⟩⟩

/-- `leakDoomE` (`B = Bg + Bg'`). -/
theorem leakDoomE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    (L : ℕ) (π : Policy) (hL : Fits w L) (htStar : Fits w π.tStar)
    (htL : ∀ l, π.tL = some l → Fits w l) {P : Env (CTX Γ) → Prop}
    {g g' : Expr OO Γ (cGsTy vpT)} {Bg Bg' : ℕ}
    (hg : SOK P (cpaE MB g) (fun _ _ => True) Bg) (hg' : SOK P (cpaE MB g') (fun _ _ => True) Bg') :
    SOK P (cpaE MB (leakDoomE L π g g')) (fun _ _ => True) (Bg + Bg') := by
  dsimp only [leakDoomE]
  refine cpaE_let_noOp (liftReE_pair hg hg') (by rcases π.tL with _ | l <;> rfl) (fun _ _ _ => ?_)
    (fun _ _ _ => trivial)
  refine ⟨⟨hL, trivial, fun _ _ =>
    ⟨exprFitsW_ltOptE (exprFitsW_optNatLit_cpa π.tL _ htL) trivial, ⟨trivial, htStar⟩⟩⟩, ?_⟩
  split_ifs
  · exact trivial
  · exact ⟨⟨hL, trivial, fun _ _ => exprFitsW_leN htStar trivial⟩,
      ⟨exprFitsW_pGet trivial trivial, htStar⟩⟩

/-- `corrDoomE` (`B = Bg + Bp`). -/
theorem corrDoomE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    (π : Policy) (htStar : Fits w π.tStar) (htL : ∀ l, π.tL = some l → Fits w l)
    {P : Env (CTX Γ) → Prop} {g : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bg Bp : ℕ}
    (hg : SOK P (cpaE MB g) (fun _ _ => True) Bg) (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp) :
    SOK P (cpaE MB (corrDoomE π g p)) (fun _ _ => True) (Bg + Bp) := by
  dsimp only [corrDoomE]
  refine cpaE_let_noOp (liftReE_pair hg hp) (by cases π.auth <;> rcases π.tL with _ | l <;> rfl)
    (fun _ _ _ => ?_) (fun _ _ _ => trivial)
  cases π.auth
  · exact ⟨exprFitsW_boolEq trivial trivial,
      ⟨⟨exprFitsW_pGet trivial trivial, htStar⟩, exprFitsW_leN htStar (exprFitsW_maxN trivial trivial)⟩⟩
  · exact ⟨exprFitsW_boolEq trivial trivial,
      exprFitsW_ltOptE (exprFitsW_optNatLit_cpa π.tL _ htL) (exprFitsW_pGet trivial trivial)⟩

/-- `privOutC` (`B = Bes + max (Bb + Bb') Bdraw`). -/
theorem privOutC_sessOK {vpT hsT : Ty (Fig8CkaSig ℓ Pt)}
    (L Δ : ℕ) (π : Policy) (drawBit : ∀ {Γ''}, Comp OO I₁ Γ'' .bool)
    (hL : Fits w L) (hΔ : Fits w Δ) (htStar : Fits w π.tStar)
    (htLΔ : ∀ l, π.tL = some l → Fits w (l + Δ)) {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (CTX Γ) → Prop} {b b' : Expr OO Γ .bool} {es : Expr OO Γ (esTy vpT hsT)}
    {Bb Bb' Bes Bdraw : ℕ}
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb) (hb' : SOK P (cpaE MB b') (fun _ _ => True) Bb')
    (hes : SOK P (cpaE MB es) (fun _ _ => True) Bes)
    (hdraw : SOK P (cpaC MB (drawBit (Γ'' := Γ))) (fun _ _ => True) Bdraw) :
    SOK P (cpaC MB (privOutC L Δ π drawBit b b' es))
      (fun _ _ => True) (Bes + max (Bb + Bb') Bdraw) := by
  have htL : ∀ l, π.tL = some l → Fits w l :=
    fun l hl => lt_of_le_of_lt (Nat.le_add_right l Δ) (htLΔ l hl)
  have hpv : SOK P (cpaE MB (privValidE L Δ π es)) (fun _ _ => True) Bes := by
    dsimp only [privValidE]
    refine cpaE_let_noOp hes (by rcases π.tL with _ | l <;> rfl) (fun _ _ _ => ?_)
      (fun _ _ _ => trivial)
    refine ⟨⟨trivial, OuterDFEnginePureSOK.exprFitsW_validGuessE (exprFitsW_optNatLit_cpa π.tL _ htL)
        htStar fun l hl => ⟨hΔ, htLΔ l (by
          cases h : π.tL with
          | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hl
          | some v =>
              rw [h] at hl; simp [optNatLit, compilePureAuxExpr, Expr.eval] at hl
              exact congrArg some hl)⟩⟩,
      exprFitsW_optNatEqE (exprFitsW_cCanonE MB L hL (.nat π.tStar) (.fst .v0) _ htStar trivial)
        (exprFitsW_optNatLit_cpa π.tL _ htL)⟩
  dsimp only [cpaC, privOutC, compilePureAuxComp]
  exact liftReC_ite hpv
    ((cpaE_boolEq (M := MB) hb hb').conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (le_max_left _ _))
    (hdraw.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (le_max_right _ _))

/-! ## §2. Table-Backed `cInTransitE` (via `OuterDFEnginePureSOK.hdrCtEqE_sessOK`) -/

/-- **`cInTransitE`** (`B = Bs + Bq + Bc + k * (bPtEq + bSer + bU64 + bBv)`). -/
theorem cInTransitE_sessOK (hw64 : 64 ≤ w)
    {vpT : Ty (Fig8CkaSig ℓ Pt)} {vpOK : (MTy vpT).denote → Prop}
    {L qep k rawCap mCap ptCap₁ ptCap₂ wLen Bmax bPtEq bSer bU64 bBv : ℕ}
    (hL : Fits w L)
    (hsFit : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap₁ → (BitCodec.encode q).length ≤ ptCap₂ →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : Env (CTX Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {qParty : Expr OO Γ .bool} {c : Expr OO Γ CKAHdrCt} {Bs Bq Bc : ℕ}
    (hs : SOK P (cpaE MB s) (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap₁ Bmax g) Bs)
    (hq : SOK P (cpaE MB qParty) (fun _ _ => True) Bq)
    (hc : SOK P (cpaE MB c)
      (fun _ (cv : CHdrCt ℓ Pt) => optPtBitsLe ptCap₂ cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc) :
    SOK P (cpaE MB (cInTransitE L s qParty c))
      (fun _ (y : Option (CRec ℓ Pt)) => ∀ r1, y = some r1 → RecInv qep k rawCap mCap ptCap₁ r1)
      (Bs + Bq + Bc + k * (bPtEq + bSer + bU64 + bBv)) := by
  have heqPt : SOK (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).1).length ≤ ptCap₁ ∧
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) bPtEq :=
    sok_triv (Fig8CkaLiftE.liftReE_op_grp .ptEq (liftReE_var _ .zero) (Bq := bPtEq)
      (fun ρ x hP hx _ => by rcases ρ with _ | ⟨⟨p, q⟩, _⟩; subst hx; exact hPtEq p q hP.1 hP.2)
      (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)) (by omega)
  dsimp only [cpaE, cInTransitE, compilePureAuxExpr]
  refine sok_b (liftReE_letE (Bb := k * (bPtEq + bSer + bU64 + bBv))
    (liftReE_pair hs (liftReE_pair hq hc)) ?_) (by omega)
  refine (liftReE_findB L k hL (Bl := 0) (Bp := bPtEq + bSer + bU64 + bBv)
    (ElemOK := fun _ (r : CRec ℓ Pt) => RecInv qep k rawCap mCap ptCap₁ r) ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by simp)
  · exact liftReE_cpa_noOp MB
      (cGsTrans (Γ' := .prod (cGsTy vpT) (.prod .bool CKAHdrCt) :: Γ) (.fst .v0))
      rfl (fun _ _ _ => trivial) (fun ρ hP _ => by
        rcases ρ with _ | ⟨⟨⟨_, _, _, _, _, _, trList, _, _, _, _, _⟩, _, _⟩, _⟩
        exact ⟨le_trans (List.length_take_le' L trList) hP.2.1.2.2.2.2.2.2.2.1,
          fun r hr => hP.2.1.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_take hr)⟩)
  · refine (liftReE_and
      (cpaE_boolEq (M := MB) (liftReE_fst (liftReE_fst (liftReE_var _ .zero)))
        (liftReE_fst (liftReE_snd (liftReE_var _ (.succ .zero)))))
      (OuterDFEnginePureSOK.hdrCtEqE_sessOK MB
        (Γ := cRecTy :: .prod (cGsTy vpT) (.prod .bool CKAHdrCt) :: Γ)
        (c₁ := cRecCt (.var .zero)) (c₂ := .snd (.snd (.var (.succ .zero))))
        (Q₁ := fun _ (c : CHdrCt ℓ Pt) => optPtBitsLe ptCap₁ c.1.2 ∧ c.2.2.1.1.length ≤ rawCap)
        (Q₂ := fun _ (c : CHdrCt ℓ Pt) => optPtBitsLe ptCap₂ c.1.2 ∧ c.2.2.1.1.length ≤ wLen)
        (EqTPre := fun p q _ =>
          (BitCodec.encode p).length ≤ ptCap₁ ∧ (BitCodec.encode q).length ≤ ptCap₂)
        (EqEPre := fun a b _ => a.2.1.1.length ≤ rawCap ∧ b.2.1.1.length ≤ wLen)
        (liftReE_of_hasNoOps _ rfl (fun _ _ _ => by dsimp only [cRecCt, compilePureAuxExpr]; exact trivial)
          (fun ρ hP _ => by rcases ρ with _ | ⟨r0, _⟩; exact ⟨hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩))
        (liftReE_of_hasNoOps _ rfl (fun _ _ _ => by dsimp only [compilePureAuxExpr]; exact trivial)
          (fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hP.1.2.2.2))
        (fun _ _ _ _ _ _ ha hb hax hby =>
          ⟨by rw [hax] at ha; exact ha.1, by rw [hby] at hb; exact hb.1⟩)
        (fun _ _ _ _ ha hb => ⟨ha.2, hb.2⟩)
        heqPt
        (eqEExpr_sessOK_asym hw64 (sLen₁ := rawCap) (sLen₂ := wLen) hsFit hSer hU64 hBv))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end OpFreeBookkeeping

end CkaEngine

end Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
