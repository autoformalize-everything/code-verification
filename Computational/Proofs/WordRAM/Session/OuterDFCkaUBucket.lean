/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import ckaDFCompilePureAuxRed_* and adaptQDFVal / adaptRDFVal appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE / liftReC appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen, hooksCKABucketParPaperC, ckaStartRecvBucketParPaperAnsE, validGuessBucketParPaperE appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK

/-!
# Stage-2 `(tL, par)` Bucket `B_cka_u` & Shared CKA `startRecv` `SessOK` Core

**Not trusted.** Isolated `#57`-specific `SessOK` layer for `redCKAAuthDFPaperBucketProgGen`
plus the shared `ckaStartRecvAns_core_sessOK` engine used by BOTH
`hooksCKABucketParPaperC_startRecv_sessOK` (here) and `ckaShiftedStartRecvC_sessOK`
(`OuterDFCkaHooksSOK`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaIface)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Engine (cAuthOKE cGsTy esG optNatLit)
open CryptoGames.SM.Construction (bucketParPaperAuthCfgEC ckaBucketEsTy ckaEsTy ckaHsTy
  ckaVpTy hooksCKABucketParPaperC initCKAEStateC redCKAAuthDFPaperBucketProgGen
  validGuessBucketParPaperE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaStT ckaTargetIface fsRecvStT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
  (ckaDFCompilePureAuxRed_finish_sessOK sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (exprFitsW_cAuthOKE
  exprOps_false_cAuthOKE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ret_eq liftReE_and liftReE_bool liftReE_callPureMacroAux liftReE_caseOpt liftReE_eqN
  liftReE_fst liftReE_ite liftReE_letE liftReE_modK liftReE_nat liftReE_none liftReE_not
  liftReE_of_qFree liftReE_pair liftReE_snd liftReE_some liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-- Canonical `ckaIface` matching `ckaPureAuxBundle` (`B_cka` / `B_cka_u`). -/
@[expose, reducible] def ckaSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-! ## §0. Leak-guess bounds & `noOp` expression fast-path -/

section Bounds

/-- Every `some l ∈ admissibleLastLeakGuesses Δ tMax` satisfies `l + Δ ≤ tMax`. -/
theorem admissibleLastLeakGuesses_some_add_le {Δ tMax l : ℕ}
    (h : some l ∈ admissibleLastLeakGuesses Δ tMax) : l + Δ ≤ tMax := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, false_or] at h
  obtain ⟨k, hk, hEq⟩ := h
  injection hEq with hkl; subst hkl; omega

/-- Convenience `Fits w k` from `k ≤ 16` and `64 ≤ w`. -/
theorem fits_small {w k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ 16) : Fits w k := by
  change k < 2 ^ w
  exact lt_of_le_of_lt hk
    (lt_of_lt_of_le (by norm_num : 16 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64))

/-- Structural predicate: source `Expr` contains NO `.op` nodes (`O'`-polymorphic). -/
@[expose] def isNoOpE {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op _ _ => False
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => isNoOpE a ∧ isNoOpE b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => isNoOpE a
  | _, _, .ite c a b => isNoOpE c ∧ isNoOpE a ∧ isNoOpE b
  | _, _, .caseOpt e n s => isNoOpE e ∧ isNoOpE n ∧ isNoOpE s
  | _, _, .caseSum e l r => isNoOpE e ∧ isNoOpE l ∧ isNoOpE r
  | _, _, .letE e b => isNoOpE e ∧ isNoOpE b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => isNoOpE l ∧ isNoOpE p
  | _, _, .foldrB _ l z f => isNoOpE l ∧ isNoOpE z ∧ isNoOpE f
  | _, _, .tset m i a => isNoOpE m ∧ isNoOpE i ∧ isNoOpE a

private theorem isNoOpE_imp_exprOps {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      isNoOpE e → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => False.elim h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => isNoOpE_imp_exprOps a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h =>
      ⟨isNoOpE_imp_exprOps a h.1, isNoOpE_imp_exprOps b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨isNoOpE_imp_exprOps a h.1, isNoOpE_imp_exprOps b h.2.1, isNoOpE_imp_exprOps c h.2.2⟩

/-- **Generic zero-work `SessOK` certificate for any `.op`-free compiled expression.** -/
theorem liftReE_compilePureAuxExpr_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (hno : isNoOpE e)
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      (fun ρ y => y = (compilePureAuxExpr M e).eval ρ) 0 :=
  pureAux_of_noOps M e (isNoOpE_imp_exprOps e hno) hfits (fun _ _ _ => rfl)

end Bounds

/-! ## §1. `validGuessBucketParPaperE`, `cAuthOKE`, & `bucketParPaperAuthCfgEC` -/

section BucketAndFinish

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "SOKaw" => SessOK w (aEnc ℓ Pt) A Wd

/-- **`validGuessBucketParPaperE` (`0` extra work!)** over any lifted `tE` (shared by CKA & PRNG). -/
theorem validGuessBucketParPaperE_sessOK {S₁ : Sig} {O₁ : Ops S₁}
    {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty sSig}
    (M : PureAuxBundle S₁ sSig O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (h2 : Fits w 2) (Δbucket : ℕ) (tL : Option ℕ)
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w Δbucket ∧ Fits w (l + Δbucket))
    (par : Bool) {Γ : List (Ty S₁)} {tE : Expr O₁ Γ .nat}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qt : Env (mapCtx M.fSort auxT Γ) → ℕ → Prop} {Bt : ℕ}
    (htE : SOKaw P (lRE0 (compilePureAuxExpr M tE)) Qt Bt) :
    SOKaw P (lRE0 (compilePureAuxExpr M (validGuessBucketParPaperE Δbucket tL par tE)))
      (fun _ _ => True) (Bt + Bt) := by
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  have hOpt : SOKaw P (lRE0 (compilePureAuxExpr M (optNatLit tL))) (fun _ o => o = tL) 0 := by
    cases tL with
    | none => exact liftReE_none P
    | some l =>
      exact (liftReE_some (liftReE_nat P l (htL l rfl).1)).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl
  have hBody : SOKaw
      (fun ρ' : Env ((.prod (.opt .nat) .nat) :: mapCtx M.fSort auxT Γ) =>
        P (envTl ρ') ∧ (envHd ρ').1 = tL)
      (lRE0 (compilePureAuxExpr M (Expr.caseOpt (O := O₁) (.fst .v0) (.bool true)
        (CryptoGames.SM.leN (.add .v0 (.nat Δbucket)) (.snd .v1)))))
      (fun _ _ => True) 0 := by
    refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial)
      (fun ρ _ _ => by rcases ρ with _ | ⟨⟨o, _⟩, _⟩; cases o <;> rfl)
    rintro (_ | ⟨⟨o, n⟩, ρ⟩) hp _
    rw [show o = tL from hp.2]; refine ⟨trivial, ?_⟩
    cases tL with | none => trivial | some l => exact ⟨trivial, ⟨trivial, (htL l rfl).2⟩⟩
  have hL := (liftReE_letE (Qb := fun _ _ => True)
    ((liftReE_pair hOpt htE).conseq (fun _ h => h) (fun _ _ _ h => h.1) (Nat.zero_add Bt).le) hBody) <~T
    (Nat.add_zero Bt).le
  have hSender := (liftReE_not (liftReE_eqN (liftReE_modK 2 h2 htE) (liftReE_nat P 1 h1))) <~T
    (Nat.add_zero Bt).le
  exact (liftReE_and hL ((liftReE_ite (liftReE_bool P par) hSender ((liftReE_not hSender) <~T le_rfl)) <~T
    (Nat.zero_add Bt).le)) <~T le_rfl

/-- **`cAuthOKE L Δ (optNatLit tL) tE sE` (`0` work, completely pure!).** -/
theorem cAuthOKE_sessOK {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    {auxT : Ty sSig} (M : PureAuxBundle (ckaSrcSig ℓ Pt) sSig O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (L Δ : ℕ) (hL : Fits w L) (hΔ : Fits w Δ)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δ))
    {vpT : Ty (ckaSrcSig ℓ Pt)} {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (tE : Expr O₁ Γ .nat) (sE : Expr O₁ Γ (cGsTy vpT))
    (hnoT : isNoOpE tE) (hnoS : isNoOpE sE) (P : Env (mapCtx M.fSort auxT Γ) → Prop)
    (htF : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr M tE) ρ)
    (hsF : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr M sE) ρ) :
    SOKaw P (lRE0 (compilePureAuxExpr M (cAuthOKE L Δ (optNatLit tL) tE sE))) (fun _ _ => True) 0 := by
  have hno : ExprOps (fun _ => False) (cAuthOKE (O' := O₁) L Δ (optNatLit tL) tE sE) :=
    exprOps_false_cAuthOKE L Δ (by cases tL <;> simp [optNatLit, ExprOps])
      (isNoOpE_imp_exprOps tE hnoT) (isNoOpE_imp_exprOps sE hnoS)
  refine pureAux_of_noOps M _ hno (fun ρ hp hρ => exprFitsW_cAuthOKE M L Δ
    (fits_small hw64 (by norm_num)) hL (optNatLit tL) tE sE ρ
    (by cases tL with | none => trivial | some l => exact (htL l rfl).1)
    (htF ρ hp hρ) (hsF ρ hp hρ) fun l hl => by
      cases h : tL with
      | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hl
      | some x =>
        simp only [optNatLit, compilePureAuxExpr, Expr.eval, h, Option.some.injEq] at hl
        subst hl; exact ⟨hΔ, (htL x h).2⟩) (fun _ _ _ => trivial)

/-- `bucketParPaperAuthCfgEC.injectFullE` (`0` extra work over `tE`). -/
theorem bucketParPaperAuthCfgEC_injectFullE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)} {auxT : Ty sSig}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) sSig (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (Δbucket : ℕ) (hΔ : Fits w Δbucket)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket))
    (par : Bool) {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat} {Bt : ℕ}
    (ht : SOKaw P (lRE0 (compilePureAuxExpr M tE)) (fun _ _ => True) Bt) :
    let cfg : CryptoGames.SM.Engine.ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) :=
      bucketParPaperAuthCfgEC Δbucket tL par
    SOKaw P (lRE0 (compilePureAuxExpr M (cfg.injectFullE tE))) (fun _ _ => True) (Bt + Bt) :=
  validGuessBucketParPaperE_sessOK M (fits_small hw64 (by norm_num)) Δbucket tL
    (fun l hl => let h := htL l hl; ⟨h.1, hΔ, h.2⟩) par ht

local notation "srOp[" idOf "," B0 "]" o:arg Q:arg B:arg =>
  SOKaw (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B))
    (lRE0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)) Q B

/-- Compact 4-op certificate bundle required by `ckaStartRecv*AnsE`. -/
structure StartRecvOpCerts (idOf : Party → IdentityKey) (B0 : ℕ)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (BeqT BckaRecv BprngUp BfsInitR : ℕ) : Prop where
  eqT : srOp[idOf, B0] .eqT (fun _ _ => True) BeqT
  ckaReceive : srOp[idOf, B0] .ckaReceive (fun _ _ => True) BckaRecv
  prngUp : srOp[idOf, B0] .prngUp (fun _ _ => True) BprngUp
  fsInitReceiver : srOp[idOf, B0] .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR

/-- Postcondition for CKA `startRecv` answer expressions (`RsInitPost` on every created `rs`). -/
@[expose] def startRecvAnsPost (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (some (_, (_, rs))) => RsInitPost rs
  | _ => True

end BucketAndFinish

/-! ## §2. Shared `ckaStartRecvAns_core_sessOK`, `startRecv`, `init`, & `finish` -/

section CkaBucketWrappers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}

local notation "sEnc" => aEnc ℓ Pt
local notation "ckaTgt" => ckaTargetIface ℓ Pt
local notation "lREc" => liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
local notation "lRCc" => liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "cOps[" idOf "," B0 "]" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "cM[" idOf "," B0 "]" =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "cCtx[" Γ "]" =>
  mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "bE[" idOf "," B0 "]" P:arg e:arg Q:arg B:arg =>
  SOK P (lREc (compilePureAuxExpr cM[idOf, B0] e)) Q B

private theorem bPure {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    (e : Expr cOps[idOf, B0] Γ t)
    (hno : ExprOps (fun _ => False) e := by simp only [ExprOps, Expr.v0, Expr.v1, Expr.v2, and_self]; try trivial)
    (hf : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] e) ρ := by
      intro _ _ _; simp only [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, and_self]; try trivial) :
    bE[idOf, B0] P e (fun _ _ => True) 0 :=
  pureAux_of_noOps (I := ckaTgt) cM[idOf, B0] e hno hf (fun _ _ _ => trivial)

private theorem bOp {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Q : (mapTy (fSortCKA ℓ Pt) (cOps[idOf, B0].cod o)).denote → Prop} {Bop : ℕ}
    (hop : SOK (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)) (fun _ y => Q y) Bop)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    {a : Expr cOps[idOf, B0] Γ (cOps[idOf, B0].dom o)} {Ba : ℕ}
    (ha : bE[idOf, B0] P a (fun _ _ => True) Ba)
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) :
    bE[idOf, B0] P (.op o a) (fun _ y => Q y) (Ba + Bop) :=
  liftReE_letE ha ((liftReE_callPureMacroAux (I := ckaTgt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ hop).conseq
    (fun ρ h => by simpa [envHd, envTl] using haux (envTl ρ) h.1) (fun _ _ _ hy => hy) le_rfl)

private theorem bCaseOpt0 {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {a t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {e : Expr cOps[idOf, B0] Γ (.opt a)} {en : Expr cOps[idOf, B0] Γ t}
    {es : Expr cOps[idOf, B0] (a :: Γ) t} {Q : Env cCtx[Γ] → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {Be Bbody : ℕ} (he : bE[idOf, B0] P e (fun _ _ => True) Be) (hn : bE[idOf, B0] P en Q Bbody)
    (hs : bE[idOf, B0] (fun ρ' => P (envTl ρ')) es (fun ρ' y => Q (envTl ρ') y) Bbody) :
    bE[idOf, B0] P (.caseOpt e en es) Q (Be + Bbody) :=
  liftReE_caseOpt (I := ckaTgt) he (fun _ _ _ _ => trivial)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

/-- Shared `prngUp` + `fsInitReceiver` emit tail for `noneArm` and `someArm` of `ckaStartRecv*`. -/
private theorem liftReE_prngUp_fsInitR_emit {B0 : ℕ} {idOf : Party → IdentityKey}
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTgt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost
      BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (γE : Expr cOps[idOf, B0] Γ (.opt (.base .γ)))
    (σE : Expr cOps[idOf, B0] Γ (.base .sig)) (iE : Expr cOps[idOf, B0] Γ (.base .i)) {Bγ Bi : ℕ}
    (hγ : bE[idOf, B0] P γE (fun _ _ => True) Bγ)
    (hσ : bE[idOf, B0] P σE (fun _ _ => True) 0) (hi : bE[idOf, B0] P iE (fun _ _ => True) Bi) :
    let eP : Expr cOps[idOf, B0] Γ (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := cOps[idOf, B0]) CKAOp.prngUp (.pair σE iE)
    bE[idOf, B0] P (.some (.some (.pair γE (.pair (.fst eP)
        (Expr.op (O := cOps[idOf, B0]) CKAOp.fsInitReceiver (.snd eP))))))
      (fun _ y => startRecvAnsPost RsInitPost y) (Bγ + 2 * (Bi + BprngUp) + BfsInitR) := by
  intro eP
  have hP := (bOp .prngUp hOps.prngUp (a := .pair σE iE)
    ((liftReE_pair hσ hi) <~T (Nat.zero_add _).le) haux) <~T le_rfl
  have hRs := bOp .fsInitReceiver hOps.fsInitReceiver (a := .snd eP)
    ((liftReE_snd hP) <~T le_rfl) haux
  exact (liftReE_some (liftReE_some (liftReE_pair hγ (liftReE_pair (liftReE_fst hP) hRs)))).conseq
    (fun _ h => h) (fun _ _ _ hy => by rcases hy with ⟨_, ⟨⟨_, _, _⟩, h1, rfl⟩, rfl⟩; exact h1.2.2) (by omega)

/-- **Unified `startRecv` answer-expression `SessOK` core** parametric over any `0`-work boolean
guard `guardE` (unifies `ckaStartRecvBucketParPaperAnsE` AND `ckaStartRecvAnsE`!). -/
theorem ckaStartRecvAns_core_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTgt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost
      BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (tE : Expr cOps[idOf, B0] Γ .nat)
    (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ))) (σE : Expr cOps[idOf, B0] Γ (.base .sig))
    (tnE : Expr cOps[idOf, B0] Γ (.base .t))
    (guardE : Expr cOps[idOf, B0]
      ((.prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))) :: Γ)
      .bool)
    {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bt Bγ Bσ Btn : ℕ}
    (hh : bE[idOf, B0] P hE (fun _ _ => True) Bh) (ht : bE[idOf, B0] P tE (fun _ _ => True) Bt)
    (hγ : bE[idOf, B0] P γvE (fun _ _ => True) Bγ) (hσ : bE[idOf, B0] P σE (fun _ _ => True) Bσ)
    (htn : bE[idOf, B0] P tnE (fun _ _ => True) Btn)
    (hGuard : bE[idOf, B0] (fun ρ => (P (envTl ρ) ∧ True) ∧ True) guardE (fun _ _ => True) 0) :
    let O' := cOps[idOf, B0]
    let argsT : Ty (ckaSrcSig ℓ Pt) :=
      .prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
    let honestE : Expr O' (argsT :: Γ) (.opt (.base .i)) :=
      .caseOpt (.tget (.fst .v0) (.fst (.snd .v0))) .none
        (.ite (Expr.op (O := O') CKAOp.eqT
            (.pair (.fst .v0) (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
          (.some (.snd .v0)) .none)
    let noneArm : Expr O' (argsT :: Γ)
        (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
      .ite guardE
        (.caseOpt (.fst (.snd (.snd .v0))) .none
          (let kOut : Expr O' (.base .γ :: argsT :: Γ) (.prod (.base .γ) (.base .i)) :=
            Expr.op (O := O') CKAOp.ckaReceive
              (.pair .v0 (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
           let pOut : Expr O' (.base .γ :: argsT :: Γ) (.prod (.base .sig) (.base .k)) :=
            Expr.op (O := O') CKAOp.prngUp
              (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd kOut))
           .some (.some (.pair (.some (.fst kOut))
             (.pair (.fst pOut) (Expr.op (O := O') CKAOp.fsInitReceiver (.snd pOut)))))))
        (.some .none)
    let someArm : Expr O' (.base .i :: argsT :: Γ)
        (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
      let pOut : Expr O' (.base .i :: argsT :: Γ) (.prod (.base .sig) (.base .k)) :=
        Expr.op (O := O') CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) .v0)
      let γv' : Expr O' (.base .i :: argsT :: Γ) (.opt (.base .γ)) :=
        .caseOpt (.fst (.snd (.snd (.var (.succ .zero))))) .none
          (.some (.fst (Expr.op (O := O') CKAOp.ckaReceive
            (.pair .v0 (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))
      .some (.some (.pair γv' (.pair (.fst pOut) (Expr.op (O := O') CKAOp.fsInitReceiver (.snd pOut)))))
    bE[idOf, B0] P (.letE (.pair hE (.pair tE (.pair γvE (.pair σE tnE))))
        (.caseOpt honestE noneArm someArm))
      (fun _ y => startRecvAnsPost RsInitPost y)
      ((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) := by
  intro O' argsT honestE noneArm someArm
  let Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR
  refine liftReE_letE ((liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn)))) <~T le_rfl) ?_
  refine bCaseOpt0 (Γ := argsT :: Γ) (Be := BeqT) (Bbody := Bbody) ?_ ?_ ?_
  · refine (bCaseOpt0 (Γ := argsT :: Γ) (Be := 0) (Bbody := BeqT) (bPure (.tget (.fst .v0) (.fst (.snd .v0))))
      ((liftReE_none _) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
    refine (liftReE_ite (I := ckaTgt) (Bbody := 0)
      ((bOp .eqT hOps.eqT (a := .pair (.fst .v0) (.snd (.snd (.snd (.snd .v1)))))
        (bPure (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1)) <~T (Nat.zero_add _).le)
      (bPure (.some (.snd .v0))) ((liftReE_none _) <~T le_rfl)) <~T (Nat.add_zero _).le
  · refine (liftReE_ite (Bbody := Bbody) (hGuard.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h) le_rfl) ?_
      ((liftReE_some (liftReE_none _)).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]; trivial) (Nat.zero_le _))) <~ (Nat.zero_add _).le
    refine (bCaseOpt0 (Γ := argsT :: Γ) (Be := 0) (Bbody := Bbody) (bPure (.fst (.snd (.snd .v0))))
      ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; trivial) (Nat.zero_le _)) ?_) <~
      (Nat.zero_add _).le
    have hAuxK : ∀ ρ : Env cCtx[(.base .γ) :: argsT :: Γ], P (envTl (envTl ρ)) ∧ True →
        ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          ((.base .γ) :: argsT :: Γ)) = (idOf .A, idOf .B) :=
      fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1
    let kOut : Expr O' (.base .γ :: argsT :: Γ) (.prod (.base .γ) (.base .i)) :=
      Expr.op (O := O') CKAOp.ckaReceive (.pair .v0 (.snd (.snd (.snd (.snd .v1)))))
    have hK : bE[idOf, B0] (fun ρ : Env cCtx[(.base .γ) :: argsT :: Γ] => P (envTl (envTl ρ)) ∧ True)
        kOut (fun _ _ => True) BckaRecv :=
      (bOp .ckaReceive hOps.ckaReceive (a := .pair .v0 (.snd (.snd (.snd (.snd .v1)))))
        (bPure (.pair .v0 (.snd (.snd (.snd (.snd .v1)))))) hAuxK) <~T (Nat.zero_add _).le
    exact (liftReE_prngUp_fsInitR_emit hOps hAuxK (.some (.fst kOut)) (.fst (.snd (.snd (.snd .v1)))) (.snd kOut)
      ((liftReE_some (liftReE_fst hK)) <~T le_rfl)
      (bPure (.fst (.snd (.snd (.snd .v1))))) ((liftReE_snd hK) <~T le_rfl)) <~ (by dsimp only [Bbody]; omega)
  · have hAuxI : ∀ ρ : Env cCtx[(.base .i) :: argsT :: Γ], P (envTl (envTl ρ)) ∧ True →
        ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          ((.base .i) :: argsT :: Γ)) = (idOf .A, idOf .B) :=
      fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1
    let γv' : Expr O' (.base .i :: argsT :: Γ) (.opt (.base .γ)) :=
      .caseOpt (.fst (.snd (.snd .v1))) .none
        (.some (.fst (Expr.op (O := O') CKAOp.ckaReceive (.pair .v0 (.snd (.snd (.snd (.snd .v2))))))))
    have hγ' : bE[idOf, B0] (fun ρ : Env cCtx[(.base .i) :: argsT :: Γ] => P (envTl (envTl ρ)) ∧ True)
        γv' (fun _ _ => True) BckaRecv :=
      (bCaseOpt0 (Γ := (.base .i) :: argsT :: Γ) (Be := 0) (Bbody := BckaRecv) (bPure (.fst (.snd (.snd .v1))))
        ((liftReE_none _) <~T (Nat.zero_le _))
        ((liftReE_some (liftReE_fst (bOp .ckaReceive hOps.ckaReceive
          (a := .pair .v0 (.snd (.snd (.snd (.snd .v2)))))
          (bPure (.pair .v0 (.snd (.snd (.snd (.snd .v2))))))
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1)))) <~T
          (Nat.zero_add _).le)) <~T (Nat.zero_add _).le
    exact (liftReE_prngUp_fsInitR_emit hOps hAuxI γv' (.fst (.snd (.snd (.snd .v1)))) .v0 hγ'
      (bPure (.fst (.snd (.snd (.snd .v1))))) ((liftReE_var _ .zero) <~T le_rfl)) <~
      (by dsimp only [Bbody]; omega)

/-- **`SessOK` for `(hooksCKABucketParPaperC B Δcka Δbucket tL par).startRecv` (`#57` hook)**. -/
theorem hooksCKABucketParPaperC_startRecv_sessOK
    (idOf : Party → IdentityKey) (B0 B Δcka Δbucket : ℕ) (hw64 : 64 ≤ w) (hΔ : Fits w Δbucket)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket)) (par : Bool)
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    {Ac : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam ckaTgt hw0)}
    {Wdc : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam ckaTgt hw0)}
    (hOps : StartRecvOpCerts (I := ckaTgt) (A := Ac) (Wd := Wdc) (hw0 := hw0)
      idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ))) (σE : Expr cOps[idOf, B0] Γ (.base .sig))
    (tnE : Expr cOps[idOf, B0] Γ (.base .t))
    {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bt Bγ Bσ Btn : ℕ} {Qh : Env cCtx[Γ] → (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaHsTy).denote → Prop}
    (hh : SessOK w sEnc Ac Wdc P (lREc (compilePureAuxExpr cM[idOf, B0] hE)) Qh Bh)
    (ht : SessOK w sEnc Ac Wdc P (lREc (compilePureAuxExpr cM[idOf, B0] tE)) (fun _ _ => True) Bt)
    (hγ : SessOK w sEnc Ac Wdc P (lREc (compilePureAuxExpr cM[idOf, B0] γvE)) (fun _ _ => True) Bγ)
    (hσ : SessOK w sEnc Ac Wdc P (lREc (compilePureAuxExpr cM[idOf, B0] σE)) (fun _ _ => True) Bσ)
    (htn : SessOK w sEnc Ac Wdc P (lREc (compilePureAuxExpr cM[idOf, B0] tnE)) (fun _ _ => True) Btn) :
    let M := cM[idOf, B0]
    let hk : CryptoGames.SM.Engine.HooksC cOps[idOf, B0] (ckaSrcIface ℓ Pt)
        (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy :=
      hooksCKABucketParPaperC B Δcka Δbucket tL par
    SessOK w sEnc Ac Wdc P (lRCc (compilePureAuxComp M (hk.startRecv hE ctxE pE tE γvE σE tnE)))
      (fun ρ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
          (.prod (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs)))))
            ckaHsTy)).denote) =>
        startRecvAnsPost RsInitPost y.1 ∧ Qh ρ y.2)
      (((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) + Bh) := by
  intro M hk
  dsimp only [hk, hooksCKABucketParPaperC, compilePureAuxComp]; rw [liftReC_ret_eq]
  exact (liftReE_pair (ckaStartRecvAns_core_sessOK (A := Ac) (Wd := Wdc) idOf B0 hOps hE tE γvE σE tnE
    (validGuessBucketParPaperE Δbucket tL par (.fst (.snd .v0))) haux (hh <~T le_rfl) ht hγ hσ htn
    ((validGuessBucketParPaperE_sessOK (I := ckaTgt) (A := Ac) (Wd := Wdc) M
      (fits_small hw64 (by norm_num)) Δbucket tL (fun l hl => let h := htL l hl; ⟨h.1, hΔ, h.2⟩) par
      (tE := .fst (.snd (.var .zero))) (bPure (A := Ac) (Wd := Wdc) (.fst (.snd .v0)))) <~T
      (Nat.add_zero 0).le)) hh) <~ le_rfl

/-- Zero-overhead wrapper turning `initCKAEStateC ⟨true, tL, 0⟩ false` into
`redCKAAuthDFPaperBucketProgGen.init`. -/
theorem redCKAAuthDFPaperBucketProgGen_init_sessOK {B0 L B Δcka Δbucket qep maxSkip Binit : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    {P : Env cCtx[[.unit]] → Prop} {Qes : (mapTy (fSortCKA ℓ Pt) ckaEsTy).denote → Prop}
    (hinit : SOK P (lRCc (compilePureAuxComp cM[idOf, B0] (initCKAEStateC ⟨true, tL, 0⟩ (.bool false))))
      (fun _ es => Qes es) Binit) :
    let R : CostedReduction cOps[idOf, B0] (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
        .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M R.init)) (fun _ y => Qes y.2.1 ∧ y.2.2 = none) Binit := by
  intro R M
  dsimp only [R, redCKAAuthDFPaperBucketProgGen, compilePureAuxComp]
  refine (liftReC_bind_ok hinit ?_) <~ (Nat.add_zero Binit).le
  rw [liftReC_ret_eq]
  exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq
    (fun _ h => h) (fun ρ _ hp hy => by
      rcases ρ with ⟨es, r⟩; exact ⟨by simpa [envHd] using (hy.2.1 ▸ hp.2), hy.2.2⟩) le_rfl

/-- **Ready-to-plug `finish` field for `KitSessTriple`** on `redCKAAuthDFPaperBucketProgGen`. -/
theorem compileCkaDF_bucket_finish_sessOK {B0 L B Δcka Δbucket qep maxSkip : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + Δcka)))
    (Pst : (mapTy (fSortCKA ℓ Pt) ckaBucketEsTy).denote → Prop) :
    let R : CostedReduction cOps[idOf, B0] (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
        .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := cM[idOf, B0]
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SOK (fun ρ : Env [R'.σ, .bool] => Pst (envHd ρ).1 ∧ (envHd ρ).2 = (idOf .A, idOf .B))
      (lRCc R'.finish) (fun _ _ => True) 0 := by
  intro R M R'
  refine ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam ckaTgt
    idOf M.opMacro M.sampMacro M.queryMacro R (Pst := Pst) (Qout := fun _ => True) (Bc := 0) ?_
  dsimp only [R, redCKAAuthDFPaperBucketProgGen, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTgt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 0) (Bk := 0)
    (by rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_snd (liftReE_var _ _))) <~T le_rfl) ?_
  refine liftReC_caseOpt (I := ckaTgt) (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
    (Be := 0) (Bbody := 0) ((liftReE_snd (liftReE_var _ _)) <~T le_rfl) (fun _ _ _ _ => trivial)
    (by rw [liftReC_ret_eq]; exact (liftReE_bool _ false) <~T le_rfl) ?_
  rw [liftReC_ret_eq]
  have hAuth := cAuthOKE_sessOK (I := ckaTgt) (A := A) (Wd := Wd)
    (Γ := [.nat, ckaBucketEsTy, ckaBucketEsTy, .bool]) M hw64 L (2 + Δcka) hL hΔ tL htL
    .v0 (esG (.fst .v1)) trivial trivial (fun _ => True)
    (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, Expr.v0])
    (fun _ _ _ => by simp only [esG, compilePureAuxExpr, exprFitsW, Expr.v1])
  exact (liftReE_and (liftReE_and (liftReE_not (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_var _ _)))))
    (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var _ _)))))))
    (hAuth.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)) <~T le_rfl

end CkaBucketWrappers

end Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket
