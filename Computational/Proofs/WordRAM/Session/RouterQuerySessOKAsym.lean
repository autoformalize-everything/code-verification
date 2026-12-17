/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKAsym`

**Not trusted.** Opaque-budget wrappers, zero-op/pure-bound checkers, `hybSessShp`,
asymmetric `(capK, capQ)` macro & `slotOtccaImpl` certificates, and pure `HybridCosted`
expression certificates (`findInTransitBody`, `anyInTransitBody`, `removeFromTransitBody`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5.Costed (anyInTransitBody findInTransitBody hsTy recMatchesE
  removeFromTransitBody)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (OtccaOp)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalPairTy decKE encKE eqChalSomeE eqSaltE
  isSlotChalSaltE orE saltOfE saltSlotStTy sampleSlotIdealC slotKeyOfC slotSaltDecC slotSaltEncC)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV128 BV256 Comp Env Expr Iface Ops OTCCATag PlainT Sig Ty
  UniformSamplerTag atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyBaseIface
  derivedMsgKeysT fig8PubAdT fsaeadHeaderIface lctT slotAdT slotOtccaTargetIface wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy prgZeroMacroBundle
  slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compWkTop1 compilePureComp
  compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  clampedProtoSignalCodec eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr
  idKeyLitExpr lHeaderExpr opPure opSym saltOfSlotAdExpr sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsCoinComp liftFsExpr
  liftNoQuerySlotComp renId1 renId2 saltSlotStAtomTy slotOtccaImpl hybSessStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (aExprL aWorkL liftReE_sound)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_ite_any SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv aeadKDecExpr_sessOK aeadKEncExpr_sessOK bits_maxWNat cap_fits_small
  eqSaltExpr_sessOK fig8PubAdShp fit_bytesAppend8 fit_bytesLit fit_fixedEq fit_idKeyLit
  fit_pkLit fit_signalMsgParse fit_u32OfNat fit_u64LeBytes fit_u8Lit hybRecShp maxWNat ofCaps
  ofCaps_le saltOfSlotAdExpr_sessOK sampleMsgKeyComp_sessOK sat_bv128 sat_bv256 sat_pk
  sat_plain sat_u32 sat_u8 slotAdShp wireSaltCtShp SessOK.liftReE_letE SessOK.liftReE_wkTop1
  SessOK.liftRe_renId2)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp
  SessOK.liftReE_and SessOK.liftReE_caseOpt SessOK.liftReE_iteU SessOK.liftReE_not
  SessOK.liftReE_some saltSlotShp sat_saltSlotShp_of_inv sessOK_of_false)

/-! ## 1. Opaque-Budget Wrapper, Zero-Op Checkers, `hybSessShp`, & Pure `HybridCosted` Certs -/

/-- Decidable syntactic check that an expression contains zero `Expr.op` nodes. -/
@[expose] def noOpsB {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpsB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpsB a && noOpsB b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpsB a && noOpsB b && noOpsB c

private theorem exprOps_of_noOpsB {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpsB e = true → ExprOps (fun _ => False) e := by
  intro Γ t e h
  induction e <;> simp_all [noOpsB, ExprOps]

theorem exprWork_zero_of_noOpsB {S : Sig} {O : Ops S}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : noOpsB e = true) (ρ : Env Γ) :
    exprWork opX e ρ ≤ 0 := by
  simpa only [Nat.zero_mul] using
    exprWork_le_cost_on (P := fun _ => False) (cOp := 0) (fun _ h => h.elim) e
      (exprOps_of_noOpsB e he) ρ

@[expose] def optMax2 : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (max a b)
  | _, _ => none

/-- Returns `some m` when `e` has no `.op`, `.add`, `.mulK`, `.cons`, or `.foldrB` nodes and
all static nat/fuel constants in `e` are bounded by `m`. -/
@[expose] def pureBoundE {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Option ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => some 0
  | _, _, .nat n => some n
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b => optMax2 (pureBoundE a) (pureBoundE b)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => pureBoundE a
  | _, _, .divK k a | _, _, .modK k a => optMax2 (some k) (pureBoundE a)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      optMax2 (some K) (optMax2 (pureBoundE a) (pureBoundE b))
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      optMax2 (pureBoundE c) (optMax2 (pureBoundE a) (pureBoundE b))
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .foldrB _ _ _ _
  | _, _, .op _ _ => none

private theorem optMax2_eq_some {o1 o2 : Option ℕ} {m : ℕ} (h : optMax2 o1 o2 = some m) :
    ∃ a b, o1 = some a ∧ o2 = some b ∧ m = max a b := by
  cases o1 with
  | none => cases h
  | some a => cases o2 with | none => cases h | some b => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

theorem noOpsB_of_pureBoundE {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {m : ℕ},
      pureBoundE e = some m → noOpsB e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | add _ _ | mulK _ _ | cons _ _ | foldrB _ _ _ _ | op _ _ => intro _ h; cases h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih
  | divK _ _ ih | modK _ _ ih =>
    intro _ h; obtain ⟨_, _, _, ha, _⟩ := optMax2_eq_some h; exact ih ha
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
    intro _ h; obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h
    simp only [noOpsB, iha ha, ihb hb, Bool.and_self]
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    intro _ h; obtain ⟨_, _, _, h2, _⟩ := optMax2_eq_some h
    obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h2
    simp only [noOpsB, iha ha, ihb hb, Bool.and_self]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    intro _ h; obtain ⟨_, _, hc, h2, _⟩ := optMax2_eq_some h
    obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h2
    simp only [noOpsB, ihc hc, iha ha, ihb hb, Bool.and_self]

theorem exprFitsW_of_pureBoundE {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {m : ℕ},
      pureBoundE e = some m → Fits w m → ∀ ρ : Env Γ, exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _ _ _; trivial
  | nat _ => intro _ h hm _; cases h; exact hm
  | add _ _ | mulK _ _ | cons _ _ | foldrB _ _ _ _ | op _ _ => intro _ h _ _; cases h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih
  | divK _ _ ih | modK _ _ ih =>
    intro _ h hm ρ; obtain ⟨_, _, hk, ha, rfl⟩ := optMax2_eq_some h; cases hk
    have ⟨h1, h2⟩ := Nat.max_lt.mp hm; exact ⟨h1, ih ha h2 ρ⟩
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
    intro _ h hm ρ; obtain ⟨_, _, ha, hb, rfl⟩ := optMax2_eq_some h
    have ⟨h1, h2⟩ := Nat.max_lt.mp hm; exact ⟨iha ha h1 ρ, ihb hb h2 _⟩
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    intro _ h hm ρ; obtain ⟨_, _, hK, h2, rfl⟩ := optMax2_eq_some h; cases hK
    obtain ⟨_, _, ha, hb, rfl⟩ := optMax2_eq_some h2
    have ⟨h1, h23⟩ := Nat.max_lt.mp hm; have ⟨h2, h3⟩ := Nat.max_lt.mp h23
    first | exact ⟨h1, iha ha h2 ρ, ihb hb h3 ρ⟩
          | exact ⟨h1, iha ha h2 ρ, fun x _ => ihb hb h3 (.cons x ρ)⟩
  | ite c _ _ ihc iha ihb | caseOpt c _ _ ihc iha ihb
  | caseSum c _ _ ihc iha ihb | tset c _ _ ihc iha ihb =>
    intro _ h hm ρ; obtain ⟨_, _, hc, h2, rfl⟩ := optMax2_eq_some h
    obtain ⟨_, _, ha, hb, rfl⟩ := optMax2_eq_some h2
    have ⟨h1, h23⟩ := Nat.max_lt.mp hm; have ⟨h2, h3⟩ := Nat.max_lt.mp h23
    first
    | (refine ⟨ihc hc h1 ρ, ?_⟩; split_ifs <;> [exact iha ha h2 ρ; exact ihb hb h3 ρ])
    | (refine ⟨ihc hc h1 ρ, ?_⟩; cases c.eval ρ with
        | none => exact iha ha h2 ρ | some x => exact ihb hb h3 (.cons x ρ))
    | (refine ⟨ihc hc h1 ρ, ?_⟩; cases c.eval ρ with
        | inl x => exact iha ha h2 (.cons x ρ) | inr y => exact ihb hb h3 (.cons y ρ))
    | exact ⟨ihc hc h1 ρ, iha ha h2 ρ, ihb hb h3 ρ⟩

@[expose, reducible] def Fig8OpW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) :=
  (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ

section PureAndSlotAsym

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

local notation "OpW" => Fig8OpW ℓ Pt C Dh encPt encT lam
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "RH" cap:max opW:max => RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam) cap (maxWNat w) opW

/-- Opaque `≤` wrapper shielding large symbolic `aWorkL` bounds in local hypotheses from `omega`. -/
structure ShieldLe (a b : ℕ) : Prop where
  out : a ≤ b

theorem SessOK.shieldB {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    ∃ B' : ℕ, ShieldLe B' B ∧ SessOK w enc A Wd P c Q B' :=
  ⟨B, ⟨le_rfl⟩, h⟩

theorem SessOK.opaqueB_le {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    ∃ B' : ℕ, B' ≤ B ∧ SessOK w enc A Wd P c Q B' :=
  ⟨B, le_rfl, h⟩

omit [BitCodec Pt] [SampleableType Pt] in
theorem liftQFree_of_noOpsB {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr FOps Γ t), noOpsB e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  intro Γ t e h
  induction e <;> simp_all [noOpsB, LiftQFree, liftReX,
    Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
    Computational.Proofs.ReductionDsl.OpQuery.qFree]

theorem SessOK.liftRe_ret_pure {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (e : Expr FOps Γ t)
    {m : ℕ} (hb : pureBoundE e = some m) (hm : Fits w m)
    (hQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q 0 :=
  SessOK.liftRe_ret (B := 0) e (liftQFree_of_noOpsB e (noOpsB_of_pureBoundE e hb))
    (fun ρ _ _ => exprFitsW_of_pureBoundE e hb hm ρ) hQ
    (fun ρ _ _ => exprWork_zero_of_noOpsB e (noOpsB_of_pureBoundE e hb) ρ)

@[expose] def hybHsShp (capK uMax maxNat : ℕ) :
    Shp (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (hsTy (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))) :=
  (((((), uMax), (uMax, uMax * (maxForwardJumps + 1))), ((), ((), ()))),
    (((uMax, hybRecShp capK maxNat), (uMax, uMax)),
      ((uMax * (maxForwardJumps + 1), (capK + 2, capK)), ((capK + 2, capK), ()))))

@[expose] def hybSessShp (capK uMax maxNat : ℕ) : Shp (hybSessStTy ℓ Pt) :=
  (hybHsShp capK uMax maxNat,
    ((), ((capK + 2, capK), (uMax * (maxForwardJumps + 1), ((capK + 2, capK), (capK + 2, capK))))))

section HybShpProof
set_option linter.unusedSectionVars false

theorem sat_hybHsShp_of_inv {capK u uMax maxNat : ℕ} (hu : u ≤ uMax) (hum : uMax ≤ maxNat)
    {s : (hybSessStTy ℓ Pt).denote} (h : HybSessInv capK u maxNat s) :
    Sat (aEnc ℓ Pt) _ (hybHsShp capK uMax maxNat) s.1 := by
  have hmul : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
  rcases s with ⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩,
    ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, sl⟩
  rcases h with ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, _⟩
  refine ⟨⟨⟨⟨trivial, h1.trans hu⟩, ⟨?_, h3.trans hmul⟩⟩, ⟨trivial, trivial, trivial⟩⟩,
    ⟨⟨⟨h6.trans hu, fun r hr => let ⟨r1, r2, r3, r4, r5⟩ := h8 r hr
        ⟨r1.trans (hu.trans hum), r3, r4, r2.trans (hu.trans hum), r5⟩⟩,
      ⟨h7.trans hu, fun c hc => (h9 c hc).trans hu⟩⟩,
      ⟨⟨h4.trans hmul, fun i => ?_⟩, ⟨?_, fun _ => trivial⟩⟩⟩⟩
  · cases corrAt with | none => exact trivial | some c => exact (h2 c rfl).trans hu
  · change Sat (aEnc ℓ Pt) (.opt BV256) (capK + 2, capK) (keysT i)
    cases hki : keysT i with | none => exact trivial | some mk => exact h10 i mk hki
  · cases corrK with | none => exact trivial | some ck => exact h11 ck rfl

theorem sat_hybSessShp_of_inv {capK u uMax maxNat : ℕ} (hu : u ≤ uMax) (hum : uMax ≤ maxNat)
    {s : (hybSessStTy ℓ Pt).denote} (h : HybSessInv capK u maxNat s) :
    Sat (aEnc ℓ Pt) (hybSessStTy ℓ Pt) (hybSessShp capK uMax maxNat) s := by
  have hmul : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
  refine ⟨sat_hybHsShp_of_inv hu hum h, ?_⟩
  rcases s with ⟨hs, _ | w0 | ⟨pos, w', mk⟩⟩
  · exact trivial
  · exact h.2.2.2.2.2.2.2.2.2.2.2
  · have hsl := h.2.2.2.2.2.2.2.2.2.2.2; exact ⟨hsl.1.trans hmul, hsl.2.1, hsl.2.2⟩

end HybShpProof

/-! ### Asymmetric `(capK, capQ)` Macro Certificates (`capK ≤ capQ`) -/

section AsymMacros

variable {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I hw0 e
local notation "SO" => SessOK w (aEnc ℓ Pt) A Wd

omit [BitCodec Pt] [SampleableType Pt] in
private theorem asym_bytesEq32 {capQ u qR j capN : ℕ}
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (a b : ℕ × ℕ) (ha : a.1 ≤ capQ + 80) (hb : b.1 ≤ capQ + 80) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ capN opW) (.inl (.inl (.bytesEq 32 32))) (a, b) :=
  ⟨trivial, hBQ.fits_opIo (by
    change (((32 * max a.1 b.1 + 31) / 32 + 1) +
      ((32 * max a.1 b.1 + 31) / 32 + 1) + 1 + 1) + 1 ≤ _
    omega)⟩

private theorem eqSlotAdExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod slotAdT slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2)
      (LRe (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (fun _ _ => True)
      (aWorkL w (RH capQ opW) (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil)
        (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RH capQ opW) hHQ
    (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl
  have hfe := fit_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
    ⟨⟨trivial, ⟨trivial, trivial, trivial⟩,
      ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hfe.2.2.2.2 _⟩⟩⟩,
     ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
      ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega)
          (by change capQ + 2 ≤ _; omega)⟩,
       ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩,
        ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
          asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega)
            (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem eqWireSaltCtExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod wireSaltCtT wireSaltCtT] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2)
      (LRe (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (fun _ _ => True)
      (aWorkL w (RH capQ opW) (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) .nil)
        (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RH capQ opW) hHQ
    (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl
  have hfe := fit_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩,
    asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
    ⟨⟨⟨trivial, trivial⟩, hfe.2.2.1 _⟩, ⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩⟩⟩⟩

theorem aeadKDecExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aWorkL w (RH capQ opW)
        (.cons (ofCaps capQ 0 0 derivedMsgKeysT,
          (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
        (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))) := by
  have hKlo := hBK.2.1
  have hmkLe := ofCaps_le (ℓ := ℓ) (Pt := Pt) (N₁ := 0) (N₂ := 0) (L₁ := 0) (L₂ := 0)
    hKQ le_rfl le_rfl derivedMsgKeysT
  exact (aeadKDecExpr_sessOK (idOf := idOf) hBQ opW hHQ).conseq
    (fun ρ h => ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ hmkLe h.1, h.2.1, h.2.2⟩)
    (fun _ y _ _ => by cases y with | none => exact trivial | some p => exact sat_plain (by omega) p)
    le_rfl

abbrev AeadKDecSessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (capK capQ Bkd : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
      Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
    (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
    (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) Bkd

@[expose] def aeadKDecAsymBudget (capQ : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW)
    (.cons (ofCaps capQ 0 0 derivedMsgKeysT,
      (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))

private theorem sessOK_by_env_local {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Γ, P ρ₀ → SO (fun ρ => P ρ ∧ ρ = ρ₀) cm Q B) : SO P cm Q B :=
  ⟨fun ρ hP hρ => (h ρ hP).fits ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).post ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).dyn ρ ⟨hP, rfl⟩ hρ⟩

@[expose] def aeadKDecParseScrutExpr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)]
      (.opt ReductionDsl.signalParsedT) :=
  let vArg : Expr (atomicFsOps ℓ Pt C encT)
    [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)]
    (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) := .var .zero
  opPure ℓ Pt C encT .signalMsgParse
    (opPure ℓ Pt C encT .bytesAppend8
      (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd vArg))))
        (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit)))

@[expose] def aeadKDecSomeBodyExpr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT)
      [ReductionDsl.signalParsedT, .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)]
      (.opt PlainT) :=
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [ReductionDsl.signalParsedT, argT]
  let vP : Expr (atomicFsOps ℓ Pt C encT) Γ₁ ReductionDsl.signalParsedT := .var .zero
  let vArg1 : Expr (atomicFsOps ℓ Pt C encT) Γ₁ argT := .var (.succ .zero)
  let mk1 := Expr.fst vArg1; let ad1 := Expr.fst (Expr.snd vArg1)
  let w1 := Expr.fst (Expr.snd (Expr.snd vArg1)); let hdr1 := Expr.fst (Expr.snd ad1)
  let ids : Expr (atomicFsOps ℓ Pt C encT) Γ₁ (.prod ReductionDsl.IdKey ReductionDsl.IdKey) :=
    Expr.ite (.eqN (.modK 2 (Expr.fst hdr1)) (.nat 1))
      (.pair (idKeyLitExpr ℓ Pt C encT (idOf .A)) (idKeyLitExpr ℓ Pt C encT (idOf .B)))
      (.pair (idKeyLitExpr ℓ Pt C encT (idOf .B)) (idKeyLitExpr ℓ Pt C encT (idOf .A)))
  let fullWire := opPure ℓ Pt C encT .bytesAppend8
    (.pair (Expr.fst w1) (opPure ℓ Pt C encT .u64LeBytes (Expr.snd w1)))
  let macOk := opSym ℓ Pt C encT .signalMsgVerifyMac
    (.pair fullWire (.pair (Expr.snd (Expr.snd (Expr.snd vP)))
      (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk1)))))
  let hdrOk := eqWireSignalHdrExpr ℓ Pt C encT
    (.pair (Expr.fst vP) (Expr.snd (Expr.snd vP))) (lHeaderExpr ℓ Pt C encT ad1)
  .ite (.and macOk hdrOk)
    (opSym ℓ Pt C encT .aes256CbcDec
      (.pair (Expr.fst (Expr.fst mk1)) (.pair (Expr.snd (Expr.fst mk1)) (Expr.fst (Expr.snd vP)))))
    .none

@[expose] def aeadKDecParseBudget (w capK capQ : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      capQ (maxWNat w) opW)
    (.cons (ofCaps capK 0 0 derivedMsgKeysT,
      (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT))

@[expose] def aeadKDecSomeWork (idOf : Party → IdentityKey)
    (w capK capQ cCt cPq cAd : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      capQ (maxWNat w) opW)
    (.cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT,
        ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
      (.cons (ofCaps capK 0 0 derivedMsgKeysT,
        (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil))
    (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))

private theorem aeadKDecExpr_parse_sessOK {capQ u qR j : ℕ}
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) (capK : ℕ) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)))
      (fun ρ res => ∀ p, res = some p → p.2.1.length + p.2.2.1.length +
        optBytesLen p.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
      (aeadKDecParseBudget w capK capQ opW) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let εArg : AEnv [argT] :=
    .cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil
  let eParse : Expr FOps [argT] (.opt ReductionDsl.signalParsedT) :=
    liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)
  have hqParse : LiftQFree (W := W) C K Dh encPt encT decT lam eParse := by
    unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hParseRet := liftReE_sound (RH capQ opW) hHQ eParse εArg
    ⟨⟨⟨trivial, ⟨trivial, fit_bytesLit hBQ opW 8 (List.replicate 8 0#8) (by simp) (by decide)⟩⟩,
      fit_bytesAppend8 hBQ opW _ _ le_rfl le_rfl
        (by change ((List.replicate 8 0#8).length + 8 - 1) / 8 ≤ 4; simp)⟩,
     fit_signalMsgParse hBQ opW _
       (by change max (capQ + 2) ((8 + 8 - 1) / 8) + 2 ≤ _; omega)
       (by change capQ + 72 ≤ _; omega)⟩
  unfold liftReE at hParseRet ⊢
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 eParse hqParse] at hParseRet ⊢
  refine SessOK.ret A Wd
    (fun ρ hp hρ => (SessOK.ret_dest hParseRet ρ
      (by rcases ρ with _ | ⟨⟨mk, ad, ct⟩, _ | _⟩; exact ⟨⟨hp.1, hp.2.1, hp.2.2⟩, trivial⟩) hρ).1)
    (fun ρ hp hρ p hpEq => ?_)
    (fun ρ hp hρ => (SessOK.ret_dest hParseRet ρ
      (by rcases ρ with _ | ⟨⟨mk, ad, ct⟩, _ | _⟩; exact ⟨⟨hp.1, hp.2.1, hp.2.2⟩, trivial⟩) hρ).2.1)
  have hev : (liftReX C K Dh encPt encT decT lam eParse).eval ρ =
      (aeadKDecParseScrutExpr ℓ Pt C encT).eval ρ :=
    (Fig8LiftReSOK.liftReX_eval C K Dh encPt encT decT lam eParse ρ).trans
      (SessionCostedFig8.BundlesMultiFsBase.liftFsExpr_eval _ ρ)
  rw [hev] at hpEq
  rcases ρ with _ | ⟨⟨mk, ad, ⟨⟨ser, tag⟩, cSalt⟩⟩, _ | _⟩
  rcases p with ⟨hdr, ct, pq, ad?⟩
  have hparse_eq : (ReductionDsl.atomicPureOps ℓ Pt).eval .signalMsgParse
      (ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8) = some (hdr, ct, pq, ad?) := hpEq
  have hsum := signalMsgParse_eval_sum_le ℓ Pt _ hparse_eq
  have hlen : (ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8).length = ser.length + 8 := by
    rw [List.length_append, List.length_take, List.length_replicate]; rfl
  change ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8; omega

private theorem aeadKDecSomeBody_aOk {capK capQ u qR j cCt cPq cAd : ℕ} (hw0 : 0 < w)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (hcPq : cPq ≤ capQ + 72) (hcAd : cAd ≤ capQ + 72) (opW : OpW) :
    (aExprL w (RH capQ opW)
      (.cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT,
          ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
        (.cons (ofCaps capK 0 0 derivedMsgKeysT,
          (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil))
      (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))).2 := by
  have hQlo := hBQ.2.1; have hbm := bits_maxWNat hw0
  have h1 : Fits w 1 := cap_fits_small hBQ (by omega)
  have h2 : Fits w 2 := cap_fits_small hBQ (by omega)
  have hfe := fit_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, fit_u64LeBytes hBQ opW (capQ + 2, capQ) le_rfl⟩⟩,
        fit_bytesAppend8 hBQ opW _ _ le_rfl le_rfl (by change 1 ≤ 4; omega)⟩,
       ⟨trivial,
        ⟨⟨⟨h2, trivial⟩, h1⟩, ⟨fit_idKeyLit hBQ opW _ _, fit_idKeyLit hBQ opW _ _⟩,
          ⟨fit_idKeyLit hBQ opW _ _, fit_idKeyLit hBQ opW _ _⟩⟩,
        ⟨⟨⟨h2, trivial⟩, h1⟩, ⟨fit_idKeyLit hBQ opW _ _, fit_idKeyLit hBQ opW _ _⟩,
          ⟨fit_idKeyLit hBQ opW _ _, fit_idKeyLit hBQ opW _ _⟩⟩, trivial⟩⟩, trivial⟩,
     ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, fit_u8Lit hBQ opW _⟩,
       ⟨⟨trivial, fit_pkLit hBQ opW _ _, ⟨trivial, trivial⟩⟩,
        ⟨⟨⟨trivial, h1⟩, fit_u32OfNat hBQ opW (maxWNat w) hbm⟩, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨⟨⟨trivial, trivial⟩, hfe.1 _⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.2 _⟩,
       ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
        ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _
          (by change cPq + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
         ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
           asym_bytesEq32 hBQ opW _ _
             (by change cAd + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩

theorem aeadKDecExpr_joint_sessOK {capK capQ u qR j Bsome : ℕ}
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd)
    (hBsome : ∀ cCt cPq cAd : ℕ, cCt ≤ capQ + 72 → cPq ≤ capQ + 72 → cAd ≤ capQ + 72 →
      cCt + cPq + cAd ≤ capQ + 74 → aeadKDecSomeWork idOf w capK capQ cCt cPq cAd opW ≤ Bsome) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aeadKDecParseBudget w capK capQ opW + Bsome) := by
  have hKlo := hBK.2.1; have hQlo := hBQ.2.1
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2
  let Qe : Env [argT] → Option (ReductionDsl.signalParsedT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ res => ∀ p, res = some p → p.2.1.length + p.2.2.1.length +
      optBytesLen p.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8
  have hSome : SO (fun ρ' : Env [ReductionDsl.signalParsedT, argT] =>
        P0 (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (LRe (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) Bsome := by
    apply sessOK_by_env_local; intro ρ₀ hP₀
    rcases ρ₀ with _ | ⟨⟨⟨ver, rk, ctr, pctr⟩, ct, pq, ad?⟩, _ | ⟨⟨mk, adV, ⟨⟨ser, tag⟩, cSalt⟩⟩, _ | _⟩⟩
    have hsum : ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8 := hP₀.2 _ rfl
    have hserSat : (aEnc ℓ Pt (.bytes 32) ser).length ≤ capQ := hP₀.1.2.2.1.1.2
    rw [aEnc_bytes_length] at hserSat
    let cCt := 9 * ct.length + 1; let cPq := 9 * pq.length + 1
    let cAd := 9 * optBytesLen ad? + 1
    let ε₀ : AEnv [ReductionDsl.signalParsedT, argT] :=
      .cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT,
          ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
        (.cons (ofCaps capK 0 0 derivedMsgKeysT,
          (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    have hEnv₀ : EnvSat (aEnc ℓ Pt) ε₀
        (.cons ((ver, rk, ctr, pctr), ct, pq, ad?) (.cons (mk, adV, (ser, tag), cSalt) .nil)) := by
      refine ⟨⟨⟨sat_u8 (by omega) ver, sat_pk (by omega) rk,
          sat_u32 (by omega) ctr, sat_u32 (by omega) pctr⟩,
        ⟨by change (ct.length + 31) / 32 ≤ cCt + 2; omega, by rw [aEnc_bytes_length]⟩,
        ⟨by change (pq.length + 31) / 32 ≤ cPq + 2; omega, by rw [aEnc_bytes_length]⟩, ?_⟩,
        ⟨hP₀.1.1, hP₀.1.2.1, hP₀.1.2.2⟩, trivial⟩
      cases ad? with
      | none => exact trivial
      | some a => exact ⟨by change (a.length + 31) / 32 ≤ 9 * a.length + 1 + 2; omega,
          by rw [aEnc_bytes_length]; exact le_rfl⟩
    have hcSum : cCt + cPq + cAd ≤ capQ + 74 := by dsimp only [cCt, cPq, cAd]; omega
    exact (liftReE_sound (RH capQ opW) hHQ (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf)) ε₀
      (aeadKDecSomeBody_aOk (idOf := idOf) hw0 hBQ (by omega) (by omega) opW)).conseq
      (fun _ hp => hp.2 ▸ hEnv₀)
      (fun _ y _ _ => by cases y with | none => exact trivial | some p => exact sat_plain (by omega) p)
      (hBsome cCt cPq cAd (by omega) (by omega) (by omega) hcSum)
  exact (SessOK.liftReE_caseOpt (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)) .none
    (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))
    (aeadKDecExpr_parse_sessOK (I := I) (A := A) (Wd := Wd) hBQ opW hHQ capK)
    (SessOK.liftRe_ret (B := 0) .none rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => Nat.zero_le _)) hSome).conseq (fun _ h => h) (fun _ _ _ h => h)
    (Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.zero_le _, le_rfl⟩) _)

@[expose] def aeadRDecOfKdBudget (capQ Bkd : ℕ) (opW : OpW) : ℕ :=
  let argT := Ty.prod BV256 (.prod slotAdT (wireSaltCtT (ℓ := ℓ) (Pt := Pt)))
  let vArg : Expr (atomicFsOps ℓ Pt C encT) [argT] argT := .var .zero
  let aSalt := saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg))
  let condE : Expr (atomicFsOps ℓ Pt C encT) [argT] .bool :=
    opPure ℓ Pt C encT .bv256Eq (.pair (Expr.snd (Expr.snd (Expr.snd vArg))) aSalt)
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT]
      (.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))) :=
    opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst vArg) (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit) (.some aSalt)))
  let argShp := ((capQ + 2, capQ),
    (slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w), wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
  aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr condE) +
    (aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr mksE) + Bkd)

theorem aeadRDecExpr_of_kd_sessOK {capK capQ u qR j Bkd : ℕ} (hKQ : capK ≤ capQ)
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd)
    (hKd : AeadKDecSessOK idOf I hw0 A Wd capK capQ Bkd) :
    SO (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadRDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aeadRDecOfKdBudget (w := w) capQ Bkd opW) := by
  have hKlo := hBK.2.1
  let argT := Ty.prod BV256 (.prod slotAdT (wireSaltCtT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let vArg : Expr (atomicFsOps ℓ Pt C encT) [argT] argT := .var .zero
  let aSalt := saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg))
  let condE : Expr (atomicFsOps ℓ Pt C encT) [argT] .bool :=
    opPure ℓ Pt C encT .bv256Eq (.pair (Expr.snd (Expr.snd (Expr.snd vArg))) aSalt)
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst vArg) (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit) (.some aSalt)))
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2
  let argShp := ((capQ + 2, capQ),
    (slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w), wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
  have hP0Q : ∀ ρ : Env [argT], P0 ρ → EnvSat (aEnc ℓ Pt) (.cons argShp .nil) ρ := fun ρ h => by
    rcases ρ with _ | ⟨⟨s, ad, ct⟩, _ | _⟩
    exact ⟨⟨⟨h.1.1.trans (Nat.add_le_add_right hKQ 2), h.1.2.trans hKQ⟩, h.2.1, h.2.2⟩, trivial⟩
  have hCond := (liftReE_sound (RH capQ opW) hHQ (liftFsExpr condE) (.cons argShp .nil)
    ⟨⟨trivial, trivial⟩, (fit_fixedEq hBQ opW).2.2.2.1 _⟩).conseq hP0Q (fun _ _ _ _ => trivial) le_rfl
  have hMks : SO P0 (LRe (liftFsExpr mksE))
      (fun _ mks => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.2.1 ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) mks.2.2.1)
      (aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr mksE)) :=
    (liftReE_sound (RH capQ opW) hHQ (liftFsExpr mksE) (.cons argShp .nil)
      ⟨⟨trivial, ⟨⟨trivial, ⟨cap_fits_small hBQ (by have := hBQ.2.1; change 768 * 1 ≤ _; omega),
        hBQ.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩⟩, trivial⟩⟩, trivial⟩).conseq
      hP0Q (fun _ mks _ _ => ⟨sat_bv256 (by omega) mks.1,
        sat_bv256 (by omega) mks.2.1, sat_bv128 (by omega) mks.2.2.1⟩) le_rfl
  let pairE : Expr FOps [mksT, argT] (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
    .pair (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))))
      (.fst (.snd (.var .zero)))) (.snd (.var (.succ .zero)))
  have hPair : SO (fun ρ : Env [mksT, argT] => P0 (envTl ρ) ∧
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧
      Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ).2.2.1) (LRe pairE)
      (fun _ pr => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) pr.1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) pr.2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) pr.2.2) 0 :=
    SessOK.liftRe_ret_pure pairE rfl (Nat.two_pow_pos w) fun ρ h _ => by
      rcases ρ with _ | ⟨mks, _ | ⟨⟨s, ad, ct⟩, _ | _⟩⟩
      exact ⟨⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, h.1.2.1, h.1.2.2⟩
  have hk := SessOK.liftReE_wkTop1 (Γ := [mksT, argT])
    (P := fun x : (Ty.prod (S := atomicSig ℓ Pt) derivedMsgKeysT (.prod slotAdT wireSaltCtT)).denote =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) x.1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) x.2.1 ∧
      Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) x.2.2)
    (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) hKd
  have hThen := SessOK.liftReE_letE
    (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
    (liftFsExpr mksE) (.letE pairE ((liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)).renameM renId1))
    hMks (SessOK.liftReE_letE
      (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) pairE _ hPair
      (hk.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))
  exact (SessOK.liftReE_iteU (liftFsExpr condE) _ .none hCond hThen
    (SessOK.liftRe_ret (B := 0) .none rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => Nat.zero_le _))).conseq (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [aeadRDecOfKdBudget]; rw [Nat.zero_add]
        exact Nat.add_le_add_left (Nat.max_le.mpr ⟨le_rfl, Nat.zero_le _⟩) _)

end AsymMacros

/-! ### Explicit-Budget `slotKeyOfC`, `slotSaltEncC`, `slotSaltDecC` (Asym), & `slotOtccaImpl` -/

section SlotOtccaExplicit

variable {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I0 hw0 c
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I0 hw0 e
local notation "SwM" => slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "SSInv(" capK ", " u ")" => SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w)
local notation "SatBV(" capK ")" => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK)
local notation "SatMk(" capK ")" => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT)
local notation "SatPl(" capK ")" => Sat (aEnc ℓ Pt) PlainT (capK + 2, capK)
local notation "SatSAd(" capK ")" => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w))
local notation "SatCt(" capK ")" => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK)
local notation "SSt" => saltSlotStAtomTy ℓ Pt
local notation "SwSaltOf" => saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwEqSalt" => eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwEncK" => encKE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwDecK" => decKE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwEqChal" => eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwOr" => orE C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SwIsChalS" => isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
private theorem retP {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (e : Expr FOps Γ t)
    {m : ℕ} (hb : pureBoundE e = some m) (hm : Fits w m)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SOF P (LRc (.ret e)) Q 0 :=
  SessOK.liftRe_ret_pure e hb hm hQ

@[expose] def slotKeyBudget {Γ : List (Ty (saltWireSig Pt ℓ))}
    (capK uMax qR Bs128 Bs256 : ℕ) (opW : OpW)
    (tailCtx : AEnv (mapPureCtx (SwM).baseTy Γ)) : ℕ :=
  let findE : Expr FOps (BV256 :: SSt :: mapPureCtx (SwM).baseTy Γ)
      (.opt (.prod BV256 derivedMsgKeysT)) :=
    liftFsExpr (compilePureExpr SwM
      (Expr.findB (O := saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (2 * qR + 4)
        (.snd (.var (.succ .zero))) (SwEqSalt (.var (.succ .zero)) (.fst (.var .zero)))))
  aWorkL w (RH capK opW)
    (.cons (capK + 2, capK) (.cons (saltSlotShp capK uMax (maxWNat w)) tailCtx)) findE +
    (Bs256 + Bs128 + Bs256)

omit [BitCodec Pt] in
private theorem liftNoQuery_sampMsgKey_eq' {Δ : List (Ty (atomicSig ℓ Pt))} :
    liftNoQuerySlotComp (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      .none .none (compWkTop1 (Γ := Δ) (sampleMsgKeyComp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) =
    liftFsCoinComp (sampleMsgKeyComp (Γ := .unit :: Δ) ℓ Pt C encT
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)) := rfl

private theorem slotKeyOfC_sessOK_le {Γ : List (Ty (saltWireSig Pt ℓ))}
    {capK uMax qR j Bbool Bs128 Bs256 : ℕ} (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : OpW) (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (tailCtx : AEnv (mapPureCtx (SwM).baseTy Γ)) :
    ∃ Bkey : ℕ, Bkey ≤ slotKeyBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW tailCtx ∧
      ∀ u ≤ uMax,
        SOF (fun ρ : Env (BV256 :: SSt :: mapPureCtx (SwM).baseTy Γ) =>
            SatBV(capK) (envHd ρ) ∧ SSInv(capK, u) (envHd (envTl ρ)) ∧
            EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl ρ)))
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp SwM
            (slotKeyOfC (Γ := Γ) C clampedProtoSignalCodec ℓ encT idOf 1 1 (2 * qR + 4)))))
          (fun ρ r => SatMk(capK) r.1 ∧ SSInv(capK, u + 1) r.2 ∧
            r.2.1 = (envHd (envTl ρ)).1) Bkey := by
  have hKlo := hBK.2.1
  have huMaxFit : Fits w (uMax + 1) := by
    have h4 := hBK.fits_nat; change (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w at h4
    have := Nat.le_mul_of_pos_right (uMax + 1) (show 0 < maxForwardJumps + 1 by omega)
    change uMax + 1 < 2 ^ w; omega
  let entryT : Ty (atomicSig ℓ Pt) := .prod BV256 derivedMsgKeysT
  let ΓT := mapPureCtx (SwM).baseTy Γ
  let saltShp : Shp (BV256 (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  let mkShp : Shp (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)) := ofCaps capK 0 0 derivedMsgKeysT
  let findE : Expr FOps (BV256 :: SSt :: ΓT) (.opt entryT) :=
    liftFsExpr (compilePureExpr SwM
      (Expr.findB (O := saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (2 * qR + 4)
        (.snd (.var (.succ .zero))) (SwEqSalt (.var (.succ .zero)) (.fst (.var .zero)))))
  obtain ⟨Bfind, hBfind_le, hFindS⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capK opW) hHK findE
      (.cons saltShp (.cons (saltSlotShp capK uMax (maxWNat w)) tailCtx))
      ⟨hBK.fits_qSim, trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, (fit_fixedEq hBK opW).2.2.2.1 _⟩⟩⟩)
  refine ⟨Bfind + (Bs256 + Bs128 + Bs256), Nat.add_le_add hBfind_le le_rfl, fun u hu => ?_⟩
  let P0 : Env (BV256 :: SSt :: ΓT) → Prop := fun ρ =>
    SatBV(capK) (envHd ρ) ∧ SSInv(capK, u) (envHd (envTl ρ)) ∧ EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl ρ))
  let Qout : Env (BV256 :: SSt :: ΓT) → (Ty.prod derivedMsgKeysT SSt).denote → Prop := fun ρ r =>
    SatMk(capK) r.1 ∧ SSInv(capK, u + 1) r.2 ∧ r.2.1 = (envHd (envTl ρ)).1
  have hFind : SOF P0 (LRe findE) (fun _ o => Sat (aEnc ℓ Pt) (.opt entryT) (saltShp, mkShp) o) Bfind :=
    hFindS.conseq (fun ρ h => by
      rcases ρ with _ | ⟨salt, _ | ⟨st, ρt⟩⟩
      exact ⟨h.1, sat_saltSlotShp_of_inv (h.2.1.mono le_rfl hu le_rfl), h.2.2⟩) (fun _ _ _ ho => ho) le_rfl
  have hSampCall : SOF (fun _ : Env (BV256 :: SSt :: ΓT) => True)
      (LRc (.bind (.ret .unit) (liftNoQuerySlotComp .none .none
        (compWkTop1 (sampleMsgKeyComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))))
      (fun _ mk => SatMk(capK) mk) (Bs256 + Bs128 + Bs256) := by
    rw [liftNoQuery_sampMsgKey_eq']
    exact (SessOK.liftRe_bind (b := derivedMsgKeysT) (Qa := fun _ _ => True)
      (Qb := fun _ mk => SatMk(capK) mk) (retP .unit rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      ((sampleMsgKeyComp_sessOK (by omega) hS.w128 hS.w256 hS.fit128 hS.fit256).conseq
        (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hNoneCons : SOF (fun ρ : Env (derivedMsgKeysT :: BV256 :: SSt :: ΓT) =>
      P0 (envTl ρ) ∧ SatMk(capK) (envHd ρ))
      (LRc (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero))))
        (.cons (.pair (.var (.succ .zero)) (.var .zero)) (.snd (.var (.succ (.succ .zero)))))))))
      (fun ρ r => Qout (envTl ρ) r) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨mk, _ | ⟨salt, _ | ⟨⟨ch, tbl⟩, ρt⟩⟩⟩
        have hlen : tbl.length ≤ u := hp.1.2.1.2.1
        exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial,
          lt_of_le_of_lt (show tbl.length + 1 ≤ uMax + 1 by omega) huMaxFit⟩)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨mk, _ | ⟨salt, _ | ⟨⟨ch, tbl⟩, ρt⟩⟩⟩
        have hlen : tbl.length ≤ u := hp.1.2.1.2.1
        exact ⟨hp.2, ⟨hp.1.2.1.1, show tbl.length + 1 ≤ u + 1 by omega, fun e he => by
          rcases List.mem_cons.mp he with rfl | hm; exact ⟨hp.1.1, hp.2⟩; exact hp.1.2.1.2.2 e hm⟩, rfl⟩)
      (fun _ _ _ => Nat.zero_le _)
  have hNone := (SessOK.liftRe_bind (b := .prod derivedMsgKeysT SSt) (Qb := Qout)
    (hSampCall.conseq (P' := P0) (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl) hNoneCons).conseq
    (B' := Bs256 + Bs128 + Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSome : SOF (fun ρ : Env (entryT :: BV256 :: SSt :: ΓT) =>
      P0 (envTl ρ) ∧ Sat (aEnc ℓ Pt) entryT (saltShp, mkShp) (envHd ρ))
      (LRc (.ret (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ r => Qout (envTl ρ) r) 0 :=
    retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨s, mk⟩, _ | ⟨salt, _ | ⟨st, ρt⟩⟩⟩
      exact ⟨hp.2.2, hp.1.2.1.mono le_rfl (by omega) le_rfl, rfl⟩
  exact (SessOK.liftRe_caseOpt_any findE hFind
    (hNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hSome).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotSaltEncBudget (capK uMax qR Bs128 Bs256 : ℕ) (opW : OpW) : ℕ :=
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let plShp : Shp (PlainT (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  let Bke := aWorkL w (RH capK opW)
    (.cons (ofCaps capK 0 0 derivedMsgKeysT, (adShp, plShp)) .nil)
    (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))
  slotKeyBudget (Γ := [.prod (slotAdTy Pt ℓ) (.base .plain)]) (idOf := idOf) (w := w)
    capK uMax qR Bs128 Bs256 opW (.cons (adShp, plShp) .nil) + (Bke + Bke)

private theorem slotSaltEncC_sessOK_le {capK uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (opW : OpW)
    (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Benc : ℕ, Benc ≤ slotSaltEncBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW ∧
      ∀ u ≤ uMax,
        SOF (fun ρ : Env [SSt, .prod slotAdT PlainT] =>
            SSInv(capK, u) (envHd ρ) ∧ SatSAd(capK) (envHd (envTl ρ)).1 ∧
            SatPl(capK) (envHd (envTl ρ)).2)
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp SwM
            (slotSaltEncC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 false (2 * qR + 4)))))
          (fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧
            SSInv(capK, u + 1) r.2) Benc := by
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let plShp : Shp (PlainT (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  obtain ⟨Bkey, hBkey_le, hKey⟩ := slotKeyOfC_sessOK_le
    (Γ := [.prod (slotAdTy Pt ℓ) (.base .plain)]) (idOf := idOf) hBK opW hHK hS (.cons (adShp, plShp) .nil)
  have hSaltM := saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capK := capK)
  obtain ⟨Bke, hBke_le, hKEncM⟩ := SessOK.opaqueB_le
    (aeadKEncExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) hBK opW hHK)
  refine ⟨Bkey + (Bke + Bke), Nat.add_le_add hBkey_le (Nat.add_le_add hBke_le hBke_le), fun u hu => ?_⟩
  let P0 : Env [SSt, .prod slotAdT PlainT] → Prop := fun ρ =>
    SSInv(capK, u) (envHd ρ) ∧ SatSAd(capK) (envHd (envTl ρ)).1 ∧ SatPl(capK) (envHd (envTl ρ)).2
  let Qout : Env [SSt, .prod slotAdT PlainT] → (Ty.prod (.opt wireSaltCtT) SSt).denote → Prop := fun _ r =>
    Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SSInv(capK, u + 1) r.2
  let ΓE0 : List (Ty (saltWireSig Pt ℓ)) := [saltSlotStTy (Pt := Pt) ℓ, .prod (slotAdTy Pt ℓ) (.base .plain)]
  let ΓE2 : List (Ty (saltWireSig Pt ℓ)) := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: ΓE0
  let rKeyT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT SSt
  let P2 : Env (rKeyT :: BV256 :: [SSt, .prod slotAdT PlainT]) → Prop := fun ρ =>
    SatMk(capK) (envHd ρ).1 ∧ SSInv(capK, u + 1) (envHd ρ).2 ∧
    SatSAd(capK) (envHd (envTl (envTl (envTl ρ)))).1 ∧ SatPl(capK) (envHd (envTl (envTl (envTl ρ)))).2
  have hSalt : SOF (fun ρ => P0 ρ ∧ True)
      (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓE0) (SwSaltOf (.fst (.var (.succ .zero)))))))
      (fun _ s => SatBV(capK) s) 0 :=
    SessOK.liftPureOp SwM (Γ := ΓE0) (Sum.inl OtccaOp.saltOf) (.fst (.var (.succ .zero))) hSaltM
      (retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2.1)
      (fun _ _ _ _ _ hy => hy) le_rfl
  have hCtExpr : SOF P2 (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓE2)
        (SwEncK (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero))))))))) (fun _ ct => SatCt(capK) ct) Bke :=
    SessOK.liftPureOp SwM (Γ := ΓE2) (Sum.inl OtccaOp.enc)
      (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ (.succ .zero))))))) hKEncM
      (retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩)
      (fun _ _ _ _ _ hy => hy) (by omega)
  have hLive : SOF (fun ρ => P2 ρ ∧ false = false)
      (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓE2)
        (.pair (.some (SwEncK (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
            (.snd (.var (.succ (.succ (.succ .zero)))))))
          (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (SwEncK (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
              (.snd (.var (.succ (.succ (.succ .zero)))))))) (.snd (.snd (.var .zero))))))))
      (fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SSInv(capK, u + 1) r.2)
      (Bke + Bke) :=
    (SessOK.liftReE_pair _ _ (SessOK.liftReE_some _ hCtExpr)
      (SessOK.liftReE_pair _ _ (SessOK.liftReE_some _ (SessOK.liftReE_pair _ _
        (retP (P := P2) (Q := fun _ ad => SatSAd(capK) ad) (.fst (.var (.succ (.succ (.succ .zero)))))
          rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2.2.1)
        hCtExpr))
        (retP (P := P2) (Q := fun ρ tbl => tbl = (envHd ρ).2.2) (.snd (.snd (.var .zero)))
          rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl))).conseq (fun _ h => h.1)
      (fun _ r hp hr => by
        rcases r with ⟨r1, ch', tbl'⟩; obtain ⟨ct1, hctEq, hct1⟩ := hr.1
        obtain ⟨⟨p, hpEq, had, hct2⟩, htblEq⟩ := hr.2; dsimp only at hctEq hpEq htblEq ⊢
        rw [hctEq, hpEq, htblEq]; exact ⟨hct1, ⟨⟨had, hct2⟩, hp.1.2.1.2.1, hp.1.2.1.2.2⟩⟩) (by omega)
  have hAfterSalt := SessOK.liftRe_bind (b := .prod (.opt wireSaltCtT) SSt)
    (Qb := fun ρ r => Qout (envTl ρ) r)
    ((hKey u hu).conseq
      (P' := fun ρ : Env (BV256 :: [SSt, .prod slotAdT PlainT]) => (P0 (envTl ρ) ∧ True) ∧ SatBV(capK) (envHd ρ))
      (fun ρ h => by rcases ρ with _ | ⟨s, _ | ⟨st, _ | ⟨am, _ | _⟩⟩⟩; exact ⟨h.2, h.1.1.1, ⟨h.1.1.2.1, h.1.1.2.2⟩, trivial⟩)
      (fun _ _ _ h => h) le_rfl)
    ((SessOK.liftRe_ite_any (.bool false)
      (retP (P := P2) (Q := fun _ b => b = false) (.bool false) rfl (Nat.two_pow_pos w) fun _ _ _ => rfl)
      (sessOK_of_false (P := fun ρ => P2 ρ ∧ true = false) (cm := LRc (liftNoQuerySlotComp .none .none (compilePureComp SwM (Γ := ΓE2)
        (.bind (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1
            (.fst (.var (.succ (.succ (.succ .zero))))))
          (.ret (.pair (.some (.var .zero))
            (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
              (.snd (.snd (.var (.succ .zero))))))))))) fun _ h => Bool.noConfusion h.2) hLive).conseq
      (fun _ h => ⟨h.2.1, h.2.2.1, h.1.1.1.2.1, h.1.1.1.2.2⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.liftRe_ite_any (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
    (retP (P := P0) (Q := fun _ _ => True) (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
      rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
    (retP (P := fun ρ => P0 ρ ∧ True) (Q := Qout) (.pair .none (.var .zero)) rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨st, _⟩; exact ⟨trivial, hp.1.1.mono le_rfl (Nat.le_succ u) le_rfl⟩)
    (SessOK.liftRe_bind (b := .prod (.opt wireSaltCtT) SSt) (Qb := Qout) hSalt hAfterSalt)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotSaltDecOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ) (opW : OpW) : ℕ :=
  let adShpK := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let ctShpK := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capK
  let adShpQ := slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w)
  let ctShpQ := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ
  let BeqS := aWorkL w (RH capK opW) (.cons ((capK + 2, capK), (capK + 2, capK)) .nil)
    (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let BeqA := aWorkL w (RH capQ opW) (.cons (adShpK, adShpQ) .nil)
    (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let BeqC := aWorkL w (RH capQ opW) (.cons (ctShpK, ctShpQ) .nil)
    (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let Bkey := slotKeyBudget (Γ := [.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ)]) (idOf := idOf) (w := w)
    capK uMax qR Bs128 Bs256 opW (.cons (adShpQ, ctShpQ) .nil)
  BeqS + (BeqS + (BeqA + BeqC)) + (Bkey + Bkd)

private theorem slotSaltDecC_of_kd_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 Bkd0 : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW)
    (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK capQ Bkd0) :
    ∃ Bdec : ℕ, Bdec ≤ slotSaltDecOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd0 opW ∧
      ∀ (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [SSt, .prod slotAdT wireSaltCtT] =>
            SSInv(capK, u) (envHd ρ) ∧ SatSAd(capQ) (envHd (envTl ρ)).1 ∧
            SatCt(capQ) (envHd (envTl ρ)).2)
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp SwM
            (slotSaltDecC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 nf false (2 * qR + 4)))))
          (fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧
            SSInv(capK, u + 1) r.2) Bdec := by
  have hKlo := hBK.2.1
  let adShpK := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let ctShpK := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capK
  let adShpQ := slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w)
  let ctShpQ := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ
  obtain ⟨Bkey, hBkey_le, hKey⟩ := slotKeyOfC_sessOK_le
    (Γ := [.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ)]) (idOf := idOf) hBK opW hHK hS (.cons (adShpQ, ctShpQ) .nil)
  have hSaltMK := saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capK := capK)
  have hSaltMQ : SOF (fun ρ : Env [slotAdT] => SatSAd(capQ) (envHd ρ))
      (LRe (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))) (fun _ s => SatBV(capK) s) 0 :=
    (saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capK := capQ)).conseq (fun _ h => h) (fun _ s _ _ => sat_bv256 (by omega) s) le_rfl
  obtain ⟨BeqS, hBeqS_le, hEqSaltM⟩ := SessOK.opaqueB_le (eqSaltExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) hBK opW hHK)
  obtain ⟨BeqA, hBeqA_le, hEqAdM⟩ := SessOK.opaqueB_le (eqSlotAdExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) hKQ hBQ opW hHQ)
  obtain ⟨BeqC, hBeqC_le, hEqCtM⟩ := SessOK.opaqueB_le (eqWireSaltCtExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) hKQ hBQ opW hHQ)
  obtain ⟨Bkd, hBkd_le, hKDecM⟩ := SessOK.opaqueB_le hKd
  refine ⟨BeqS + (BeqS + (BeqA + BeqC)) + (Bkey + Bkd),
    Nat.add_le_add (Nat.add_le_add hBeqS_le (Nat.add_le_add hBeqS_le (Nat.add_le_add hBeqA_le hBeqC_le)))
      (Nat.add_le_add hBkey_le hBkd_le), fun nf u hu => ?_⟩
  let P0 : Env [SSt, .prod slotAdT wireSaltCtT] → Prop := fun ρ =>
    SSInv(capK, u) (envHd ρ) ∧ SatSAd(capQ) (envHd (envTl ρ)).1 ∧ SatCt(capQ) (envHd (envTl ρ)).2
  let Qout : Env [SSt, .prod slotAdT wireSaltCtT] → (Ty.prod (.opt PlainT) SSt).denote → Prop := fun _ r =>
    Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SSInv(capK, u + 1) r.2
  have hNoneRet : ∀ (P' : Env [SSt, .prod slotAdT wireSaltCtT] → Prop),
      (∀ ρ, P' ρ → P0 ρ) → SOF P' (LRc (.ret (.pair .none (.var .zero)))) Qout 0 := fun _ himp =>
    retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨st, _⟩; exact ⟨trivial, (himp _ hp).1.mono le_rfl (Nat.le_succ u) le_rfl⟩
  let ΓD0 : List (Ty (saltWireSig Pt ℓ)) := [saltSlotStTy (Pt := Pt) ℓ, .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ)]
  let ΓDs : List (Ty (saltWireSig Pt ℓ)) := chalPairTy (Pt := Pt) ℓ :: ΓD0
  let ΓD2 : List (Ty (saltWireSig Pt ℓ)) := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: ΓD0
  let chalPairT : Ty (atomicSig ℓ Pt) := .prod slotAdT wireSaltCtT
  let Ps : Env (chalPairT :: [SSt, .prod slotAdT wireSaltCtT]) → Prop := fun ρ' =>
    P0 (envTl ρ') ∧ Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) (some (envHd ρ'))
  have hSaltA : SOF P0 (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓD0) (SwSaltOf (.fst (.var (.succ .zero)))))))
      (fun _ s => SatBV(capK) s) 0 :=
    SessOK.liftPureOp SwM (Γ := ΓD0) (Sum.inl OtccaOp.saltOf) (.fst (.var (.succ .zero))) hSaltMQ
      (retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2.1)
      (fun _ _ _ _ _ hy => hy) le_rfl
  have hGuard1 : SOF P0 (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓD0)
      (.not (SwEqSalt (.snd (.snd (.var (.succ .zero)))) (SwSaltOf (.fst (.var (.succ .zero)))))))))
      (fun _ _ => True) BeqS :=
    (SessOK.liftReE_not _ (SessOK.liftPureOp SwM (Γ := ΓD0) (Sum.inl OtccaOp.eqSalt)
      (.pair (.snd (.snd (.var (.succ .zero)))) (SwSaltOf (.fst (.var (.succ .zero))))) hEqSaltM
      (SessOK.liftReE_pair _ _ (retP (P := P0) (.snd (.snd (.var (.succ .zero)))) rfl (Nat.two_pow_pos w)
        fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, s⟩, _⟩⟩; exact sat_bv256 (by omega) s) hSaltA)
      (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hChalOpt : SOF P0 (LRe (.fst (.var .zero)))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) o) 0 :=
    retP (.fst (.var .zero)) rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _⟩; exact (sat_saltSlotShp_of_inv hp.1).1
  have hFls : SOF (fun ρ => P0 ρ ∧ Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) none)
      (LRe (.bool false)) (fun _ _ => True) 0 := retP _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial
  have hBoolConst : ∀ b : Bool, SOF P0 (LRe (.bool b)) (fun _ _ => True) 0 := fun _ =>
    retP _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial
  have hEqChal : SOF P0 (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓD0)
      (SwEqChal (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))))))
      (fun _ _ => True) (BeqA + BeqC) :=
    (SessOK.liftReE_caseOpt _ _ _ hChalOpt hFls ((SessOK.liftReE_and _ _
      (SessOK.liftPureOp SwM (Γ := ΓDs) (Sum.inl OtccaOp.eqAD)
        (.pair (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) hEqAdM
        (retP (P := Ps) _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.2.1, hp.1.2.1⟩)
        (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)
      (SessOK.liftPureOp SwM (Γ := ΓDs) (Sum.inl OtccaOp.eqC)
        (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))) hEqCtM
        (retP (P := Ps) _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.2.2, hp.1.2.2⟩)
        (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hGuard2 : SOF (fun ρ => P0 ρ ∧ True) (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓD0) (if nf then
      SwOr (SwOr (.bool false) (.not (SwIsChalS (.fst (.var .zero)) (SwSaltOf (.fst (.var (.succ (.succ .zero))))))))
        (SwEqChal (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))
    else SwOr (.bool false)
        (SwEqChal (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ _ => True) (BeqS + (BeqA + BeqC)) := by
    cases nf with
    | false =>
      exact (SessOK.liftReE_iteU _ _ _ (hBoolConst false) (hBoolConst true) hEqChal).conseq
        (fun _ h => h.1) (fun _ _ _ h => h) (by omega)
    | true =>
      have hEqS2 : SOF Ps (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓDs)
          (SwEqSalt (SwSaltOf (.fst (.var (.succ (.succ .zero))))) (SwSaltOf (.fst (.var .zero)))))))
          (fun _ _ => True) BeqS :=
        SessOK.liftPureOp SwM (Γ := ΓDs) (Sum.inl OtccaOp.eqSalt) _ hEqSaltM
          (SessOK.liftReE_pair _ _
            (SessOK.liftPureOp SwM (Γ := ΓDs) (Sum.inl OtccaOp.saltOf)
              (.fst (.var (.succ (.succ .zero)))) hSaltMQ
              (retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.2.1) (fun _ _ _ _ _ hy => hy) le_rfl)
            (SessOK.liftPureOp SwM (Γ := ΓDs) (Sum.inl OtccaOp.saltOf) (.fst (.var .zero)) hSaltMK
              (retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1)
              (fun _ _ _ _ _ hy => hy) le_rfl)) (fun _ _ _ _ _ _ => trivial) (by omega)
      exact (SessOK.liftReE_iteU _ _ _ (SessOK.liftReE_iteU _ _ _ (hBoolConst false) (hBoolConst true)
        ((SessOK.liftReE_not _ (SessOK.liftReE_caseOpt _ _ _ hChalOpt hFls hEqS2)).conseq
          (B' := BeqS) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
        (hBoolConst true) hEqChal).conseq (fun _ h => h.1) (fun _ _ _ h => h) (by omega)
  let rKeyT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT SSt
  let P2 : Env (rKeyT :: BV256 :: [SSt, .prod slotAdT wireSaltCtT]) → Prop := fun ρ =>
    SatMk(capK) (envHd ρ).1 ∧ SSInv(capK, u + 1) (envHd ρ).2 ∧
    SatSAd(capQ) (envHd (envTl (envTl (envTl ρ)))).1 ∧ SatCt(capQ) (envHd (envTl (envTl (envTl ρ)))).2
  have hDecRet : SOF P2 (LRe (liftFsExpr (compilePureExpr SwM (Γ := ΓD2)
      (.pair (SwDecK (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ (.succ .zero)))))) (.snd (.var .zero))))))
      (fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SSInv(capK, u + 1) r.2) Bkd :=
    (SessOK.liftReE_pair _ _
      (SessOK.liftPureOp SwM (Γ := ΓD2) (Sum.inl OtccaOp.dec)
        (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero))))))) hKDecM
        (retP (P := P2) _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩)
        (fun _ _ _ _ _ hy => hy) (Nat.zero_add _).le)
      (retP (P := P2) (.snd (.var .zero)) rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _⟩; exact hp.2.1)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hAfterSalt := SessOK.liftRe_bind (b := .prod (.opt PlainT) SSt) (Qb := fun ρ r => Qout (envTl ρ) r)
    ((hKey u hu).conseq
      (P' := fun ρ : Env (BV256 :: [SSt, .prod slotAdT wireSaltCtT]) => ((P0 (envTl ρ) ∧ True) ∧ True) ∧ SatBV(capK) (envHd ρ))
      (fun ρ h => by rcases ρ with _ | ⟨s, _ | ⟨st, _ | ⟨ae, _ | _⟩⟩⟩; exact ⟨h.2, h.1.1.1.1, ⟨h.1.1.1.2.1, h.1.1.1.2.2⟩, trivial⟩)
      (fun _ _ _ h => h) le_rfl)
    (hDecRet.conseq (fun _ h => ⟨h.2.1, h.2.2.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.liftRe_ite_any _ hGuard1 (hNoneRet _ fun _ h => h.1)
    (SessOK.liftRe_ite_any _ hGuard2 (hNoneRet _ fun _ h => h.1.1)
      (SessOK.liftRe_bind (b := .prod (.opt PlainT) SSt) (Qb := Qout)
        (hSaltA.conseq (P' := fun ρ => (P0 ρ ∧ True) ∧ True) (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
        hAfterSalt))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotOtccaAsymDomSat (capK capQ maxNat : ℕ) :
    (g : OTCCATag) → ((slotOtccaTargetIface ℓ Pt).dom g).denote → Prop
  | .enc, (ad, m) => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK maxNat) ad ∧ SatPl(capK) m
  | .dec, (ad, ct) => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ maxNat) ad ∧ SatCt(capQ) ct

@[expose] def slotOtccaOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ) (opW : OpW) :
    OTCCATag → ℕ
  | .enc => slotSaltEncBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW
  | .dec => slotSaltDecOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

@[expose] def slotOtccaAsymBudget (capK capQ uMax qR Bs128 Bs256 : ℕ) (opW : OpW) :
    OTCCATag → ℕ :=
  slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256
    (aeadKDecAsymBudget (idOf := idOf) (w := w) capQ opW) opW

private theorem slotOtcca_tget_tset_aux {arg2 out1 : Ty (atomicSig ℓ Pt)} {capK u B : ℕ}
    {Parg : (Ty.prod slotAdT arg2).denote → Prop} {Qout : out1.denote → Prop}
    {stepC : Comp FOps (withAtomicSmp I0) [saltSlotStAtomTy ℓ Pt, .prod slotAdT arg2]
      (.prod out1 (saltSlotStAtomTy ℓ Pt))}
    (hStep0 : SOF (fun ρ => SSInv(capK, u) (envHd ρ) ∧ Parg (envHd (envTl ρ))) (LRc stepC)
      (fun _ r => Qout r.1 ∧ SSInv(capK, u + 1) r.2) B) :
    SOF (fun ρ : Env [.prod slotAdT arg2, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        Parg (envHd ρ) ∧ ∀ idx, SSInv(capK, u) (envHd (envTl ρ) idx))
      (LRc (.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
        (.bind (stepC.renameM renId2)
          (.ret (.pair (.fst (.var .zero))
            (.tset (.var (.succ (.succ (.succ .zero))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
      (fun _ r => Qout r.1 ∧ ∀ idx, SSInv(capK, u + 1) (r.2 idx)) B := by
  have hGet : SOF (fun ρ : Env [.prod slotAdT arg2, .tbl SSt] =>
        Parg (envHd ρ) ∧ ∀ idx, SSInv(capK, u) (envHd (envTl ρ) idx))
      (LRc (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))) (fun _ s => SSInv(capK, u) s) 0 :=
    retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨x, _ | ⟨tbl, _⟩⟩; exact hp.2 x.1.1
  have hStep := (SessOK.liftRe_renId2
      (P := fun s (x : (Ty.prod slotAdT arg2).denote) => SSInv(capK, u) s ∧ Parg x)
      (Q := fun _ _ (r : (Ty.prod out1 SSt).denote) => Qout r.1 ∧ SSInv(capK, u + 1) r.2)
      (Γ := [.tbl SSt]) hStep0).conseq
    (P' := fun ρ : Env (SSt :: [.prod slotAdT arg2, .tbl SSt]) =>
      (Parg (envHd (envTl ρ)) ∧ ∀ idx, SSInv(capK, u) (envHd (envTl (envTl ρ)) idx)) ∧
      SSInv(capK, u) (envHd ρ)) (fun _ h => ⟨h.2, h.1.1⟩) (fun _ _ _ h => h) le_rfl
  have hSet : SOF (fun ρ : Env (Ty.prod out1 SSt :: SSt :: [.prod slotAdT arg2, .tbl SSt]) =>
        ((Parg (envHd (envTl (envTl ρ))) ∧ ∀ idx, SSInv(capK, u) (envHd (envTl (envTl (envTl ρ))) idx)) ∧
          SSInv(capK, u) (envHd (envTl ρ))) ∧ Qout (envHd ρ).1 ∧ SSInv(capK, u + 1) (envHd ρ).2)
      (LRc (.ret (.pair (.fst (.var .zero)) (.tset (.var (.succ (.succ (.succ .zero))))
        (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))
      (fun _ r => Qout r.1 ∧ ∀ idx, SSInv(capK, u + 1) (r.2 idx)) 0 :=
    retP _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨r0, s'⟩, _ | ⟨s0, _ | ⟨x, _ | ⟨tbl, _⟩⟩⟩⟩
      refine ⟨hp.2.1, fun idx => ?_⟩
      change SSInv(capK, u + 1) (if idx = x.1.1 then s' else tbl idx)
      split_ifs
      · exact hp.2.2
      · exact (hp.1.1.2 idx).mono le_rfl (by omega) le_rfl
  exact (SessOK.liftRe_bind hGet (SessOK.liftRe_bind hStep hSet)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotOtccaImpl_of_kd_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW)
    (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK capQ Bkd) :
    ∃ Botcca : OTCCATag → ℕ,
      (∀ g, Botcca g ≤ slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW g) ∧
      ∀ (g : OTCCATag) (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)] =>
            slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) g (envHd ρ) ∧
            ∀ idx, SSInv(capK, u) (envHd (envTl ρ) idx))
          (LRc (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) g))
          (fun _ r => SlotOtccaSessOK.slotOtccaCodSat (ℓ := ℓ) (Pt := Pt) capK g r.1 ∧
            ∀ idx, SSInv(capK, u + 1) (r.2 idx)) (Botcca g) := by
  obtain ⟨Benc, hBenc_le, hEnc⟩ := slotSaltEncC_sessOK_le (idOf := idOf) hBK opW hHK hS
  obtain ⟨Bdec, hBdec_le, hDec⟩ := slotSaltDecC_of_kd_sessOK_le (idOf := idOf) hKQ hBK hBQ opW hHK hHQ hS hKd
  refine ⟨fun | .enc => Benc | .dec => Bdec, fun | .enc => hBenc_le | .dec => hBdec_le, fun g nf u hu => ?_⟩
  cases g with
  | enc => exact slotOtcca_tget_tset_aux ((hEnc u hu).conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)
  | dec => exact slotOtcca_tget_tset_aux ((hDec nf u hu).conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)

theorem slotOtccaImpl_asym_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW)
    (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Botcca : OTCCATag → ℕ,
      (∀ g, Botcca g ≤ slotOtccaAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 opW g) ∧
      ∀ (g : OTCCATag) (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)] =>
            slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) g (envHd ρ) ∧
            ∀ idx, SSInv(capK, u) (envHd (envTl ρ) idx))
          (LRc (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) g))
          (fun _ r => SlotOtccaSessOK.slotOtccaCodSat (ℓ := ℓ) (Pt := Pt) capK g r.1 ∧
            ∀ idx, SSInv(capK, u + 1) (r.2 idx)) (Botcca g) :=
  slotOtccaImpl_of_kd_sessOK_le (idOf := idOf) hKQ hBK hBQ opW hHK hHQ hS
    (aeadKDecExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) hKQ hBK hBQ opW hHQ)

/-! ### Pure `HybridCosted` Expression Certificates (`findInTransit`, `anyInTransit`, `removeFromTransit`) -/

abbrev HybHsAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (hsTy (CK := BitVec 256) (MK := BitVec 256)
      (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))

abbrev HybRecAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .nat (.prod fig8PubAdT (.prod PlainT (.prod .nat wireSaltCtT)))

abbrev findInTransitAtomE (qSim : ℕ) :
    Expr FOps [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] (.opt (HybRecAtomTy ℓ Pt)) :=
  liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (findInTransitBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 qSim))

abbrev anyInTransitAtomE (qSim : ℕ) :
    Expr FOps [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] .bool :=
  liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (anyInTransitBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 qSim))

@[expose] def findInTransitAsymBudget (capK capQ uMax qR : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW)
    (.cons (hybHsShp capK uMax (maxWNat w),
      (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (findInTransitAtomE (idOf := idOf) (2 * qR + 4))

@[expose] def anyInTransitAsymBudget (capK capQ uMax qR : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW)
    (.cons (hybHsShp capK uMax (maxWNat w),
      (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))

private theorem recMatches_aOk {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW) :
    let qryShp := (fig8PubAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w),
      (maxWNat w, wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
    (aExprL w (RH capQ opW)
      (.cons (hybRecShp capK (maxWNat w))
        (.cons qryShp (.cons (hybHsShp capK uMax (maxWNat w), qryShp) .nil)))
      (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (recMatchesE (Γ := [.prod (hsTy (CK := BitVec 256) (MK := BitVec 256)
            (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))
            (.prod (.base .ad) (.prod .nat (.base .ct)))])
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)))).2 := by
  have hfe := fit_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hfe.2.2.2.2 _⟩⟩⟩,
       ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
        ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega)
            (by change capQ + 2 ≤ _; omega)⟩,
         ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩,
           ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _
             (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
      ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega)
          (by change capQ + 2 ≤ _; omega)⟩,
       ⟨⟨⟨trivial, trivial⟩, hfe.2.2.1 _⟩, ⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩⟩⟩⟩⟩⟩⟩

theorem findInTransitBody_asym_sessOK {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW)
    (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (findInTransitAtomE (idOf := idOf) (2 * qR + 4)))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o)
      (findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW) :=
  (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capQ opW) hHQ
    (findInTransitAtomE (idOf := idOf) (2 * qR + 4))
    (.cons (hybHsShp capK uMax (maxWNat w),
      (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (by change True ∧ Fits w (2 * qR + 4) ∧ True ∧ _
        exact ⟨trivial, hBQ.fits_qSim, trivial, recMatches_aOk (idOf := idOf) hKQ hBQ opW⟩)).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨hs0, ad, ct⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
    (fun _ _ _ ho => ho) le_rfl

theorem anyInTransitBody_asym_sessOK {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW)
    (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))) (fun _ _ => True)
      (anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW) :=
  (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capQ opW) hHQ
    (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))
    (.cons (hybHsShp capK uMax (maxWNat w),
      (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (by change True ∧ Fits w (2 * qR + 4) ∧ True ∧ _
        exact ⟨trivial, hBQ.fits_qSim, trivial, recMatches_aOk (idOf := idOf) hKQ hBQ opW⟩)).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨hs0, ad, ct⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl

private theorem foldr_filter_length_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.foldr (fun x acc => if p x then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
    have ih := foldr_filter_length_le p xs; dsimp only [List.foldr, List.length]
    split_ifs <;> [exact Nat.succ_le_succ ih; exact le_trans ih (Nat.le_succ _)]

private theorem mem_foldr_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {y : α},
      y ∈ xs.foldr (fun x acc => if p x then x :: acc else acc) [] → y ∈ xs
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, y, h => by
    dsimp only [List.foldr] at h; split_ifs at h
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_foldr_filter p hm)
    · exact List.mem_cons_of_mem x (mem_foldr_filter p h)

theorem removeFromTransitBody_sessOK {capK u uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    SOF (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (LRe (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ hs' => ∀ sl, HybSessInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) ((envHd ρ).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (hs', sl)) 0 := by
  have hqSim1Fit : Fits w ((2 * qR + 4) + 1) := by
    have h4 := hBK.fits_nat; change (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w at h4
    change (2 * qR + 4) + 1 < 2 ^ w; omega
  have hDropFit : ∀ {α : Type} (p : α → Bool) (xs : List α) (k : ℕ),
      Fits w ((((xs.take (2 * qR + 4)).drop (k + 1)).foldr
        (fun y acc => if p y then y :: acc else acc) []).length + 1) := fun p xs k =>
    lt_of_le_of_lt (Nat.succ_le_succ ((foldr_filter_length_le p _).trans
      (by simp only [List.length_drop, List.length_take]; omega))) hqSim1Fit
  refine SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl)
    (fun ρ _ _ => by
      rcases ρ with _ | ⟨⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩,
        ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, i0⟩, _ | _⟩
      refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩,
        ⟨⟨?_, ?_⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
      · refine ⟨hBK.fits_qSim, trivial, trivial, fun k _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split_ifs
        · exact ⟨trivial, trivial, hDropFit (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0))) inTr k⟩
        · exact trivial
      · refine ⟨hBK.fits_qSim, trivial, trivial, fun k _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split_ifs
        · exact ⟨trivial, trivial, hDropFit (fun (y : ℕ) => !(decide (y = i0))) chs k⟩
        · exact trivial)
    (fun ρ _ _ sl hInv => by
      rcases ρ with _ | ⟨⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩,
        ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, i0⟩, _ | _⟩
      rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      exact ⟨h1, h2, h3, h4, h5,
        ((foldr_filter_length_le (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0)))
          (inTr.take (2 * qR + 4))).trans (List.length_take_le' _ _)).trans h6,
        ((foldr_filter_length_le (fun (y : ℕ) => !(decide (y = i0)))
          (chs.take (2 * qR + 4))).trans (List.length_take_le' _ _)).trans h7,
        fun r hr => h8 r (List.mem_of_mem_take (mem_foldr_filter
          (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0))) hr)),
        fun c hc => h9 c (List.mem_of_mem_take (mem_foldr_filter
          (fun (y : ℕ) => !(decide (y = i0))) hc)), h10, h11, h12⟩)
    (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)

end SlotOtccaExplicit

end PureAndSlotAsym

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym
