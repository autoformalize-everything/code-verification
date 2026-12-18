/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms

/-!
# Two-Stage Forgetful Simulation for `AuthHandshakeShCr`

Proves `TwoStageForgetSim` between the kind-split shadow-indexed reduction
`shcrAuth1KeyKindProg` and the reference atomic reduction `shcrOldAtomicProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open Computational.Proofs.ReductionDsl.StepSim (bumpPred bind_congr_support)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (TwoStageForgetSim forgetPreOut)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy embedVal projVal embedVal_projVal projVal_embedVal embedCtx embedEnv mapComp
   compRename compRename_eval liftRen authQenc_eq
   comp_queries_zero_of_zero mapComp_eval liftAuthHandle_eval liftAuth2Stage aiAuthPrim tlAuthPrim)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B bundleV preKeyMsgV)
open _root_.SignalPqxdh.Security.ReductionDsl
  (authStateTy authRespTy sessionIdTy preKeyBundleTy authQueryTy principalEntryTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (Ext v rs RS SCS shcrStTy pauseTy sendQTy recvQTy
   letV bindV caseOptV caseSumV eFind eAny eMap eCaseOpt eLet eLet2
   stRo stRoot stAdv stPrin stSpks stOpks stUsedO stUsedN stKyb stUpd stMk scBase
   buPqspkB pdBu emptyAuthStE kyberCheckE onBase
   isAdvRegC koskSenderOkC hkdfOrRoC rootRoC finishC recvTailC recvB
   initPrin1KeyB corruptB genSpkB genOpkB roB roRootB registerB
   shcrInit1KeyC shcrExtractC shcrResumeC shcrFinC shcrGenSpkB shcrSendC shcrAcceptB
   tryPauseC pauseCheckC shcrPre1KeyC shcrPost1KeyC
   shcrReductionAuthProg shcrReductionAuthProg1Key shcrAuth1KeyDslProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authBaseShadowStTy authRespAtomicTy authSendQAtomicTy authBaseAtomicTy
   forgetAuthBaseShadow emptyRoBothAvlE baseRoCacheE baseRootRoCacheE
   roBaseShadowArmC roRootBaseShadowArmC initPrin1KeyKB corruptKB genOpkKB registerKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (shcrAuth1KeyKindProg shcrKindInitC shcrKindChDoneC shcrKindFinishC
   shcrKindHandlePreC shcrKindHandlePostC liftAuthPrim1 syncShcrShadowRespC dropShadow1 shcrBaseArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
  (recvTailKC recvKB shcrFinishSendKC shcrSendKC shcrAcceptKB shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds AuthCounterInv
   AuthBaseValOnlineBounded AuthBaseAtomOnlineBounded
   valRoCache valRootRoCache atomRoCache atomRootRoCache
   RoBothShadowRel CacheStepAtMostOne
   authShcrShadowStTy forgetShcr shcrOldAtomicProg
   AuthBaseShadowAt shcrShadowBase AuthShcrShadowAt
   AuthShcrInv AuthShcrPauseInv dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
  (syncRoBothC_sim emptyRoBothAvlE_roBothShadowRel roBaseShadowArmC_sim roRootBaseShadowArmC_sim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms
  (findHonestC_fuel_eq shcrExtractC_fuel_eq preCheckC_fuel_eq checkSigsC_fuel_eq
   initPrin1KeyKB_fuel_eq initPrin1KeyB_preserves_online_ro
   corruptKB_fuel_eq corruptB_preserves_online_ro
   genSpkB_preserves_online_ro genOpkKB_fuel_eq genOpkB_preserves_online_ro
   registerKB_preserves_online_ro)

private abbrev PT := Ty pqSig
private abbrev AT := Ty pqAtomicSig
private abbrev E (Γ : List PT) (t : PT) := Expr pqxdhOps Γ t
private abbrev CP (Γ : List PT) (t : PT) := Comp pqxdhOps pqPrimIface Γ t
private abbrev CA (Γ : List AT) (t : AT) := Comp pqAtomicOps pqAuthPrimIface Γ t
private abbrev scTy : PT := .prod (B 32) (B 1568)

/-! ## 1. Counter, shadow, projection, and DSL combinator helpers -/

private theorem AuthShcrShadowAt.mono {S : Setup} {b : QueryBudget}
    {nOn nOn' nRo nRo' nRoot nRoot' : ℕ} (hOn : nOn ≤ nOn') (hRo : nRo ≤ nRo') (hRt : nRoot ≤ nRoot')
    {s' : authShcrShadowStTy.denote} (h : AuthShcrShadowAt S b nOn nRo nRoot s') :
    AuthShcrShadowAt S b nOn' nRo' nRoot' s' :=
  ⟨h.base_ok.mono hOn hRo hRt, Nat.le_trans h.ir_le hOn, Nat.le_trans h.rr_le hOn⟩

private theorem bumpPred_slots {S : Setup} (c : Fin 4 → ℕ) (t : AuthQuery S) :
    (authSimPred S 0 t → ¬ authSimPred S 1 t → ¬ authSimPred S 2 t →
      bumpPred (authSimPred S) c t 0 = c 0 + 1 ∧ bumpPred (authSimPred S) c t 1 = c 1 ∧
        bumpPred (authSimPred S) c t 2 = c 2) ∧
    (¬ authSimPred S 0 t → authSimPred S 1 t → ¬ authSimPred S 2 t →
      bumpPred (authSimPred S) c t 0 = c 0 ∧ bumpPred (authSimPred S) c t 1 = c 1 + 1 ∧
        bumpPred (authSimPred S) c t 2 = c 2) ∧
    (¬ authSimPred S 0 t → ¬ authSimPred S 1 t → authSimPred S 2 t →
      bumpPred (authSimPred S) c t 0 = c 0 ∧ bumpPred (authSimPred S) c t 1 = c 1 ∧
        bumpPred (authSimPred S) c t 2 = c 2 + 1) :=
  ⟨fun h0 h1 h2 => by simp [bumpPred, h0, h1, h2],
   fun h0 h1 h2 => by simp [bumpPred, h0, h1, h2],
   fun h0 h1 h2 => by simp [bumpPred, h0, h1, h2]⟩

private def projEnv : {Γ : List PT} → Env (embedCtx Γ) → Env Γ
  | [], .nil => .nil
  | t :: _, .cons y ρ => .cons (projVal t y) (projEnv ρ)

private theorem embedEnv_projEnv : ∀ {Γ : List PT} (ρ : Env (embedCtx Γ)), embedEnv (projEnv ρ) = ρ
  | [], .nil => rfl
  | t :: _, .cons y ρ => by simp [projEnv, embedEnv, embedEnv_projEnv ρ]

private theorem tlAuthPrim_unsupported_zero : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl

private theorem mapComp_tlAuthPrim_eval_embed {Γ : List PT} {t : PT} (c : CP Γ t) (ρ : Env Γ) :
    (mapComp tlAuthPrim c).eval (embedEnv ρ) = embedVal t <$> c.eval ρ :=
  mapComp_eval tlAuthPrim c (comp_queries_zero_of_zero tlAuthPrim_unsupported_zero c) ρ

private theorem mapComp_tlAuthPrim_eval {Γ : List PT} {t : PT} (c : CP Γ t) (ρ : Env (embedCtx Γ)) :
    (mapComp tlAuthPrim c).eval ρ = embedVal t <$> c.eval (projEnv ρ) := by
  conv_lhs => rw [← embedEnv_projEnv ρ]; exact mapComp_tlAuthPrim_eval_embed c (projEnv ρ)

private theorem atomRoCache_embedVal (st : authStateTy.denote) : atomRoCache (embedVal authStateTy st) = valRoCache st := by
  change List.map (embedVal (.prod (B 192) _)) (valRoCache st) = valRoCache st
  have hid : embedVal (.prod (B 192) (.prod (B 32) (.prod (B 32) (B 32)))) = id := funext fun ⟨_, _, _, _⟩ => rfl
  simp [hid]

private theorem atomRootRoCache_embedVal (st : authStateTy.denote) : atomRootRoCache (embedVal authStateTy st) = valRootRoCache st := by
  change List.map (embedVal (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) (valRootRoCache st) = valRootRoCache st
  have hid : embedVal (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))) = id := funext fun ⟨⟨_, _⟩, _, _⟩ => rfl
  simp [hid]

private theorem shcrShadow_proj_bounds {S : Setup} {b : QueryBudget} {nOn nRo nRt : ℕ} {s' : authShcrShadowStTy.denote}
    (h : AuthShcrShadowAt S b nOn nRo nRt s') :
    let s0 := projVal shcrStTy s'.1
    AuthBaseValOnlineBounded nOn s0.1 ∧ (valRoCache s0.1).length ≤ nRo ∧
    (valRootRoCache s0.1).length ≤ nRt ∧ s0.2.2.2.2.2.1.length ≤ nOn ∧ s0.2.2.2.2.2.2.1.length ≤ nOn := by
  intro s0
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := by rw [hs1]; rfl
  have hIR : s'.1.2.2.2.2.2.1.length = s0.2.2.2.2.2.1.length := by rw [hs1]; exact List.length_map _
  have hRR : s'.1.2.2.2.2.2.2.1.length = s0.2.2.2.2.2.2.1.length := by rw [hs1]; exact List.length_map _
  refine ⟨(AuthBaseAtomOnlineBounded.iff_embedVal s0.1).mp (hs1_1 ▸ h.base_ok.online_le), ?_, ?_,
      by have := h.ir_le; omega, by have := h.rr_le; omega⟩
  · have h1 := h.base_ok.ro_len_le
    change (atomRoCache s'.1.1).length ≤ _ at h1
    rwa [hs1_1, atomRoCache_embedVal] at h1
  · have h1 := h.base_ok.root_len_le
    change (atomRootRoCache s'.1.1).length ≤ _ at h1
    rwa [hs1_1, atomRootRoCache_embedVal] at h1

private theorem mk_shcrShadowAt {S : Setup} {b : QueryBudget} {nOn nRo nRt : ℕ}
    (sL : shcrStTy.denote) (avls : roBothAvlTy.denote)
    (hOn : AuthBaseValOnlineBounded nOn sL.1) (hRo : (valRoCache sL.1).length ≤ nRo)
    (hRt : (valRootRoCache sL.1).length ≤ nRt)
    (hRel : RoBothShadowRel (AuthKindFuels.ofBudget S b).K_cap (embedVal authStateTy sL.1) avls)
    (hIR : sL.2.2.2.2.2.1.length ≤ nOn) (hRR : sL.2.2.2.2.2.2.1.length ≤ nOn) :
    AuthShcrShadowAt S b nOn nRo nRt (embedVal shcrStTy sL, avls) := by
  refine ⟨⟨(AuthBaseAtomOnlineBounded.iff_embedVal sL.1).mpr hOn, ?_, ?_, hRel⟩, ?_, ?_⟩
  · change (atomRoCache (embedVal authStateTy sL.1)).length ≤ nRo; rwa [atomRoCache_embedVal]
  · change (atomRootRoCache (embedVal authStateTy sL.1)).length ≤ nRt; rwa [atomRootRoCache_embedVal]
  · change (embedVal shcrStTy sL).2.2.2.2.2.1.length ≤ nOn
    rw [show (embedVal shcrStTy sL).2.2.2.2.2.1.length = sL.2.2.2.2.2.1.length from List.length_map _]
    exact hIR
  · change (embedVal shcrStTy sL).2.2.2.2.2.2.1.length ≤ nOn
    rw [show (embedVal shcrStTy sL).2.2.2.2.2.2.1.length = sL.2.2.2.2.2.2.1.length from List.length_map _]
    exact hRR

private theorem take_eq_of_length_le {α : Type} {l : List α} {K Q : ℕ} (hK : l.length ≤ K) (hQ : l.length ≤ Q) :
    l.take K = l.take Q := by rw [List.take_of_length_le hK, List.take_of_length_le hQ]

private theorem hs_letV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    (e : E Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by simp [letV, Comp.letC, Comp.eval]

private theorem hs_bindV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps I Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (bindV m k).eval ρ = (m.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) := rfl

private theorem hs_caseOptV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    (o : E Γ (.opt τ₁)) (kn : Comp pqxdhOps I Γ τ₂) (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (caseOptV o kn ks).eval ρ = match o.eval ρ with | none => kn.eval ρ | some x => (ks .zero).eval (.cons x ρ) := by
  simp only [caseOptV, Comp.eval]; cases o.eval ρ <;> rfl

private theorem hs_eFind_eq {Γ : List PT} {τ : PT} (K Q : ℕ) (xs : E Γ (.list τ)) (p : Var (τ :: Γ) τ → E
    (τ :: Γ) .bool) (ρ : Env Γ)
    (hK : (xs.eval ρ).length ≤ K) (hQ : (xs.eval ρ).length ≤ Q) : (eFind K xs p).eval ρ = (eFind Q xs p).eval ρ := by
  simp only [eFind, Expr.findBounded, Expr.eval, take_eq_of_length_le hK hQ]

private theorem hs_eAny_eq {Γ : List PT} {τ : PT} (K Q : ℕ) (xs : E Γ (.list τ)) (p : Var (τ :: Γ) τ → E
    (τ :: Γ) .bool) (ρ : Env Γ)
    (hK : (xs.eval ρ).length ≤ K) (hQ : (xs.eval ρ).length ≤ Q) : (eAny K xs p).eval ρ = (eAny Q xs p).eval ρ := by
  simp only [eAny, Expr.anyBounded, Expr.eval, take_eq_of_length_le hK hQ]

private theorem hs_eMap_eq {Γ : List PT} {τ₁ τ₂ : PT} (K Q : ℕ) (xs : E Γ (.list τ₁)) (f : Var (τ₁ :: Γ) τ₁ → E
    (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hK : (xs.eval ρ).length ≤ K) (hQ : (xs.eval ρ).length ≤ Q) : (eMap K xs f).eval ρ = (eMap Q xs f).eval ρ := by
  simp only [eMap, Expr.mapBounded, Expr.eval, take_eq_of_length_le hK hQ]

private theorem hs_eMap_length_le {Γ : List PT} {τ₁ τ₂ : PT} (K : ℕ) (xs : E Γ (.list τ₁)) (f : Var (τ₁ :: Γ) τ₁ → E
    (τ₁ :: Γ) τ₂)
    (ρ : Env Γ) {n : ℕ} (hL : (xs.eval ρ).length ≤ n) : ((eMap K xs f).eval ρ).length ≤ n := by
  simp only [eMap, Expr.mapBounded, Expr.eval, List.length_map, List.length_take]
  exact Nat.le_trans (Nat.min_le_right _ _) hL

private theorem hs_letV_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {e₁ e₂ : E Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ}
    (he : e₁.eval ρ = e₂.eval ρ) (hk : ∀ x, (k₁ .zero).eval (.cons x ρ) = (k₂ .zero).eval (.cons x ρ)) :
    (letV e₁ k₁).eval ρ = (letV e₂ k₂).eval ρ := by rw [hs_letV_eval, hs_letV_eval, he, hk]

private theorem hs_letV_congr_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {e₁ e₂ : E Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ}
    (he : e₁.eval ρ = e₂.eval ρ) (hk : ∀ x, x = e₁.eval ρ → (k₁ .zero).eval (.cons x ρ) = (k₂ .zero).eval (.cons x ρ)) :
    (letV e₁ k₁).eval ρ = (letV e₂ k₂).eval ρ := by rw [hs_letV_eval, hs_letV_eval, ← he]; exact hk _ rfl

private theorem hs_bindV_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {m₁ m₂ : Comp pqxdhOps I Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ}
    (hm : m₁.eval ρ = m₂.eval ρ) (hk : ∀ x, (k₁ .zero).eval (.cons x ρ) = (k₂ .zero).eval (.cons x ρ)) :
    (bindV m₁ k₁).eval ρ = (bindV m₂ k₂).eval ρ := by rw [hs_bindV_eval, hs_bindV_eval, hm]; exact congrArg (_ >>= ·) (funext hk)

private theorem hs_ite_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ : PT}
    {c₁ c₂ : E Γ .bool} {t₁ t₂ f₁ f₂ : Comp pqxdhOps I Γ τ} {ρ : Env Γ}
    (hc : c₁.eval ρ = c₂.eval ρ) (ht : t₁.eval ρ = t₂.eval ρ) (hf : f₁.eval ρ = f₂.eval ρ) :
    (Comp.ite c₁ t₁ f₁).eval ρ = (Comp.ite c₂ t₂ f₂).eval ρ := by simp only [Comp.eval, hc, ht, hf]

private theorem hs_caseOptV_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {o₁ o₂ : E Γ (.opt τ₁)} {kn₁ kn₂ : Comp pqxdhOps I Γ τ₂} {ks₁ ks₂ : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ}
    (ho : o₁.eval ρ = o₂.eval ρ) (hkn : kn₁.eval ρ = kn₂.eval ρ) (hks : ∀ x, (ks₁ .zero).eval (.cons x ρ) =
        (ks₂ .zero).eval (.cons x ρ)) :
    (caseOptV o₁ kn₁ ks₁).eval ρ = (caseOptV o₂ kn₂ ks₂).eval ρ := by
  rw [hs_caseOptV_eval, hs_caseOptV_eval, ho]; cases o₂.eval ρ with | none => exact hkn | some x => exact hks x

private theorem support_hs_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {e : E Γ τ₁} {k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ} {P : τ₂.denote → Prop}
    (h : ∀ x, x = e.eval ρ → ∀ y ∈ support ((k .zero).eval (.cons x ρ)),
        P y) : ∀ y ∈ support ((letV e k).eval ρ), P y :=
  fun y hy => by rw [hs_letV_eval] at hy; exact h _ rfl y hy

private theorem support_hs_letV_any {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {e : E Γ τ₁} {k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ} {P : τ₂.denote → Prop}
    (h : ∀ x, ∀ y ∈ support ((k .zero).eval (.cons x ρ)), P y) : ∀ y ∈ support ((letV e k).eval ρ), P y :=
  support_hs_letV fun x _ => h x

private theorem support_hs_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {m : Comp pqxdhOps I Γ τ₁} {k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ} {P : τ₂.denote → Prop}
    (h : ∀ x ∈ support (m.eval ρ), ∀ y ∈ support ((k .zero).eval (.cons x ρ)),
        P y) : ∀ y ∈ support ((bindV m k).eval ρ), P y :=
  fun y hy => by simp only [hs_bindV_eval, support_bind, Set.mem_iUnion, exists_prop] at hy; rcases hy with ⟨x, hx, hy⟩; exact h x hx y hy

private theorem support_hs_bindV_any {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {m : Comp pqxdhOps I Γ τ₁} {k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ} {P : τ₂.denote → Prop}
    (h : ∀ x, ∀ y ∈ support ((k .zero).eval (.cons x ρ)), P y) : ∀ y ∈ support ((bindV m k).eval ρ), P y :=
  support_hs_bindV fun x _ => h x

private theorem support_hs_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ : PT}
    {c : E Γ .bool} {t f : Comp pqxdhOps I Γ τ} {ρ : Env Γ} {P : τ.denote → Prop}
    (ht : c.eval ρ = true → ∀ y ∈ support (t.eval ρ), P y) (hf : c.eval ρ = false → ∀ y ∈ support (f.eval ρ), P y) :
    ∀ y ∈ support ((Comp.ite c t f).eval ρ), P y := fun y hy => by
  simp only [Comp.eval] at hy; cases hc : c.eval ρ <;> rw [hc] at hy <;> [exact hf hc y hy; exact ht hc y hy]

private theorem support_hs_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {o : E Γ (.opt τ₁)} {kn : Comp pqxdhOps I Γ τ₂} {ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {ρ : Env Γ} {P : τ₂.denote → Prop}
    (hkn : ∀ y ∈ support (kn.eval ρ), P y) (hks : ∀ x, ∀ y ∈ support ((ks .zero).eval (.cons x ρ)), P y) :
    ∀ y ∈ support ((caseOptV o kn ks).eval ρ), P y := fun y hy => by
  rw [hs_caseOptV_eval] at hy; cases ho : o.eval ρ <;> rw [ho] at hy <;> [exact hkn y hy; exact hks _ y hy]

private theorem support_hs_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ : PT}
    {e : E Γ τ} {ρ : Env Γ} {P : τ.denote → Prop} (h : P (e.eval ρ)) : ∀ y ∈ support ((Comp.ret
        (I := I) e).eval ρ), P y :=
  fun y hy => by simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hy; rwa [hy]

private theorem ext_step_wk {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) : (Ext.step (σ := σ) (Γ := Γ)
    (Δ := Δ)).wk x = .succ (h.wk x) := rfl
private theorem ext_refl_wk {Γ : List PT} {τ : PT} (x : Var Γ τ) : (Ext.refl (Γ := Γ)).wk x = x := rfl
private theorem env_cons_get_succ {Δ : List PT} {σ τ : PT} (val : σ.denote) (ρ : Env Δ) (x : Var Δ τ) : (Env.cons val ρ).get (.succ x) = ρ.get x := rfl
private theorem env_cons_get_zero {Δ : List PT} {τ : PT} (val : τ.denote) (ρ : Env Δ) : (Env.cons val ρ).get .zero = val := rfl

local macro "hs_env_simpa" "(" h:term ")" : tactic => `(tactic| simpa only [ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using ($h))
local macro "hs_ret_abort" h:ident : tactic => `(tactic| (apply support_hs_ret; simpa only [rs, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using $h))
local macro "hs_field_len" fld:ident "(" h:term ")" : tactic => `(tactic| (unfold $fld; simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using ($h)))

private theorem liftAuthPrim1_eval {a r : PT} (c : CP [a] r) {Γ : List AT} (e : Expr pqAtomicOps Γ
    (embedTy a)) (ρ : Env Γ) :
    (liftAuthPrim1 c e).eval ρ = embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [liftAuthPrim1, Comp.eval, pure_bind]
  rw [compRename_eval (mapComp tlAuthPrim c) _ (.cons (e.eval ρ) .nil) (.cons
      (e.eval ρ) ρ) (fun v => by cases v with | zero => rfl | succ v => nomatch v),
    mapComp_tlAuthPrim_eval]; rfl

private theorem RoBothShadowRel.of_cache_eq {cap : ℕ} {st st' : authBaseAtomicTy.denote} {avls : roBothAvlTy.denote}
    (h : RoBothShadowRel cap st avls) (hRo : atomRoCache st' = atomRoCache st) (hRt : atomRootRoCache st' = atomRootRoCache st) :
    RoBothShadowRel cap st' avls := by rcases h with ⟨hV, hN1, hN2⟩; exact ⟨by rwa [hRo, hRt], by rwa [hRo], by rwa [hRt]⟩

set_option linter.constructorNameAsVariable false in
private theorem syncShcrShadowRespC_bind_sim {Γ : List AT} (cap : ℕ) (s' : authShcrShadowStTy.denote)
    (c_leg : CA Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap s'.1.1 s'.2) (hBothE : ∀ rs, roBothE.eval (.cons rs ρ) = s'.2)
    (hStep : ∀ rs ∈ support (c_leg.eval ρ),
      CacheStepAtMostOne (atomRoCache s'.1.1) (atomRoCache rs.2.1) ∧
      CacheStepAtMostOne (atomRootRoCache s'.1.1) (atomRootRoCache rs.2.1) ∧
      (atomRoCache rs.2.1).length ≤ cap ∧ (atomRootRoCache rs.2.1).length ≤ cap) :
    let synced := Comp.bind c_leg (syncShcrShadowRespC cap .v0 roBothE)
    Prod.map id forgetShcr <$> synced.eval ρ = c_leg.eval ρ ∧
    ∀ p ∈ support (synced.eval ρ), ∃ rs ∈ support (c_leg.eval ρ), p.1 = rs.1 ∧ p.2.1 = rs.2 ∧ RoBothShadowRel cap p.2.1.1 p.2.2 := by
  have hEach : ∀ rs ∈ support (c_leg.eval ρ),
      ∃ avls' : roBothAvlTy.denote, (syncShcrShadowRespC cap .v0 roBothE).eval (.cons rs ρ) = pure (rs.1, (rs.2,
          avls')) ∧ RoBothShadowRel cap rs.2.1 avls' := by
    intro rs hrs; rcases hStep rs hrs with ⟨hRoS, hRtS, hRoC, hRtC⟩
    simp only [syncShcrShadowRespC, Comp.eval, pure_bind]
    rw [show ((Expr.v0.pair roBothE).eval (.cons rs ρ)) = (rs, s'.2) by simp [Expr.eval, Expr.v0, Env.get, hBothE rs]]
    obtain ⟨avls', hSyncEval, hRel'⟩ := syncRoBothC_sim (I := pqAuthPrimIface) cap s'.1.1 rs.2.1 s'.2
      (baseRoCacheE (.fst (.snd (.fst .v0)))) (baseRootRoCacheE (.fst (.snd (.fst .v0)))) (.snd .v0) (.cons (rs, s'.2)
          (.cons rs ρ))
      hRel hRoS hRtS hRoC hRtC rfl rfl rfl
    rw [hSyncEval, pure_bind]; exact ⟨avls', rfl, hRel'⟩
  refine ⟨by
      dsimp only [Comp.eval]; rw [map_bind]; conv_rhs => rw [← bind_pure (c_leg.eval ρ)]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun rs hrs => by obtain ⟨_, hEval, _⟩ := hEach rs hrs; rw [hEval]; rfl,
    fun p hp => by
      dsimp only [Comp.eval] at hp; rw [mem_support_bind_iff] at hp; rcases hp with ⟨rs, hrs, hp'⟩
      obtain ⟨avls', hEval, hRel'⟩ := hEach rs hrs; rw [hEval, support_pure, Set.mem_singleton_iff] at hp'; subst hp'
      exact ⟨rs, hrs, rfl, rfl, hRel'⟩⟩

/-! ## 2. `init`, `chDone`, `finish` -/

private theorem shcr_hInit (S : Setup) (b : QueryBudget) (x : ((PB 1568).prod (PB 3168)).denote) :
    Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).init.eval (.cons x .nil) = (shcrOldAtomicProg S b).init.eval (.cons x .nil) ∧
    ∀ as' ∈ support ((shcrAuth1KeyKindProg S b).init.eval (.cons x .nil)), AuthShcrInv S b 0 as'.2 := by
  dsimp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, shcrKindInitC, liftAuth2Stage, shcrAuth1KeyDslProg,
      shcrReductionAuthProg1Key, Comp.eval]
  refine ⟨by rw [map_bind]; exact (OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => rfl).trans (bind_pure _), fun as' has' => ?_⟩
  erw [mem_support_bind_iff] at has'; rcases has' with ⟨us, hus, has'⟩
  simp only [Expr.eval, Env.get, Expr.v0, support_pure, Set.mem_singleton_iff] at has'; subst has'
  rw [mapComp_tlAuthPrim_eval, support_map, Set.mem_image] at hus; rcases hus with ⟨v0, hv, rfl⟩
  have hEmpty (secb : Bool) : let st := (emptyAuthStE (.var .zero : E [.bool] .bool)).eval (.cons secb .nil)
      AuthBaseValOnlineBounded 0 st ∧ valRoCache st = [] ∧ valRootRoCache st = [] :=
    ⟨⟨by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval],
      by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval],
      by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval],
      by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval], by simp [emptyAuthStE, stMk, Expr.eval],
      by simp [emptyAuthStE, stMk, Expr.eval]⟩, rfl, rfl⟩
  have hvProps : AuthBaseValOnlineBounded 0 v0.2.1 ∧ valRoCache v0.2.1 = [] ∧ valRootRoCache v0.2.1 = [] ∧
      v0.2.2.2.2.2.2.1 = [] ∧ v0.2.2.2.2.2.2.2.1 = [] := by
    dsimp only [shcrInit1KeyC] at hv; split_ifs at hv
    · rw [hs_bindV_eval] at hv; simp only [Comp.eval, support_bind, Set.mem_iUnion, support_pure,
          Set.mem_singleton_iff] at hv
      rcases hv with ⟨secb, _, rfl⟩; obtain ⟨h1, h2, h3⟩ := hEmpty secb; exact ⟨h1, h2, h3, rfl, rfl⟩
    · rw [hs_bindV_eval] at hv; simp only [hs_bindV_eval, Comp.eval, support_bind, Set.mem_iUnion, support_pure,
          Set.mem_singleton_iff] at hv
      rcases hv with ⟨_, _, _, _, _, _, secb, _, rfl⟩; obtain ⟨h1, h2, h3⟩ := hEmpty secb; exact ⟨h1, h2, h3, rfl, rfl⟩
  rcases hvProps with ⟨hOn, hRo, hRt, hIR, hRR⟩
  exact ⟨AuthCounterInv.zero b, mk_shcrShadowAt v0.2 _ hOn (by rw [hRo]; exact Nat.le_refl 0)
      (by rw [hRt]; exact Nat.le_refl 0)
    (emptyRoBothAvlE_roBothShadowRel _ _ _ ((atomRoCache_embedVal _).trans hRo)
        ((atomRootRoCache_embedVal _).trans hRt))
    (by simp [hIR]) (by simp [hRR])⟩

private theorem shcr_hChDone (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (bOut : Ty.bool.denote) (_hc : ∀ j, c j ≤ authSimBounds b j) (_hInv : AuthShcrInv S b c s') :
    (shcrAuth1KeyKindProg S b).chDone.eval (.cons s' (.cons bOut .nil)) =
      (shcrOldAtomicProg S b).chDone.eval (.cons (forgetShcr s') (.cons bOut .nil)) := by
  simp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, forgetShcr, shcrKindChDoneC, liftAuth2Stage,
      shcrReductionAuthProg1Key,
    Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
  exact compRename_eval _ (fun {a} => dropShadow1) (.cons s'.1 (.cons bOut .nil)) (.cons s'.1 (.cons s'
      (.cons bOut .nil)))
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

private theorem shcr_hFinish (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (bOut : Ty.bool.denote) (y : ((PB 32).prod (PB 1568)).denote)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    (shcrAuth1KeyKindProg S b).finish.eval (.cons s' (.cons bOut (.cons y .nil))) =
      (shcrOldAtomicProg S b).finish.eval (.cons (forgetShcr s') (.cons bOut (.cons y .nil))) := by
  simp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, forgetShcr, shcrKindFinishC, liftAuth2Stage,
    shcrReductionAuthProg1Key, shcrReductionAuthProg, Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
  rw [compRename_eval _ (fun {a} => dropShadow1) (.cons s'.1 (.cons bOut (.cons y .nil)))
    (.cons s'.1 (.cons s' (.cons bOut (.cons y .nil))))
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
  rw [mapComp_tlAuthPrim_eval, mapComp_tlAuthPrim_eval]; congr 1
  have hc0 : c 0 ≤ (AuthKindFuels.ofBudget S b).K_on := by
    have := hInv.counter_inv.on_le; dsimp [AuthKindFuels.ofBudget]; omega
  exact shcrExtractC_fuel_eq S b .vz .vz _ (by have := (shcrShadow_proj_bounds hInv.shadow_ok).2.2.2.2; exact this) hc0

/-! ## 3. Core fuel-equivalence and preservation lemmas -/

private theorem isAdvRegC_hs_fuel_eq (K Q : ℕ) {n : ℕ} {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (pk : E Δ (B 32)) (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get (h.wk st))) (hK : n ≤ K) (hKQ : K ≤ Q) :
    (isAdvRegC K st pk).eval env = (isAdvRegC Q st pk).eval env := by
  have hlenK := Nat.le_trans hb.advKeys_le hK; unfold isAdvRegC; rw [hs_bindV_eval, hs_bindV_eval]
  refine congrArg (_ >>= ·) (funext fun p => ?_); simp only [Comp.eval]
  exact congrArg pure (hs_eAny_eq K Q _ _ (.cons p env) hlenK (Nat.le_trans hlenK hKQ))

private theorem koskSenderOkC_hs_fuel_eq (S : Setup) (b : QueryBudget) {n : ℕ} {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (ik : E Δ (B 32)) (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get (h.wk st))) (hn : n ≤
        (AuthKindFuels.ofBudget S b).K_on) :
    (koskSenderOkC S (AuthKindFuels.ofBudget S b).K_on st ik).eval env = (koskSenderOkC S b.q_total st ik).eval env :=
      by
  unfold koskSenderOkC
  rw [hs_letV_eval, hs_letV_eval, hs_bindV_eval, hs_bindV_eval,
      findHonestC_fuel_eq S b st _ _ (by hs_env_simpa (hb)) hn]
  exact congrArg (_ >>= ·) (funext fun f => by
    rw [hs_bindV_eval, hs_bindV_eval,
        isAdvRegC_hs_fuel_eq _ _ st _ _ (by hs_env_simpa (hb)) hn (AuthKindFuels.K_on_le_q_total S b)])

private theorem hkdfOrRoC_fuel_eq (K Q : ℕ) (useRo : Bool) {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (sec : E Δ (B 192)) (env : Env Δ) (hK : (valRoCache (env.get (h.wk st))).length ≤ K) (hQ : (valRoCache (env.get
        (h.wk st))).length ≤ Q) :
    (hkdfOrRoC K useRo st sec).eval env = (hkdfOrRoC Q useRo st sec).eval env := by
  unfold hkdfOrRoC; rw [hs_letV_eval, hs_letV_eval]; cases useRo with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [hs_caseOptV_eval, hs_caseOptV_eval,
        hs_eFind_eq K Q _ _ _ (by dsimp only [stRo, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]; exact hK) (by dsimp only [stRo, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]; exact hQ)]

private theorem hkdfOrRoC_step (K : ℕ) (useRo : Bool) {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (sec : E Δ (B 192)) (env : Env Δ) (hK : (valRoCache (env.get (h.wk st))).length ≤ K) :
    ∀ out ∈ support ((hkdfOrRoC K useRo st sec).eval env), CacheStepAtMostOne (valRoCache (env.get (h.wk st))) out.2 := by
  intro out hout; unfold hkdfOrRoC at hout; rw [hs_letV_eval] at hout
  set l := valRoCache (env.get (h.wk st)); set k := sec.eval env
  cases useRo with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hs_bindV_eval, Comp.eval, Expr.eval, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨_, _, rfl⟩; exact CacheStepAtMostOne.refl l
  | true =>
    simp only [↓reduceIte, hs_caseOptV_eval] at hout
    have hfind : (eFind K (stRo (v st)) (fun e => Expr.bytesBeq (.fst (v e)) (v (Var.zero : Var (B 192 :: Δ)
        (B 192))))).eval (.cons k env) =
        l.find? (fun p => p.1 == k) := by change List.find? (fun p => p.1 == k) (List.take K l) = _; rw [List.take_of_length_le hK]
    rw [hfind] at hout; cases hopt : l.find? (fun p => p.1 == k) with
    | none =>
      rw [hopt, hs_bindV_eval] at hout
      simp only [Comp.eval, Expr.eval, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨dk, _, rfl⟩; exact Or.inr ⟨k, dk, Option.isNone_iff_eq_none.mpr hopt, rfl⟩
    | some kv =>
      rw [hopt] at hout
      simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact CacheStepAtMostOne.refl l

private theorem rootRoC_hs_fuel_eq (K Q : ℕ) {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (rk dh : E Δ (B 32)) (env : Env Δ) (hK : (valRootRoCache (env.get (h.wk st))).length ≤ K) (hQ : (valRootRoCache
        (env.get (h.wk st))).length ≤ Q) :
    (rootRoC K st rk dh).eval env = (rootRoC Q st rk dh).eval env := by
  unfold rootRoC
  rw [hs_letV_eval, hs_letV_eval, hs_caseOptV_eval, hs_caseOptV_eval,
      hs_eFind_eq K Q _ _ _ (by dsimp only [stRoot, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]; exact hK) (by dsimp only [stRoot, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]; exact hQ)]

private theorem rootRoC_hs_step (K : ℕ) {Γ Δ : List PT} (st : Var Γ authStateTy) [h : Ext Γ Δ]
    (rk dh : E Δ (B 32)) (env : Env Δ) (hK : (valRootRoCache (env.get (h.wk st))).length ≤ K) :
    ∀ out ∈ support ((rootRoC K st rk dh).eval env), CacheStepAtMostOne (valRootRoCache (env.get (h.wk st))) out.2 := by
  intro out hout; unfold rootRoC at hout; rw [hs_letV_eval, hs_caseOptV_eval] at hout
  set l := valRootRoCache (env.get (h.wk st)); set k : (Ty.prod (B 32) (B 32)).denote := (rk.eval env, dh.eval env)
  have hfind : (eFind K (stRoot (v st)) (fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bytes2Eq (.fst
      (v e)) (v (Var.zero : Var (.prod (B 32) (B 32) :: Δ) _)))).eval (.cons ((rk.pair dh).eval env) env) =
      l.find? (fun p => p.1 == k) := by
    change List.find? (fun p =>
        (p.1.1 == rk.eval env && p.1.2 == dh.eval env)) (List.take K l) = _; rw [List.take_of_length_le hK]
    exact Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine.pair32_find?_beq_eq l _ _
  rw [hfind] at hout; cases hopt : l.find? (fun p => p.1 == k) with
  | none =>
    rw [hopt] at hout
    simp only [hs_bindV_eval, Comp.eval, Expr.eval, Expr.listCons, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] at hout
    rcases hout with ⟨rk1, _, ck1, _, rfl⟩; exact Or.inr ⟨k, (rk1, ck1), Option.isNone_iff_eq_none.mpr hopt, rfl⟩
  | some kv =>
    rw [hopt] at hout
    simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact CacheStepAtMostOne.refl l

set_option maxRecDepth 4096 in
private theorem shcrFinishSendKC_fuel_eq (K_on K_ro Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy) (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ scTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get
        (h₁.wk st)))
    (hOnK : n ≤ K_on) (hOnQ : n ≤ Q) (hRoK : (valRoCache (env.get (h₁.wk st))).length ≤ K_ro) (hRoQ : (valRoCache
        (env.get (h₁.wk st))).length ≤ Q)
    (hRtK : (valRootRoCache (env.get (h₁.wk st))).length ≤ K_ro) (hRtQ : (valRootRoCache (env.get
        (h₁.wk st))).length ≤ Q) :
    (shcrFinishSendKC K_on K_ro st d ks sc).eval env = (finishC Q st d ks sc).eval env := by
  have hSpkK := Nat.le_trans hb.spkBundles_le hOnK; have hSpkQ := Nat.le_trans hb.spkBundles_le hOnQ
  unfold shcrFinishSendKC finishC
  refine hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_letV_congr rfl fun _ => hs_letV_congr rfl fun pp => hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ =>
    hs_bindV_congr (hkdfOrRoC_fuel_eq K_ro Q true st _ _ hRoK hRoQ) fun _ =>
    hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ =>
    hs_bindV_congr (rootRoC_hs_fuel_eq K_ro Q st _ _ _ hRtK hRtQ) fun _ =>
    hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ =>
    hs_caseOptV_congr rfl rfl fun _ => hs_bindV_congr rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_bindV_congr rfl fun _ => hs_letV_congr rfl fun _ => hs_letV_congr ?_ fun _ => hs_letV_congr rfl fun _ => rfl
  dsimp only [eCaseOpt,
      Expr.eval]; cases pp with | none => rfl | some _ => exact Prod.ext (hs_eAny_eq K_on Q _ _ _ hSpkK hSpkQ) (hs_eAny_eq K_on Q _ _ _ hSpkK hSpkQ)

private theorem finishC_preserves (Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy) (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ scTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get
        (h₁.wk st)))
    (hRoQ : (valRoCache (env.get (h₁.wk st))).length ≤ Q) (hRtQ : (valRootRoCache (env.get (h₁.wk st))).length ≤ Q) :
    ∀ out ∈ support ((finishC Q st d ks sc).eval env), match out.2 with
      | none => True
      | some b' => AuthBaseValOnlineBounded (n + 1) b' ∧
          CacheStepAtMostOne (valRoCache (env.get (h₁.wk st))) (valRoCache b') ∧
          CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk st))) (valRootRoCache b') := by
  unfold finishC
  iterate 11 (apply support_hs_letV_any; intro _)
  iterate 5 (apply support_hs_bindV_any; intro _)
  apply support_hs_bindV; intro dr hdr
  have hdrStep : CacheStepAtMostOne (valRoCache (env.get (h₁.wk st))) dr.2 := by
    hs_env_simpa (hkdfOrRoC_step Q true st _ _ (by hs_env_simpa (hRoQ)) dr hdr)
  iterate 2 (apply support_hs_bindV_any; intro _)
  apply support_hs_bindV; intro rkOut hrk
  have hrkStep : CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk st))) rkOut.2 := by
    hs_env_simpa (rootRoC_hs_step Q st _ _ _ (by hs_env_simpa (hRtQ)) rkOut hrk)
  iterate 3 (apply support_hs_bindV_any; intro _)
  apply support_hs_caseOptV; · exact support_hs_ret trivial
  intro _; apply support_hs_bindV_any; intro _; apply support_hs_letV_any; intro _; apply support_hs_bindV_any; intro _
  iterate 3 (apply support_hs_letV_any; intro _)
  apply support_hs_ret; simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
  exact ⟨{ hb.mono (Nat.le_succ n) with sessions_le := Nat.succ_le_succ hb.sessions_le, usedSendSessions_le := Nat.succ_le_succ hb.usedSendSessions_le }, hdrStep, hrkStep⟩

private theorem shcrFinC_preserves {n : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (sid : E Δ sessionIdTy) (pqspkPk : E Δ (B 1568)) (sc : Var Γ₂ scTy)
    (out : Var Γ₃ (.prod authRespTy (.opt authStateTy)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] {env : Env Δ}
    {y : SCS.denote} (hy : y ∈ support ((shcrFinC s sid pqspkPk sc out).eval env))
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hIR : (env.get (h₁.wk s)).2.2.2.2.2.1.length ≤ n)
    (hRR : (env.get (h₁.wk s)).2.2.2.2.2.2.1.length ≤ n)
    (hFin : match (env.get (h₃.wk out)).2 with
      | none => True
      | some b' => AuthBaseValOnlineBounded (n + 1) b' ∧
          CacheStepAtMostOne (valRoCache (env.get (h₁.wk s)).1) (valRoCache b') ∧
          CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache b')) :
    AuthBaseValOnlineBounded (n + 1) y.2.1 ∧
      CacheStepAtMostOne (valRoCache (env.get (h₁.wk s)).1) (valRoCache y.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache y.2.1) ∧
      y.2.2.2.2.2.2.1.length ≤ n + 1 ∧ y.2.2.2.2.2.2.2.1.length ≤ n + 1 := by
  unfold shcrFinC at hy; rw [hs_letV_eval, hs_caseOptV_eval] at hy
  simp only [v, Comp.eval, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] at hy ⊢
  cases hopt : (env.get (h₃.wk out)).2 with
  | none =>
    rw [hopt] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact ⟨hb.mono (Nat.le_succ n), CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _, Nat.le_trans hIR
        (Nat.le_succ n), Nat.le_trans hRR (Nat.le_succ n)⟩
  | some b' =>
    rw [hopt] at hy hFin; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact ⟨hFin.1, hFin.2.1, hFin.2.2, Nat.succ_le_succ hIR, Nat.le_trans hRR (Nat.le_succ n)⟩

private theorem shcrResumeKC_fuel_eq (K_on1 K_ro Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (sc : Var Γ₁ scTy) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₃.wk s)).1) (hOnK : n ≤ K_on1) (hOnQ : n ≤ Q)
    (hRoK : (valRoCache (env.get (h₃.wk s)).1).length ≤ K_ro) (hRoQ : (valRoCache (env.get (h₃.wk s)).1).length ≤ Q)
    (hRtK : (valRootRoCache (env.get (h₃.wk s)).1).length ≤ K_ro) (hRtQ : (valRootRoCache (env.get
        (h₃.wk s)).1).length ≤ Q) :
    (shcrResumeKC K_on1 K_ro sc d s).eval env = (shcrResumeC Q sc d s).eval env := by
  unfold shcrResumeKC shcrResumeC
  refine hs_letV_congr_eq rfl fun st hst => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ =>
    hs_bindV_congr rfl fun _ => hs_letV_congr rfl fun _ => hs_bindV_congr ?_ fun _ => rfl
  exact shcrFinishSendKC_fuel_eq K_on1 K_ro Q Var.zero d Var.zero sc _ (hst ▸ hb) hOnK hOnQ (hst ▸ hRoK) (hst ▸ hRoQ) (hst ▸ hRtK) (hst ▸ hRtQ)

private theorem shcrResumeC_preserves (Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (sc : Var Γ₁ scTy) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₃.wk s)).1) (hRoQ : (valRoCache (env.get (h₃.wk s)).1).length ≤ Q)
    (hRtQ : (valRootRoCache (env.get (h₃.wk s)).1).length ≤ Q)
    (hIR : (env.get (h₃.wk s)).2.2.2.2.2.1.length ≤ n) (hRR : (env.get (h₃.wk s)).2.2.2.2.2.2.1.length ≤ n) :
    ∀ rs ∈ support ((shcrResumeC Q sc d s).eval env),
      AuthBaseValOnlineBounded (n + 1) rs.2.1 ∧
      CacheStepAtMostOne (valRoCache (env.get (h₃.wk s)).1) (valRoCache rs.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₃.wk s)).1) (valRootRoCache rs.2.1) ∧
      rs.2.2.2.2.2.2.1.length ≤ n + 1 ∧ rs.2.2.2.2.2.2.2.1.length ≤ n + 1 := by
  unfold shcrResumeC
  refine support_hs_letV fun st hst => support_hs_bindV_any fun _ => support_hs_bindV_any fun _ =>
    support_hs_bindV_any fun _ => support_hs_letV_any fun _ => support_hs_bindV fun out hout =>
    support_hs_bindV fun r hr => support_hs_ret ?_
  have hst' : st = (env.get (h₃.wk s)).1 := hst
  have hFin := finishC_preserves Q Var.zero d Var.zero sc _ (hst' ▸ hb) (hst' ▸ hRoQ) (hst' ▸ hRtQ) out hout
  have hS := shcrFinC_preserves s _ _ sc .zero hr hb hIR hRR (by
    change match out.2 with | none => True | some b' => _
    cases hopt : out.2 with | none => trivial | some b' => rw [hopt] at hFin; exact ⟨hFin.1, hst' ▸ hFin.2.1,
        hst' ▸ hFin.2.2⟩)
  simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using hS

private def twoVarRen {A B : PT} {Δ : List PT} (vA : Var Δ A) (vB : Var Δ B) : ∀ {t}, Var [A, B] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB

private def threeVarRen {A B C : PT} {Δ : List PT} (vA : Var Δ A) (vB : Var Δ B) (vC : Var Δ C) : ∀ {t}, Var [A, B,
    C] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB | _, .succ (.succ .zero) => vC

private theorem arm2_wk_eval {P R : PT} (arm0 : CP [P, shcrStTy] R)
    {Γs₁ Γs₂ Δ₁ Δ₂ : List PT} [h₁ : Ext Γs₁ (P :: Δ₁)] [h₂ : Ext Γs₂ (P :: Δ₂)]
    (s₁ : Var Γs₁ shcrStTy) (s₂ : Var Γs₂ shcrStTy) {c₁ : CP (P :: Δ₁) R} {c₂ : CP (P :: Δ₂) R}
    {env₁ : Env (P :: Δ₁)} {env₂ : Env (P :: Δ₂)}
    (hc₁ : compRename (twoVarRen .zero (h₁.wk s₁)) arm0 = c₁) (hc₂ : compRename (twoVarRen .zero (h₂.wk s₂)) arm0 = c₂)
    (hx : env₁.get .zero = env₂.get .zero) (hs : env₁.get (h₁.wk s₁) = env₂.get
        (h₂.wk s₂)) : c₁.eval env₁ = c₂.eval env₂ := by
  rw [← hc₁, ← hc₂,
    compRename_eval arm0 _ (.cons (env₁.get .zero) (.cons (env₁.get
        (h₁.wk s₁)) .nil)) env₁ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
    compRename_eval arm0 _ (.cons (env₂.get .zero) (.cons (env₂.get
        (h₂.wk s₂)) .nil)) env₂ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
    hx, hs]

private theorem arm2_wk_eval_base {P R : PT} (arm0 : CP [P, shcrStTy] R)
    {Γs₁ Δ₁ : List PT} [h₁ : Ext Γs₁ (P :: Δ₁)] (s₁ : Var Γs₁ shcrStTy)
    {c₁ : CP (P :: Δ₁) R} {env₁ : Env (P :: Δ₁)}
    (hc₁ : compRename (twoVarRen .zero (h₁.wk s₁)) arm0 = c₁) :
    c₁.eval env₁ = arm0.eval (.cons (env₁.get .zero) (.cons (env₁.get (h₁.wk s₁)) .nil)) := by
  rw [← hc₁, compRename_eval arm0 _ (.cons (env₁.get .zero) (.cons (env₁.get (h₁.wk s₁)) .nil)) env₁
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]

private theorem twoBaseRen_eval {P R : PT} {Δ₁ Δ₂ : List PT} (c0 : CP [authStateTy, P] R)
    (vSt₁ : Var Δ₁ authStateTy) (vX₁ : Var Δ₁ P) (vSt₂ : Var Δ₂ authStateTy) (vX₂ : Var Δ₂ P)
    {c₁ : CP Δ₁ R} {c₂ : CP Δ₂ R} (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (hc₁ : compRename (twoVarRen vSt₁ vX₁) c0 = c₁) (hc₂ : compRename (twoVarRen vSt₂ vX₂) c0 = c₂)
    (hSt : env₁.get vSt₁ = env₂.get vSt₂) (hX : env₁.get vX₁ = env₂.get vX₂) : c₁.eval env₁ = c₂.eval env₂ := by
  rw [← hc₁, ← hc₂,
    compRename_eval c0 _ (.cons (env₁.get vSt₁) (.cons
        (env₁.get vX₁) .nil)) env₁ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
    compRename_eval c0 _ (.cons (env₂.get vSt₂) (.cons
        (env₂.get vX₂) .nil)) env₂ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
    hSt, hX]

set_option maxRecDepth 4096 in
private theorem shcrResumeC_env_eq (Q : ℕ) (sL : shcrStTy.denote) (pL : pauseTy.denote) (yL : scTy.denote) :
    (shcrResumeC Q (Γ₁ := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Δ := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]) .zero .zero .zero).eval
      (.cons yL (.cons pL (.cons sL (Env.cons (t := .prod shcrStTy (.prod pauseTy scTy)) (sL, (pL, yL)) .nil)))) =
    (shcrResumeC Q (Γ₁ := [scTy]) (Γ₂ := [pauseTy, scTy]) (Γ₃ := [shcrStTy, pauseTy, scTy])
        (Δ := [shcrStTy, pauseTy, scTy]) .vz .vz .vz).eval (.cons sL (.cons pL (.cons yL .nil))) := by
  let c0 := shcrResumeC Q (Γ₁ := [scTy]) (Γ₂ := [pauseTy, scTy]) (Γ₃ := [shcrStTy, pauseTy, scTy]) (Δ := [shcrStTy,
      pauseTy, scTy]) .vz .vz .vz
  have hc : compRename (threeVarRen (.succ (.succ .zero)) (.succ .zero) .zero) c0 =
      shcrResumeC Q (Γ₁ := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Δ := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]) .zero .zero .zero := rfl
  rw [← hc]
  exact compRename_eval c0 _ (.cons sL (.cons pL (.cons yL .nil))) (.cons yL (.cons pL (.cons sL (Env.cons
      (t := .prod shcrStTy (.prod pauseTy scTy)) (sL, (pL, yL)) .nil))))
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

private theorem sync_shcr_step_ok {S : Setup} {b : QueryBudget} {Γ : List AT} {c' : Fin 4 → ℕ}
    (s' : authShcrShadowStTy.denote) (c_leg : CA Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy) (ρ : Env Γ)
    (mL : OracleComp _root_.SignalPqxdh.PrimBaseSpec SCS.denote)
    (hCnt' : AuthCounterInv b c') (hRel : RoBothShadowRel (AuthKindFuels.ofBudget S b).K_cap s'.1.1 s'.2)
    (hBothE : ∀ rs, roBothE.eval (.cons rs ρ) = s'.2) (hLeg : c_leg.eval ρ = embedVal SCS <$> mL)
    (hEach : ∀ rL ∈ support mL,
      AuthBaseValOnlineBounded (c' 0) rL.2.1 ∧
      CacheStepAtMostOne (valRoCache (projVal shcrStTy s'.1).1) (valRoCache rL.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (projVal shcrStTy s'.1).1) (valRootRoCache rL.2.1) ∧
      (valRoCache rL.2.1).length ≤ c' 0 + c' 1 ∧ (valRootRoCache rL.2.1).length ≤ c' 0 + c' 2 ∧
      rL.2.2.2.2.2.2.1.length ≤ c' 0 ∧ rL.2.2.2.2.2.2.2.1.length ≤ c' 0) :
    let synced := Comp.bind c_leg (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 roBothE)
    Prod.map id forgetShcr <$> synced.eval ρ = embedVal SCS <$> mL ∧
    ∀ p ∈ support (synced.eval ρ), AuthShcrInv S b c' p.2 := by
  let F := AuthKindFuels.ofBudget S b; let s0 := projVal shcrStTy s'.1
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := by rw [← embedVal_projVal shcrStTy s'.1]; rfl
  have hCap : c' 0 + c' 1 ≤ F.K_cap ∧ c' 0 + c' 2 ≤ F.K_cap := by
    have := hCnt'.on_le; have := hCnt'.ro_le; have := hCnt'.roRoot_le; dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hSync := syncShcrShadowRespC_bind_sim F.K_cap s' c_leg roBothE ρ hRel hBothE fun rs hrs => by
    rw [hLeg, support_map, Set.mem_image] at hrs; rcases hrs with ⟨rL, hrL, rfl⟩
    obtain ⟨_, hRoS, hRtS, hRoL, hRtL, _, _⟩ := hEach rL hrL
    change CacheStepAtMostOne (atomRoCache s'.1.1) (atomRoCache (embedVal authStateTy rL.2.1)) ∧
      CacheStepAtMostOne (atomRootRoCache s'.1.1) (atomRootRoCache (embedVal authStateTy rL.2.1)) ∧
      (atomRoCache (embedVal authStateTy rL.2.1)).length ≤ F.K_cap ∧ (atomRootRoCache
          (embedVal authStateTy rL.2.1)).length ≤ F.K_cap
    rw [hs1_1, atomRoCache_embedVal, atomRoCache_embedVal, atomRootRoCache_embedVal, atomRootRoCache_embedVal]
    exact ⟨hRoS, hRtS, Nat.le_trans hRoL hCap.1, Nat.le_trans hRtL hCap.2⟩
  refine ⟨hSync.1.trans hLeg, fun p hp => ?_⟩
  obtain ⟨rs, hrs, _, hrs2, hRel'⟩ := hSync.2 p hp
  rw [hLeg, support_map, Set.mem_image] at hrs; rcases hrs with ⟨rL, hrL, rfl⟩
  obtain ⟨hb1, _, _, hRoL, hRtL, hIR1, hRR1⟩ := hEach rL hrL
  have hp2 : p.2 = (embedVal shcrStTy rL.2, p.2.2) := Prod.ext hrs2 rfl
  rw [hp2]
  exact ⟨hCnt', mk_shcrShadowAt rL.2 p.2.2 hb1 hRoL hRtL
      (by change RoBothShadowRel _ (embedVal SCS rL).2.1 p.2.2; rw [← hrs2]; exact hRel') hIR1 hRR1⟩

/-! ## 4. `resume` -/

set_option maxHeartbeats 600000 in
private theorem shcr_hResume (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (p' : (embedTy pauseTy).denote) (s' : authShcrShadowStTy.denote) (y : ((PB 32).prod (PB 1568)).denote)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hPause : AuthShcrPauseInv S b c p' s') :
    Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).resume.eval (.cons s' (.cons p' (.cons y .nil))) =
      (shcrOldAtomicProg S b).resume.eval (.cons (forgetShcr s') (.cons p' (.cons y .nil))) ∧
    ∀ vs' ∈ support ((shcrAuth1KeyKindProg S b).resume.eval (.cons s' (.cons p'
        (.cons y .nil)))), AuthShcrInv S b c vs'.2 := by
  let F := AuthKindFuels.ofBudget S b; let sL := projVal shcrStTy s'.1; let pL := projVal pauseTy p'; let yL :=
    projVal scTy y
  obtain ⟨hb, hRoLen0, hRtLen0, hIR0, hRR0⟩ := shcrShadow_proj_bounds hPause.shadow_pre
  have hBnd : (c 0 - 1) + 1 = c 0 ∧ c 0 - 1 ≤ F.K_on1 ∧ c 0 - 1 ≤ b.q_total ∧
      (valRoCache sL.1).length ≤ F.K_ro ∧ (valRoCache sL.1).length ≤ b.q_total ∧
      (valRootRoCache sL.1).length ≤ F.K_ro ∧ (valRootRoCache sL.1).length ≤ b.q_total := by
    have := hPause.counter_inv.on_le; have := hPause.counter_inv.ro_le; have := hPause.counter_inv.roRoot_le
    have := hPause.counter_inv.tot_le; have := hPause.counter_inv.sum_eq; have := hPause.one_le_on
    dsimp only [F, AuthKindFuels.ofBudget, sL] at hRoLen0 hRtLen0 ⊢; omega
  let c_ref := shcrResumeC b.q_total (Γ₁ := [scTy]) (Γ₂ := [pauseTy, scTy]) (Γ₃ := [shcrStTy, pauseTy,
      scTy]) (Δ := [shcrStTy, pauseTy, scTy]) .vz .vz .vz
  let ρ : Env [authShcrShadowStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)] := .cons s' (.cons p' (.cons y .nil))
  let ρL : Env [shcrStTy, pauseTy, scTy] := .cons sL (.cons pL (.cons yL .nil))
  have hc_leg : (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.fst (.snd (.var (.succ .zero)))) fun d =>
      letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc => shcrResumeKC F.K_on1 F.K_ro sc d s)
      (.pair (.fst .v0) (.pair .v1 .v2))).eval ρ = embedVal SCS <$> c_ref.eval ρL := by
    rw [liftAuthPrim1_eval]; apply congrArg (embedVal SCS <$> ·); rw [hs_letV_eval, hs_letV_eval, hs_letV_eval]
    simp only [Expr.eval, env_cons_get_zero, env_cons_get_succ]
    let tup : (Ty.prod shcrStTy (.prod pauseTy scTy)).denote := (sL, (pL, yL))
    exact (shcrResumeKC_fuel_eq F.K_on1 F.K_ro b.q_total
      (Γ₁ := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
      (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
      (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
      .zero .zero .zero (.cons yL (.cons pL (.cons sL (.cons tup .nil))))
      hb hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2.1 hBnd.2.2.2.2.1 hBnd.2.2.2.2.2.1 hBnd.2.2.2.2.2.2).trans
      (shcrResumeC_env_eq b.q_total sL pL yL)
  have hOld : (shcrOldAtomicProg S b).resume.eval (.cons (forgetShcr s') (.cons p'
      (.cons y .nil))) = embedVal SCS <$> c_ref.eval ρL := by
    dsimp only [shcrOldAtomicProg, forgetShcr, liftAuth2Stage, shcrAuth1KeyDslProg, shcrReductionAuthProg1Key,
        shcrReductionAuthProg]
    exact mapComp_tlAuthPrim_eval c_ref (.cons s'.1 (.cons p' (.cons y .nil)))
  rw [hOld]
  exact sync_shcr_step_ok s' _ (.snd .v1) ρ (c_ref.eval ρL) hPause.counter_inv hPause.shadow_pre.base_ok.ro_shadow (fun _ => rfl) hc_leg fun rL hrL => by
    obtain ⟨hb1, hRoS, hRtS, hIR1, hRR1⟩ := shcrResumeC_preserves b.q_total
      (Γ₁ := [scTy]) (Γ₂ := [pauseTy, scTy]) (Γ₃ := [shcrStTy, pauseTy, scTy])
      .vz .vz .vz ρL hb hBnd.2.2.2.2.1 hBnd.2.2.2.2.2.2 hIR0 hRR0 rL hrL
    rw [hBnd.1] at hb1 hIR1 hRR1
    change CacheStepAtMostOne (valRoCache sL.1) (valRoCache rL.2.1) at hRoS
    change CacheStepAtMostOne (valRootRoCache sL.1) (valRootRoCache rL.2.1) at hRtS
    have hRoS' := hRoS.length_le; have hRtS' := hRtS.length_le
    dsimp only [sL] at hRoS' hRtS'
    exact ⟨hb1, hRoS, hRtS, by omega, by omega, hIR1, hRR1⟩

/-! ## 5. `recv`, `send`, `genSpk`, `ro`, `roRoot`, and `handlePost` -/

private theorem hs_kyberCheckE_eq {Γ : List PT} (K Q : ℕ) (used : E Γ (.list (.prod .nat (.prod .u32 (.prod .u32
    (B 32))))))
    (entry : E Γ (.prod .nat (.prod .u32 (.prod .u32 (B 32))))) (ρ : Env Γ) (hK :
        (used.eval ρ).length ≤ K) (hKQ : K ≤ Q) :
    (kyberCheckE K used entry).eval ρ = (kyberCheckE Q used entry).eval ρ := by
  simp only [kyberCheckE, eLet2, eLet, eAny, v, Expr.anyBounded, Expr.eval, ext_step_wk, ext_refl_wk,
      env_cons_get_succ, env_cons_get_zero,
    take_eq_of_length_le hK (Nat.le_trans hK hKQ)]; rfl

private theorem hs_kyberCheckE_snd_len_le {Γ : List PT} (K : ℕ) {n : ℕ} (used : E Γ (.list (.prod .nat (.prod .u32
    (.prod .u32 (B 32))))))
    (entry : E Γ (.prod .nat (.prod .u32 (.prod .u32 (B 32))))) (ρ : Env Γ) (hL : (used.eval ρ).length ≤ n) :
    ((kyberCheckE K used entry).eval ρ).2.length ≤ n + 1 := by
  unfold kyberCheckE eLet2 eLet
  dsimp only [Expr.eval, Expr.listCons, v, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
  have hIf : ∀ b : Bool, (if b = true then (false, used.eval ρ) else (true,
      entry.eval ρ :: used.eval ρ)).2.length ≤ n + 1 := fun b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> (try rw [List.length_cons]) <;> omega
  exact hIf _

private theorem recvTailKC_fuel_eq (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : E Δ (.opt (B 32)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get
        (h₁.wk st)))
    (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on) (hRoK : (valRoCache (env.get (h₁.wk st))).length ≤
        (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache (env.get (h₁.wk st))).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (recvTailKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk st x kE bE oSk?).eval env =
      (recvTailC S b.q_total opk st x kE bE oSk?).eval env := by
  have hOnQ := AuthKindFuels.K_on_le_q_total S b; have hRoQ := AuthKindFuels.K_ro_le_q_total S b
  have hKybOn := Nat.le_trans hb.seenKyberBaseKeys_le hOnK; have hOpkOn := Nat.le_trans hb.opkEntries_le hOnK
  unfold recvTailKC recvTailC
  iterate 4 refine hs_letV_congr rfl fun _ => ?_
  iterate 2 refine hs_bindV_congr rfl fun _ => ?_
  refine hs_letV_congr (hs_kyberCheckE_eq _ _ _ _ _ (by hs_field_len stKyb (hKybOn)) hOnQ) fun _ =>
    hs_ite_congr rfl rfl (hs_bindV_congr rfl fun _ => hs_caseOptV_congr rfl rfl fun _ => ?_)
  iterate 4 refine hs_bindV_congr rfl fun _ => ?_
  refine hs_bindV_congr (hkdfOrRoC_fuel_eq _ _ true st _ _ (by hs_env_simpa (hRoK)) (Nat.le_trans
      (by hs_env_simpa (hRoK)) hRoQ)) fun _ =>
    hs_bindV_congr rfl fun _ => hs_bindV_congr (rootRoC_hs_fuel_eq _ _ st _ _ _ (by hs_env_simpa (hRtK)) (Nat.le_trans
        (by hs_env_simpa (hRtK)) hRoQ)) fun _ => ?_
  iterate 3 refine hs_bindV_congr rfl fun _ => ?_
  refine hs_caseOptV_congr rfl rfl fun _ => ?_
  iterate 2 refine hs_bindV_congr rfl fun _ => ?_
  refine hs_caseOptV_congr rfl rfl fun _ => hs_bindV_congr (findHonestC_fuel_eq S b st _ _
      (by hs_env_simpa (hb)) hOnK) fun _ => hs_letV_congr ?_ fun _ => rfl
  cases opk
  · rfl
  · simp only [↓reduceIte, stUpd, stMk, Expr.eval]
    rw [hs_eMap_eq (AuthKindFuels.ofBudget S b).K_on b.q_total _ _ _ (by hs_field_len stOpks (hOpkOn)) (Nat.le_trans
        (by hs_field_len stOpks (hOpkOn)) hOnQ)]

private theorem recvTailC_preserves (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : E Δ (.opt (B 32)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) (hb : AuthBaseValOnlineBounded n (env.get
        (h₁.wk st)))
    (hRoQ : (valRoCache (env.get (h₁.wk st))).length ≤ Q) (hRtQ : (valRootRoCache (env.get (h₁.wk st))).length ≤ Q) :
    ∀ out ∈ support ((recvTailC S Q opk st x kE bE oSk?).eval env),
      AuthBaseValOnlineBounded (n + 1) out.2 ∧ CacheStepAtMostOne (valRoCache (env.get (h₁.wk st))) (valRoCache out.2) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk st))) (valRootRoCache out.2) ∧ out.2.2.2.2.1 = (env.get
          (h₁.wk st)).2.2.2.1 := by
  have hb1 := hb.mono (Nat.le_succ n)
  have hAbort : AuthBaseValOnlineBounded (n + 1) (env.get (h₁.wk st)) ∧
      CacheStepAtMostOne (valRoCache (env.get (h₁.wk st))) (valRoCache (env.get (h₁.wk st))) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk st))) (valRootRoCache (env.get (h₁.wk st))) ∧
      (env.get (h₁.wk st)).2.2.2.1 = (env.get (h₁.wk st)).2.2.2.1 := ⟨hb1, CacheStepAtMostOne.refl _,
          CacheStepAtMostOne.refl _, rfl⟩
  unfold recvTailC
  iterate 4 (apply support_hs_letV_any; intro _)
  iterate 2 (apply support_hs_bindV_any; intro _)
  apply support_hs_letV; intro kcVal hkc
  have hkcLen : kcVal.2.length ≤ n + 1 :=
    hkc ▸ hs_kyberCheckE_snd_len_le Q _ _ _ (by hs_field_len stKyb (hb.seenKyberBaseKeys_le))
  apply support_hs_ite; · intro _; hs_ret_abort hAbort
  intro _; apply support_hs_bindV_any; intro _; apply support_hs_caseOptV; · hs_ret_abort hAbort
  intro _; iterate 4 (apply support_hs_bindV_any; intro _)
  apply support_hs_bindV; intro dr hdr
  have hdrStep : CacheStepAtMostOne (valRoCache (env.get (h₁.wk st))) dr.2 := by
    hs_env_simpa (hkdfOrRoC_step Q true st _ _ (by hs_env_simpa (hRoQ)) dr hdr)
  apply support_hs_bindV_any; intro _; apply support_hs_bindV; intro rkOut hrk
  have hrkStep : CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk st))) rkOut.2 := by
    hs_env_simpa (rootRoC_hs_step Q st _ _ _ (by hs_env_simpa (hRtQ)) rkOut hrk)
  iterate 3 (apply support_hs_bindV_any; intro _)
  apply support_hs_caseOptV
  · apply support_hs_ret; simp only [rs, stUpd, stMk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ,
        env_cons_get_zero, valRoCache, valRootRoCache]
    exact ⟨{ hb1 with }, hdrStep, hrkStep, trivial⟩
  intro _; iterate 2 (apply support_hs_bindV_any; intro _)
  apply support_hs_caseOptV
  · apply support_hs_ret; simp only [rs, stUpd, stMk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ,
        env_cons_get_zero, valRoCache, valRootRoCache]
    exact ⟨{ hb1 with }, hdrStep, hrkStep, trivial⟩
  intro _; apply support_hs_bindV_any; intro _; apply support_hs_letV; intro st' hst'; apply support_hs_ret
  simp only [rs, v, Expr.eval, ext_refl_wk, env_cons_get_zero]; subst hst'
  cases opk <;> simp only [Bool.false_eq_true, ↓reduceIte, stUpd, stMk, v, Expr.eval, ext_step_wk, ext_refl_wk,
      env_cons_get_succ, env_cons_get_zero, valRoCache, valRootRoCache]
  · exact ⟨{ hb1 with usedRecvNoOPK_le := Nat.succ_le_succ hb.usedRecvNoOPK_le, seenKyberBaseKeys_le := hkcLen },
        hdrStep, hrkStep, trivial⟩
  · exact ⟨{ hb1 with opkEntries_le := hs_eMap_length_le Q _ _ _ (by hs_field_len stOpks (hb1.opkEntries_le)), usedRecvOPK_le := Nat.succ_le_succ hb.usedRecvOPK_le, seenKyberBaseKeys_le := hkcLen }, hdrStep, hrkStep, trivial⟩

private theorem recvKB_fuel_eq (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk st))) (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRoK : (valRoCache (env.get (h₁.wk st))).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache (env.get (h₁.wk st))).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (recvKB S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro opk st x).eval env = (recvB S b.q_total opk st x).eval env := by
  have hOnQ := AuthKindFuels.K_on_le_q_total S b
  have hPrinOn := Nat.le_trans hb.principals_le hOnK
  have hSpkOn := Nat.le_trans hb.spkBundles_le hOnK
  have hOpkOn := Nat.le_trans hb.opkEntries_le hOnK
  unfold recvKB recvB
  iterate 3 refine hs_letV_congr rfl fun _ => ?_
  refine hs_ite_congr rfl rfl (hs_ite_congr ?_ rfl ?_)
  · cases opk
    · refine hs_eAny_eq _ _ _ _ _ ?_ (Nat.le_trans ?_ hOnQ) <;> simpa only [Bool.false_eq_true, ↓reduceIte, v, stUsedN, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using Nat.le_trans hb.usedRecvNoOPK_le hOnK
    · refine hs_eAny_eq _ _ _ _ _ ?_ (Nat.le_trans ?_ hOnQ) <;> simpa only [↓reduceIte, v, stUsedO, Expr.eval,
          ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] using Nat.le_trans hb.usedRecvOPK_le hOnK
  refine hs_bindV_congr (koskSenderOkC_hs_fuel_eq S b st _ _ (by hs_env_simpa (hb)) hOnK) fun _ => hs_ite_congr rfl rfl
    (hs_caseOptV_congr (hs_eFind_eq _ _ _ _ _ (by hs_field_len stPrin (hPrinOn)) (Nat.le_trans
        (by hs_field_len stPrin (hPrinOn)) hOnQ)) rfl fun _ =>
    hs_caseOptV_congr (hs_eFind_eq _ _ _ _ _ (by hs_field_len stSpks (hSpkOn)) (Nat.le_trans
        (by hs_field_len stSpks (hSpkOn)) hOnQ)) rfl fun _ => ?_)
  iterate 2 refine hs_letV_congr rfl fun _ => ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact recvTailKC_fuel_eq S b false st x _ _ _ _ (by hs_env_simpa (hb)) hOnK (by hs_env_simpa (hRoK)) (by hs_env_simpa (hRtK))
  · simp only [↓reduceIte]
    refine hs_caseOptV_congr (hs_eFind_eq _ _ _ _ _ (by hs_field_len stOpks (hOpkOn)) (Nat.le_trans
        (by hs_field_len stOpks (hOpkOn)) hOnQ)) rfl fun _ =>
      hs_ite_congr rfl rfl (recvTailKC_fuel_eq S b true st x _ _ _ _ (by hs_env_simpa (hb)) hOnK
          (by hs_env_simpa (hRoK)) (by hs_env_simpa (hRtK)))

private theorem onBase_recvB_preserves (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hRoQ : (valRoCache (env.get (h₁.wk s)).1).length ≤ Q)
    (hRtQ : (valRootRoCache (env.get (h₁.wk s)).1).length ≤ Q) :
    ∀ r ∈ support ((onBase s fun g => recvB S Q opk g x).eval env),
      AuthBaseValOnlineBounded (n + 1) r.2.1 ∧ CacheStepAtMostOne (valRoCache (env.get
          (h₁.wk s)).1) (valRoCache r.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache r.2.1) ∧
      r.2.1.2.2.2.1 = (env.get (h₁.wk s)).1.2.2.2.1 ∧ r.2.2.2.2.2.2.1 = (env.get (h₁.wk s)).2.2.2.2.2.1 ∧
      r.2.2.2.2.2.2.2.1 = (env.get (h₁.wk s)).2.2.2.2.2.2.1 := by
  have hRecvB : ∀ out ∈ support ((recvB S Q opk (Γ₁ := authStateTy :: Δ) .vz x).eval (.cons (env.get (h₁.wk s)).1 env)),
      AuthBaseValOnlineBounded (n + 1) out.2 ∧ CacheStepAtMostOne (valRoCache (env.get
          (h₁.wk s)).1) (valRoCache out.2) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache out.2) ∧ out.2.2.2.2.1 = (env.get
          (h₁.wk s)).1.2.2.2.1 := by
    have hAbort : AuthBaseValOnlineBounded (n + 1) (env.get (h₁.wk s)).1 ∧
        CacheStepAtMostOne (valRoCache (env.get (h₁.wk s)).1) (valRoCache (env.get (h₁.wk s)).1) ∧
        CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache (env.get (h₁.wk s)).1) ∧
        (env.get (h₁.wk s)).1.2.2.2.1 = (env.get (h₁.wk s)).1.2.2.2.1 := ⟨hb.mono (Nat.le_succ n),
            CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _, rfl⟩
    unfold recvB; iterate 3 (apply support_hs_letV_any; intro _)
    apply support_hs_ite; · intro _; hs_ret_abort hAbort
    intro _; apply support_hs_ite; · intro _; hs_ret_abort hAbort
    intro _; apply support_hs_bindV_any; intro _; apply support_hs_ite; · intro _; hs_ret_abort hAbort
    intro _; apply support_hs_caseOptV; · hs_ret_abort hAbort
    intro _; apply support_hs_caseOptV; · hs_ret_abort hAbort
    intro _; iterate 2 (apply support_hs_letV_any; intro _)
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]; intro out hout
      hs_env_simpa (recvTailC_preserves S Q false (Γ₁ := authStateTy :: Δ) .vz x _ _ _ _ (by hs_env_simpa (hb))
          (by hs_env_simpa (hRoQ)) (by hs_env_simpa (hRtQ)) out hout)
    · simp only [↓reduceIte]; apply support_hs_caseOptV; · hs_ret_abort hAbort
      intro _; apply support_hs_ite; · intro _; hs_ret_abort hAbort
      intro _ out hout
      hs_env_simpa (recvTailC_preserves S Q true (Γ₁ := authStateTy :: Δ) .vz x _ _ _ _ (by hs_env_simpa (hb))
          (by hs_env_simpa (hRoQ)) (by hs_env_simpa (hRtQ)) out hout)
  unfold onBase; apply support_hs_bindV; intro r0 hr0
  rw [hs_letV_eval] at hr0
  rcases hRecvB r0 hr0 with ⟨hB, hRoS, hRtS, hSpks⟩
  apply support_hs_ret
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
  exact ⟨hB, hRoS, hRtS, hSpks, trivial, trivial⟩

private theorem shcrAcceptKB_fuel_eq (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRoK : (valRoCache (env.get (h₁.wk s)).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache (env.get (h₁.wk s)).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk s x).eval env =
      (shcrAcceptB S b.q_total opk s x).eval env := by
  have hOnQ := AuthKindFuels.K_on_le_q_total S b; have hRoQ := AuthKindFuels.K_ro_le_q_total S b
  have hOnBase : (onBase s fun g => recvKB S (AuthKindFuels.ofBudget S b).K_on
      (AuthKindFuels.ofBudget S b).K_ro opk g x).eval env =
      (onBase s fun g => recvB S b.q_total opk g x).eval env := by
    unfold onBase; refine hs_bindV_congr ?_ fun _ => rfl; rw [hs_letV_eval, hs_letV_eval]
    exact recvKB_fuel_eq S b opk .vz x (.cons (env.get
        (h₁.wk s)).1 env) (by hs_env_simpa (hb)) hOnK (by hs_env_simpa (hRoK)) (by hs_env_simpa (hRtK))
  unfold shcrAcceptKB shcrAcceptB; rw [hs_bindV_eval, hs_bindV_eval, hOnBase]
  refine bind_congr_support _ _ _ fun r hr => ?_
  have hSpkOn : r.2.1.2.2.2.1.length ≤ (AuthKindFuels.ofBudget S b).K_on :=
    (onBase_recvB_preserves S b.q_total opk s x env hb (Nat.le_trans hRoK hRoQ)
        (Nat.le_trans hRtK hRoQ) r hr).2.2.2.1 ▸ Nat.le_trans hb.spkBundles_le hOnK
  refine hs_letV_congr rfl fun _ => hs_caseOptV_congr (hs_eFind_eq _ _ _ _ _ ?_ (Nat.le_trans ?_ hOnQ)) rfl fun _ => rfl
  all_goals simpa only [v, stSpks, scBase, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ,
      env_cons_get_zero] using hSpkOn

private theorem shcrAcceptB_preserves_c0 (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hRoQ : (valRoCache (env.get (h₁.wk s)).1).length ≤ Q)
    (hRtQ : (valRootRoCache (env.get (h₁.wk s)).1).length ≤ Q)
    (hIR : (env.get (h₁.wk s)).2.2.2.2.2.1.length ≤ n) (hRR : (env.get (h₁.wk s)).2.2.2.2.2.2.1.length ≤ n) :
    ∀ rs ∈ support ((shcrAcceptB S Q opk s x).eval env),
      AuthBaseValOnlineBounded (n + 1) rs.2.1 ∧ CacheStepAtMostOne (valRoCache (env.get
          (h₁.wk s)).1) (valRoCache rs.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache rs.2.1) ∧
      rs.2.2.2.2.2.2.1.length ≤ n + 1 ∧ rs.2.2.2.2.2.2.2.1.length ≤ n + 1 := by
  unfold shcrAcceptB; apply support_hs_bindV; intro r hr
  rcases onBase_recvB_preserves S Q opk s x env hb hRoQ hRtQ r hr with ⟨hB, hRoS, hRtS, _, hIREq, hRREq⟩
  have hRetR : AuthBaseValOnlineBounded (n + 1) r.2.1 ∧ CacheStepAtMostOne (valRoCache (env.get
      (h₁.wk s)).1) (valRoCache r.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache r.2.1) ∧
      r.2.2.2.2.2.2.1.length ≤ n + 1 ∧ r.2.2.2.2.2.2.2.1.length ≤ n + 1 :=
    ⟨hB, hRoS, hRtS,
        by rw [hIREq]; exact Nat.le_trans hIR (Nat.le_succ n), by rw [hRREq]; exact Nat.le_trans hRR (Nat.le_succ n)⟩
  apply support_hs_letV_any; intro _; apply support_hs_caseOptV; · hs_ret_abort hRetR
  intro _; apply support_hs_bindV_any; intro _; apply support_hs_caseOptV; · hs_ret_abort hRetR
  intro _
  apply support_hs_ret
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero, List.length_cons]
  exact ⟨hB, hRoS, hRtS,
      by rw [hIREq]; exact Nat.le_trans hIR (Nat.le_succ n), by rw [hRREq]; exact Nat.succ_le_succ hRR⟩

private theorem tryPauseC_fuel_eq (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hn : n ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (tryPauseC S (AuthKindFuels.ofBudget S b).K_on opk s x).eval env = (tryPauseC S b.q_total opk s x).eval env := by
  unfold tryPauseC; refine hs_ite_congr rfl rfl (hs_letV_congr_eq rfl fun st hst => ?_)
  have hbSt : AuthBaseValOnlineBounded n st := hst ▸ hb
  exact hs_bindV_congr (preCheckC_fuel_eq S b opk (Var.zero : Var (authStateTy :: Δ) authStateTy) x
      (.cons st env) hbSt hn) fun _ =>
    hs_caseOptV_congr rfl rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_bindV_congr (checkSigsC_fuel_eq S b (Γ₁ := authStateTy :: Δ) .zero .zero _ hbSt hn) fun _ => rfl

private theorem shcrSendKC_fuel_eq (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRoK : (valRoCache (env.get (h₁.wk s)).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache (env.get (h₁.wk s)).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (shcrSendKC S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro opk s x).eval env = (shcrSendC S b.q_total opk s x).eval env := by
  let F := AuthKindFuels.ofBudget S b
  have hOnQ := Nat.le_trans hOnK (AuthKindFuels.K_on_le_q_total S b)
  have hRoQ := Nat.le_trans hRoK (AuthKindFuels.K_ro_le_q_total S b)
  have hRtQ := Nat.le_trans hRtK (AuthKindFuels.K_ro_le_q_total S b)
  unfold shcrSendKC shcrSendC; refine hs_ite_congr rfl rfl (hs_letV_congr_eq rfl fun st hst => ?_)
  have hbSt : AuthBaseValOnlineBounded n st := hst ▸ hb
  exact hs_bindV_congr (preCheckC_fuel_eq S b opk (Γ₁ := authStateTy :: Δ) .zero x (.cons st env) hbSt hOnK) fun _ =>
    hs_caseOptV_congr rfl rfl fun _ => hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ =>
    hs_bindV_congr rfl fun _ => hs_bindV_congr rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_bindV_congr (checkSigsC_fuel_eq S b (Γ₁ := authStateTy :: Δ) .zero .zero _ hbSt hOnK) fun _ =>
    hs_ite_congr rfl rfl (hs_bindV_congr rfl fun _ => hs_caseOptV_congr rfl rfl fun _ => hs_letV_congr rfl fun _ =>
    hs_bindV_congr (shcrFinishSendKC_fuel_eq F.K_on F.K_ro b.q_total (Γ₁ := authStateTy :: Δ)
        (Γ₂ := pauseTy :: .opt pauseTy :: authStateTy :: Δ) .zero .zero .zero .zero _
      hbSt hOnK hOnQ (hst ▸ hRoK) (hst ▸ hRoQ) (hst ▸ hRtK) (hst ▸ hRtQ)) fun _ => rfl)

set_option maxHeartbeats 600000 in
private theorem shcrSendC_preserves (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ} {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hRoQ : (valRoCache (env.get (h₁.wk s)).1).length ≤ Q)
    (hRtQ : (valRootRoCache (env.get (h₁.wk s)).1).length ≤ Q)
    (hIR : (env.get (h₁.wk s)).2.2.2.2.2.1.length ≤ n) (hRR : (env.get (h₁.wk s)).2.2.2.2.2.2.1.length ≤ n) :
    ∀ rs ∈ support ((shcrSendC S Q opk s x).eval env),
      AuthBaseValOnlineBounded (n + 1) rs.2.1 ∧ CacheStepAtMostOne (valRoCache (env.get
          (h₁.wk s)).1) (valRoCache rs.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk s)).1) (valRootRoCache rs.2.1) ∧
      rs.2.2.2.2.2.2.1.length ≤ n + 1 ∧ rs.2.2.2.2.2.2.2.1.length ≤ n + 1 := by
  set s0 := env.get (h₁.wk s)
  have hNoop : AuthBaseValOnlineBounded (n + 1) s0.1 ∧ CacheStepAtMostOne (valRoCache s0.1) (valRoCache s0.1) ∧
      CacheStepAtMostOne (valRootRoCache s0.1) (valRootRoCache s0.1) ∧ s0.2.2.2.2.2.1.length ≤ n + 1 ∧
        s0.2.2.2.2.2.2.1.length ≤ n + 1 :=
    ⟨hb.mono (Nat.le_succ n), CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _, Nat.le_trans hIR (Nat.le_succ n),
        Nat.le_trans hRR (Nat.le_succ n)⟩
  unfold shcrSendC
  refine support_hs_ite (fun _ => support_hs_ret hNoop) fun _ => support_hs_letV fun st hst =>
    support_hs_bindV_any fun _ => support_hs_caseOptV (support_hs_ret hNoop) fun _ =>
    support_hs_bindV_any fun _ => support_hs_bindV_any fun _ => support_hs_bindV_any fun _ => support_hs_bindV_any fun _ =>
    support_hs_letV_any fun _ => support_hs_bindV_any fun _ => support_hs_ite (fun _ => support_hs_ret hNoop) fun _ =>
    support_hs_bindV_any fun _ => support_hs_caseOptV (support_hs_ret hNoop) fun _ => support_hs_letV_any fun _ =>
    support_hs_bindV fun out hout => ?_
  have hst' : st = (env.get (h₁.wk s)).1 := hst
  have hFin := finishC_preserves Q (Γ₁ := authStateTy :: Δ) (Γ₂ := pauseTy :: .opt pauseTy :: authStateTy :: Δ) .zero .zero .zero .zero _
    (hst' ▸ hb) (hst' ▸ hRoQ) (hst' ▸ hRtQ) out hout
  unfold shcrFinC
  intro y hy
  rw [hs_letV_eval, hs_caseOptV_eval] at hy
  simp only [v, Comp.eval, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero] at hy ⊢
  cases hopt : out.2 with
  | none =>
      rw [hopt] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hNoop
  | some b' =>
      rw [hopt] at hy hFin; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
      rcases hFin with ⟨hb', hRoS, hRtS⟩
      exact ⟨hb', hst' ▸ hRoS, hst' ▸ hRtS, Nat.succ_le_succ hIR, Nat.le_trans hRR (Nat.le_succ n)⟩

private theorem hs_caseSumV_inl_eval {Δ : List PT} {A B R : PT} (e : E Δ (.sum A B))
    (kl : Var (A :: Δ) A → CP (A :: Δ) R) (kr : Var (B :: Δ) B → CP
        (B :: Δ) R) {env : Env Δ} {a : A.denote} (he : e.eval env = .inl a) :
    (caseSumV e kl kr).eval env = (kl .zero).eval (.cons a env) := by simp only [caseSumV, Comp.eval, he]

private theorem hs_caseSumV_inr_eval {Δ : List PT} {A B R : PT} (e : E Δ (.sum A B))
    (kl : Var (A :: Δ) A → CP (A :: Δ) R) (kr : Var (B :: Δ) B → CP
        (B :: Δ) R) {env : Env Δ} {b : B.denote} (he : e.eval env = .inr b) :
    (caseSumV e kl kr).eval env = (kr .zero).eval (.cons b env) := by simp only [caseSumV, Comp.eval, he]

private theorem tryPauseC_env_eq (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (sendQTy :: Δ)] (env : Env (sendQTy :: Δ)) :
    (tryPauseC S K opk s (Var.zero : Var (sendQTy :: Δ) _)).eval env =
      (tryPauseC S K opk (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval (.cons (env.get .zero) (.cons
          (env.get (h₁.wk s)) .nil)) := by
  cases opk with
  | false =>
    exact arm2_wk_eval_base (tryPauseC S K false (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz) s rfl
  | true =>
    exact arm2_wk_eval_base (tryPauseC S K true (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz) s rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem shcrSendC_env_eq (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (sendQTy :: Δ)] (env : Env (sendQTy :: Δ)) :
    (shcrSendC S K opk s (Var.zero : Var (sendQTy :: Δ) _)).eval env =
      (shcrSendC S K opk (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval
        (Env.cons (t := sendQTy) (env.get .zero) (Env.cons (t := shcrStTy) (env.get (h₁.wk s)) .nil)) := by
  cases opk with
  | false =>
    exact arm2_wk_eval_base (shcrSendC S K false (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz) s rfl
  | true =>
    exact arm2_wk_eval_base (shcrSendC S K true (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz) s rfl

set_option maxRecDepth 4096 in
private theorem shcrAcceptB_env_eq (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (recvQTy :: Δ)] (env : Env (recvQTy :: Δ)) :
    (shcrAcceptB S K opk s (Var.zero : Var (recvQTy :: Δ) _)).eval env =
      (shcrAcceptB S K opk (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) .vz .vz).eval
        (Env.cons (t := recvQTy) (env.get .zero) (Env.cons (t := shcrStTy) (env.get (h₁.wk s)) .nil)) := by
  cases opk with
  | false =>
    exact arm2_wk_eval_base (shcrAcceptB S K false (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) .vz .vz) s rfl
  | true =>
    exact arm2_wk_eval_base (shcrAcceptB S K true (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) .vz .vz) s rfl

private theorem onBase_initPrin1KeyB_env_eq (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (.nat :: Δ)] (env : Env (.nat :: Δ)) :
    (onBase s fun g => initPrin1KeyB K g (Var.zero : Var (.nat :: Δ) .nat)).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [.nat, shcrStTy]) .vz fun g =>
        initPrin1KeyB K g (Var.zero : Var [.nat, shcrStTy] .nat)).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := .nat) (onBase (Γ₁ := [shcrStTy]) (Δ := [.nat, shcrStTy]) .vz fun g =>
    initPrin1KeyB K g (Var.zero : Var [.nat, shcrStTy] .nat)) s rfl

private theorem onBase_corruptB_env_eq (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (.nat :: Δ)] (env : Env (.nat :: Δ)) :
    (onBase s fun g => corruptB K g (Var.zero : Var (.nat :: Δ) .nat)).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [.nat, shcrStTy]) .vz fun g =>
        corruptB K g (Var.zero : Var [.nat, shcrStTy] .nat)).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := .nat) (onBase (Γ₁ := [shcrStTy]) (Δ := [.nat, shcrStTy]) .vz fun g =>
    corruptB K g (Var.zero : Var [.nat, shcrStTy] .nat)) s rfl

private theorem shcrGenSpkB_env_eq (S : Setup) (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (.prod .nat .nat :: Δ)] (env : Env (.prod .nat .nat :: Δ)) :
    (shcrGenSpkB S K s (Var.zero : Var (.prod .nat .nat :: Δ) _)).eval env =
      (shcrGenSpkB S K (Γ₁ := [shcrStTy]) (Γ₂ := [.prod .nat .nat, shcrStTy]) .vz .vz).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := .prod .nat .nat)
    (shcrGenSpkB S K (Γ₁ := [shcrStTy]) (Γ₂ := [.prod .nat .nat, shcrStTy]) .vz .vz) s rfl

private theorem onBase_genOpkB_env_eq (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (.prod .nat (.prod .nat .nat) :: Δ)] (env : Env (.prod .nat (.prod .nat .nat) :: Δ)) :
    (onBase s fun g => genOpkB K g (Var.zero : Var (.prod .nat (.prod .nat .nat) :: Δ) _)).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [.prod .nat (.prod .nat .nat), shcrStTy]) .vz fun g =>
        genOpkB K g (Var.zero : Var [.prod .nat (.prod .nat .nat), shcrStTy] _)).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := .prod .nat (.prod .nat .nat))
    (onBase (Γ₁ := [shcrStTy]) (Δ := [.prod .nat (.prod .nat .nat), shcrStTy]) .vz fun g =>
      genOpkB K g (Var.zero : Var [.prod .nat (.prod .nat .nat), shcrStTy] _)) s rfl

private theorem onBase_roB_env_eq (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (B 192 :: Δ)] (env : Env (B 192 :: Δ)) :
    (onBase s fun g => roB K g (Var.zero : Var (B 192 :: Δ) (B 192))).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [B 192, shcrStTy]) .vz fun g =>
        roB K g (Var.zero : Var [B 192, shcrStTy] (B 192))).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := B 192) (onBase (Γ₁ := [shcrStTy]) (Δ := [B 192, shcrStTy]) .vz fun g =>
    roB K g (Var.zero : Var [B 192, shcrStTy] (B 192))) s rfl

private theorem onBase_roRootB_env_eq (K : ℕ) {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (.prod (B 32) (B 32) :: Δ)] (env : Env (.prod (B 32) (B 32) :: Δ)) :
    (onBase s fun g => roRootB K g (Var.zero : Var (.prod (B 32) (B 32) :: Δ) _)).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [.prod (B 32) (B 32), shcrStTy]) .vz fun g =>
        roRootB K g (Var.zero : Var [.prod (B 32) (B 32), shcrStTy] _)).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := .prod (B 32) (B 32))
    (onBase (Γ₁ := [shcrStTy]) (Δ := [.prod (B 32) (B 32), shcrStTy]) .vz fun g =>
      roRootB K g (Var.zero : Var [.prod (B 32) (B 32), shcrStTy] _)) s rfl

private theorem onBase_registerB_env_eq {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (B 32 :: Δ)] (env : Env (B 32 :: Δ)) :
    (onBase s fun g => registerB g (Var.zero : Var (B 32 :: Δ) (B 32))).eval env =
      (onBase (Γ₁ := [shcrStTy]) (Δ := [B 32, shcrStTy]) .vz fun g =>
        registerB g (Var.zero : Var [B 32, shcrStTy] (B 32))).eval
        (.cons (env.get .zero) (.cons (env.get (h₁.wk s)) .nil)) :=
  arm2_wk_eval_base (P := B 32) (onBase (Γ₁ := [shcrStTy]) (Δ := [B 32, shcrStTy]) .vz fun g =>
    registerB g (Var.zero : Var [B 32, shcrStTy] (B 32))) s rfl

local macro "peel_shcr_post_lhs" : tactic => `(tactic| (conv_lhs => dsimp only [shcrPost1KeyC]; (repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]); (try rw [hs_caseSumV_inl_eval _ _ _ rfl])))
local macro "peel_shcr_post_both" : tactic => `(tactic| (
  conv_lhs => dsimp only [shcrPost1KeyC]; (repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]); (try rw [hs_caseSumV_inl_eval _ _ _ rfl])
  conv_rhs => dsimp only [shcrPost1KeyC]; (repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]); (try rw [hs_caseSumV_inl_eval _ _ _ rfl])))

private theorem shcrPost1KeyC_wk_eval (S : Setup) (K : ℕ) (p :
    (Ty.opt pauseTy).denote) (s0 : shcrStTy.denote) (t : AuthQuery S) :
    (shcrPost1KeyC S K (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := .opt pauseTy :: [shcrStTy,
        authQueryTy]) .vz .vz).eval
        (.cons p (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil))) =
      (shcrPost1KeyC S K (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy,
          authQueryTy]) .vz .vz).eval
        (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) := by
  let Γs := [shcrStTy, authQueryTy]
  cases t <;> peel_shcr_post_both
  · rw [onBase_initPrin1KeyB_env_eq K (Γ₁ := Γs) .vz, onBase_initPrin1KeyB_env_eq K (Γ₁ := Γs) .vz]; rfl
  · rw [onBase_corruptB_env_eq K (Γ₁ := Γs) .vz, onBase_corruptB_env_eq K (Γ₁ := Γs) .vz]; rfl
  · rw [shcrGenSpkB_env_eq S K (Γ₁ := Γs) .vz, shcrGenSpkB_env_eq S K (Γ₁ := Γs) .vz]; rfl
  · rw [onBase_genOpkB_env_eq K (Γ₁ := Γs) .vz, onBase_genOpkB_env_eq K (Γ₁ := Γs) .vz]; rfl
  · rw [shcrSendC_env_eq S K true (Γ₁ := Γs) .vz, shcrSendC_env_eq S K true (Γ₁ := Γs) .vz]; rfl
  · rw [shcrSendC_env_eq S K false (Γ₁ := Γs) .vz, shcrSendC_env_eq S K false (Γ₁ := Γs) .vz]; rfl
  · rw [shcrAcceptB_env_eq S K true (Γ₁ := Γs) .vz, shcrAcceptB_env_eq S K true (Γ₁ := Γs) .vz]; rfl
  · rw [shcrAcceptB_env_eq S K false (Γ₁ := Γs) .vz, shcrAcceptB_env_eq S K false (Γ₁ := Γs) .vz]; rfl
  · rw [onBase_roB_env_eq K (Γ₁ := Γs) .vz, onBase_roB_env_eq K (Γ₁ := Γs) .vz]; rfl
  · rw [onBase_roRootB_env_eq K (Γ₁ := Γs) .vz, onBase_roRootB_env_eq K (Γ₁ := Γs) .vz]; rfl
  · rfl
  · rw [onBase_registerB_env_eq (Γ₁ := Γs) .vz, onBase_registerB_env_eq (Γ₁ := Γs) .vz]; rfl

private theorem shcrBaseArmC_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) (xL : arg.denote)
    (stepK stepRef : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hFuel : (stepK (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
        (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1).1 (.cons ((projVal shcrStTy s'.1).1, xL) .nil))) =
      (stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
          (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1).1 (.cons ((projVal shcrStTy s'.1).1, xL) .nil))))
    (hWk : (stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
        (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1).1 (.cons ((projVal shcrStTy s'.1).1, xL) .nil))) =
      (stepRef (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy]) (Δ := [authStateTy, arg,
          shcrStTy]) .zero .zero).eval
        (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) xL (Env.cons (t := shcrStTy)
            (projVal shcrStTy s'.1) .nil))))
    (hPres : ∀ r ∈ support ((stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy,
        .prod authStateTy arg]) (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1).1 (.cons ((projVal shcrStTy s'.1).1, xL) .nil)))),
      AuthBaseValOnlineBounded (c 0 + 1) r.2 ∧ valRoCache r.2 = valRoCache (projVal shcrStTy s'.1).1 ∧
        valRootRoCache r.2 = valRootRoCache (projVal shcrStTy s'.1).1) :
    let ρ_arm : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] := .cons (embedVal arg xL) (.cons s' (.cons
        ((authCodec S).qenc t) .nil))
    let env_old : Env [arg, shcrStTy] := Env.cons (t := arg) xL (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil)
    Prod.map id forgetShcr <$> (shcrBaseArmC (S := S) (fun st x => stepK st x)).eval ρ_arm =
      embedVal SCS <$> (onBase (Γ₁ := [shcrStTy]) .vz (fun g => stepRef g (Var.zero : Var [arg,
          shcrStTy] arg))).eval env_old ∧
    ∀ p ∈ support ((shcrBaseArmC (S := S) (fun st x => stepK st x)).eval ρ_arm), AuthShcrInv S b (bumpPred
        (authSimPred S) c t) p.2 := by
  intro ρ_arm env_old; let s0 := projVal shcrStTy s'.1
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := by rw [hs1]; rfl
  have hs1_2 : s'.1.2 = (embedVal shcrStTy s0).2 := by rw [hs1]
  have hArgProj : projVal (.prod authStateTy arg) ((Expr.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps [embedTy arg,
      authShcrShadowStTy, (authCodec S).Q] _).eval ρ_arm) = (s0.1, xL) := by
    change (projVal authStateTy s'.1.1, projVal arg (embedVal arg xL)) = _
    rw [hs1_1, projVal_embedVal, projVal_embedVal]
  have hLift : (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var
      (.succ .zero))) fun x => stepK st x) (.pair (.fst (.fst .v1)) .v0)).eval ρ_arm =
      embedVal RS <$> (stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy,
          .prod authStateTy arg]) (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval (.cons xL
              (.cons s0.1 (Env.cons (t := .prod authStateTy arg) (s0.1, xL) .nil))) := by
    rw [liftAuthPrim1_eval, hArgProj]; apply congrArg (embedVal RS <$> ·); rw [hs_letV_eval, hs_letV_eval]; exact hFuel
  have hArm : (shcrBaseArmC (S := S) (fun st x => stepK st x)).eval ρ_arm =
      (embedVal RS <$> (stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy,
          .prod authStateTy arg]) (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval (.cons xL
              (.cons s0.1 (Env.cons (t := .prod authStateTy arg) (s0.1, xL) .nil)))) >>=
      fun rs => pure ((rs.1, ((rs.2, s'.1.2), s'.2)) : (Ty.prod (authCodec S).R authShcrShadowStTy).denote) := by
    change (liftAuthPrim1 _ _).eval ρ_arm >>= _ = _; rw [hLift]; rfl
  have hOnBase : (onBase (Γ₁ := [shcrStTy]) .vz (fun g => stepRef g (Var.zero : Var [arg,
      shcrStTy] arg))).eval env_old =
      (stepRef (Γ₁ := [authStateTy, .prod authStateTy arg]) (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
          (Δ := [arg, authStateTy, .prod authStateTy arg]) .zero .zero).eval (.cons xL (.cons s0.1 (Env.cons
              (t := .prod authStateTy arg) (s0.1, xL) .nil))) >>=
      fun r => pure ((r.1, (r.2, s0.2)) : SCS.denote) := by
    unfold onBase; rw [hs_bindV_eval, hs_letV_eval]
    dsimp only [s0, env_old, scBase, v, Expr.eval, Env.get, Var.vz, ext_step_wk, ext_refl_wk, env_cons_get_succ,
        env_cons_get_zero]
    rw [← hWk]
    rfl
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c t).1 hOn hNotRo hNotRt
  refine ⟨by rw [hArm, hOnBase]; erw [bind_map_left, map_bind, map_bind]; exact OracleComp.bind_congr_of_forall_mem_support _ fun r _ => by rw [map_pure, map_pure]; exact congrArg pure (Prod.ext rfl (Prod.ext rfl hs1_2)), fun p hp => ?_⟩
  rw [hArm] at hp; erw [bind_map_left, mem_support_bind_iff] at hp; rcases hp with ⟨r, hr,
      hp'⟩; erw [mem_support_pure_iff] at hp'; subst hp'
  obtain ⟨hb1, hRoEq, hRtEq⟩ := hPres r hr
  have hRoA : atomRoCache (embedVal authStateTy r.2) = atomRoCache s'.1.1 := by
    rw [hs1_1, atomRoCache_embedVal, atomRoCache_embedVal, hRoEq]
  have hRtA : atomRootRoCache (embedVal authStateTy r.2) = atomRootRoCache s'.1.1 := by
    rw [hs1_1, atomRootRoCache_embedVal, atomRootRoCache_embedVal, hRtEq]
  refine ⟨hInv.counter_inv.bump t hroom, ?_⟩; rw [hc0, hc1, hc2]
  exact ⟨⟨(AuthBaseAtomOnlineBounded.iff_embedVal r.2).mpr hb1,
      by change (atomRoCache (embedVal authStateTy r.2)).length ≤ _; rw [hRoA]; exact Nat.le_trans hInv.shadow_ok.base_ok.ro_len_le (by omega),
    by change (atomRootRoCache (embedVal authStateTy r.2)).length ≤ _; rw [hRtA]; exact Nat.le_trans hInv.shadow_ok.base_ok.root_len_le (by omega),
    RoBothShadowRel.of_cache_eq hInv.shadow_ok.base_ok.ro_shadow hRoA hRtA⟩,
    Nat.le_trans hInv.shadow_ok.ir_le (Nat.le_succ _), Nat.le_trans hInv.shadow_ok.rr_le (Nat.le_succ _)⟩

private theorem shcrGenSpk_sim (S : Setup) (b : QueryBudget) (c : Fin 4 →
  ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (xL : (Ty.prod .nat .nat).denote) (hroom : ∀ k, authSimPred S k t →
      c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t) :
    let F := AuthKindFuels.ofBudget S b
    let ρ_arm : Env [.prod .nat .nat, authShcrShadowStTy, (authCodec S).Q] := .cons xL (.cons s' (.cons
        ((authCodec S).qenc t) .nil))
    let env_old : Env [.prod .nat .nat, shcrStTy] := Env.cons (t := .prod .nat .nat) xL (Env.cons (t := shcrStTy)
        (projVal shcrStTy s'.1) .nil)
    let arm : CA [.prod .nat .nat, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy) :=
      .bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var
          (.succ .zero))) fun x => shcrGenSpkB S F.K_on s x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))
    Prod.map id forgetShcr <$> arm.eval ρ_arm = embedVal SCS <$> (shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy])
        (Γ₂ := [.prod .nat .nat, shcrStTy]) .vz .vz).eval env_old ∧
    ∀ p ∈ support (arm.eval ρ_arm), AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  intro F ρ_arm env_old arm; let s0 := projVal shcrStTy s'.1
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := by rw [hs1]; rfl
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hK : c 0 ≤ F.K_on := Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds hOn hroom).1
  have hQ : c 0 ≤ b.q_total := Nat.le_trans hK (AuthKindFuels.K_on_le_q_total S b)
  let env_in : Env [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)] := .cons xL (.cons s0 (.cons (s0,
      xL) .nil))
  have hGenFuel : ∀ {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (x : Var Γ₂
      (.prod .nat .nat)) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ),
      AuthBaseValOnlineBounded (c 0) (env.get
          (h₁.wk st)) → (genSpkB F.K_on st x).eval env = (genSpkB b.q_total st x).eval env := by
    intro Γ₁ Γ₂ Δ st x h₁ _ env hb
    have hSK := List.take_of_length_le (Nat.le_trans hb.spkBundles_le hK)
    have hSQ := List.take_of_length_le (Nat.le_trans hb.spkBundles_le hQ)
    have hPK := List.take_of_length_le (Nat.le_trans hb.principals_le hK)
    have hPQ := List.take_of_length_le (Nat.le_trans hb.principals_le hQ)
    simp only [genSpkB, Comp.iteC, caseOptV, Comp.caseOptC, eAny, Expr.anyBounded, eFind, Expr.findBounded, stSpks,
        stPrin, v, Comp.eval, Expr.eval, hSK, hSQ, hPK, hPQ]
  have hFuel : (shcrGenSpkB S F.K_on (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) (Γ₂ := [.prod .nat .nat,
      shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero .zero).eval env_in =
      (shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) (Γ₂ := [.prod .nat .nat, shcrStTy,
          .prod shcrStTy (.prod .nat .nat)]) .zero .zero).eval env_in := by
    unfold shcrGenSpkB; apply hs_caseOptV_congr rfl
    · unfold onBase; exact hs_bindV_congr (hs_letV_congr_eq rfl fun g hg => hGenFuel .zero _ _
          (hg.symm ▸ hb0)) fun _ => rfl
    · intro bPair; apply hs_ite_congr rfl
      · unfold onBase; exact hs_bindV_congr (hs_letV_congr_eq rfl fun g hg => hGenFuel .zero _ _
            (hg.symm ▸ hb0)) fun _ => rfl
      · exact hs_ite_congr (hs_eAny_eq _ _ _ _ _ (Nat.le_trans hb0.spkBundles_le hK)
            (Nat.le_trans hb0.spkBundles_le hQ)) rfl
          (hs_caseOptV_congr (hs_eFind_eq _ _ _ _ _ (Nat.le_trans hb0.principals_le hK)
              (Nat.le_trans hb0.principals_le hQ)) rfl fun _ => rfl)
  have hWk : (shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) (Γ₂ := [.prod .nat .nat,
      shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero .zero).eval env_in =
      (shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy]) (Γ₂ := [.prod .nat .nat, shcrStTy]) .vz .vz).eval env_old :=
    shcrGenSpkB_env_eq S b.q_total .zero env_in
  have hArm : arm.eval ρ_arm =
      (embedVal SCS <$> (shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)])
          (Γ₂ := [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero .zero).eval env_in) >>=
      fun rs => pure ((rs.1, (rs.2, s'.2)) : (Ty.prod (authCodec S).R authShcrShadowStTy).denote) := by
    change (liftAuthPrim1 _ _).eval ρ_arm >>= _ = _
    rw [liftAuthPrim1_eval]
    apply congrArg (· >>= _)
    apply congrArg (embedVal SCS <$> ·)
    rw [hs_letV_eval, hs_letV_eval]
    exact hFuel
  have hPres : ∀ r ∈ support ((shcrGenSpkB S b.q_total (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)])
      (Γ₂ := [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero .zero).eval env_in),
      AuthBaseValOnlineBounded (c 0 + 1) r.2.1 ∧ valRoCache r.2.1 = valRoCache s0.1 ∧ valRootRoCache r.2.1 = valRootRoCache s0.1 ∧ r.2.2 = s0.2 := by
    have hOB : ∀ {Δ' : List PT} (s : Var [shcrStTy,
        .prod shcrStTy (.prod .nat .nat)] shcrStTy) (x : Var [.prod .nat .nat, shcrStTy,
            .prod shcrStTy (.prod .nat .nat)] (.prod .nat .nat))
        [h₁ : Ext [shcrStTy, .prod shcrStTy (.prod .nat .nat)] Δ'] [h₂ : Ext [.prod .nat .nat, shcrStTy,
            .prod shcrStTy (.prod .nat .nat)] Δ'] (env : Env Δ'), env.get (h₁.wk s) = s0 →
        ∀ r ∈ support ((onBase s fun g => genSpkB b.q_total g x).eval env),
        AuthBaseValOnlineBounded (c 0 + 1) r.2.1 ∧ valRoCache r.2.1 = valRoCache s0.1 ∧ valRootRoCache r.2.1 = valRootRoCache s0.1 ∧ r.2.2 = s0.2 := by
      intro Δ' s x h₁ h₂ env hs
      unfold onBase; refine support_hs_bindV fun rsOut hrsOut => support_hs_ret ?_
      rw [hs_letV_eval] at hrsOut; have hS : (scBase (v s)).eval env = s0.1 := by simp [v, Expr.eval, hs]
      rw [hS] at hrsOut
      obtain ⟨hb1, hRo, hRt⟩ :=
        genSpkB_preserves_online_ro b.q_total (Γ₁ := authStateTy :: _) .zero x (.cons s0.1 env) hb0 rsOut hrsOut
      simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero, hs] using
        (⟨hb1, hRo, hRt, rfl⟩ : AuthBaseValOnlineBounded (c 0 + 1) rsOut.2 ∧ valRoCache rsOut.2 = valRoCache s0.1 ∧
          valRootRoCache rsOut.2 = valRootRoCache s0.1 ∧ s0.2 = s0.2)
    unfold shcrGenSpkB
    refine support_hs_caseOptV (hOB .zero .zero env_in rfl) fun _ =>
      support_hs_ite (fun _ => hOB .zero .zero _ rfl) fun _ =>
      support_hs_ite (fun _ => support_hs_ret ⟨hb0.mono (Nat.le_succ _), rfl, rfl, rfl⟩) fun _ =>
      support_hs_caseOptV (support_hs_ret ⟨hb0.mono (Nat.le_succ _), rfl, rfl, rfl⟩) fun _ =>
      support_hs_bindV_any fun _ => support_hs_bindV_any fun _ => support_hs_bindV_any fun _ =>
      support_hs_bindV_any fun _ => support_hs_bindV_any fun _ => support_hs_bindV_any fun _ =>
      support_hs_ret (by simp only [Expr.eval, Prod.mk.eta, v, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
                         exact ⟨{ hb0.mono (Nat.le_succ _) with spkBundles_le := Nat.succ_le_succ hb0.spkBundles_le },
                             rfl, rfl, rfl⟩)
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c t).1 hOn hNotRo hNotRt
  refine ⟨by rw [hArm, ← hWk]; erw [bind_map_left, map_bind, map_eq_bind_pure_comp]; exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => by rw [map_pure]; rfl, fun p hp => ?_⟩
  rw [hArm] at hp; erw [bind_map_left, mem_support_bind_iff] at hp; rcases hp with ⟨r, hr,
      hp'⟩; erw [mem_support_pure_iff] at hp'; subst hp'
  obtain ⟨hb1, hRoEq, hRtEq, hr2Eq⟩ := hPres r hr
  have hRoA : atomRoCache (embedVal shcrStTy r.2).1 = atomRoCache s'.1.1 := by
    change atomRoCache (embedVal authStateTy r.2.1) = _; rw [hs1_1, atomRoCache_embedVal, atomRoCache_embedVal, hRoEq]
  have hRtA : atomRootRoCache (embedVal shcrStTy r.2).1 = atomRootRoCache s'.1.1 := by
    change atomRootRoCache (embedVal authStateTy r.2.1) = _
    rw [hs1_1, atomRootRoCache_embedVal, atomRootRoCache_embedVal, hRtEq]
  have hs2Eq : (embedVal shcrStTy r.2).2 = s'.1.2 := by rw [show r.2 = (r.2.1, s0.2) from Prod.ext rfl hr2Eq, hs1]; rfl
  refine ⟨hInv.counter_inv.bump t hroom, ?_⟩; rw [hc0, hc1, hc2]
  exact ⟨⟨(AuthBaseAtomOnlineBounded.iff_embedVal r.2.1).mpr hb1, by change (atomRoCache (embedVal shcrStTy r.2).1).length ≤ _; rw [hRoA]; exact Nat.le_trans hInv.shadow_ok.base_ok.ro_len_le (by omega),
    by change (atomRootRoCache (embedVal shcrStTy r.2).1).length ≤ _; rw [hRtA]; exact Nat.le_trans hInv.shadow_ok.base_ok.root_len_le (by omega),
    RoBothShadowRel.of_cache_eq hInv.shadow_ok.base_ok.ro_shadow hRoA hRtA⟩,
    by change (embedVal shcrStTy r.2).2.2.2.2.2.1.length ≤ _; rw [hs2Eq]; exact Nat.le_trans hInv.shadow_ok.ir_le (Nat.le_succ _),
    by change (embedVal shcrStTy r.2).2.2.2.2.2.2.1.length ≤ _; rw [hs2Eq]; exact Nat.le_trans hInv.shadow_ok.rr_le (Nat.le_succ _)⟩

set_option linter.constructorNameAsVariable false in
private theorem shcrRoLikeArm_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) (inp : arg.denote)
    (arm0C : CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy authBaseShadowStTy))
    (refB : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    (hroom : ∀ k, authSimPred S k t → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s')
    (hSim : let ρ_arm : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] := Env.cons (t := embedTy arg) (embedVal arg inp) (.cons s' (.cons ((authCodec S).qenc t) .nil))
      Prod.map id forgetAuthBaseShadow <$> arm0C.eval ρ_arm =
        (mapComp tlAuthPrim (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero)).eval
          (Env.cons (t := embedTy authStateTy) (shcrShadowBase s').1 (Env.cons (t := embedTy arg) (embedVal arg inp) .nil)) ∧
      ∀ r ∈ support (arm0C.eval ρ_arm), AuthBaseShadowAt S b (bumpPred (authSimPred S) c t 0)
        (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1) (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2) r.2)
    (hWk : (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero).eval (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp .nil)) =
      (refB (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy]) .zero .zero).eval (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil))))
    (hc0 : bumpPred (authSimPred S) c t 0 = c 0) :
    let ρ_arm : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] := Env.cons (t := embedTy arg) (embedVal arg inp) (.cons s' (.cons ((authCodec S).qenc t) .nil))
    let env_old : Env [arg, shcrStTy] := Env.cons (t := arg) inp (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil)
    let arm : CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy) :=
      .bind arm0C (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
    Prod.map id forgetShcr <$> arm.eval ρ_arm = embedVal SCS <$> (onBase (Γ₁ := [shcrStTy]) .vz (fun g => refB g (Var.zero : Var [arg, shcrStTy] arg))).eval env_old ∧
    ∀ p ∈ support (arm.eval ρ_arm), AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  intro ρ_arm env_old arm; let s0 := projVal shcrStTy s'.1
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := by rw [hs1]; rfl
  have hs1_2 : s'.1.2 = (embedVal shcrStTy s0).2 := by rw [hs1]
  obtain ⟨hMap, hSup⟩ := hSim
  have hLeg : Prod.map id forgetAuthBaseShadow <$> arm0C.eval ρ_arm =
      embedVal RS <$> (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero).eval (Env.cons (t := authStateTy) s0.1 (Env.cons (t := arg) inp .nil)) := by
    rw [hMap, show (Env.cons (t := embedTy authStateTy) (shcrShadowBase s').1 (Env.cons (t := embedTy arg) (embedVal arg inp) .nil)) =
      embedEnv (Env.cons (t := authStateTy) s0.1 (Env.cons (t := arg) inp .nil)) from by change Env.cons s'.1.1 _ = Env.cons (embedVal authStateTy s0.1) _; rw [hs1_1]]
    exact mapComp_tlAuthPrim_eval_embed _ _
  have hOnBase : (onBase (Γ₁ := [shcrStTy]) .vz (fun g => refB g (Var.zero : Var [arg, shcrStTy] arg))).eval env_old =
      (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero).eval (Env.cons (t := authStateTy) s0.1 (Env.cons (t := arg) inp .nil)) >>=
      fun r => pure ((r.1, (r.2, s0.2)) : SCS.denote) := by
    unfold onBase; rw [hs_bindV_eval, hs_letV_eval]
    dsimp only [s0, env_old, scBase, v, Expr.eval, Env.get, Var.vz, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]; rw [← hWk]; rfl
  have hArm : arm.eval ρ_arm = arm0C.eval ρ_arm >>= fun q => pure ((q.1, ((q.2.1, s'.1.2), q.2.2)) : (Ty.prod (authCodec S).R authShcrShadowStTy).denote) := by
    dsimp only [arm, Comp.eval]; exact congrArg (_ >>= ·) (funext fun _ => rfl)
  refine ⟨?_, fun p hp => ?_⟩
  · rw [hArm, hOnBase]
    have hLhs : Prod.map id forgetShcr <$> (arm0C.eval ρ_arm >>= fun q => pure ((q.1, ((q.2.1, s'.1.2), q.2.2)) :
        (Ty.prod (authCodec S).R authShcrShadowStTy).denote)) =
        (Prod.map id forgetAuthBaseShadow <$> arm0C.eval ρ_arm) >>= fun rs => pure ((rs.1, (rs.2, s'.1.2)) : (Ty.prod
            (authCodec S).R (embedTy shcrStTy)).denote) := by
      erw [map_bind,
          bind_map_left]; exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => by rw [map_pure]; rfl
    rw [hLhs, hLeg]; erw [bind_map_left, map_bind]
    exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => by rw [map_pure]; exact congrArg pure (Prod.ext rfl (Prod.ext rfl hs1_2))
  · rw [hArm] at hp; generalize arm0C.eval ρ_arm = m0 at hp hSup
    erw [mem_support_bind_iff] at hp; rcases hp with ⟨q, hq, hp'⟩; erw [mem_support_pure_iff] at hp'; subst hp'
    exact ⟨hInv.counter_inv.bump t hroom, hSup q hq,
        by rw [hc0]; exact hInv.shadow_ok.ir_le, by rw [hc0]; exact hInv.shadow_ok.rr_le⟩

private theorem shcrSyncArm_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) (xL : arg.denote)
    (stepK stepRef : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ shcrStTy → Var Γ₂ arg → CP Δ SCS)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hFuel : (stepK (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg]) (Δ := [arg,
        shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (.cons (projVal shcrStTy s'.1, xL) .nil))) =
      (stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg]) (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (.cons (projVal shcrStTy s'.1, xL) .nil))))
    (hWk : (stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg]) (Δ := [arg,
        shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (.cons (projVal shcrStTy s'.1, xL) .nil))) =
      (stepRef (Γ₁ := [shcrStTy]) (Γ₂ := [arg, shcrStTy]) (Δ := [arg, shcrStTy]) .vz .vz).eval (Env.cons (t := arg) xL
          (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil)))
    (hPres : ∀ rL ∈ support ((stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy,
        .prod shcrStTy arg]) (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (.cons (projVal shcrStTy s'.1, xL) .nil)))),
      AuthBaseValOnlineBounded (c 0 + 1) rL.2.1 ∧
      CacheStepAtMostOne (valRoCache (projVal shcrStTy s'.1).1) (valRoCache rL.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (projVal shcrStTy s'.1).1) (valRootRoCache rL.2.1) ∧
      rL.2.2.2.2.2.2.1.length ≤ c 0 + 1 ∧ rL.2.2.2.2.2.2.2.1.length ≤ c 0 + 1) :
    let F := AuthKindFuels.ofBudget S b
    let ρ_arm : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] := .cons (embedVal arg xL) (.cons s' (.cons
        ((authCodec S).qenc t) .nil))
    let env_old : Env [arg, shcrStTy] := Env.cons (t := arg) xL (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil)
    let arm : CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy) :=
      .bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => stepK s x)
          (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))
    Prod.map id forgetShcr <$> arm.eval ρ_arm = embedVal SCS <$> (stepRef (Γ₁ := [shcrStTy]) (Γ₂ := [arg,
        shcrStTy]) .vz .vz).eval env_old ∧
    ∀ p ∈ support (arm.eval ρ_arm), AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  intro F ρ_arm env_old arm; let s0 := projVal shcrStTy s'.1
  obtain ⟨_, hRoLen0, hRtLen0, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c t).1 hOn hNotRo hNotRt
  have hc_leg : (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => stepK s x)
      (.pair (.fst .v1) .v0)).eval ρ_arm =
      embedVal SCS <$> (stepRef (Γ₁ := [shcrStTy]) (Γ₂ := [arg, shcrStTy]) .vz .vz).eval env_old := by
    rw [liftAuthPrim1_eval, show projVal (.prod shcrStTy arg) ((Expr.pair
        (.fst .v1) .v0 : Expr pqAtomicOps [embedTy arg, authShcrShadowStTy, (authCodec S).Q] _).eval ρ_arm) = (s0,
            xL) from by
      change (projVal shcrStTy s'.1, projVal arg (embedVal arg xL)) = _; rw [projVal_embedVal]]
    apply congrArg (embedVal SCS <$> ·); rw [hs_letV_eval, hs_letV_eval]; exact hFuel.trans hWk
  exact sync_shcr_step_ok s' _ (.snd .v2) ρ_arm _ (hInv.counter_inv.bump t hroom) hInv.shadow_ok.base_ok.ro_shadow (fun _ => rfl) hc_leg fun rL hrL => by
    rw [← hWk] at hrL; obtain ⟨hb1, hRoS, hRtS, hIR1, hRR1⟩ := hPres rL hrL
    have := hRoS.length_le; have := hRtS.length_le; rw [hc0, hc1, hc2]
    exact ⟨hb1, hRoS, hRtS, by omega, by omega, hIR1, hRR1⟩

private theorem shcr_online_bounds (S : Setup) (b : QueryBudget) (c : Fin 4 →
  ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t →
      c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') (hOn : authSimPred S 0 t) :
    let F := AuthKindFuels.ofBudget S b; let s0 := projVal shcrStTy s'.1
    AuthBaseValOnlineBounded (c 0) s0.1 ∧ c 0 ≤ F.K_on ∧ (valRoCache s0.1).length ≤ F.K_ro ∧
      (valRootRoCache s0.1).length ≤ F.K_ro ∧
    (valRoCache s0.1).length ≤ b.q_total ∧ (valRootRoCache s0.1).length ≤ b.q_total ∧ s0.2.2.2.2.2.1.length ≤ c 0 ∧ s0.2.2.2.2.2.2.1.length ≤ c 0 := by
  obtain ⟨hb0, hRoLen0, hRtLen0, hIR0, hRR0⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  obtain ⟨hc0On, hcRo1, hcRt1, _⟩ := hInv.counter_inv.online_step_bounds hOn hroom
  have hRoK : (valRoCache (projVal shcrStTy s'.1).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro := by omega
  have hRtK : (valRootRoCache (projVal shcrStTy s'.1).1).length ≤ (AuthKindFuels.ofBudget S b).K_ro := by omega
  exact ⟨hb0, Nat.le_of_succ_le hc0On, hRoK, hRtK, Nat.le_trans hRoK (AuthKindFuels.K_ro_le_q_total S b),
      Nat.le_trans hRtK (AuthKindFuels.K_ro_le_q_total S b), hIR0, hRR0⟩

private theorem post_sim_congr {ι : Type} {T : OracleSpec ι} {A B C : Type} {m₁ m₂ : OracleComp T A} {n₁ n₂ : OracleComp T B}
    {f : A → C} {g : B → C} {P : A → Prop} (h : f <$> m₂ = g <$> n₂ ∧ ∀ p ∈ support m₂,
        P p) (hm : m₁ = m₂) (hn : n₁ = n₂) :
    f <$> m₁ = g <$> n₁ ∧ ∀ p ∈ support m₁, P p := by rw [hm, hn]; exact h

private theorem shcrOldAtomic_handlePost_eval (S : Setup) (b : QueryBudget) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) :
    (shcrOldAtomicProg S b).handlePost.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) =
    embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy,
        authQueryTy]) .vz .vz).eval
      (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) := by
  dsimp only [shcrOldAtomicProg, liftAuth2Stage, shcrAuth1KeyDslProg, shcrReductionAuthProg1Key]
  conv_lhs => rw [show forgetShcr s' = embedVal shcrStTy (projVal shcrStTy s'.1) from (embedVal_projVal shcrStTy s'.1).symm]
  exact liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero _ (projVal shcrStTy s'.1) t

private theorem shcrOldAtomic_handlePre_eval (S : Setup) (b : QueryBudget) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) :
    (shcrOldAtomicProg S b).handlePre.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) =
    embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy))) <$>
      (shcrPre1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy,
          authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) := by
  dsimp only [shcrOldAtomicProg, liftAuth2Stage, shcrAuth1KeyDslProg, shcrReductionAuthProg1Key]
  conv_lhs => rw [show forgetShcr s' = embedVal shcrStTy (projVal shcrStTy s'.1) from (embedVal_projVal shcrStTy s'.1).symm]
  exact liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero _ (projVal shcrStTy s'.1) t

private theorem post_sim_congr_rhs_shcr {S : Setup} {b : QueryBudget} {c : Fin 4 → ℕ} {t : AuthQuery S}
    {m : OracleComp _root_.SignalPqxdh.PrimBaseSpec ((authCodec S).R.denote × authShcrShadowStTy.denote)}
    {n₁ n₂ : OracleComp _root_.SignalPqxdh.PrimBaseSpec SCS.denote}
    (h : Prod.map id forgetShcr <$> m =
        @Functor.map (OracleComp _root_.SignalPqxdh.PrimBaseSpec) _ SCS.denote
          ((authCodec S).R.denote × (embedTy shcrStTy).denote) (embedVal SCS) n₂ ∧
      ∀ p ∈ support m, AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2)
    (hn : n₁ = n₂) :
    Prod.map id forgetShcr <$> m = embedVal SCS <$> n₁ ∧
    ∀ p ∈ support m, AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [hn]; exact h

private theorem comp_eval_eq_of_eq {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sg T} {Γ : List (Ty Sg)} {τ : Ty Sg}
    {c₁ c₂ : Comp O I Γ τ} {ρ₁ ρ₂ : Env Γ} (hc : c₁ = c₂) (hρ : ρ₁ = ρ₂) :
    c₁.eval ρ₁ = c₂.eval ρ₂ := by subst hc; subst hρ; rfl

private theorem dispatchAuthQEval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (ρ : Env Γ) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    dispatchAuthQEval (I := I) (S := S) (out := out) ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      match t with
      | .initPrin u => a1.eval (.cons (embedVal .nat u.val) ρ)
      | .corruptIK u => a2.eval (.cons (embedVal .nat u.val) ρ)
      | .genSPK u j => a3.eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => a4.eval (.cons (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val))) ρ)
      | .sendOPK u i bu m0 m1 => a5.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
      | .sendNoOPK u i bu m0 m1 => a6.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
      | .recvOPK k j o msg => a7.eval (.cons (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
      | .recvNoOPK k j l msg => a8.eval (.cons (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
      | .roQuery sec => a9.eval (.cons (embedVal (B 192) sec) ρ)
      | .roRootQuery rk dh => a10.eval (.cons (embedVal (.prod (B 32) (B 32)) (rk, dh)) ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ)
      | .registerKey sk => a12.eval (.cons (embedVal (B 32) sk) ρ) := by
  cases t <;> (dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl)

private theorem shcrAuth1KeyKindProg_handlePost_eval_match (S : Setup) (b : QueryBudget)
    (s' : authShcrShadowStTy.denote) (t : AuthQuery S) :
    (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u =>
          (shcrBaseArmC S (fun st x => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x)).eval
            (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.initPrin u)) .nil)))
      | .corruptIK u =>
          (shcrBaseArmC S (fun st x => corruptKB (AuthKindFuels.ofBudget S b) st x)).eval
            (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.corruptIK u)) .nil)))
      | .genSPK u j =>
          (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
              shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on s x) (.pair (.fst .v1) .v0))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
            CA [.prod .nat .nat, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := .prod .nat .nat) (u.val, j.val) (.cons s' (.cons ((authCodec S).qenc (.genSPK u j)) .nil)))
      | .genOPK u j o =>
          (shcrBaseArmC S (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x)).eval
            (Env.cons (t := embedTy (.prod .nat (.prod .nat .nat)))
              (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val)))
              (.cons s' (.cons ((authCodec S).qenc (.genOPK u j o)) .nil)))
      | .sendOPK u i bu m0 m1 =>
          (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
              shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
            (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
            CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
              (.cons s' (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)))
      | .sendNoOPK u i bu m0 m1 =>
          (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
              shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
            (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
            CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
              (.cons s' (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)))
      | .recvOPK k j o msg =>
          (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
              shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
            (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
            CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg))))
              (.cons s' (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil)))
      | .recvNoOPK k j l msg =>
          (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
              shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
            (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
            CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg))))
              (.cons s' (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil)))
      | .roQuery sec =>
          (Comp.bind (roBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
            CA [embedTy (B 192), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy (B 192)) (embedVal (B 192) sec)
              (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
      | .roRootQuery rk dh =>
          (Comp.bind (roRootBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
            CA [embedTy (.prod (B 32) (B 32)), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := embedTy (.prod (B 32) (B 32))) (embedVal (.prod (B 32) (B 32)) (rk, dh))
              (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
      | .revealDhSecrets =>
          (Comp.ret (AuthCoreK.aNoneAtomicE.pair .v1) :
            CA [.unit, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
            (Env.cons (t := .unit) () (.cons s' (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))
      | .registerKey sk =>
          (shcrBaseArmC S (fun st x => registerKB st x)).eval
            (Env.cons (t := embedTy (B 32)) (embedVal (B 32) sk)
              (.cons s' (.cons ((authCodec S).qenc (.registerKey sk)) .nil))) := by
  change (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) = _
  dsimp only [shcrKindHandlePostC, AuthCoreKArms.shcrSendKC, AuthCoreKArms.shcrAcceptKB]
  refine Eq.trans (dispatchAuthQ_eval_qenc (.var (.succ .zero)) _ t rfl _ _ _ _ _ _ _ _ _ _ _ _)
    (Eq.trans (dispatchAuthQEval_match _ t _ _ _ _ _ _ _ _ _ _ _ _) ?_)
  cases t <;> exact comp_eval_eq_of_eq rfl rfl

local macro "shcr_kind_post_eq" "(" _q:term ")" : tactic => `(tactic| (
  rw [shcrAuth1KeyKindProg_handlePost_eval_match]))

local macro "shcr_kind_pre_eq" "(" q:term ")" : tactic => `(tactic| (
  change (shcrKindHandlePreC _ _).eval _ = _
  dsimp only [shcrKindHandlePreC, AuthCoreKArms.shcrSendKC, AuthCoreKArms.shcrAcceptKB]
  refine Eq.trans (dispatchAuthQ_eval_qenc (.var (.succ .zero)) _ ($q) rfl _ _ _ _ _ _ _ _ _ _ _ _)
    (Eq.trans (dispatchAuthQEval_match _ ($q) _ _ _ _ _ _ _ _ _ _ _ _) ?_)
  exact comp_eval_eq_of_eq rfl rfl))

private theorem shcrSendKC_fuel_eq_cons (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ}
    (xL : sendQTy.denote) (s0 : shcrStTy.denote)
    (hb : AuthBaseValOnlineBounded n s0.1) (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRoK : (valRoCache s0.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache s0.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk
        (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
        (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil))) =
      (shcrSendC S b.q_total opk
        (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
        (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil))) :=
  shcrSendKC_fuel_eq S b opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy])
    (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
    .zero .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil))) hb hOnK hRoK hRtK

private theorem shcrSendC_env_eq_cons (S : Setup) (K : ℕ) (opk : Bool) (xL : sendQTy.denote) (s0 : shcrStTy.denote) :
    (shcrSendC S K opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
        (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil))) =
      (shcrSendC S K opk (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) (Δ := [sendQTy, shcrStTy]) .vz .vz).eval
        (Env.cons (t := sendQTy) xL (Env.cons (t := shcrStTy) s0 .nil)) :=
  (shcrSendC_env_eq S K opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) (Δ := [shcrStTy, .prod shcrStTy sendQTy])
    .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil)))).trans
    (comp_eval_eq_of_eq rfl rfl)

private theorem shcrSendC_preserves_cons (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ}
    (xL : sendQTy.denote) (s0 : shcrStTy.denote)
    (hb : AuthBaseValOnlineBounded n s0.1) (hRoQ : (valRoCache s0.1).length ≤ Q)
    (hRtQ : (valRootRoCache s0.1).length ≤ Q)
    (hIR : s0.2.2.2.2.2.1.length ≤ n) (hRR : s0.2.2.2.2.2.2.1.length ≤ n) :
    ∀ rL ∈ support ((shcrSendC S Q opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy])
        (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
        .zero .zero).eval (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil)))),
      AuthBaseValOnlineBounded (n + 1) rL.2.1 ∧
      CacheStepAtMostOne (valRoCache s0.1) (valRoCache rL.2.1) ∧
      CacheStepAtMostOne (valRootRoCache s0.1) (valRootRoCache rL.2.1) ∧
      rL.2.2.2.2.2.2.1.length ≤ n + 1 ∧ rL.2.2.2.2.2.2.2.1.length ≤ n + 1 :=
  shcrSendC_preserves S Q opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy])
    (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy])
    .zero .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, xL) .nil))) hb hRoQ hRtQ hIR hRR

private theorem shcrAcceptKB_fuel_eq_cons (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ}
    (xL : recvQTy.denote) (s0 : shcrStTy.denote)
    (hb : AuthBaseValOnlineBounded n s0.1) (hOnK : n ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRoK : (valRoCache s0.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtK : (valRootRoCache s0.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    (shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk
        (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy]) (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
        (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil))) =
      (shcrAcceptB S b.q_total opk
        (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy]) (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
        (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil))) :=
  shcrAcceptKB_fuel_eq S b opk (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy])
    (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
    .zero .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil))) hb hOnK hRoK hRtK

private theorem shcrAcceptB_env_eq_cons (S : Setup) (K : ℕ) (opk : Bool) (xL : recvQTy.denote) (s0 : shcrStTy.denote) :
    (shcrAcceptB S K opk (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy]) (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
        (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) .zero .zero).eval
        (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil))) =
      (shcrAcceptB S K opk (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) (Δ := [recvQTy, shcrStTy]) .vz .vz).eval
        (Env.cons (t := recvQTy) xL (Env.cons (t := shcrStTy) s0 .nil)) :=
  (shcrAcceptB_env_eq S K opk (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy]) (Δ := [shcrStTy, .prod shcrStTy recvQTy])
    .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil)))).trans
    (comp_eval_eq_of_eq rfl rfl)

private theorem shcrAcceptB_preserves_cons (S : Setup) (Q : ℕ) (opk : Bool) {n : ℕ}
    (xL : recvQTy.denote) (s0 : shcrStTy.denote)
    (hb : AuthBaseValOnlineBounded n s0.1) (hRoQ : (valRoCache s0.1).length ≤ Q)
    (hRtQ : (valRootRoCache s0.1).length ≤ Q)
    (hIR : s0.2.2.2.2.2.1.length ≤ n) (hRR : s0.2.2.2.2.2.2.1.length ≤ n) :
    ∀ rL ∈ support ((shcrAcceptB S Q opk (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy])
        (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
        .zero .zero).eval (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil)))),
      AuthBaseValOnlineBounded (n + 1) rL.2.1 ∧
      CacheStepAtMostOne (valRoCache s0.1) (valRoCache rL.2.1) ∧
      CacheStepAtMostOne (valRootRoCache s0.1) (valRootRoCache rL.2.1) ∧
      rL.2.2.2.2.2.2.1.length ≤ n + 1 ∧ rL.2.2.2.2.2.2.2.1.length ≤ n + 1 := by
  intro rL hrL
  exact shcrAcceptB_preserves_c0 S Q opk (Γ₁ := [shcrStTy, .prod shcrStTy recvQTy])
    (Γ₂ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]) (Δ := [recvQTy, shcrStTy, .prod shcrStTy recvQTy])
    .zero .zero (.cons xL (.cons s0 (Env.cons (t := .prod shcrStTy recvQTy) (s0, xL) .nil))) hb hRoQ hRtQ hIR hRR
    rL (by with_reducible exact hrL)

private theorem shcrPost1KeyC_eval_sendOPK (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) =
    (shcrSendC S Q true (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval
      (Env.cons (t := sendQTy) (u.val, (i.val, (bundleV bu, (m0, m1)))) (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs; exact shcrSendC_env_eq S Q true (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_sendNoOPK (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) =
    (shcrSendC S Q false (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval
      (Env.cons (t := sendQTy) (u.val, (i.val, (bundleV bu, (m0, m1)))) (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs; exact shcrSendC_env_eq S Q false (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_recvOPK (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : _root_.SignalPqxdh.PreKeyMsg) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvOPK k j o msg)) .nil)) =
    (shcrAcceptB S Q true (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) .vz .vz).eval
      (Env.cons (t := recvQTy) (k.val, (j.val, (o.val, preKeyMsgV msg))) (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs; exact shcrAcceptB_env_eq S Q true (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_recvNoOPK (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : _root_.SignalPqxdh.PreKeyMsg) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvNoOPK k j l msg)) .nil)) =
    (shcrAcceptB S Q false (Γ₁ := [shcrStTy]) (Γ₂ := [recvQTy, shcrStTy]) .vz .vz).eval
      (Env.cons (t := recvQTy) (k.val, (j.val, (l.val, preKeyMsgV msg))) (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs; exact shcrAcceptB_env_eq S Q false (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_roQuery (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roQuery sec)) .nil)) =
    (onBase (Γ₁ := [shcrStTy]) .vz fun g => roB Q g (Var.zero : Var [B 192, shcrStTy] (B 192))).eval
      (Env.cons (t := B 192) sec (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs
  exact onBase_roB_env_eq Q (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_roRootQuery (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (rk dh : _root_.SignalPqxdh.Bytes) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
    (onBase (Γ₁ := [shcrStTy]) .vz fun g => roRootB Q g (Var.zero : Var [.prod (B 32) (B 32), shcrStTy] _)).eval
      (Env.cons (t := .prod (B 32) (B 32)) (rk, dh) (Env.cons (t := shcrStTy) s0 .nil)) := by
  peel_shcr_post_lhs
  exact onBase_roRootB_env_eq Q (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcrPost1KeyC_eval_register (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote)
    (sk : _root_.SignalPqxdh.Bytes) :
    (shcrPost1KeyC S Q (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
      (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
      (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.registerKey sk)) .nil)) =
    (onBase (Γ₁ := [shcrStTy]) .vz fun g => registerB g (Var.zero : Var [B 32, shcrStTy] (B 32))).eval
      (Env.cons (t := B 32) sk (Env.cons (t := shcrStTy) s0 .nil)) := by
  conv_lhs => dsimp only [shcrPost1KeyC]; repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
  exact onBase_registerB_env_eq (Γ₁ := [shcrStTy, authQueryTy]) .vz _

private theorem shcr_hPost_initPrin (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id)
    (hroom : ∀ j, authSimPred S j (.initPrin u) → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (shcrBaseArmC S (fun st x => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.initPrin u)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.initPrin u)) .nil)) ∧
    ∀ p ∈ support ((shcrBaseArmC S (fun st x => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.initPrin u)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.initPrin u)) p.2 := by
  let Γs := [shcrStTy, authQueryTy]
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hOnK := Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds (t := .initPrin u) trivial hroom).1
  have hSim := shcrBaseArmC_sim S b (arg := .nat) c s' (.initPrin u) u.val
    (fun st x => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x) (fun st x => initPrin1KeyB b.q_total st x)
    hroom hInv trivial nofun nofun (initPrin1KeyKB_fuel_eq S b .zero .zero _ hb0 hOnK)
    (twoBaseRen_eval (initPrin1KeyB b.q_total (Γ₁ := [authStateTy, .nat]) (Γ₂ := [.nat]) (Δ := [authStateTy,
        .nat]) .zero .zero) (.succ .zero) .zero .zero (.succ .zero) _ _ rfl rfl rfl rfl)
    (initPrin1KeyB_preserves_online_ro b.q_total .zero .zero _ hb0)
  dsimp only at hSim
  with_reducible refine post_sim_congr_rhs_shcr hSim ?_
  peel_shcr_post_lhs
  exact onBase_initPrin1KeyB_env_eq b.q_total (Γ₁ := Γs) .vz _

private theorem shcr_hPost_corruptIK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id)
    (hroom : ∀ j, authSimPred S j (.corruptIK u) → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (shcrBaseArmC S (fun st x => corruptKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.corruptIK u)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.corruptIK u)) .nil)) ∧
    ∀ p ∈ support ((shcrBaseArmC S (fun st x => corruptKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy .nat) (embedVal .nat u.val) (.cons s' (.cons ((authCodec S).qenc (.corruptIK u)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.corruptIK u)) p.2 := by
  let Γs := [shcrStTy, authQueryTy]
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hOnK := Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds (t := .corruptIK u) trivial hroom).1
  have hSim := shcrBaseArmC_sim S b (arg := .nat) c s' (.corruptIK u) u.val
    (fun st x => corruptKB (AuthKindFuels.ofBudget S b) st x) (fun st x => corruptB b.q_total st x)
    hroom hInv trivial nofun nofun (corruptKB_fuel_eq S b .zero .zero _ hb0 hOnK)
    (twoBaseRen_eval (corruptB b.q_total (Γ₁ := [authStateTy, .nat]) (Γ₂ := [.nat]) (Δ := [authStateTy,
        .nat]) .zero .zero) (.succ .zero) .zero .zero (.succ .zero) _ _ rfl rfl rfl rfl)
    (fun r hr => let ⟨hbN, hRo, hRt⟩ := corruptB_preserves_online_ro b.q_total .zero .zero _ hb0 r hr; ⟨hbN.mono
        (Nat.le_succ _), hRo, hRt⟩)
  dsimp only at hSim
  with_reducible refine post_sim_congr_rhs_shcr hSim ?_
  peel_shcr_post_lhs
  exact onBase_corruptB_env_eq b.q_total (Γ₁ := Γs) .vz _

private theorem shcr_hPost_genSPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (hroom : ∀ k, authSimPred S k (.genSPK u j) → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on s x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
        CA [.prod .nat .nat, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := .prod .nat .nat) (u.val, j.val) (.cons s' (.cons ((authCodec S).qenc (.genSPK u j)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.genSPK u j)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on s x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
        CA [.prod .nat .nat, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := .prod .nat .nat) (u.val, j.val) (.cons s' (.cons ((authCodec S).qenc (.genSPK u j)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.genSPK u j)) p.2 := by
  let Γs := [shcrStTy, authQueryTy]
  have hSim := shcrGenSpk_sim S b c s' (.genSPK u j) (u.val, j.val) hroom hInv trivial nofun nofun
  dsimp only at hSim
  with_reducible refine post_sim_congr_rhs_shcr hSim ?_
  peel_shcr_post_lhs
  exact shcrGenSpkB_env_eq S b.q_total (Γ₁ := Γs) .vz _

private theorem shcr_hPost_genOPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hroom : ∀ k, authSimPred S k (.genOPK u j o) → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (shcrBaseArmC S (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy (.prod .nat (.prod .nat .nat)))
          (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val)))
          (.cons s' (.cons ((authCodec S).qenc (.genOPK u j o)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.genOPK u j o)) .nil)) ∧
    ∀ p ∈ support ((shcrBaseArmC S (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x)).eval
        (Env.cons (t := embedTy (.prod .nat (.prod .nat .nat)))
          (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val)))
          (.cons s' (.cons ((authCodec S).qenc (.genOPK u j o)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.genOPK u j o)) p.2 := by
  let Γs := [shcrStTy, authQueryTy]
  let argTy : PT := .prod .nat (.prod .nat .nat)
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hOnK := Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds (t := .genOPK u j o) trivial hroom).1
  have hSim := shcrBaseArmC_sim S b (arg := argTy) c s' (.genOPK u j o) (u.val, (j.val, o.val))
    (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x) (fun st x => genOpkB b.q_total st x)
    hroom hInv trivial nofun nofun (genOpkKB_fuel_eq S b .zero .zero _ hb0 hOnK)
    (twoBaseRen_eval (genOpkB b.q_total (Γ₁ := [authStateTy, argTy]) (Γ₂ := [argTy]) (Δ := [authStateTy,
        argTy]) .zero .zero) (.succ .zero) .zero .zero (.succ .zero) _ _ rfl rfl rfl rfl)
    (genOpkB_preserves_online_ro b.q_total .zero .zero _ hb0)
  dsimp only [argTy] at hSim
  with_reducible refine post_sim_congr_rhs_shcr hSim ?_
  peel_shcr_post_lhs
  exact onBase_genOpkB_env_eq b.q_total (Γ₁ := Γs) .vz _

private theorem shcr_hPost_sendOPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ k, authSimPred S k (.sendOPK u i bu m0 m1) → c k + 1 ≤ authSimBounds b k)
    (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
          (.cons s' (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
          (.cons s' (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1)) p.2 := by
  obtain ⟨hb0', hOnK, hRoK, hRtK, hRoQ, hRtQ, hIR0, hRR0⟩ :=
    shcr_online_bounds S b c s' (.sendOPK u i bu m0 m1) hroom hInv trivial
  let xL : sendQTy.denote := (u.val, (i.val, (bundleV bu, (m0, m1))))
  have hSim := shcrSyncArm_sim S b (arg := sendQTy) c s' (.sendOPK u i bu m0 m1) xL
    (fun s x => shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x)
    (fun s x => shcrSendC S b.q_total true s x) hroom hInv trivial nofun nofun
    (shcrSendKC_fuel_eq_cons S b true xL (projVal shcrStTy s'.1) hb0' hOnK hRoK hRtK)
    (shcrSendC_env_eq_cons S b.q_total true xL (projVal shcrStTy s'.1))
    (shcrSendC_preserves_cons S b.q_total true xL (projVal shcrStTy s'.1) hb0' hRoQ hRtQ hIR0 hRR0)
  dsimp only [xL] at hSim
  with_reducible exact post_sim_congr_rhs_shcr hSim (shcrPost1KeyC_eval_sendOPK S b.q_total (projVal shcrStTy s'.1) u i bu m0 m1)

private theorem shcr_hPost_sendNoOPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ k, authSimPred S k (.sendNoOPK u i bu m0 m1) → c k + 1 ≤ authSimBounds b k)
    (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
          (.cons s' (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy sendQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy sendQTy) (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))))
          (.cons s' (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1)) p.2 := by
  obtain ⟨hb0', hOnK, hRoK, hRtK, hRoQ, hRtQ, hIR0, hRR0⟩ :=
    shcr_online_bounds S b c s' (.sendNoOPK u i bu m0 m1) hroom hInv trivial
  let xL : sendQTy.denote := (u.val, (i.val, (bundleV bu, (m0, m1))))
  have hSim := shcrSyncArm_sim S b (arg := sendQTy) c s' (.sendNoOPK u i bu m0 m1) xL
    (fun s x => shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x)
    (fun s x => shcrSendC S b.q_total false s x) hroom hInv trivial nofun nofun
    (shcrSendKC_fuel_eq_cons S b false xL (projVal shcrStTy s'.1) hb0' hOnK hRoK hRtK)
    (shcrSendC_env_eq_cons S b.q_total false xL (projVal shcrStTy s'.1))
    (shcrSendC_preserves_cons S b.q_total false xL (projVal shcrStTy s'.1) hb0' hRoQ hRtQ hIR0 hRR0)
  dsimp only [xL] at hSim
  with_reducible exact post_sim_congr_rhs_shcr hSim (shcrPost1KeyC_eval_sendNoOPK S b.q_total (projVal shcrStTy s'.1) u i bu m0 m1)

private theorem shcrSyncArm_post_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) (xL : arg.denote)
    (stepK stepRef : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ shcrStTy → Var Γ₂ arg → CP Δ SCS)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hFuel : (stepK (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg])
        (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (Env.cons (t := .prod shcrStTy arg) (projVal shcrStTy s'.1, xL) .nil))) =
      (stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg])
        (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (Env.cons (t := .prod shcrStTy arg) (projVal shcrStTy s'.1, xL) .nil))))
    (hWk : (stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg])
        (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (Env.cons (t := .prod shcrStTy arg) (projVal shcrStTy s'.1, xL) .nil))) =
      (stepRef (Γ₁ := [shcrStTy]) (Γ₂ := [arg, shcrStTy]) (Δ := [arg, shcrStTy]) .vz .vz).eval
        (Env.cons (t := arg) xL (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil)))
    (hPres : ∀ rL ∈ support ((stepRef (Γ₁ := [shcrStTy, .prod shcrStTy arg]) (Γ₂ := [arg, shcrStTy, .prod shcrStTy arg])
        (Δ := [arg, shcrStTy, .prod shcrStTy arg]) .zero .zero).eval
        (.cons xL (.cons (projVal shcrStTy s'.1) (Env.cons (t := .prod shcrStTy arg) (projVal shcrStTy s'.1, xL) .nil)))),
      AuthBaseValOnlineBounded (c 0 + 1) rL.2.1 ∧
      CacheStepAtMostOne (valRoCache (projVal shcrStTy s'.1).1) (valRoCache rL.2.1) ∧
      CacheStepAtMostOne (valRootRoCache (projVal shcrStTy s'.1).1) (valRootRoCache rL.2.1) ∧
      rL.2.2.2.2.2.2.1.length ≤ c 0 + 1 ∧ rL.2.2.2.2.2.2.2.1.length ≤ c 0 + 1)
    (hPostEq : (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      (stepRef (Γ₁ := [shcrStTy]) (Γ₂ := [arg, shcrStTy]) (Δ := [arg, shcrStTy]) .vz .vz).eval
        (Env.cons (t := arg) xL (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil))) :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          stepK s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy arg) (embedVal arg xL) (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          stepK s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy arg) (embedVal arg xL) (.cons s' (.cons ((authCodec S).qenc t) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  have hSim := shcrSyncArm_sim S b c s' t xL stepK stepRef hroom hInv hOn hNotRo hNotRt hFuel hWk hPres
  dsimp only at hSim
  exact post_sim_congr_rhs_shcr hSim hPostEq

private theorem shcrRoLikeArm_post_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S) (inp : arg.denote)
    (arm0C : CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy authBaseShadowStTy))
    (refB : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    (hroom : ∀ k, authSimPred S k t → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s')
    (hSim : let ρ_arm : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] := Env.cons (t := embedTy arg) (embedVal arg inp) (.cons s' (.cons ((authCodec S).qenc t) .nil))
      Prod.map id forgetAuthBaseShadow <$> arm0C.eval ρ_arm =
        (mapComp tlAuthPrim (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero)).eval
          (Env.cons (t := embedTy authStateTy) (shcrShadowBase s').1 (Env.cons (t := embedTy arg) (embedVal arg inp) .nil)) ∧
      ∀ r ∈ support (arm0C.eval ρ_arm), AuthBaseShadowAt S b (bumpPred (authSimPred S) c t 0)
        (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1) (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2) r.2)
    (hWk : (refB (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero).eval (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp .nil)) =
      (refB (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy]) .zero .zero).eval (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil))))
    (hc0 : bumpPred (authSimPred S) c t 0 = c 0)
    (hPostEq : (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      (onBase (Γ₁ := [shcrStTy]) .vz (fun g => refB g (Var.zero : Var [arg, shcrStTy] arg))).eval
        (Env.cons (t := arg) inp (Env.cons (t := shcrStTy) (projVal shcrStTy s'.1) .nil))) :
    Prod.map id forgetShcr <$>
      (Comp.bind arm0C (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy arg) (embedVal arg inp) (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((Comp.bind arm0C (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy arg, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy arg) (embedVal arg inp) (.cons s' (.cons ((authCodec S).qenc t) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  have hS := shcrRoLikeArm_sim S b c s' t inp arm0C refB hroom hInv hSim hWk hc0
  dsimp only at hS
  exact post_sim_congr_rhs_shcr hS hPostEq

private theorem roB_wk_eval (Q : ℕ) (s0 : shcrStTy.denote) (sec : (B 192).denote) :
    (roB Q (Γ₁ := [authStateTy, B 192]) (Γ₂ := [B 192]) (Δ := [authStateTy, B 192]) .zero .zero).eval
      (Env.cons (t := authStateTy) s0.1 (Env.cons (t := B 192) sec .nil)) =
    (roB Q (Γ₁ := [authStateTy, B 192, shcrStTy]) (Γ₂ := [B 192, shcrStTy]) .zero .zero).eval
      (Env.cons (t := authStateTy) s0.1 (Env.cons (t := B 192) sec (Env.cons (t := shcrStTy) s0 .nil))) :=
  twoBaseRen_eval (roB Q (Γ₁ := [authStateTy, B 192]) (Γ₂ := [B 192]) (Δ := [authStateTy, B 192]) .zero .zero)
    .zero (.succ .zero) .zero (.succ .zero) _ _ rfl rfl rfl rfl

private theorem roRootB_wk_eval (Q : ℕ) (s0 : shcrStTy.denote) (inp : (Ty.prod (B 32) (B 32)).denote) :
    (roRootB Q (Γ₁ := [authStateTy, .prod (B 32) (B 32)]) (Γ₂ := [.prod (B 32) (B 32)])
        (Δ := [authStateTy, .prod (B 32) (B 32)]) .zero .zero).eval
      (Env.cons (t := authStateTy) s0.1 (Env.cons (t := .prod (B 32) (B 32)) inp .nil)) =
    (roRootB Q (Γ₁ := [authStateTy, .prod (B 32) (B 32), shcrStTy]) (Γ₂ := [.prod (B 32) (B 32), shcrStTy]) .zero .zero).eval
      (Env.cons (t := authStateTy) s0.1 (Env.cons (t := .prod (B 32) (B 32)) inp (Env.cons (t := shcrStTy) s0 .nil))) :=
  twoBaseRen_eval (roRootB Q (Γ₁ := [authStateTy, .prod (B 32) (B 32)]) (Γ₂ := [.prod (B 32) (B 32)])
      (Δ := [authStateTy, .prod (B 32) (B 32)]) .zero .zero)
    .zero (.succ .zero) .zero (.succ .zero) _ _ rfl rfl rfl rfl

private theorem shcr_hPost_recvOPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (hroom : ∀ r, authSimPred S r (.recvOPK k j o msg) → c r + 1 ≤ authSimBounds b r) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg))))
          (.cons s' (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvOPK k j o msg)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg))))
          (.cons s' (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.recvOPK k j o msg)) p.2 := by
  obtain ⟨hb0', hOnK, hRoK, hRtK, hRoQ, hRtQ, hIR0, hRR0⟩ :=
    shcr_online_bounds S b c s' (.recvOPK k j o msg) hroom hInv trivial
  have hOn : authSimPred S 0 (.recvOPK k j o msg) := trivial
  have hNotRo : ¬ authSimPred S 1 (.recvOPK k j o msg) := nofun
  have hNotRt : ¬ authSimPred S 2 (.recvOPK k j o msg) := nofun
  with_reducible
    exact shcrSyncArm_post_sim S b (arg := recvQTy) c s' (.recvOPK k j o msg)
      (k.val, (j.val, (o.val, preKeyMsgV msg)))
      (fun s x => shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x)
      (fun s x => shcrAcceptB S b.q_total true s x)
      hroom hInv hOn hNotRo hNotRt
      (shcrAcceptKB_fuel_eq_cons S b true (k.val, (j.val, (o.val, preKeyMsgV msg))) (projVal shcrStTy s'.1) hb0' hOnK hRoK hRtK)
      (shcrAcceptB_env_eq_cons S b.q_total true (k.val, (j.val, (o.val, preKeyMsgV msg))) (projVal shcrStTy s'.1))
      (shcrAcceptB_preserves_cons S b.q_total true (k.val, (j.val, (o.val, preKeyMsgV msg))) (projVal shcrStTy s'.1) hb0' hRoQ hRtQ hIR0 hRR0)
      (shcrPost1KeyC_eval_recvOPK S b.q_total (projVal shcrStTy s'.1) k j o msg)

private theorem shcr_hPost_recvNoOPK (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (hroom : ∀ r, authSimPred S r (.recvNoOPK k j l msg) → c r + 1 ≤ authSimBounds b r) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg))))
          (.cons s' (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvNoOPK k j l msg)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [embedTy recvQTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy recvQTy) (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg))))
          (.cons s' (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.recvNoOPK k j l msg)) p.2 := by
  obtain ⟨hb0', hOnK, hRoK, hRtK, hRoQ, hRtQ, hIR0, hRR0⟩ :=
    shcr_online_bounds S b c s' (.recvNoOPK k j l msg) hroom hInv trivial
  have hOn : authSimPred S 0 (.recvNoOPK k j l msg) := trivial
  have hNotRo : ¬ authSimPred S 1 (.recvNoOPK k j l msg) := nofun
  have hNotRt : ¬ authSimPred S 2 (.recvNoOPK k j l msg) := nofun
  with_reducible
    exact shcrSyncArm_post_sim S b (arg := recvQTy) c s' (.recvNoOPK k j l msg)
      (k.val, (j.val, (l.val, preKeyMsgV msg)))
      (fun s x => shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x)
      (fun s x => shcrAcceptB S b.q_total false s x)
      hroom hInv hOn hNotRo hNotRt
      (shcrAcceptKB_fuel_eq_cons S b false (k.val, (j.val, (l.val, preKeyMsgV msg))) (projVal shcrStTy s'.1) hb0' hOnK hRoK hRtK)
      (shcrAcceptB_env_eq_cons S b.q_total false (k.val, (j.val, (l.val, preKeyMsgV msg))) (projVal shcrStTy s'.1))
      (shcrAcceptB_preserves_cons S b.q_total false (k.val, (j.val, (l.val, preKeyMsgV msg))) (projVal shcrStTy s'.1) hb0' hRoQ hRtQ hIR0 hRR0)
      (shcrPost1KeyC_eval_recvNoOPK S b.q_total (projVal shcrStTy s'.1) k j l msg)

private theorem shcr_hPost_roQuery (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (sec : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ k, authSimPred S k (.roQuery sec) → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (roBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy (B 192), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy (B 192)) (embedVal (B 192) sec)
          (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roQuery sec)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (roBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy (B 192), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy (B 192)) (embedVal (B 192) sec)
          (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.roQuery sec)) p.2 := by
  obtain ⟨hRoK, hRoQ, hKCap⟩ := hInv.counter_inv.ro_step_bounds (t := .roQuery sec) trivial hroom
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c (.roQuery sec)).2.1 nofun trivial nofun
  obtain ⟨hM, hS⟩ := roBaseShadowArmC_sim S b (.pair (.fst (.fst .v1)) (.snd .v1)) .v0
    (Env.cons (t := embedTy (B 192)) (embedVal (B 192) sec) (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
    (shcrShadowBase s') (embedVal (B 192) sec) rfl rfl hInv.shadow_ok.base_ok (by omega) (by omega)
  generalize (roBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      CA [embedTy (B 192), authShcrShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy authBaseShadowStTy)) = arm0 at hM hS ⊢
  with_reducible
    exact shcrRoLikeArm_post_sim S b (arg := B 192) c s' (.roQuery sec) sec
      arm0 (fun g x => roB b.q_total g x) hroom hInv
      ⟨hM, fun r hr => by rw [hc0, hc1, hc2, show c 0 + (c 1 + 1) = (c 0 + c 1) + 1 by omega]; exact hS r hr⟩
      (roB_wk_eval b.q_total (projVal shcrStTy s'.1) sec) hc0
      (shcrPost1KeyC_eval_roQuery S b.q_total (projVal shcrStTy s'.1) sec)

private theorem shcr_hPost_roRootQuery (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (rk dh : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ k, authSimPred S k (.roRootQuery rk dh) → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.bind (roRootBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy (.prod (B 32) (B 32)), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy (.prod (B 32) (B 32))) (embedVal (.prod (B 32) (B 32)) (rk, dh))
          (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roRootQuery rk dh)) .nil)) ∧
    ∀ p ∈ support ((Comp.bind (roRootBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        CA [embedTy (.prod (B 32) (B 32)), authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := embedTy (.prod (B 32) (B 32))) (embedVal (.prod (B 32) (B 32)) (rk, dh))
          (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.roRootQuery rk dh)) p.2 := by
  obtain ⟨hRtK, hRtQ, hKCap⟩ := hInv.counter_inv.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c (.roRootQuery rk dh)).2.2 nofun nofun trivial
  obtain ⟨hM, hS⟩ := roRootBaseShadowArmC_sim S b (.pair (.fst (.fst .v1)) (.snd .v1)) .v0
    (Env.cons (t := embedTy (.prod (B 32) (B 32))) (embedVal (.prod (B 32) (B 32)) (rk, dh))
      (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
    (shcrShadowBase s') (embedVal (.prod (B 32) (B 32)) (rk, dh)) rfl rfl hInv.shadow_ok.base_ok (by omega) (by omega)
  generalize (roRootBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      CA [embedTy (.prod (B 32) (B 32)), authShcrShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy authBaseShadowStTy)) = arm0 at hM hS ⊢
  with_reducible
    exact shcrRoLikeArm_post_sim S b (arg := .prod (B 32) (B 32)) c s' (.roRootQuery rk dh) (rk, dh)
      arm0 (fun g x => roRootB b.q_total g x) hroom hInv
      ⟨hM, fun r hr => by rw [hc0, hc1, hc2, show c 0 + (c 2 + 1) = (c 0 + c 2) + 1 by omega]; exact hS r hr⟩
      (roRootB_wk_eval b.q_total (projVal shcrStTy s'.1) (rk, dh)) hc0
      (shcrPost1KeyC_eval_roRootQuery S b.q_total (projVal shcrStTy s'.1) rk dh)

private theorem shcr_hPost_reveal (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (hroom : ∀ k, authSimPred S k .revealDhSecrets → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (Comp.ret (AuthCoreK.aNoneAtomicE.pair .v1) :
        CA [.unit, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := .unit) () (.cons s' (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc .revealDhSecrets) .nil)) ∧
    ∀ p ∈ support ((Comp.ret (AuthCoreK.aNoneAtomicE.pair .v1) :
        CA [.unit, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (Env.cons (t := .unit) () (.cons s' (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c .revealDhSecrets) p.2 := by
  let s0 := projVal shcrStTy s'.1
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c .revealDhSecrets).1 trivial nofun nofun
  refine post_sim_congr (m₂ := pure ((.inl (), s') : (Ty.prod (authCodec S).R authShcrShadowStTy).denote))
    (n₂ := pure ((.inl (), s0) : SCS.denote))
    ⟨by erw [map_pure, map_pure]; exact congrArg pure (Prod.ext rfl (embedVal_projVal shcrStTy s'.1).symm), fun p hp => ?_⟩
    rfl (by peel_shcr_post_lhs; rfl)
  erw [mem_support_pure_iff] at hp; subst hp
  refine ⟨hInv.counter_inv.bump .revealDhSecrets hroom, ?_⟩; rw [hc0, hc1, hc2]
  exact AuthShcrShadowAt.mono (Nat.le_succ _) (by omega) (by omega) hInv.shadow_ok

private theorem shcr_hPost_register (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (sk : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ k, authSimPred S k (.registerKey sk) → c k + 1 ≤ authSimBounds b k) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
      (shcrBaseArmC S (fun st x => registerKB st x)).eval
        (Env.cons (t := embedTy (B 32)) (embedVal (B 32) sk)
          (.cons s' (.cons ((authCodec S).qenc (.registerKey sk)) .nil))) =
      embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
        (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.registerKey sk)) .nil)) ∧
    ∀ p ∈ support ((shcrBaseArmC S (fun st x => registerKB st x)).eval
        (Env.cons (t := embedTy (B 32)) (embedVal (B 32) sk)
          (.cons s' (.cons ((authCodec S).qenc (.registerKey sk)) .nil)))),
      AuthShcrInv S b (bumpPred (authSimPred S) c (.registerKey sk)) p.2 := by
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hSim := shcrBaseArmC_sim S b (arg := B 32) c s' (.registerKey sk) sk (fun st x => registerKB st x)
    (fun st x => registerB st x)
    hroom hInv trivial nofun nofun rfl
    (twoBaseRen_eval (registerB (Γ₁ := [authStateTy, B 32]) (Γ₂ := [B 32]) (Δ := [authStateTy,
        B 32]) .zero .zero) (.succ .zero) .zero .zero (.succ .zero) _ _ rfl rfl rfl rfl)
    (registerKB_preserves_online_ro .zero .zero _ hb0)
  dsimp only at hSim
  with_reducible exact post_sim_congr_rhs_shcr hSim (shcrPost1KeyC_eval_register S b.q_total (projVal shcrStTy s'.1) sk)

private theorem shcr_hPost_of_eq {S : Setup} {b : QueryBudget} {c : Fin 4 → ℕ} {s' : authShcrShadowStTy.denote}
    {t : AuthQuery S}
    {m : OracleComp _root_.SignalPqxdh.PrimBaseSpec ((authCodec S).R.denote × authShcrShadowStTy.denote)}
    (hm : (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) = m)
    (h : Prod.map id forgetShcr <$> m =
        embedVal SCS <$> (shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy])
          (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
          (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) ∧
      ∀ p ∈ support m, AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2) :
    Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePost.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [hm, shcrOldAtomic_handlePost_eval]; exact h

private theorem shcr_hPost (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePost.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  refine shcr_hPost_of_eq (shcrAuth1KeyKindProg_handlePost_eval_match S b s' t) ?_
  cases t with
  | initPrin u => dsimp only; with_reducible exact shcr_hPost_initPrin S b c s' u hroom hInv
  | corruptIK u => dsimp only; with_reducible exact shcr_hPost_corruptIK S b c s' u hroom hInv
  | genSPK u j => dsimp only; with_reducible exact shcr_hPost_genSPK S b c s' u j hroom hInv
  | genOPK u j o => dsimp only; with_reducible exact shcr_hPost_genOPK S b c s' u j o hroom hInv
  | sendOPK u i bu m0 m1 => dsimp only; with_reducible exact shcr_hPost_sendOPK S b c s' u i bu m0 m1 hroom hInv
  | sendNoOPK u i bu m0 m1 => dsimp only; with_reducible exact shcr_hPost_sendNoOPK S b c s' u i bu m0 m1 hroom hInv
  | recvOPK k j o msg => dsimp only; with_reducible exact shcr_hPost_recvOPK S b c s' k j o msg hroom hInv
  | recvNoOPK k j l msg => dsimp only; with_reducible exact shcr_hPost_recvNoOPK S b c s' k j l msg hroom hInv
  | roQuery sec => dsimp only; with_reducible exact shcr_hPost_roQuery S b c s' sec hroom hInv
  | roRootQuery rk dh => dsimp only; with_reducible exact shcr_hPost_roRootQuery S b c s' rk dh hroom hInv
  | revealDhSecrets => dsimp only; with_reducible exact shcr_hPost_reveal S b c s' hroom hInv
  | registerKey sk => dsimp only; with_reducible exact shcr_hPost_register S b c s' sk hroom hInv

/-! ## 6. `handlePre` and main `TwoStageForgetSim` theorem -/

private theorem shcr_pre_none_eq (S : Setup) (b : QueryBudget) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (hPost : Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons
        ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePost.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil))) :
    forgetPreOut id forgetShcr <$> (Sum.inl <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons
        ((authCodec S).qenc t) .nil)) :
      OracleComp _root_.SignalPqxdh.PrimBaseSpec (((authCodec S).R.denote × authShcrShadowStTy.denote) ⊕
          ((PB 1568 : AT).denote × (embedTy pauseTy).denote × authShcrShadowStTy.denote))) =
    embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy))) <$>
      ((shcrPost1KeyC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy,
          authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons
            ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) >>= fun r => pure (.inl r)) := by
  have hMap : ∀ {α β γ : Type} (f : β → γ) (g : α → β) (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α),
      f <$> (g <$> m) = (f ∘ g) <$> m := fun f g m => by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  have h1 : forgetPreOut id forgetShcr <$> (Sum.inl <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons
      ((authCodec S).qenc t) .nil)) :
      OracleComp _root_.SignalPqxdh.PrimBaseSpec (((authCodec S).R.denote × authShcrShadowStTy.denote) ⊕
          ((PB 1568 : AT).denote × (embedTy pauseTy).denote × authShcrShadowStTy.denote))) =
      Sum.inl <$> (Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil))) := by
    erw [hMap, hMap]; rfl
  rw [h1, hPost, shcrOldAtomic_handlePost_eval S b s' t]
  rw [show (fun r : SCS.denote => (pure (.inl r) : OracleComp _root_.SignalPqxdh.PrimBaseSpec (SCS.denote ⊕ (Ty.prod
      (B 1568) (.prod pauseTy shcrStTy)).denote))) = pure ∘ Sum.inl from rfl,
    ← map_eq_bind_pure_comp]
  erw [hMap, hMap]; rfl

attribute [local irreducible] SplitRo.AvlRoTableDefs.avlInsertAtPathC in
private theorem shcrSyncRoHeadB192C_eval_eq (cap : ℕ) {Γ₁ Γ₂ : List AT}
    (l1 : Expr pqAtomicOps Γ₁ AuthCoreK.roListAtomicTy) (t1 : Expr pqAtomicOps Γ₁ AuthCoreK.roAvlTy)
    (l2 : Expr pqAtomicOps Γ₂ AuthCoreK.roListAtomicTy) (t2 : Expr pqAtomicOps Γ₂ AuthCoreK.roAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l1.eval ρ₁ = l2.eval ρ₂) (ht : t1.eval ρ₁ = t2.eval ρ₂) :
    (AuthCoreK.syncRoHeadB192C (I := pqAuthPrimIface) cap l1 t1).eval ρ₁ =
      (AuthCoreK.syncRoHeadB192C (I := pqAuthPrimIface) cap l2 t2).eval ρ₂ := by
  dsimp only [AuthCoreK.syncRoHeadB192C]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]; rw [hl, ht]
  dsimp only [Comp.eval, AuthCoreK.listHeadOptE, Expr.eval, Expr.v0, Env.get]
  cases l2.eval ρ₂ with
  | nil => rfl
  | cons hd tl =>
    simp only [List.take, List.find?, pure_bind, Env.get, Expr.v1]
    refine congrArg₂ Bind.bind ?_ (funext fun sr => ?_)
    · simp only [SplitRo.AvlRoTableDefs.avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, SplitRo.AvlRoTableDefs.avlRootE, SplitRo.AvlRoTableDefs.avlShapeE,
        SplitRo.AvlRoTableDefs.avlKvE]
    · cases sr.1 with
      | some _ => rfl
      | none =>
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        symm
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        congr 1

attribute [local irreducible] SplitRo.AvlRoTableDefs.avlInsertAtPathC in
private theorem shcrSyncRoHeadPair32C_eval_eq (cap : ℕ) {Γ₁ Γ₂ : List AT}
    (l1 : Expr pqAtomicOps Γ₁ AuthCoreK.roRootListAtomicTy) (t1 : Expr pqAtomicOps Γ₁ AuthCoreK.roRootAvlTy)
    (l2 : Expr pqAtomicOps Γ₂ AuthCoreK.roRootListAtomicTy) (t2 : Expr pqAtomicOps Γ₂ AuthCoreK.roRootAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l1.eval ρ₁ = l2.eval ρ₂) (ht : t1.eval ρ₁ = t2.eval ρ₂) :
    (AuthCoreK.syncRoHeadPair32C (I := pqAuthPrimIface) cap l1 t1).eval ρ₁ =
      (AuthCoreK.syncRoHeadPair32C (I := pqAuthPrimIface) cap l2 t2).eval ρ₂ := by
  dsimp only [AuthCoreK.syncRoHeadPair32C]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]; rw [hl, ht]
  dsimp only [Comp.eval, AuthCoreK.listHeadOptE, Expr.eval, Expr.v0, Env.get]
  cases l2.eval ρ₂ with
  | nil => rfl
  | cons hd tl =>
    simp only [List.take, List.find?, pure_bind, Env.get, Expr.v1]
    refine congrArg₂ Bind.bind ?_ (funext fun sr => ?_)
    · simp only [SplitRo.AvlRoTableDefs.avlSearchPair32C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, SplitRo.AvlRoTableDefs.avlRootE, SplitRo.AvlRoTableDefs.avlShapeE,
        SplitRo.AvlRoTableDefs.avlKvE, SplitRo.AvlRoTableDefs.orBoolE]
    · cases sr.1 with
      | some _ => rfl
      | none =>
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        symm
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        congr 1

private theorem syncShcrShadowRespC_wk_eval (cap : ℕ) {τ : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (rs : (Ty.prod authRespAtomicTy (embedTy shcrStTy)).denote) (p : τ.denote)
    (x : authSendQAtomicTy.denote) (s' : authShcrShadowStTy.denote) (ρ : Env Γ) :
    (syncShcrShadowRespC cap .v0 (.snd .v3)).eval (.cons rs (.cons p (.cons x (.cons s' ρ)))) =
    (syncShcrShadowRespC cap .v0 (.snd .v2)).eval (.cons rs (.cons x (.cons s' ρ))) := by
  dsimp only [syncShcrShadowRespC, AuthCoreK.syncRoBothC]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get, pure_bind]
  have hRo : (baseRoCacheE (.fst (.snd (.fst (.var .zero))))).eval
      (.cons (rs, s'.2) (.cons rs (.cons p (.cons x (.cons s' ρ))))) =
      (baseRoCacheE (.fst (.snd (.fst (.var .zero))))).eval
      (.cons (rs, s'.2) (.cons rs (.cons x (.cons s' ρ)))) := by
    simp only [baseRoCacheE, AuthCoreK.liftExpr1, Expr.eval, Env.get]; rfl
  have hRt : (baseRootRoCacheE (.fst (.snd (.fst (.var .zero))))).eval
      (.cons (rs, s'.2) (.cons rs (.cons p (.cons x (.cons s' ρ))))) =
      (baseRootRoCacheE (.fst (.snd (.fst (.var .zero))))).eval
      (.cons (rs, s'.2) (.cons rs (.cons x (.cons s' ρ)))) := by
    simp only [baseRootRoCacheE, AuthCoreK.liftExpr1, Expr.eval, Env.get]; rfl
  rw [hRo, hRt]
  refine congrArg₂ Bind.bind ?_ (funext fun _ => rfl)
  refine congrArg₂ Bind.bind (shcrSyncRoHeadB192C_eval_eq cap _ _ _ _ _ _ rfl rfl) (funext fun _ => ?_)
  refine congrArg₂ Bind.bind (shcrSyncRoHeadPair32C_eval_eq cap _ _ _ _ _ _ rfl rfl) (funext fun _ => rfl)

private theorem shcr_hPre_of_send (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (t : AuthQuery S) (opk : Bool) (x0 : sendQTy.denote) (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hKindPre : (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          bindV (tryPauseC S (AuthKindFuels.ofBudget S b).K_on opk s x) fun p =>
          .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))) (.pair (.fst .v1) .v0))
        (.caseOpt .v0 (.bind (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var
            (.succ .zero))) fun x =>
            shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk s x) (.pair
                (.fst .v2) .v1))
          (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))) :
        CA [authSendQAtomicTy, authShcrShadowStTy, (authCodec S).Q]
          (.sum (.prod (authCodec S).R authShcrShadowStTy) (.prod (PB 1568) (.prod
              (embedTy pauseTy) authShcrShadowStTy)))).eval
        (.cons (embedVal sendQTy x0) (.cons s' (.cons ((authCodec S).qenc t) .nil))))
    (hKindPost : (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk s x) (.pair
              (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) :
        CA [authSendQAtomicTy, authShcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R authShcrShadowStTy)).eval
        (.cons (embedVal sendQTy x0) (.cons s' (.cons ((authCodec S).qenc t) .nil))))
    (hPauseQ : (pauseCheckC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy, authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) =
      (tryPauseC S b.q_total opk (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval (.cons x0 (.cons (projVal shcrStTy s'.1) .nil))) :
    forgetPreOut id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePre.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ v s'₁, .inl (v, s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) → AuthShcrInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
    (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) → AuthShcrPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁) := by
  let F := AuthKindFuels.ofBudget S b; let s0 := projVal shcrStTy s'.1
  let pkOf (d : pauseTy.denote) : (B 1568).denote := (buPqspkB (pdBu (v (Var.zero : Var [pauseTy] pauseTy)))).eval (.cons d .nil)
  let M_pause := (tryPauseC S b.q_total opk (Γ₁ := [shcrStTy]) (Γ₂ := [sendQTy, shcrStTy]) .vz .vz).eval (.cons x0 (.cons s0 .nil))
  have hPostSim := shcr_hPost S b c s' t hc hroom hInv
  have hs0 : forgetShcr s' = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hc0 : c 0 ≤ F.K_on := by have := hInv.counter_inv.on_le; dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hPreEval : (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (M_pause >>= fun p => match p with
        | none => Sum.inl <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))
        | some d => pure (.inr (embedVal (B 1568) (pkOf d), (embedVal pauseTy d, s')))) := by
    rw [hKindPre]; dsimp only [Comp.eval]; rw [liftAuthPrim1_eval]
    rw [show projVal (.prod shcrStTy sendQTy) ((Expr.pair (.fst .v1) .v0 : Expr pqAtomicOps [authSendQAtomicTy, authShcrShadowStTy, (authCodec S).Q] _).eval
      (.cons (embedVal sendQTy x0) (.cons s' (.cons ((authCodec S).qenc t) .nil)))) = (s0, x0) from by change (projVal shcrStTy s'.1, projVal sendQTy (embedVal sendQTy x0)) = _; rw [projVal_embedVal]]
    rw [hs_letV_eval, hs_letV_eval, hs_bindV_eval]
    change (embedVal (.opt (.prod (B 1568) pauseTy)) <$> ((tryPauseC S F.K_on opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) (Γ₂ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) (Δ := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]) .zero .zero).eval (.cons x0 (.cons s0 (Env.cons (t := .prod shcrStTy sendQTy) (s0, x0) .nil))) >>= _)) >>= _ = _
    rw [tryPauseC_fuel_eq S b opk .zero .zero _ hb0 hc0, tryPauseC_env_eq S b.q_total opk .zero _, map_bind, bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support M_pause fun p _ => ?_
    cases p with
    | none =>
      change (embedVal (.opt (.prod (B 1568) pauseTy)) <$> pure none) >>= _ = _
      rw [map_pure, pure_bind, map_eq_bind_pure_comp]; dsimp only [Function.comp_def]
      change (Comp.bind (Comp.bind
        (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var
            (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x) (.pair (.fst .v2) .v1))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v3)))
        (.ret (.inl .v0) : CA _ (.sum (.prod authRespAtomicTy ((embedTy shcrStTy).prod roBothAvlTy)) (.prod (PB 1568)
            (.prod (embedTy pauseTy) authShcrShadowStTy))))).eval
          (Env.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none (.cons (embedVal sendQTy x0) (.cons s' (.cons
              ((authCodec S).qenc t) .nil)))) = _
      dsimp only [Comp.eval, Expr.eval, Env.get, Expr.v0]
      refine congrArg (· >>= fun x => pure (Sum.inl x)) ?_
      rw [hKindPost]; dsimp only [Comp.eval]
      refine (fun {α β} {m1 m2 : OracleComp _root_.SignalPqxdh.PrimBaseSpec α} {f1 f2 : α → OracleComp _root_.SignalPqxdh.PrimBaseSpec β}
        (hm : m1 = m2) (hf : ∀ x, f1 x = f2 x) => (congrArg (· >>= f1) hm).trans (congrArg (m2 >>= ·)
            (funext hf))) ?_ fun rs => ?_
      · rw [liftAuthPrim1_eval, liftAuthPrim1_eval]; rfl
      · exact syncShcrShadowRespC_wk_eval F.K_cap (τ := embedTy (.opt (.prod
            (B 1568) pauseTy))) rs none (embedVal sendQTy x0) s' (.cons ((authCodec S).qenc t) .nil)
    | some d =>
      change (embedVal (.opt (.prod (B 1568) pauseTy)) <$> pure (some (pkOf d, d))) >>= _ = _
      rw [map_pure, pure_bind]
      rfl
  refine ⟨?_, fun vOut s'₁ hMem => ?_, fun cOut p' s'₁ hMem => ?_⟩
  · rw [hPreEval, shcrOldAtomic_handlePre_eval S b s' t]; dsimp only [shcrPre1KeyC]
    rw [hs_bindV_eval, hPauseQ]; erw [map_bind, map_bind]
    refine OracleComp.bind_congr_of_forall_mem_support M_pause fun p _ => ?_
    cases p with
    | none =>
      dsimp only; rw [hs_caseOptV_eval, hs_bindV_eval, shcrPost1KeyC_wk_eval S b.q_total none s0 t]
      exact shcr_pre_none_eq S b s' t hPostSim.1
    | some d =>
      dsimp only; rw [hs_caseOptV_eval]
      refine Eq.trans (map_pure (forgetPreOut id forgetShcr) _) ?_
      refine Eq.symm (Eq.trans (map_pure (embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy)))) (.inr (pkOf d, (d, s0)))) ?_)
      exact congrArg (fun z => pure (Sum.inr (embedVal (B 1568) (pkOf d), embedVal pauseTy d, z))) hs0.symm
  · rw [hPreEval] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨p, _, hMem⟩
    cases p with
    | none =>
      rw [map_eq_bind_pure_comp] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨q, hq,
          hEq⟩; erw [mem_support_pure_iff] at hEq; cases hEq; exact hPostSim.2 _ hq
    | some d => erw [mem_support_pure_iff] at hMem; cases hMem
  · rw [hPreEval] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨p, _, hMem⟩
    cases p with
    | none =>
      rw [map_eq_bind_pure_comp] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨_, _,
          hEq⟩; erw [mem_support_pure_iff] at hEq; cases hEq
    | some d =>
      erw [mem_support_pure_iff] at hMem; cases hMem
      obtain ⟨hc0', hc1', hc2'⟩ := (bumpPred_slots c t).1 hOn hNotRo hNotRt
      exact ⟨hInv.counter_inv.bump t hroom, by omega, by rw [show bumpPred (authSimPred S) c t 0 - 1 = c 0 by omega, hc1', hc2']; exact hInv.shadow_ok, trivial⟩

private theorem wrapInl_eval {S : Setup} {Γ : List AT}
    (c : CA Γ (.prod (authCodec S).R authShcrShadowStTy)) (ρ : Env Γ) :
    (Comp.bind c (.ret (.inl .v0)) : CA Γ (.sum (.prod (authCodec S).R authShcrShadowStTy)
      (.prod (PB 1568) (.prod (embedTy pauseTy) authShcrShadowStTy)))).eval ρ =
    Sum.inl <$> c.eval ρ := by
  dsimp only [Comp.eval, Expr.eval, Env.get, Expr.v0]; rw [map_eq_bind_pure_comp]; rfl

private theorem shcr_hPre (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    forgetPreOut id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePre.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ v s'₁, .inl (v, s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) → AuthShcrInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
    (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) → AuthShcrPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁) := by
  have hOfInl (hKindInl : (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      Sum.inl <$> (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)))
      (hNoPause : (pauseCheckC S b.q_total (Γ₁ := [shcrStTy, authQueryTy]) (Γ₂ := [authQueryTy]) (Δ := [shcrStTy,
          authQueryTy]) .vz .vz).eval
        (.cons (projVal shcrStTy s'.1) (.cons
            ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) = pure none) :
      forgetPreOut id forgetShcr <$> (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil)) =
        (shcrOldAtomicProg S b).handlePre.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v s'₁, .inl (v, s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil))) → AuthShcrInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
      (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil))) → AuthShcrPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁) := by
    have hPostSim := shcr_hPost S b c s' t hc hroom hInv
    refine ⟨by rw [hKindInl, shcrOldAtomic_handlePre_eval S b s' t]; dsimp only [shcrPre1KeyC]
               rw [hs_bindV_eval, hNoPause, pure_bind, hs_caseOptV_eval, hs_bindV_eval,
                   shcrPost1KeyC_wk_eval S b.q_total none _ t]
               exact shcr_pre_none_eq S b s' t hPostSim.1,
      fun vOut s'₁ hMem => by rw [hKindInl, map_eq_bind_pure_comp] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨p, hp, hEq⟩; erw [mem_support_pure_iff] at hEq; cases hEq; exact hPostSim.2 _ hp,
      fun cOut p' s'₁ hMem => by rw [hKindInl, map_eq_bind_pure_comp] at hMem; erw [mem_support_bind_iff] at hMem; rcases hMem with ⟨_, _, hEq⟩; erw [mem_support_pure_iff] at hEq; cases hEq⟩
  cases t with
  | sendOPK u i bu m0 m1 =>
      refine shcr_hPre_of_send S b c s' (.sendOPK u i bu m0 m1) true (u.val, (i.val, (bundleV bu, (m0,
          m1)))) hc hroom hInv trivial nofun nofun
        (by shcr_kind_pre_eq (.sendOPK u i bu m0 m1)) (by shcr_kind_post_eq (.sendOPK u i bu m0 m1)) ?_
      dsimp only [pauseCheckC]
      repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
      rw [hs_caseSumV_inl_eval _ _ _ rfl]
      exact tryPauseC_env_eq S b.q_total true .vz _
  | sendNoOPK u i bu m0 m1 =>
      refine shcr_hPre_of_send S b c s' (.sendNoOPK u i bu m0 m1) false (u.val, (i.val, (bundleV bu, (m0,
          m1)))) hc hroom hInv trivial nofun nofun
        (by shcr_kind_pre_eq (.sendNoOPK u i bu m0 m1)) (by shcr_kind_post_eq (.sendNoOPK u i bu m0 m1)) ?_
      dsimp only [pauseCheckC]
      repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
      rw [hs_caseSumV_inl_eval _ _ _ rfl]
      exact tryPauseC_env_eq S b.q_total false .vz _
  | revealDhSecrets =>
      refine hOfInl ?_ (by
        dsimp only [pauseCheckC]
        repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
        rfl)
      change (shcrKindHandlePreC S _).eval _ = Sum.inl <$> (shcrKindHandlePostC S _).eval _
      dsimp only [shcrKindHandlePreC, shcrKindHandlePostC]
      refine Eq.trans (dispatchAuthQ_eval_qenc (.var (.succ .zero)) _ .revealDhSecrets rfl _ _ _ _ _ _ _ _ _ _ _ _)
        (Eq.symm (Eq.trans (congrArg (Sum.inl <$> ·) (dispatchAuthQ_eval_qenc (.var
            (.succ .zero)) _ .revealDhSecrets rfl _ _ _ _ _ _ _ _ _ _ _ _)) ?_))
      dsimp only [dispatchAuthQEval, authCodec, Comp.eval]; exact map_pure Sum.inl _
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _ | registerKey _ =>
      refine hOfInl ?_ (by
        dsimp only [pauseCheckC]
        repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
        try rw [hs_caseSumV_inl_eval _ _ _ rfl]
        rfl)
      change (shcrKindHandlePreC S _).eval _ = Sum.inl <$> (shcrKindHandlePostC S _).eval _
      dsimp only [shcrKindHandlePreC, shcrKindHandlePostC]
      refine Eq.trans (dispatchAuthQ_eval_qenc (.var (.succ .zero)) _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _)
        (Eq.symm (Eq.trans (congrArg (Sum.inl <$> ·) (dispatchAuthQ_eval_qenc (.var (.succ .zero)) _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _)) ?_))
      dsimp only [dispatchAuthQEval, authCodec]; exact (wrapInl_eval (S := S) _ _).symm

/-- Two-stage forgetful simulation from `shcrAuth1KeyKindProg` to `shcrOldAtomicProg`. -/
theorem shcrAuth1KeyKindProg_twoStageForgetSim
    (S : Setup) (b : QueryBudget) (x : ((PB 1568).prod (PB 3168)).denote) :
    TwoStageForgetSim (shcrAuth1KeyKindProg S b) (shcrOldAtomicProg S b)
      id forgetShcr (authSimPred S) (authSimBounds b) x
      (AuthShcrInv S b) (AuthShcrPauseInv S b) where
  hInit := shcr_hInit S b x
  hPre := shcr_hPre S b
  hChDone := shcr_hChDone S b
  hResume := shcr_hResume S b
  hPost := shcr_hPost S b
  hFinish := shcr_hFinish S b

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr
