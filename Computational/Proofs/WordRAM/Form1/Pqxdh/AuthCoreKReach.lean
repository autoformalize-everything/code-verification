/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ShcrSyncAH

/-!
# Shared Non-AVL Reachability, Shadow Combinators, and Wire Bounds for Hoisted `Auth` (`AuthCoreKReach`, SR-07)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Shared helpers used across the hoisted `Auth` compiled-simulation and execution/resource proofs
alongside `RoBothAvlReach`:

1. **Constant-blob leaf bounds (`AllPbPu32B`, `BytesLe`, `DrKey32`, `DrKeyLe32`) & `k`-decoupled
   `Sat (Shp.unif pqCap B N)` / `ValFitsW` / `BaseFits` bridges (§1):**
   * `sat_unif_of_baseFits_listsLe_natsLe` and `sat_unif_of_bytesLe` decouple the base-blob block
     bound `B` (constant in query index `k`) from the list-length / nat-counter bound `N`
     (growing linearly in `k`), eliminating `Bk0 + k * δ` overflow at `w = 64` when `b.q_on = 0`
     (`b.q_total ~ 2 ^ 26`) while scaling to `w = 192, n = 2 ^ 130`.
   * `gsuppFiniteAll_nativeAnsA` (and closed specializations for `pqAuthPrimAnsBridge`,
     `pqAuthSigDdhAnsBridge`, `pqPrfMkAnsBridge`, `pqPrfHmacAnsBridge`) yields `CompXB` (`Bm = 35`)
     via `CompXBExact.compXB_exactX` for every computation over `reSampI _ f`.
2. **State invariants `AuthBaseStInv`, `AuthFixedStInv`, `IdealShadowInv` (exact honest key byte
   lengths) & worst-case `AuthWorstBaseInv`, `AuthWorstFixedInv`, `IdealShadowWorstInv` (§2):**
   * Parametric in `(S : Setup) (b : QueryBudget) (B_spqr B_pt B_ct k : ℕ)` (working at both
     `8192` and `2 ^ 17`, as well as `n = 2 ^ 130`), with `ValFitsW w sEnc` (`64 ≤ w`), `BaseFits`,
     and `Sat sEnc _ (Shp.unif pqCap ...)` corollaries.
   * Worst-case `nativeAnsA` counterparts preserve `DrKeyLe32` (`dk.2.2.length ≤ 32`) on all
     `roCache` and `ahsIdealSessions` entries unconditionally (because `drKey` is always sampled via
     `.drKey96` or `dfltDrKeyE`, never oracle-returned).
3. **Generic `AuthShadowWrapH` combinator lemmas (§3):**
   * `SOK` (`NatRange.Sat` / `Shp.unif`), `compFitsW w sEnc`, `CompXB` (`exactX`), `compQFit`, and
     `gsupp` invariant preservation across `shadowInitC`, `shadowArmC`, `shadowFstC`, `shadowBindC`,
     `shadowBind2C` (plus `swapShadowRen`, `skipShadowRen`, `shPreRen`, `shPostRen`, and
     `sok_syncFixedShadowRespC`).
4. **`compQFit (AuthDomShort B_spqr B_pt B_ct)` & monotonicity (`AuthMkDomShort`, `AuthHmDomShort`,
   `AuthSigDdhDomShort`) + offline/admin arms & shared `AuthPrfHoist` helpers (§4):**
   * Syntactic `NoVarLenPrimB` discharger + `canon*C` / `reSampC` / `lift*` transfers proving
     unconditional `QueriesArgIn` and `compQFit` across all 10 offline/admin arms
     (`initPrin1Key{,Fixed}KB`, `corrupt{,Fixed}KB`, `genSpk{,Fixed}KB`, `genOpk{,Fixed}KB`,
     `register{,Fixed}KB`) and all shared `AuthPrfHoist` / `AuthPrfBase` helpers (`findHonestHC`,
     `isGameSpkHC`, `isGameOpkHC`, `koskBundleOkHC`, `resolveSigPkHC`,
     `checkBundleProvenanceExactHC`, `checkBundleSpkHonIdealHC`, `spkHonIdealFromPeerHC`,
     `matchIdealHC`, `prepareAuthHybridRecvHC`, `finishAuthHybridSendHC`,
     `finishCpaHC`, `finishIntHC`, `hkdfRoC`, `rootRoC`, `finalizeAuthFixedKDsl`), plus step
     invariant preservation and `CompXB` / `compFitsW`.
5. **Shared `authGame` query / response wire bounds (`authQ_bytesLe_of_encQ`, `authRSer ≤ authNIO n`) (§5).**
6. **Concrete satisfiability witnesses at BOTH `w = 64` and `w = 192, n = 2 ^ 130` (§6).**
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec Fits wordsFor)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface SigCodec pqAtomicSig pqAtomicOps)
open SignalPqxdh (Setup SetupFits32 QueryBudget Bytes PreKeyMsg AuthQuery)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open SignalPqxdh.Security.RAM (authGame)
open SignalPqxdh.Security.ReductionDsl (authStateTy principalEntryTy spkBundleEntryTy opkEntryTy
  authSessionEntryTy)
open SignalPqxdh.Security.ReductionDsl.AuthPrf (authSlotStateTy idealAuthSessionTy initKemRecordTy
  recvKemRecordTy p8PeerTy)
open SignalPqxdh.Security.ReductionDsl.AuthPrf renaming
  authStateTy → PrfAuthStateTy,
  principalEntryTy → PrfPrincipalEntryTy

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedCtx mapComp compRename liftRen
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authBaseAtomicTy authFixedAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (swapShadowRen
  skipShadowRen shPreRen shPostRen shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW EnvFitsW wireEval gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite
  fsWordA_ansFinite wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (wfit_of_pbTy pqLawful)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthPrimIface_shape pqPrfMkIface_shape
  pqPrfHmacIface_shape)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (lift_get wireEval_rename compFitsW_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Ty.maxW)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (Comp.baseFits_gsupp_q)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards (ListsLe)
open Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps (NatsLe natsLe_mono)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (QueriesArgIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (compQFit_of_queriesArgIn)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge layNoNat pqAuthPrimAnsBridge
  pqPrfMkAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.DslWordCodecProofs (encode_length packBits_length)

/-- Padding constant bounding `(t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L`
on any `layNoNat L = true` layout. -/
@[expose] def layPad1 {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit => 0
  | _, .bool => 0
  | _, .base _ _ => 1
  | _, .opt L => layPad1 L + 1
  | _, .prod L M => layPad1 L + layPad1 M
  | _, .sum L M => max (layPad1 L) (layPad1 M) + 1
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => 0

private theorem wordEnc_one_le_layEnc {S : Sig} [SigCodec S] :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      (t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L
  | _, .unit, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .bool, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .base b _, _, v => by
      have hlen : ((Ty.base b : Ty S).wordEnc 1 v).length =
          wordsFor 1 ((SigCodec.codec b).encode v).length + 1 := by
        simp only [Ty.wordEnc, List.length_cons, packBits_length (by decide : 0 < 1)]
      have hwf : wordsFor 1 ((SigCodec.codec b).encode v).length =
          ((SigCodec.codec b).encode v).length := by
        simp [wordsFor]
      rw [hlen, hwf]
      simp only [layEnc, sEnc, layPad1]
      omega
  | _, .opt _, _, none => by simp [layEnc, layPad1, Ty.wordEnc]; omega
  | _, .opt L, h, some a => by
      have ih := wordEnc_one_le_layEnc L h a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .prod L M, h, v => by
      have ih1 := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 v.1
      have ih2 := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_append]
      omega
  | _, .sum L _, h, .inl a => by
      have ih := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .sum _ M, h, .inr b => by
      have ih := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 b
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ =>
      Bool.noConfusion h

/-- Any `PqIfaceAnsBridge` with `wfin (I.cod g)` has finite guarded supports under `B.nativeAnsA cap`
(for both `I` and `reSampI I f`), unlocking `CompXBExact.compXB_exactX` (`Bm = 35`) everywhere! -/
theorem gsuppFiniteAll_nativeAnsA {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (cap : ℕ)
    (hfin : ∀ g : I.Tag, Computational.Proofs.WordRAM.Compile.GsuppFiniteA.wfin (I.cod g)) :
    GsuppFiniteAll I (B.nativeAnsA cap) := by
  refine gsupp_finite_of_ansFinite (B.nativeAnsA cap) fun g x => ?_
  refine (fsWordA_ansFinite pqLawful 1 (2 * cap + layPad1 (B.codLay g)) I hfin g x).subset ?_
  intro y hy
  change (@BitCodec.encode _ ((I.cod g).wordCodec 1) y).length ≤ 2 * cap + layPad1 (B.codLay g)
  rw [encode_length 1 (I.cod g) y]
  change ((I.cod g).wordEnc 1 y).length * 1 ≤ 2 * cap + layPad1 (B.codLay g)
  rw [Nat.mul_one]
  exact (wordEnc_one_le_layEnc (B.codLay g) (B.noNat g) y).trans (by
    have hcap : (layEnc sEnc (B.codLay g) y).length ≤ cap := hy
    omega)

theorem gsuppFiniteAll_reSamp_nativeAnsA {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (f : SampFn I) (cap : ℕ)
    (hfin : ∀ g : I.Tag, Computational.Proofs.WordRAM.Compile.GsuppFiniteA.wfin (I.cod g)) :
    GsuppFiniteAll (reSampI I f) (B.nativeAnsA cap) :=
  gsuppFiniteAll_nativeAnsA (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.ansBridgeReSamp B f)
    cap hfin

theorem pqAuthPrim_gsuppFiniteAll (f : SampFn pqAuthPrimIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f) (pqAuthPrimAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqAuthPrimAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqAuthPrimIface_shape.cod g)))

theorem pqPrfMk_gsuppFiniteAll (f : SampFn pqPrfMkIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqPrfMkIface f) (pqPrfMkAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqPrfMkAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqPrfMkIface_shape.cod g)))

theorem pqPrfHmac_gsuppFiniteAll (f : SampFn pqPrfHmacIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqPrfHmacIface f) (pqPrfHmacAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqPrfHmacAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqPrfHmacIface_shape.cod g)))

/-! ## §3. Generic `AuthShadowWrapH` Combinator Lemmas (`SOK`, `compFitsW`, `CompXB`, `compQFit`, `gsupp`) -/

section ShadowCombinators

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}

/-- `compQFit` is invariant under `compRename` along agreeing environments. -/
theorem compQFit_rename (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S_sig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (compRename ξ c) ρ' ↔ compQFit A Q c ρ) := by
  induction c with
  | ret _ | sample _ _ => intros; exact Iff.rfl
  | query g e =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | ite b c d ihc ihd =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval b ξ ρ ρ' hρ]
      split_ifs <;> [exact ihc ξ ρ ρ' hρ; exact ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | caseSum e l r ihl ihr =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)
  | iter n e body ihb =>
      intro Δ ξ ρ ρ' hρ
      have hwe : (fun a => wireEval (compRename (liftRen ξ) body) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_rename body (liftRen ξ) (.cons a ρ) (.cons a ρ') (lift_get ξ hρ a)
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ, hwe]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        ihb (liftRen ξ) (.cons a ρ) (.cons a ρ') (lift_get ξ hρ a)
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ]
      exact forall₂_congr fun x _ => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | foldM K l z f ihf =>
      intro Δ ξ ρ ρ' hρ
      have hwe : (fun x acc => wireEval (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_rename f (liftRen (liftRen ξ))
          (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) x)
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval z ξ ρ ρ' hρ, hwe]
      exact forall₂_congr fun _ _ => forall₂_congr fun x _ => forall₂_congr fun acc _ =>
        ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (lift_get _ (lift_get ξ hρ acc) x)

end ShadowCombinators

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
