/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`evalCompR`, `RIfHooks`, `pqAuthPrimIface` types in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
-- proof-setup: allow-public-import (`pqECNatAuthPrimG`, `nativeAnsAG`, `auAuthPrimCapG` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
-- proof-setup: allow-public-import (`authAnsCap` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
-- proof-setup: allow-public-import (`AutoPqCanonMiscCore.isGameKindB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
-- proof-setup: allow-public-import (`AuthDomShort` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
-- proof-setup: allow-public-import (`AuthHmDomShort` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
-- proof-setup: allow-public-import (`AuHmShortDom` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import ProofLib.Solvers

/-!
# Shared `pqAuthPrimIface` / `pqPrfHmacIface` / `pqPrfMkIface` Regime Hooks (`PqAuthRegimePrim`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides interface-reusable hooks for `PqAuthRegimeComp.evalCompR` across all `Auth` arms:
1. Atomic sampler hook (`authAtomicSmpEval`, `AuthAtomicSmpOk`, `authAtomicSmpEval_ok`);
2. Unified `AuthPTagDomQ` discharging `AuthDomShort (2 ^ 17)^3` and `AuPrimVarBudLe authAnsCap`,
   plus `pqPrimHooksDom` / `pqPrimHooksShort` and `gsupp_mono_ans` / `compOps_reSampC`;
3. Honest-run `HonestPrimAnsR`, `pqPrimHooksHonest`, and `RespFitR` / `encode_rdec_le_of_respFitR`;
4. `AuthQuery` online/offline shapes and `pqPrfHmacIface` / `pqPrfMkIface` hooks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Iface PB PTag PU32 Ty atomicBaseSamplers pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes PreKeyBundleInput
  PreKeyMsg QueryBudget Setup SetupFits32 authSpec isAuthRoQuery isAuthRoRootQuery kyberCtLen
  kyberPkLen prfHmacSpec prfMsgKeysSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeysOfV pqAuthPrimIface
  pqPrfHmacIface pqPrfMkIface preKeyMsgT)
open _root_.SignalPqxdh.LegacyCosted (authRT authRdec)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (authRdec_embedVal embedVal_projVal projVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadDec_byte_len_le aeadEnc_byte_len_le
  authResponse_shortAns_of_queryFit chainKdf_byte_lens deriveMsgKeys_byte_lens encode_bytes_len
  encode_nat_len_le encode_option_len_le hkdfDerive96_byte_lens rootCreateChain_byte_lens
  shortAnsAt_singleOracleSigma_iff sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (sEnc_bv128_length sEnc_bv256_length)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (sEnc_bv512_length)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (sEnc_pu32_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuHmShortDom AuMkShortDom AuShortPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (isGameKindB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPrimC
  canonAuthPrimC_queries canonPrfHmacC canonPrfHmacC_queries canonPrfMkC canonPrfMkC_queries
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (RIfHooks RIfHooksSound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (LinB NatB RShp WorkP
  pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG
  auPTagCapG_of_shortAnsAt auPrfHmacCapG auPrfMkCapG isVarAuthPTag layEnc_le_of_shortAnsAt
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (IntAnsHonest MkAnsHonest
  PrimAnsHonest isQueryBoundP_mono_pred pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay fmTagLay msgKeysLay
  pbLay_layEnc pqAuthPrimAnsBridge pqAuthPrimCodLay pqPrfHmacAnsBridge pqPrfMkAnsBridge
  sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay ptagLay)

/-! ## §1. Atomic Sampler Hook & `pqBaseSampFn_support_eq` -/

theorem pqBaseSampFn_support_eq (w : ℕ) (hw : 0 < w)
    (s : (atomicBaseSamplers 0 Empty).Samp)
    (x : ((atomicBaseSamplers 0 Empty).sDom s).denote) :
    support (pqBaseSampFn w hw s x) = support ((atomicBaseSamplers 0 Empty).samp s x) :=
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)

/-- Sampler precondition on `atomicBaseSamplers 0 Empty`: every `.index N` draw satisfies `N ≤ N0`. -/
@[expose] def AuthAtomicSmpOk (N0 : ℕ) : (atomicBaseSamplers 0 Empty).Samp → Prop
  | .index N => N ≤ N0
  | _ => True

/-- Shared atomic sampler hook (charge `6`; `.index N` bounded by `N0`). -/
@[expose] def authAtomicSmpEval :
    (s : (atomicBaseSamplers 0 Empty).Samp) → RShp ((atomicBaseSamplers 0 Empty).sDom s) →
      Option (RShp ((atomicBaseSamplers 0 Empty).sTy s) × WorkP)
  | .bool, _ => some (BoolAbs.top, WorkP.const 6)
  | .index _, _ => some (NatB.ofN, WorkP.const 6)
  | .base .bv128, _ | .base .bv256, _ | .base .bv512, _ => some ((), WorkP.const 6)

private theorem sampleIndex_le (N : ℕ) : ∀ y ∈ support (_root_.ReductionDsl.sampleIndex N), y ≤ N := by
  intro y hy; unfold _root_.ReductionDsl.sampleIndex at hy; split at hy
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨a, _, rfl⟩ := hy; exact Nat.le_of_lt a.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hy; bound_solve

theorem authAtomicSmpEval_ok {w M N0 : ℕ} {F : AuthKindFuels}
    (s : (atomicBaseSamplers 0 Empty).Samp)
    (a : RShp ((atomicBaseSamplers 0 Empty).sDom s))
    (out : RShp ((atomicBaseSamplers 0 Empty).sTy s)) (wp : WorkP) (idx : ℕ)
    (hs : AuthAtomicSmpOk N0 s) (he : authAtomicSmpEval s a = some (out, wp))
    (x : ((atomicBaseSamplers 0 Empty).sDom s).denote) :
    RShp.capsOk _ out = true ∧
    (∀ y ∈ support ((atomicBaseSamplers 0 Empty).samp s x),
      AbsVal.Sat pqBaseAbs w ((atomicBaseSamplers 0 Empty).sTy s)
        (RShp.toAbsVal M idx N0 _ out) y) ∧
    6 ≤ wp.eval F M := by
  have hw6 : 6 ≤ (WorkP.const 6).eval F M := by simp [WorkP.eval, WorkP.const]
  cases s with
  | bool =>
      simp only [authAtomicSmpEval, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, fun _ _ => trivial, hw6⟩
  | index N =>
      simp only [authAtomicSmpEval, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨rfl, fun y hy => ?_, hw6⟩
      simpa [AbsVal.Sat, RShp.toAbsVal, NatB.ofN, NatB.eval] using (sampleIndex_le N y hy).trans hs
  | base b =>
      cases b <;> simp only [authAtomicSmpEval, Option.some.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
      · exact ⟨rfl, fun y _ => ⟨trivial, le_rfl, (sEnc_bv128_length 0 Empty y).le⟩, hw6⟩
      · exact ⟨rfl, fun y _ => ⟨trivial, le_rfl, (sEnc_bv256_length 0 Empty y).le⟩, hw6⟩
      · exact ⟨rfl, fun y _ => ⟨trivial, le_rfl, (sEnc_bv512_length 0 Empty y).le⟩, hw6⟩

/-! ## §2. Unified `AuthPTagDomQ` & Worst-Case / Short `pqAuthPrimIface` Hooks -/

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have := encode_nat_len_le k
  have := Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 5)
  bound_solve

/-- Unified query-argument length precondition on `AuthPTag` (implies BOTH `AuthDomShort (2 ^ 17)^3`
and `pqPrimAnsBudget (t.enc x) ≤ authAnsCap` on all 4 variable SPQR/AEAD tags). -/
@[expose] def AuthPTagDomQ : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), (k, ad, pt) | .inr (.aeadDec _ _ _), (k, ad, pt) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 260000 ∧ pt.length ≤ 131072
  | _, _ => True

theorem authPTagDomQ_to_domShort (t : AuthPTag) (x : t.dom.denote) (hx : AuthPTagDomQ t x) :
    AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) t x := by
  rcases t with t0 | t0
  · trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ => exact hx
    | aeadEnc _ _ _ | aeadDec _ _ _ => exact hx.2.2.2.2
    | _ => trivial

theorem authPTagDomQ_to_varBud (t : AuthPTag) (x : t.dom.denote) (hx : AuthPTagDomQ t x)
    (hVar : isVarAuthPTag t = true) : pqPrimAnsBudget (t.enc x) ≤ authAnsCap := by
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  have h2 (m : ℕ) (a b : Bytes) (hm : m < 31) (_ : a.length ≤ 14563) (_ : b.length ≤ 131072) :
      2 * (BitCodec.encode m ++ BitCodec.encode a ++ BitCodec.encode b).length + 2 ^ 18 ≤
        authAnsCap := by
    have := encode_nat_le12 hm; simp only [List.length_append, hcap, encode_bytes_len]; bound_solve
  have h5 (m : ℕ) (ck mk iv ad pt : Bytes) (hm : m < 31)
      (_ : ck.length ≤ 14563) (_ : mk.length ≤ 14563) (_ : iv.length ≤ 14563)
      (_ : ad.length ≤ 260000) (_ : pt.length ≤ 131072) :
      2 * (BitCodec.encode m ++ (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++
        BitCodec.encode ad ++ BitCodec.encode pt).length + 2 ^ 18 ≤ authAnsCap := by
    have := encode_nat_le12 hm; simp only [List.length_append, hcap, encode_bytes_len]; bound_solve
  rcases t with t0 | t0
  · cases t0 <;> cases hVar
  · cases t0 with
    | spqrInitSend _ _ =>
        exact h2 14 x.1 x.2 (by decide) (hx.1.trans (by decide)) (hx.2.trans (by decide))
    | spqrInitRecv _ _ => exact h2 15 x.1 x.2 (by decide) (hx.1.trans (by decide)) hx.2
    | aeadEnc _ _ _ =>
        exact h5 17 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 (by decide)
          hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    | aeadDec _ _ _ =>
        exact h5 18 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 (by decide)
          hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    | _ => cases hVar

theorem authPTagDomQ_to_nativeAns (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hx : AuthPTagDomQ t x)
    (hS : ShortAnsAt primSpec pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x)
      (pqAuthPrimAnsBridge.ansFwd t x y)) :
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) t x y :=
  auPTagCapG_of_shortAnsAt t x y hS (authPTagDomQ_to_varBud t x hx)

/-- Check `LinB.eval M b ≤ k` for all `M ≤ 116508 = 2 ^ 20 / 9`. -/
@[expose] def linLeAtMaxM (k : ℕ) (b : LinB) : Bool :=
  decide (b.c + b.aM * 116508 ≤ k)

theorem linLeAtMaxM_ok {M k : ℕ} (hM : M ≤ 116508) {b : LinB}
    (h : linLeAtMaxM k b = true) : b.eval M ≤ k := by
  simp only [linLeAtMaxM, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_left b.aM hM; dsimp only [LinB.eval]; bound_solve

/-- Parameterized executable `AuthPTag` argument check (`kCap`, `adCap` on AEAD keys/AD). -/
@[expose] def authPTagArgChkOf (kCap adCap : ℕ) : (t : AuthPTag) → RShp t.dom → Bool
  | .inr (.spqrInitSend _ _), (bk, br) => linLeAtMaxM 32 bk && linLeAtMaxM 32 br
  | .inr (.spqrInitRecv _ _), (bk, bm) => linLeAtMaxM 32 bk && linLeAtMaxM 131072 bm
  | .inr (.aeadEnc _ _ _), ((bk1, (bk2, bk3)), (bad, bpt))
  | .inr (.aeadDec _ _ _), ((bk1, (bk2, bk3)), (bad, bpt)) =>
      linLeAtMaxM kCap bk1 && linLeAtMaxM kCap bk2 && linLeAtMaxM kCap bk3 &&
      linLeAtMaxM adCap bad && linLeAtMaxM 131072 bpt
  | _, _ => true

/-- Executable `AuthPTagDomQ` check on symbolic `RShp t.dom` (sound for `M ≤ 116508`). -/
@[expose] def authPTagArgChk (t : AuthPTag) (a : RShp t.dom) : Bool :=
  authPTagArgChkOf 14563 260000 t a

/-- Executable `AuShortPTag` check on symbolic `RShp t.dom` (sound for `M ≤ 116508`). -/
@[expose] def auShortPTagChk (t : AuthPTag) (a : RShp t.dom) : Bool :=
  authPTagArgChkOf 16384 180000 t a

/-- Executable `AuthDomShort (2 ^ 17)^3` check on symbolic `RShp t.dom` (sound for `M ≤ 116508`). -/
@[expose] def authPTagArgChkDom : (t : AuthPTag) → RShp t.dom → Bool
  | .inr (.spqrInitSend _ _), (bk, br) => linLeAtMaxM 32 bk && linLeAtMaxM 32 br
  | .inr (.spqrInitRecv _ _), (bk, bm) => linLeAtMaxM 32 bk && linLeAtMaxM 131072 bm
  | .inr (.aeadEnc _ _ _), (_, (_, bpt)) | .inr (.aeadDec _ _ _), (_, (_, bpt)) =>
      linLeAtMaxM 131072 bpt
  | _, _ => true

theorem authPTagArgChkDom_ok {w M idx N0 : ℕ} (hM : M ≤ 116508) (t : AuthPTag)
    (a : RShp t.dom) (h : authPTagArgChkDom t a = true) (x : t.dom.denote)
    (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) t x := by
  rcases t with t0 | t0
  · trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ =>
        simp only [authPTagArgChkDom, Bool.and_eq_true] at h
        exact ⟨hx.1.1.trans (linLeAtMaxM_ok hM h.1), hx.2.1.trans (linLeAtMaxM_ok hM h.2)⟩
    | aeadEnc _ _ _ | aeadDec _ _ _ => exact hx.2.2.1.trans (linLeAtMaxM_ok hM h)
    | _ => trivial

private theorem authPTagArgChkOf_ok {w M idx N0 kCap adCap : ℕ} (hM : M ≤ 116508)
    (P : (t : AuthPTag) → t.dom.denote → Prop)
    (hS : ∀ p c (x : (AuthPTag.dom (.inr (.spqrInitSend p c))).denote),
      x.1.length ≤ 32 ∧ x.2.length ≤ 32 → P _ x)
    (hR : ∀ p c (x : (AuthPTag.dom (.inr (.spqrInitRecv p c))).denote),
      x.1.length ≤ 32 ∧ x.2.length ≤ 131072 → P _ x)
    (hE : ∀ a b c (x : (AuthPTag.dom (.inr (.aeadEnc a b c))).denote),
      x.1.1.length ≤ kCap ∧ x.1.2.1.length ≤ kCap ∧ x.1.2.2.length ≤ kCap ∧
        x.2.1.length ≤ adCap ∧ x.2.2.length ≤ 131072 → P _ x)
    (hD : ∀ a b c (x : (AuthPTag.dom (.inr (.aeadDec a b c))).denote),
      x.1.1.length ≤ kCap ∧ x.1.2.1.length ≤ kCap ∧ x.1.2.2.length ≤ kCap ∧
        x.2.1.length ≤ adCap ∧ x.2.2.length ≤ 131072 → P _ x)
    (hO : ∀ t x, (∀ p c, t ≠ .inr (.spqrInitSend p c)) → (∀ p c, t ≠ .inr (.spqrInitRecv p c)) →
      (∀ a b c, t ≠ .inr (.aeadEnc a b c)) → (∀ a b c, t ≠ .inr (.aeadDec a b c)) → P t x)
    (t : AuthPTag) (a : RShp t.dom) (h : authPTagArgChkOf kCap adCap t a = true)
    (x : t.dom.denote) (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    P t x := by
  rcases t with t0 | t0
  · exact hO _ _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
  · cases t0 with
    | spqrInitSend p c =>
        simp only [authPTagArgChkOf, Bool.and_eq_true] at h
        exact hS p c x ⟨hx.1.1.trans (linLeAtMaxM_ok hM h.1), hx.2.1.trans (linLeAtMaxM_ok hM h.2)⟩
    | spqrInitRecv p c =>
        simp only [authPTagArgChkOf, Bool.and_eq_true] at h
        exact hR p c x ⟨hx.1.1.trans (linLeAtMaxM_ok hM h.1), hx.2.1.trans (linLeAtMaxM_ok hM h.2)⟩
    | aeadEnc a0 b0 c0 =>
        simp only [authPTagArgChkOf, Bool.and_eq_true] at h
        exact hE a0 b0 c0 x ⟨hx.1.1.1.trans (linLeAtMaxM_ok hM h.1.1.1.1),
          hx.1.2.1.1.trans (linLeAtMaxM_ok hM h.1.1.1.2), hx.1.2.2.1.trans (linLeAtMaxM_ok hM h.1.1.2),
          hx.2.1.1.trans (linLeAtMaxM_ok hM h.1.2), hx.2.2.1.trans (linLeAtMaxM_ok hM h.2)⟩
    | aeadDec a0 b0 c0 =>
        simp only [authPTagArgChkOf, Bool.and_eq_true] at h
        exact hD a0 b0 c0 x ⟨hx.1.1.1.trans (linLeAtMaxM_ok hM h.1.1.1.1),
          hx.1.2.1.1.trans (linLeAtMaxM_ok hM h.1.1.1.2), hx.1.2.2.1.trans (linLeAtMaxM_ok hM h.1.1.2),
          hx.2.1.1.trans (linLeAtMaxM_ok hM h.1.2), hx.2.2.1.trans (linLeAtMaxM_ok hM h.2)⟩
    | _ =>
        exact hO _ _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)

theorem authPTagArgChk_ok {w M idx N0 : ℕ} (hM : M ≤ 116508) (t : AuthPTag)
    (a : RShp t.dom) (h : authPTagArgChk t a = true) (x : t.dom.denote)
    (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    AuthPTagDomQ t x :=
  authPTagArgChkOf_ok hM AuthPTagDomQ (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun t _ hs hr he hd => by
      rcases t with t | t
      · trivial
      · cases t with
        | spqrInitSend p c => exact (hs p c rfl).elim
        | spqrInitRecv p c => exact (hr p c rfl).elim
        | aeadEnc a b c => exact (he a b c rfl).elim
        | aeadDec a b c => exact (hd a b c rfl).elim
        | _ => trivial) t a h x hx

private theorem auShortPTagChk_ok {w M idx N0 : ℕ} (hM : M ≤ 116508) (t : AuthPTag)
    (a : RShp t.dom) (h : auShortPTagChk t a = true) (x : t.dom.denote)
    (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    AuShortPTag t x :=
  authPTagArgChkOf_ok hM AuShortPTag (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun t _ hs hr he hd => by
      rcases t with t | t
      · trivial
      · cases t with
        | spqrInitSend p c => exact (hs p c rfl).elim
        | spqrInitRecv p c => exact (hr p c rfl).elim
        | aeadEnc a b c => exact (he a b c rfl).elim
        | aeadDec a b c => exact (hd a b c rfl).elim
        | _ => trivial) t a h x hx

/-- Linear bit-length bound for `BitCodec.encode (t.enc x)` (`12` tag bits + `9 * |bs| + 1` per leaf). -/
@[expose] def authPTagBitCap : (t : AuthPTag) → RShp t.dom → LinB
  | .inl .x25519, (a, b) | .inl .kemEncaps, (a, b) | .inl .kemDecaps, (a, b)
  | .inr .rootCreateChain, (a, b) | .inr (.spqrInitSend _ _), (a, b)
  | .inr (.spqrInitRecv _ _), (a, b) =>
      ⟨14 + 9 * (a.c + b.c), 9 * (a.aM + b.aM)⟩
  | .inl .x25519Base, a | .inl .isCanonical, a | .inl .pow8, a | .inl .sigPkGen, a
  | .inl .kemKeyGen, a | .inl (.hkdfDerive96 _), a
  | .inr .chainKdfSeed, a | .inr .chainKdfNext, a =>
      ⟨13 + 9 * a.c, 9 * a.aM⟩
  | .inl (.sigSign _), (a, (b, c)) | .inl (.sigVerify _), (a, (b, c)) =>
      ⟨15 + 9 * (a.c + b.c + c.c), 9 * (a.aM + b.aM + c.aM)⟩
  | .inr (.deriveMsgKeys _), (a, (_, b)) =>
      ⟨15 + 9 * (a.c + b.c), 9 * (a.aM + b.aM)⟩
  | .inr (.aeadEnc _ _ _), ((k1, (k2, k3)), (ad, pt))
  | .inr (.aeadDec _ _ _), ((k1, (k2, k3)), (ad, pt)) =>
      ⟨17 + 9 * (k1.c + k2.c + k3.c + ad.c + pt.c),
       9 * (k1.aM + k2.aM + k3.aM + ad.aM + pt.aM)⟩

theorem authPTagBitCap_ok {w M idx N0 : ℕ} (t : AuthPTag) (a : RShp t.dom)
    (x : t.dom.denote) (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    (BitCodec.encode (t.enc x)).length ≤ (authPTagBitCap t a).eval M := by
  have h1 : ∀ k < 31, ∀ (u : Bytes) (su : LinB), u.length ≤ su.eval M →
      (BitCodec.encode k ++ BitCodec.encode u).length ≤ (⟨13 + 9 * su.c, 9 * su.aM⟩ : LinB).eval M := by
    intro k hk u su hu; have := encode_nat_le12 hk
    simp only [List.length_append, encode_bytes_len, LinB.eval] at hu ⊢
    have : 9 * su.aM * M = 9 * (su.aM * M) := by nat_ring
    bound_solve
  have h2 : ∀ k < 31, ∀ (u v : Bytes) (su sv : LinB), u.length ≤ su.eval M → v.length ≤ sv.eval M →
      (BitCodec.encode k ++ BitCodec.encode u ++ BitCodec.encode v).length ≤
        (⟨14 + 9 * (su.c + sv.c), 9 * (su.aM + sv.aM)⟩ : LinB).eval M := by
    intro k hk u v su sv hu hv; have := encode_nat_le12 hk
    simp only [List.length_append, encode_bytes_len, LinB.eval] at hu hv ⊢
    have : 9 * (su.aM + sv.aM) * M = 9 * (su.aM * M) + 9 * (sv.aM * M) := by nat_ring
    bound_solve
  have h3 : ∀ k < 31, ∀ (u v z : Bytes) (su sv sz : LinB),
      u.length ≤ su.eval M → v.length ≤ sv.eval M → z.length ≤ sz.eval M →
      (BitCodec.encode k ++ BitCodec.encode u ++ BitCodec.encode v ++ BitCodec.encode z).length ≤
        (⟨15 + 9 * (su.c + sv.c + sz.c), 9 * (su.aM + sv.aM + sz.aM)⟩ : LinB).eval M := by
    intro k hk u v z su sv sz hu hv hz; have := encode_nat_le12 hk
    simp only [List.length_append, encode_bytes_len, LinB.eval] at hu hv hz ⊢
    have : 9 * (su.aM + sv.aM + sz.aM) * M =
        9 * (su.aM * M) + 9 * (sv.aM * M) + 9 * (sz.aM * M) := by nat_ring
    bound_solve
  have h5 : ∀ k < 31, ∀ (x1 x2 x3 x4 x5 : Bytes) (a1 a2 a3 a4 a5 : LinB),
      x1.length ≤ a1.eval M → x2.length ≤ a2.eval M → x3.length ≤ a3.eval M →
      x4.length ≤ a4.eval M → x5.length ≤ a5.eval M →
      (BitCodec.encode k ++ (BitCodec.encode x1 ++ BitCodec.encode x2 ++ BitCodec.encode x3) ++
        BitCodec.encode x4 ++ BitCodec.encode x5).length ≤
        (⟨17 + 9 * (a1.c + a2.c + a3.c + a4.c + a5.c),
          9 * (a1.aM + a2.aM + a3.aM + a4.aM + a5.aM)⟩ : LinB).eval M := by
    intro k hk x1 x2 x3 x4 x5 a1 a2 a3 a4 a5 hx1 hx2 hx3 hx4 hx5; have := encode_nat_le12 hk
    simp only [List.length_append, encode_bytes_len, LinB.eval] at hx1 hx2 hx3 hx4 hx5 ⊢
    have : 9 * (a1.aM + a2.aM + a3.aM + a4.aM + a5.aM) * M =
        9 * (a1.aM * M) + 9 * (a2.aM * M) + 9 * (a3.aM * M) +
        9 * (a4.aM * M) + 9 * (a5.aM * M) := by nat_ring
    bound_solve
  rcases t with t0 | t0
  · cases t0 with
    | x25519 => exact h2 0 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | x25519Base => exact h1 1 (by decide) x a hx.1
    | isCanonical => exact h1 2 (by decide) x a hx.1
    | pow8 => exact h1 3 (by decide) x a hx.1
    | sigPkGen => exact h1 4 (by decide) x a hx.1
    | sigSign _ => exact h3 5 (by decide) x.1 x.2.1 x.2.2 a.1 a.2.1 a.2.2 hx.1.1 hx.2.1.1 hx.2.2.1
    | sigVerify _ => exact h3 6 (by decide) x.1 x.2.1 x.2.2 a.1 a.2.1 a.2.2 hx.1.1 hx.2.1.1 hx.2.2.1
    | kemKeyGen => exact h1 7 (by decide) x a hx.1
    | kemEncaps => exact h2 8 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | kemDecaps => exact h2 9 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | hkdfDerive96 _ => exact h1 10 (by decide) x a hx.1
  · cases t0 with
    | rootCreateChain => exact h2 11 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | chainKdfSeed => exact h1 12 (by decide) x a hx.1
    | chainKdfNext => exact h1 13 (by decide) x a hx.1
    | spqrInitSend _ _ => exact h2 14 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | spqrInitRecv _ _ => exact h2 15 (by decide) x.1 x.2 a.1 a.2 hx.1.1 hx.2.1
    | deriveMsgKeys _ =>
        rcases a with ⟨a1, atag, a2⟩; rcases x with ⟨x1, x2⟩
        have hk := encode_nat_le12 (k := 16) (by decide)
        have h1x : x1.length ≤ a1.eval M := hx.1.1
        have hopt : (BitCodec.encode x2).length ≤ 1 + (9 * a2.eval M + 1) := by
          refine encode_option_len_le x2 (9 * a2.eval M + 1) fun s hs => ?_
          rw [hs] at hx; rw [encode_bytes_len]
          have h2x : s.length ≤ a2.eval M := by
            cases atag with | bot | none => cases hx.2 | some | any => exact hx.2.1
          bound_solve
        change (BitCodec.encode (16 : ℕ) ++ BitCodec.encode x1 ++ BitCodec.encode x2).length ≤ _
        simp only [List.length_append, authPTagBitCap, LinB.eval] at h1x hopt ⊢
        rw [encode_bytes_len]
        have : 9 * (a1.aM + a2.aM) * M = 9 * (a1.aM * M) + 9 * (a2.aM * M) := by nat_ring
        bound_solve
    | aeadEnc _ _ _ =>
        exact h5 17 (by decide) x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2
          hx.1.1.1 hx.1.2.1.1 hx.1.2.2.1 hx.2.1.1 hx.2.2.1
    | aeadDec _ _ _ =>
        exact h5 18 (by decide) x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2
          hx.1.1.1 hx.1.2.1.1 hx.1.2.2.1 hx.2.1.1 hx.2.2.1

/-- Worst-case answer shape on `AuthPTag` from `nativeAnsAG (auAuthPrimCapG authAnsCap)`. -/
@[expose] def authPTagWorstOut : (t : AuthPTag) → RShp t.cod
  | .inl .x25519 | .inl .x25519Base | .inl .pow8 | .inl .sigPkGen | .inl (.sigSign _)
  | .inr .chainKdfSeed | .inr .chainKdfNext => LinB.const 14563
  | .inl .isCanonical | .inl (.sigVerify _) => BoolAbs.top
  | .inl .kemKeyGen => (LinB.const 29127, LinB.const 29127)
  | .inl .kemEncaps => (.any, (LinB.const 29127, LinB.const 29127))
  | .inl .kemDecaps => (.any, LinB.const 14563)
  | .inl (.hkdfDerive96 _) | .inr (.deriveMsgKeys _) =>
      (LinB.const 14563, (LinB.const 14563, LinB.const 14563))
  | .inr .rootCreateChain => (LinB.const 14563, LinB.const 14563)
  | .inr (.spqrInitSend _ _) =>
      (.any, (LinB.const 932067, ((.any, LinB.const 932067), LinB.const 932067)))
  | .inr (.spqrInitRecv _ _) => (.any, (LinB.const 932067, (.any, LinB.const 932067)))
  | .inr (.aeadEnc _ _ _) => LinB.const 932067
  | .inr (.aeadDec _ _ _) => (.any, LinB.const 932067)

theorem authPTagWorstOut_capsOk (t : AuthPTag) : RShp.capsOk t.cod (authPTagWorstOut t) = true := by
  rcases t with t0 | t0 <;> cases t0 <;> rfl

private theorem bytes_le_of_pbLay {k : ℕ+} {cap : ℕ} {bs : Bytes}
    (h : (layEnc (@sEnc pqAtomicSig _) (pbLay k) bs).length ≤ cap) : bs.length ≤ cap / 9 := by
  rw [sEnc_eq_aEnc, pbLay_layEnc, bytes_encode_length] at h; bound_solve

private theorem layEnc_opt_some {t : Ty pqAtomicSig}
    (L : Computational.Proofs.WordRAM.Native.Layout.Lay t) (x : t.denote) :
    (layEnc (@sEnc pqAtomicSig _) (.opt L) (some x)).length =
      (layEnc (@sEnc pqAtomicSig _) L x).length + 1 := by simp [layEnc]

private theorem layEnc_prod {t u : Ty pqAtomicSig}
    (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
    (M : Computational.Proofs.WordRAM.Native.Layout.Lay u) (v : (t.prod u).denote) :
    (layEnc (@sEnc pqAtomicSig _) (.prod L M) v).length =
      (layEnc (@sEnc pqAtomicSig _) L v.1).length + (layEnc (@sEnc pqAtomicSig _) M v.2).length := by
  simp [layEnc]

private theorem sat_pbDom_const {w M : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes} (h : bs.length ≤ c) :
    AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.pbDom ((LinB.const c).eval M)) bs :=
  sat_pbDom (by simpa [LinB.eval, LinB.const] using h)

private theorem sat_pb_cap {w M cap c : ℕ} {k : ℕ+} {bs : Bytes} (hc : cap / 9 ≤ c)
    (h : (layEnc (@sEnc pqAtomicSig _) (pbLay k) bs).length ≤ cap) :
    AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.pbDom ((LinB.const c).eval M)) bs :=
  sat_pbDom_const ((bytes_le_of_pbLay h).trans hc)

theorem authPTagWorstOut_ok {w M idx N0 : ℕ} (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hy : nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) t x y) :
    AbsVal.Sat pqBaseAbs w t.cod (RShp.toAbsVal M idx N0 t.cod (authPTagWorstOut t)) y := by
  have hL : (layEnc (@sEnc pqAtomicSig _) (pqAuthPrimAnsBridge.codLay t) y).length ≤
      auAuthPrimCapG authAnsCap t := hy
  rcases t with t0 | t0
  · cases t0 with
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
        exact sat_pb_cap (cap := 2 ^ 17) (by decide) hL
    | isCanonical | sigVerify _ => trivial
    | kemKeyGen =>
        simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, ptagLay, layEnc_prod,
          auAuthPrimCapG, auPTagCapG] at hL
        exact ⟨sat_pb_cap (cap := 2 ^ 18) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 18) (by decide) (by bound_solve)⟩
    | kemEncaps =>
        cases y with
        | none => trivial
        | some _ =>
            simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, ptagLay,
              auAuthPrimCapG, auPTagCapG] at hL
            rw [layEnc_opt_some, layEnc_prod] at hL
            exact ⟨sat_pb_cap (cap := 2 ^ 18) (by decide) (by bound_solve),
              sat_pb_cap (cap := 2 ^ 18) (by decide) (by bound_solve)⟩
    | kemDecaps =>
        cases y with
        | none => trivial
        | some _ =>
            simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, ptagLay,
              auAuthPrimCapG, auPTagCapG] at hL
            rw [layEnc_opt_some] at hL
            exact sat_pb_cap (w := w) (cap := 2 ^ 17) (by decide) (by bound_solve)
    | hkdfDerive96 _ =>
        simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, ptagLay, layEnc_prod,
          auAuthPrimCapG, auPTagCapG] at hL
        exact ⟨sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve)⟩
  · cases t0 with
    | rootCreateChain =>
        simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay, layEnc_prod,
          auAuthPrimCapG, auPTagCapG] at hL
        exact ⟨sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve)⟩
    | chainKdfSeed | chainKdfNext => exact sat_pb_cap (cap := 2 ^ 17) (by decide) hL
    | deriveMsgKeys _ =>
        simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay, msgKeysLay,
          layEnc_prod, auAuthPrimCapG, auPTagCapG] at hL
        exact ⟨sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
          sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve)⟩
    | spqrInitSend _ _ =>
        cases y with
        | none => trivial
        | some v =>
            simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay,
              auAuthPrimCapG, auPTagCapG, authAnsCap] at hL
            rw [layEnc_opt_some, layEnc_prod, layEnc_prod] at hL
            refine ⟨sat_pb_cap (cap := 2 ^ 23) (by decide) (by bound_solve), ?_,
              sat_pb_cap (cap := 2 ^ 23) (by decide) (by bound_solve)⟩
            cases hs : v.2.1 with
            | none => trivial
            | some _ =>
                rw [hs, layEnc_opt_some] at hL
                exact sat_pb_cap (w := w) (cap := 2 ^ 23) (by decide) (by bound_solve)
    | spqrInitRecv _ _ =>
        cases y with
        | none => trivial
        | some v =>
            simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay,
              auAuthPrimCapG, auPTagCapG, authAnsCap] at hL
            rw [layEnc_opt_some, layEnc_prod] at hL
            refine ⟨sat_pb_cap (cap := 2 ^ 23) (by decide) (by bound_solve), ?_⟩
            cases hs : v.2 with
            | none => trivial
            | some _ =>
                rw [hs, layEnc_opt_some] at hL
                exact sat_pb_cap (w := w) (cap := 2 ^ 23) (by decide) (by bound_solve)
    | aeadEnc _ _ _ =>
        simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay,
          auAuthPrimCapG, auPTagCapG, authAnsCap] at hL
        exact sat_pb_cap (cap := 2 ^ 23) (by decide) hL
    | aeadDec _ _ _ =>
        cases y with
        | none => trivial
        | some _ =>
            simp only [pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, fmTagLay,
              auAuthPrimCapG, auPTagCapG, authAnsCap] at hL
            rw [layEnc_opt_some] at hL
            exact sat_pb_cap (w := w) (cap := 2 ^ 23) (by decide) (by bound_solve)

/-- Byte-length bound `≤ 2 ^ 25` on widened `AuthPTag` query inputs (ensures `pbytesWiden` `opFitsK` fits). -/
@[expose] def AuthPTagDomSmall : (t : AuthPTag) → t.dom.denote → Prop
  | .inl (.sigSign _), x | .inl (.sigVerify _), x => x.2.1.length ≤ 2 ^ 25
  | .inl (.hkdfDerive96 _), x => x.length ≤ 2 ^ 25
  | .inr (.spqrInitRecv _ _), x => x.2.length ≤ 2 ^ 25
  | .inr (.deriveMsgKeys _), x => match x.2 with | none => True | some bs => bs.length ≤ 2 ^ 25
  | .inr (.aeadEnc _ _ _), x | .inr (.aeadDec _ _ _), x =>
      x.2.1.length ≤ 2 ^ 25 ∧ x.2.2.length ≤ 2 ^ 25
  | _, _ => True

private theorem authPTagDomSmall_of_capsOk {w M idx N0 : ℕ} (hM : M ≤ 116508) (t : AuthPTag)
    (a : RShp t.dom) (hc : RShp.capsOk t.dom a = true) (x : t.dom.denote)
    (hx : AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x) :
    AuthPTagDomSmall t x := by
  have hL : ∀ {k : ℕ+} {b : LinB} {bs : Bytes}, b.fitsOk = true →
      AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) b) bs → bs.length ≤ 2 ^ 25 :=
    fun hb hs => hs.1.trans (LinB.eval_le_of_fitsOk (by bound_solve) hb)
  rcases t with t0 | t0
  · cases t0 with
    | sigSign _ | sigVerify _ =>
        simp only [RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, Bool.and_eq_true] at hc
        exact hL hc.2.1 hx.2.1
    | hkdfDerive96 _ => exact hL hc hx
    | _ => trivial
  · cases t0 with
    | spqrInitRecv _ _ =>
        simp only [RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, Bool.and_eq_true] at hc
        exact hL hc.2 hx.2
    | deriveMsgKeys _ =>
        simp only [RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, Bool.and_eq_true] at hc
        dsimp only [AuthPTagDomSmall]
        cases h2 : x.2 with
        | none => trivial
        | some bs =>
            rcases a with ⟨_, atag, ab⟩
            have hs : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M idx N0 _ ab) bs := by
              have hx2 := hx.2; rw [h2] at hx2
              cases atag with | bot | none => cases hx2 | some | any => exact hx2
            exact hL hc.2 hs
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
        simp only [RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, Bool.and_eq_true] at hc
        exact ⟨hL hc.2.1 hx.2.1, hL hc.2.2 hx.2.2⟩
    | _ => trivial

/-- Worst-case query hook checking `AuthDomShort (2 ^ 17)^3 ∧ AuthPTagDomSmall`. -/
@[expose] def authPTagWorstEvalDom (t : AuthPTag) (a : RShp t.dom) :
    Option (RShp t.cod × WorkP) :=
  if authPTagArgChkDom t a && RShp.capsOk t.dom a then
    let b := authPTagBitCap t a
    some (authPTagWorstOut t,
      WorkP.lin (49 * b.c + 68 * auAuthPrimCapG authAnsCap t + 192 + 14326) (49 * b.aM))
  else none

/-- Short-answer output shape (tightens `spqrInitSend` on `(≤32, ≤32)` to `29260` bytes). -/
@[expose] def authPTagShortOut : (t : AuthPTag) → RShp t.cod
  | .inr (.spqrInitSend _ _) =>
      (.any, (LinB.const 29260, ((.any, LinB.const 29260), LinB.const 29260)))
  | t => authPTagWorstOut t

theorem authPTagShortOut_capsOk (t : AuthPTag) : RShp.capsOk _ (authPTagShortOut t) = true := by
  rcases t with t0 | t0
  · exact authPTagWorstOut_capsOk (.inl t0)
  · cases t0 with | spqrInitSend _ _ => rfl | _ => exact authPTagWorstOut_capsOk (.inr _)

/-- Short-answer query hook checking `AuthPTagDomQ` under `ShortAnsAt ∧ pqPrimRawAns`. -/
@[expose] def authPTagShortEval (t : AuthPTag) (a : RShp t.dom) :
    Option (RShp t.cod × WorkP) :=
  if authPTagArgChk t a then some (authPTagShortOut t, WorkP.zero) else none

@[expose] def pqPrimRawAns : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)

@[expose] def pqPrimShortRawAns : AnsPred pqAuthPrimIface := fun t x y =>
  ShortAnsAt primSpec pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x)
    (pqAuthPrimAnsBridge.ansFwd t x y) ∧ pqPrimRawAns t x y

@[expose] def pqPrimReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) (auAuthPrimCapG authAnsCap)

@[expose] def pqPrimShortReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) := fun t x y =>
  ShortAnsAt primSpec pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x)
    (pqAuthPrimAnsBridge.ansFwd t x y) ∧ pqPrimReSampAns w hw0 t x y

@[expose] def pqPrimBitsQ (w : ℕ) (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length +
    68 * auAuthPrimCapG authAnsCap g + w + 14306

@[expose] def pqPrimRawSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, pqPrimBitsQ w⟩

@[expose] def pqPrimRawSiteDPlus (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun g x => pqPrimBitsQ w g x + 20⟩

@[expose] def pqPrimHooksDom : RIfHooks pqAuthPrimIface :=
  ⟨authAtomicSmpEval, authPTagWorstEvalDom⟩

@[expose] def pqPrimHooksShort : RIfHooks pqAuthPrimIface :=
  ⟨authAtomicSmpEval, authPTagShortEval⟩

private theorem linWork_49_le {F : AuthKindFuels} {w M qLen cap : ℕ} {b : LinB}
    (hw192 : w ≤ 192) (hb : qLen ≤ b.eval M) :
    49 * qLen + 68 * cap + w + 14306 + 20 ≤
      (WorkP.lin (49 * b.c + 68 * cap + 192 + 14326) (49 * b.aM)).eval F M := by
  dsimp only [WorkP.eval, WorkP.lin, LinB.eval] at hb ⊢
  have : 49 * b.aM * M = 49 * (b.aM * M) := by nat_ring
  bound_solve

private theorem authPTagShortOut_ok {w M idx N0 : ℕ} (t : AuthPTag) (x : t.dom.denote)
    (y : t.cod.denote) (hW : nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) t x y)
    (hSpqr : ∀ p c (hx : t = .inr (.spqrInitSend p c)),
      let x' : (AuthPTag.dom (.inr (.spqrInitSend p c))).denote := hx ▸ x
      let y' : (AuthPTag.cod (.inr (.spqrInitSend p c))).denote := hx ▸ y
      x'.1.length ≤ 32 ∧ x'.2.length ≤ 32 ∧
      (layEnc (@sEnc pqAtomicSig _) (fmTagLay (.spqrInitSend p c)) y').length ≤
        2 * (BitCodec.encode (14 : ℕ) ++ BitCodec.encode x'.1 ++ BitCodec.encode x'.2).length + 2 ^ 18) :
    AbsVal.Sat pqBaseAbs w t.cod (RShp.toAbsVal M idx N0 t.cod (authPTagShortOut t)) y := by
  rcases t with t0 | t0
  · exact authPTagWorstOut_ok (.inl t0) x y hW
  · cases t0 with
    | spqrInitSend p c =>
        cases y with
        | none => trivial
        | some v =>
            obtain ⟨hx1, hx2, hL⟩ := hSpqr p c rfl
            have h14 := encode_nat_le12 (k := 14) (by decide)
            simp only [List.length_append] at hL
            rw [encode_bytes_len, encode_bytes_len] at hL
            have hL' : (layEnc (@sEnc pqAtomicSig _)
                (fmTagLay (.spqrInitSend p c)) (some v)).length ≤ 263340 := by bound_solve
            dsimp only [fmTagLay] at hL'
            rw [layEnc_opt_some, layEnc_prod, layEnc_prod] at hL'
            refine ⟨sat_pb_cap (cap := 263340) (by decide) (by bound_solve), ?_,
              sat_pb_cap (cap := 263340) (by decide) (by bound_solve)⟩
            cases hs : v.2.1 with
            | none => trivial
            | some _ =>
                rw [hs, layEnc_opt_some] at hL'
                exact sat_pb_cap (w := w) (cap := 263340) (by decide) (by bound_solve)
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        exact authPTagWorstOut_ok _ x y hW

theorem pqPrimHooksDom_sound_plus {w M N0 : ℕ} {F : AuthKindFuels} (hw192 : w ≤ 192)
    (hM : M ≤ 116508) :
    RIfHooksSound pqAuthPrimIface pqPrimHooksDom w M N0 F
      pqPrimRawAns (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqPrimHooksDom, authPTagWorstEvalDom] at he
    split_ifs at he with harg
    simp only [Bool.and_eq_true] at harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨authPTagWorstOut_capsOk g,
      ⟨authPTagArgChkDom_ok hM g a harg.1 x hx, authPTagDomSmall_of_capsOk hM g a harg.2 x hx⟩,
      fun y hy => authPTagWorstOut_ok g x y hy,
      linWork_49_le hw192 (authPTagBitCap_ok g a x hx)⟩

theorem pqPrimHooksShort_sound {w M N0 : ℕ} {F : AuthKindFuels} (hM : M ≤ 116508) :
    RIfHooksSound pqAuthPrimIface pqPrimHooksShort w M N0 F
      pqPrimShortRawAns AuthPTagDomQ
      ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun _ _ => 0⟩ (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqPrimHooksShort, authPTagShortEval] at he
    split_ifs at he with harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hDom := authPTagArgChk_ok hM g a harg x hx
    refine ⟨authPTagShortOut_capsOk g, hDom, fun y hy => authPTagShortOut_ok g x y hy.2 ?_, Nat.zero_le _⟩
    rintro p c rfl
    exact ⟨hDom.1, hDom.2, layEnc_le_of_shortAnsAt pqAuthPrimAnsBridge hy.1⟩

theorem gsupp_mono_ans {S₁ : _root_.ReductionDsl.Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A₁ A₂ : AnsPred I₁} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec I₁) α) :
    gsupp I₁ A₁ oa ⊆ gsupp I₁ A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact fun _ hv => hv
  | query_bind t mx ih =>
      intro v hv; rcases t with u | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hv ⊢
        obtain ⟨z, hz, h2⟩ := hv; exact ⟨z, hz, ih z h2⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, mem_support_bind_iff] at hv ⊢
        obtain ⟨y, hy, h2⟩ := hv
        by_cases h1 : A₁ g x y
        · simp only [h1, ↓reduceIte] at h2
          exact ⟨y, hy, by simp only [hImp g x y h1, ↓reduceIte]; exact ih y h2⟩
        · simp [h1] at h2

theorem compOps_reSampC {S₁ : _root_.ReductionDsl.Sig} {O₁ : _root_.ReductionDsl.Ops S₁}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (P : O₁.Op → Prop) (f : SampFn I₁) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), CompOps P c → CompOps P (reSampC f c)
  | _, _, .ret _, h | _, _, .sample _ _, h | _, _, .query _ _, h => h
  | _, _, .bind c₁ c₂, h => ⟨compOps_reSampC P f c₁ h.1, compOps_reSampC P f c₂ h.2⟩
  | _, _, .ite _ c₁ c₂, h | _, _, .caseOpt _ c₁ c₂, h | _, _, .caseSum _ c₁ c₂, h =>
      ⟨h.1, compOps_reSampC P f c₁ h.2.1, compOps_reSampC P f c₂ h.2.2⟩
  | _, _, .iter _ _ c, h | _, _, .findM _ _ c, h | _, _, .anyM _ _ c, h
  | _, _, .mapM _ _ c, h => ⟨h.1, compOps_reSampC P f c h.2⟩
  | _, _, .consumeFirstM _ _ c _, h => ⟨h.1, compOps_reSampC P f c h.2.1, h.2.2⟩
  | _, _, .foldM _ _ _ c, h => ⟨h.1, h.2.1, compOps_reSampC P f c h.2.2⟩

/-! ## §3. Honest-Run `pqAuthPrimIface` Hooks & `RespFitR` -/

/-- Honest primitive answer predicate on `pqAuthPrimIface`. -/
@[expose] def HonestPrimAnsR : AnsPred pqAuthPrimIface :=
  fun g x y => ∃ a : primSpec.Range (g.enc x), PrimAnsHonest (g.enc x) a ∧ g.dec x a = y

/-- Honest-run answer shape on `AuthPTag` (exact `CryptoWellFormedPrimitivesδ` + `SpqrOutBoundedLinear`). -/
@[expose] def authPTagHonestOut : (t : AuthPTag) → RShp t.dom → RShp t.cod
  | .inl .x25519, _ | .inl .x25519Base, _ | .inl .pow8, _ | .inl .sigPkGen, _
  | .inr .chainKdfSeed, _ | .inr .chainKdfNext, _ => LinB.const 32
  | .inl .isCanonical, _ | .inl (.sigVerify _), _ => BoolAbs.top
  | .inl (.sigSign _), _ => LinB.const 64
  | .inl .kemKeyGen, _ => (LinB.const 1568, LinB.const 3168)
  | .inl .kemEncaps, _ => (.any, (LinB.const 32, LinB.const 1568))
  | .inl .kemDecaps, (_, bct) =>
      if bct.aM == 0 && bct.c < 1568 then (.none, LinB.const 0) else (.any, LinB.const 32)
  | .inl (.hkdfDerive96 _), _ => (LinB.const 32, (LinB.const 32, LinB.const 32))
  | .inr .rootCreateChain, _ => (LinB.const 32, LinB.const 32)
  | .inr (.deriveMsgKeys _), _ => (LinB.const 32, (LinB.const 32, LinB.const 16))
  | .inr (.spqrInitSend _ _), (bk, br) =>
      let cap := LinB.add bk (LinB.add br (LinB.const 8128))
      (.any, (cap, ((.any, LinB.const 32), cap)))
  | .inr (.spqrInitRecv _ _), (bk, bm) =>
      (.any, (LinB.add bk (LinB.add bm (LinB.const 8160)), (.any, LinB.const 32)))
  | .inr (.aeadEnc _ _ _), (_, (_, bpt)) => LinB.add bpt (LinB.const 24)
  | .inr (.aeadDec _ _ _), (_, (_, bct)) => (.any, bct)

@[expose] def pqPrimHooksHonest : RIfHooks pqAuthPrimIface where
  smpEval := authAtomicSmpEval
  qryEval g a :=
    let o := authPTagHonestOut g a
    if RShp.capsOk g.cod o then some (o, WorkP.zero) else none

@[expose] def pqPrimHonestSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun _ _ => 0⟩

theorem pqPrimHooksHonest_sound {w M N0 : ℕ} {F : AuthKindFuels} :
    RIfHooksSound pqAuthPrimIface pqPrimHooksHonest w M N0 F
      HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqPrimHooksHonest] at he
    split_ifs at he with hcap
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨hcap, trivial, ?_, by simp [pqPrimHonestSiteD, WorkP.eval, WorkP.zero]⟩
    rintro y ⟨u, ⟨P, hP, hSpqr, hu⟩, rfl⟩
    have hLin3 : ∀ (b1 b2 : LinB) (c : ℕ),
        (LinB.add b1 (LinB.add b2 (LinB.const c))).eval M = b1.eval M + b2.eval M + c := by
      intro b1 b2 c; rw [← LinB.eval_add, ← LinB.eval_add]; simp only [LinB.eval, LinB.const]; bound_solve
    rcases g with t0 | t0
    · cases t0 with
      | x25519 =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (hP.x25519_len x.1 x.2).le
      | x25519Base =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (hP.x25519Base_len x).le
      | isCanonical | sigVerify _ => trivial
      | pow8 =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (hP.pow8_len x).le
      | sigPkGen =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (by simpa [AuthPTag.dec, PTag.dec, hP.sigPkGen_eq_x25519Base] using
            (hP.x25519Base_len x).le)
      | sigSign _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (sigSign_byte_len hP x.1 x.2.1 x.2.2).le
      | kemKeyGen =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu; have hk := hP.kemKeyGen_valid x
          dsimp only [AuthPTag.dec, PTag.dec, authPTagHonestOut, RShp.toAbsVal]
          exact ⟨sat_pbDom_const (by simpa [kyberPkLen] using hk.1.le), sat_pbDom_const hk.2.le⟩
      | kemEncaps =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, PTag.dec, authPTagHonestOut, RShp.toAbsVal]
          rcases heq : P.kemEncaps x.1 x.2 with _ | ⟨ss, ct⟩
          · trivial
          · have hk := hP.kemEncaps_len x.1 x.2 ss ct heq
            exact ⟨sat_pbDom_const hk.1.le, sat_pbDom_const hk.2.le⟩
      | kemDecaps =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, PTag.dec, authPTagHonestOut]
          split_ifs with hlt
          · have hct : x.2.length ≠ kyberCtLen := by
              have hb : x.2.length ≤ a.2.eval M := hx.2.1
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlt
              simp only [LinB.eval, hlt.1, zero_mul, add_zero] at hb; unfold kyberCtLen; bound_solve
            rw [hP.kemDecaps_len_reject x.1 x.2 hct]; trivial
          · dsimp only [RShp.toAbsVal]
            rcases heq : P.kemDecaps x.1 x.2 with _ | ss
            · trivial
            · exact sat_pbDom_const (w := w) (hP.kemDecaps_len x.1 x.2 ss heq).le
      | hkdfDerive96 _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu; have hd := hkdfDerive96_byte_lens hP x
          exact ⟨sat_pbDom_const hd.1.le, sat_pbDom_const hd.2.1.le, sat_pbDom_const hd.2.2.le⟩
    · cases t0 with
      | rootCreateChain =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          have hr := rootCreateChain_byte_lens hP x.1 x.2
          exact ⟨sat_pbDom_const hr.1.le, sat_pbDom_const hr.2.le⟩
      | chainKdfSeed =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (chainKdf_byte_lens hP x).1.le
      | chainKdfNext =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          exact sat_pbDom_const (chainKdf_byte_lens hP x).2.le
      | deriveMsgKeys _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          have hd := deriveMsgKeys_byte_lens hP x.1 x.2
          exact ⟨sat_pbDom_const hd.1.le, sat_pbDom_const hd.2.1.le, sat_pbDom_const hd.2.2⟩
      | spqrInitSend _ _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, FirstMsgPTag.dec, authPTagHonestOut, RShp.toAbsVal]
          rcases heq : P.spqrInitSend x.1 x.2 with _ | ⟨stA, salt?, pqMsg⟩
          · trivial
          · obtain ⟨hA, hM⟩ := hSpqr.1 x.1 x.2 stA salt? pqMsg heq
            have h1 : x.1.length ≤ a.1.eval M := hx.1.1; have h2 : x.2.length ≤ a.2.eval M := hx.2.1
            have hev := hLin3 a.1 a.2 8128
            refine ⟨sat_pbDom (by rw [hev]; bound_solve), ?_, sat_pbDom (by rw [hev]; bound_solve)⟩
            cases salt? with
            | none => trivial
            | some salt =>
                obtain ⟨stB, hRecv⟩ := hP.spqr_corr x.1 x.2 stA (some salt) pqMsg heq
                exact sat_pbDom_const (w := w) (hP.spqrInitRecv_salt_len x.1 pqMsg stB salt hRecv)
      | spqrInitRecv _ _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, FirstMsgPTag.dec, authPTagHonestOut, RShp.toAbsVal]
          rcases heq : P.spqrInitRecv x.1 x.2 with _ | ⟨stB, salt?⟩
          · trivial
          · have hB := hSpqr.2 x.1 x.2 stB salt? heq
            have h1 : x.1.length ≤ a.1.eval M := hx.1.1; have h2 : x.2.length ≤ a.2.eval M := hx.2.1
            have hev := hLin3 a.1 a.2 8160
            refine ⟨sat_pbDom (by rw [hev]; bound_solve), ?_⟩
            cases salt? with
            | none => trivial
            | some salt => exact sat_pbDom_const (w := w) (hP.spqrInitRecv_salt_len x.1 x.2 stB salt heq)
      | aeadEnc _ _ _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, FirstMsgPTag.dec, authPTagHonestOut, RShp.toAbsVal]
          have hE := aeadEnc_byte_len_le hP (msgKeysOfV x.1) x.2.1 x.2.2
          have hpt : x.2.2.length ≤ a.2.2.eval M := hx.2.2.1
          have hev : (LinB.add a.2.2 (LinB.const 24)).eval M = a.2.2.eval M + 24 := by
            rw [← LinB.eval_add]; simp only [LinB.eval, LinB.const]; bound_solve
          exact sat_pbDom (by rw [hev]; exact hE.trans (Nat.add_le_add_right hpt 24))
      | aeadDec _ _ _ =>
          obtain rfl := (mem_support_pure_iff _ _).mp hu
          dsimp only [AuthPTag.dec, FirstMsgPTag.dec, authPTagHonestOut, RShp.toAbsVal]
          rcases heq : P.aeadDec (msgKeysOfV x.1) x.2.1 x.2.2 with _ | pt
          · trivial
          · exact sat_pbDom (w := w) ((aeadDec_byte_len_le hP (msgKeysOfV x.1) x.2.1 x.2.2 pt heq).trans hx.2.2.1)

/-- Honest `AuthResponse` fit predicate (re-exported for all `Auth` arms). -/
@[expose] def RespFitR {S : Setup} (q : AuthQuery S) (r : AuthResponse) : Prop :=
  match q, r with
  | _, .noneResp | _, .recvHonestResp => True
  | _, .initPrinResp a b | _, .corrResp a b | _, .rootKdfResp a b => a.length ≤ 32 ∧ b.length ≤ 32
  | _, .pkResp pk => pk.length ≤ 32
  | _, .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
  | _, .bundleResp b =>
      b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
      (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧ b.pqspkSig.length ≤ 64
  | .sendOPK _ _ _ m0 m1, .sendFreshResp m | .sendNoOPK _ _ _ m0 m1, .sendFreshResp m =>
      m0.length = m1.length ∧ m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧
      m.hdr.kemCt.length ≤ 1568 ∧ m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧
      m.aeadCt.length ≤ m0.length + 24
  | .sendOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m
  | .sendNoOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m =>
      m0.length = m1.length ∧ dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧
      dk.pqrKey.length ≤ 32 ∧ rk.length ≤ 32 ∧ ck.length ≤ 32 ∧
      m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧ m.hdr.kemCt.length ≤ 1568 ∧
      m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧ m.aeadCt.length ≤ m0.length + 24
  | .recvOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt
  | .recvNoOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt =>
      165 ≤ msg.hdr.kemCt.length ∧
      dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
      rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pt.length ≤ msg.aeadCt.length
  | _, _ => False

theorem encode_rdec_le_of_respFitR {S : Setup} {n : ℕ} (hn : authWireMin ≤ n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (r : (authCodec S).R.denote) (hr : RespFitR t (authRdec (projVal authRT r))) :
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := by
  have heq : (authCodec S).rdec t r = authRdec (projVal authRT r) := by
    conv_lhs => rw [← embedVal_projVal authRT r]
    exact authRdec_embedVal S t _
  rw [heq]; generalize authRdec (projVal authRT r) = ar at hr ⊢
  have hOther : ∀ ar : AuthResponse, (∀ dk rk ck pt, ar ≠ .recvUnfreshResp dk rk ck pt) →
      RespFitR t ar → (BitCodec.encode ar).length ≤ n := by
    intro ar hne hr'
    have hS := authResponse_shortAns_of_queryFit S hn t ht ar (by
      cases ar with
      | recvUnfreshResp dk rk ck pt => exact absurd rfl (hne dk rk ck pt)
      | _ => cases t <;> exact hr')
    unfold _root_.MainSecurity.ShortAns at hS
    rwa [shortAnsAt_singleOracleSigma_iff] at hS
  cases ar with
  | recvUnfreshResp dk rk ck pt =>
      have h8 := encode_nat_le12 (k := 8) (by decide)
      have hR : ∀ (msg : PreKeyMsg),
          (BitCodec.encode msg.hdr.kemCt).length + (BitCodec.encode msg.aeadCt).length ≤ n →
          165 ≤ msg.hdr.kemCt.length ∧ dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧
            dk.pqrKey.length ≤ 32 ∧ rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pt.length ≤ msg.aeadCt.length →
          (BitCodec.encode (AuthResponse.recvUnfreshResp dk rk ck pt)).length ≤ n := by
        intro msg hmsg ⟨hkem, hd1, hd2, hd3, hrk, hck, hpt⟩
        change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode dk.rootKey ++
          BitCodec.encode dk.chainKey ++ BitCodec.encode dk.pqrKey) ++
          BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pt).length ≤ n
        simp only [List.length_append, encode_bytes_len] at hmsg ⊢; bound_solve
      cases t with
      | recvOPK k j o msg =>
          have hq' : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
              BitCodec.encode o ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
                BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
                BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
                BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
                BitCodec.encode msg.aeadCt)).length ≤ n := ht
          simp only [List.length_append] at hq'
          exact hR msg (by bound_solve) hr
      | recvNoOPK k j l msg =>
          have hq' : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
              BitCodec.encode l ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
                BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
                BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
                BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
                BitCodec.encode msg.aeadCt)).length ≤ n := ht
          simp only [List.length_append] at hq'
          exact hR msg (by bound_solve) hr
      | _ => exact False.elim hr
  | _ => exact hOther _ (fun _ _ _ _ h => by cases h) hr

/-! ## §4. `AuthQuery` Online / Offline Shapes & Satisfaction -/

@[expose] def linOfM : LinB := ⟨0, 1⟩

@[expose] def bundleShp (b : LinB) :
    RShp (.prod (PB 32) (.prod PU32 (.prod (PB 32) (.prod (PB 64)
      (.prod (.opt (.prod PU32 (PB 32))) (.prod PU32 (.prod (PB 1568) (PB 64)))))))) :=
  (b, ((), (b, (b, ((.any, ((), b)), ((), (b, b)))))))

@[expose] def preKeyMsgShp (bMsg bCt : LinB) : RShp preKeyMsgT :=
  ((bMsg, (bMsg, ((), ((.any, ()), ((), bMsg))))), (bMsg, (bMsg, bCt)))

@[expose] def authQueryOnShp (S : Setup) : RShp (authCodec S).Q :=
  let sendSh := (NatB.ofN, (NatB.ofN, (bundleShp linOfM, (linOfM, linOfM))))
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp linOfM linOfM)))
  (.any, NatB.ofN, (.any, NatB.ofN, (.any, (NatB.ofN, NatB.ofN),
    (.any, (NatB.ofN, (NatB.ofN, NatB.ofN)),
      (.any, sendSh, (.any, sendSh, (.any, recvSh, (.any, recvSh,
        (.inr, linOfM, (.inr, (linOfM, linOfM), (.any, (), linOfM)))))))))))

@[expose] def authQueryOffShp (S : Setup) : RShp (authCodec S).Q :=
  let sendSh := (NatB.ofN, (NatB.ofN, (bundleShp linOfM, (linOfM, linOfM))))
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp linOfM linOfM)))
  (.inr, NatB.ofN, (.inr, NatB.ofN, (.inr, (NatB.ofN, NatB.ofN),
    (.inr, (NatB.ofN, (NatB.ofN, NatB.ofN)),
      (.inr, sendSh, (.inr, sendSh, (.inr, recvSh, (.inr, recvSh,
        (.any, linOfM, (.inl, (linOfM, linOfM), (.any, (), linOfM)))))))))))

private theorem sat_pu32 {w : ℕ} (u : UInt32) :
    AbsVal.Sat pqBaseAbs w PU32 (PqAuthRegimeDomain.fixDom 1 32) u :=
  ⟨trivial, le_rfl, (sEnc_pu32_length 0 Empty u).le⟩

private theorem bytes_le_div9 {n : ℕ} {bs : Bytes} (h : (BitCodec.encode bs).length ≤ n) :
    bs.length ≤ n / 9 := by rw [encode_bytes_len] at h; bound_solve

private theorem send_payload_sat {w nQ idx N0 : ℕ} (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hL : (BitCodec.encode bu).length + (BitCodec.encode m0).length + (BitCodec.encode m1).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w
      (_root_.ReductionDsl.bundleT.prod
        ((_root_.SignalPqxdh.Costed.PB _root_.SignalPqxdh.authMaxMsgLen).prod
          (_root_.SignalPqxdh.Costed.PB _root_.SignalPqxdh.authMaxMsgLen)))
      (RShp.toAbsVal (nQ / 9) idx N0 _ (bundleShp linOfM, (linOfM, linOfM)))
      (_root_.ReductionDsl.bundleV bu, (m0, m1)) := by
  dsimp only [_root_.ReductionDsl.bundleV]
  have hb : (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length +
      (BitCodec.encode m0).length + (BitCodec.encode m1).length ≤ nQ := hL
  simp only [List.length_append] at hb
  have hPb : ∀ {k : ℕ+} {bs : Bytes}, (BitCodec.encode bs).length ≤ nQ →
      AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.pbDom (linOfM.eval (nQ / 9))) bs :=
    fun h => sat_pbDom (by simpa [linOfM, LinB.eval] using bytes_le_div9 h)
  refine ⟨⟨hPb (by bound_solve), sat_pu32 _, hPb (by bound_solve), hPb (by bound_solve), ?_,
    sat_pu32 _, hPb (by bound_solve), hPb (by bound_solve)⟩, hPb (by bound_solve), hPb (by bound_solve)⟩
  cases ho : bu.opkB? with
  | none => trivial
  | some p =>
      rw [ho] at hb
      have hp : (BitCodec.encode p.2).length ≤ (BitCodec.encode (some p)).length := by
        change _ ≤ (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length
        simp only [List.length_cons, List.length_append]; bound_solve
      exact ⟨sat_pu32 _, hPb (by bound_solve)⟩

private theorem recv_payload_sat {w nQ idx N0 : ℕ} {m : PreKeyMsg}
    (hL : (BitCodec.encode m).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w preKeyMsgT (RShp.toAbsVal (nQ / 9) idx N0 preKeyMsgT (preKeyMsgShp linOfM linOfM))
      ((m.hdr.ikAPk, m.hdr.ekAPk, m.hdr.spkId, m.hdr.opkId?, m.hdr.pqspkId, m.hdr.kemCt),
        m.ephAPk, m.pqRatchetMsg, m.aeadCt) := by
  have hm : ((BitCodec.encode m.hdr.ikAPk ++ BitCodec.encode m.hdr.ekAPk ++
      BitCodec.encode m.hdr.spkId ++ BitCodec.encode m.hdr.opkId? ++
      BitCodec.encode m.hdr.pqspkId ++ BitCodec.encode m.hdr.kemCt) ++
      BitCodec.encode m.ephAPk ++ BitCodec.encode m.pqRatchetMsg ++
      BitCodec.encode m.aeadCt).length ≤ nQ := hL
  simp only [List.length_append] at hm
  have hPb : ∀ {k : ℕ+} {bs : Bytes}, (BitCodec.encode bs).length ≤ nQ →
      AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.pbDom (linOfM.eval (nQ / 9))) bs :=
    fun h => sat_pbDom (by simpa [linOfM, LinB.eval] using bytes_le_div9 h)
  exact ⟨⟨hPb (by bound_solve), hPb (by bound_solve), sat_pu32 _,
    by cases m.hdr.opkId? with | none => trivial | some u => exact sat_pu32 (w := w) u,
    sat_pu32 _, hPb (by bound_solve)⟩, hPb (by bound_solve), hPb (by bound_solve), hPb (by bound_solve)⟩

theorem authQueryOnShp_sat {S : Setup} {w nQ N0 idx : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (q : AuthQuery S) (hk : (authGame S).kind q = 0)
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal (nQ / 9) idx N0 (authCodec S).Q (authQueryOnShp S))
      ((authCodec S).qenc q) := by
  have henc : (BitCodec.encode q).length ≤ nQ := hq
  have hfin : ∀ {k : ℕ}, k ≤ 2 ^ 32 → ∀ x : Fin k, x.val ≤ NatB.ofN.eval idx N0 := fun hle x => by
    have := x.isLt; simp only [NatB.ofN, NatB.eval]; bound_solve
  cases q with
  | initPrin u | corruptIK u => exact hfin hS.1 u
  | genSPK u j => exact ⟨hfin hS.1 u, hfin hS.2.1 j⟩
  | genOPK u j o => exact ⟨hfin hS.1 u, hfin hS.2.1 j, hfin hS.2.2.1 o⟩
  | sendOPK u i bu m0 m1 =>
      have hL : (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact ⟨hfin hS.1 u, hfin hS.2.2.2.2.1 i, send_payload_sat (nQ := nQ) bu m0 m1 (by bound_solve)⟩
  | sendNoOPK u i bu m0 m1 =>
      have hL : (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact ⟨hfin hS.1 u, hfin hS.2.2.2.2.2 i, send_payload_sat (nQ := nQ) bu m0 m1 (by bound_solve)⟩
  | recvOPK k j o msg =>
      have hL : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode msg).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact ⟨hfin hS.1 k, hfin hS.2.1 j, hfin hS.2.2.1 o, recv_payload_sat (by bound_solve)⟩
  | recvNoOPK k j l msg =>
      have hL : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode msg).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact ⟨hfin hS.1 k, hfin hS.2.1 j, hfin hS.2.2.2.1 l, recv_payload_sat (by bound_solve)⟩
  | roQuery _ | roRootQuery _ _ => cases hk
  | revealDhSecrets => trivial
  | registerKey sk =>
      have hL : (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact sat_pbDom (w := w) (by simpa [linOfM, LinB.eval] using bytes_le_div9 (by bound_solve))

theorem authQueryOffShp_sat {S : Setup} {w nQ N0 idx : ℕ} (q : AuthQuery S)
    (hk : (authGame S).kind q = 1) (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal (nQ / 9) idx N0 (authCodec S).Q (authQueryOffShp S))
      ((authCodec S).qenc q) := by
  have henc : (BitCodec.encode q).length ≤ nQ := hq
  cases q with
  | roQuery s =>
      have hL : (BitCodec.encode (8 : ℕ) ++ BitCodec.encode s).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact sat_pbDom (w := w) (by simpa [linOfM, LinB.eval] using bytes_le_div9 (by bound_solve))
  | roRootQuery rk dh =>
      have hL : (BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ nQ := henc
      simp only [List.length_append] at hL
      exact ⟨sat_pbDom (by simpa [linOfM, LinB.eval] using bytes_le_div9 (by bound_solve)),
        sat_pbDom (by simpa [linOfM, LinB.eval] using bytes_le_div9 (by bound_solve))⟩
  | _ => cases hk

@[expose] def bMaxM : LinB := LinB.const 116508

@[expose] def preKeyMsgShp3 (bIk bEph bPq : LinB) : RShp preKeyMsgT :=
  ((bIk, (bMaxM, ((), ((.any, ()), ((), bMaxM))))), (bEph, (bPq, bMaxM)))

@[expose] def authQueryOnShpOf (S : Setup) (bIk bEph bPq : LinB) : RShp (authCodec S).Q :=
  let sendSh := (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (bMaxM, bMaxM))))
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp3 bIk bEph bPq)))
  (.any, NatB.ofN, (.any, NatB.ofN, (.any, (NatB.ofN, NatB.ofN),
    (.any, (NatB.ofN, (NatB.ofN, NatB.ofN)),
      (.any, sendSh, (.any, sendSh, (.any, recvSh, (.any, recvSh,
        (.inr, LinB.const 0, (.inr, (LinB.const 0, LinB.const 0), (.any, (), bMaxM)))))))))))

@[expose] def authQueryOnShp3 (S : Setup) (i : Fin 3) : RShp (authCodec S).Q :=
  match i.val with
  | 0 => authQueryOnShpOf S (LinB.const 58254) (LinB.const 58254) bMaxM
  | 1 => authQueryOnShpOf S (LinB.const 58254) bMaxM (LinB.const 58254)
  | _ => authQueryOnShpOf S bMaxM (LinB.const 58254) (LinB.const 58254)

@[expose] def authQueryOffShpC (S : Setup) : RShp (authCodec S).Q :=
  let sendSh := (NatB.ofN, (NatB.ofN, (bundleShp (LinB.const 0), (LinB.const 0, LinB.const 0))))
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp (LinB.const 0) (LinB.const 0))))
  (.inr, NatB.ofN, (.inr, NatB.ofN, (.inr, (NatB.ofN, NatB.ofN),
    (.inr, (NatB.ofN, (NatB.ofN, NatB.ofN)),
      (.inr, sendSh, (.inr, sendSh, (.inr, recvSh, (.inr, recvSh,
        (.any, bMaxM, (.inl, (bMaxM, bMaxM), (.any, (), LinB.const 0)))))))))))

@[expose] def authQuerySendShpH (S : Setup) : RShp (authCodec S).Q :=
  let sendSh := (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (linOfM, linOfM))))
  (.inr, NatB.const 0, (.inr, NatB.const 0, (.inr, (NatB.const 0, NatB.const 0),
    (.inr, (NatB.const 0, (NatB.const 0, NatB.const 0)),
      (.any, sendSh, (.inl, sendSh, (.bot, RShp.bot _, (.bot, RShp.bot _,
        (.bot, LinB.const 0, (.bot, (LinB.const 0, LinB.const 0), (.bot, (), LinB.const 0)))))))))))

@[expose] def authQueryRecvShpH (S : Setup) : RShp (authCodec S).Q :=
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp bMaxM linOfM)))
  (.inr, NatB.const 0, (.inr, NatB.const 0, (.inr, (NatB.const 0, NatB.const 0),
    (.inr, (NatB.const 0, (NatB.const 0, NatB.const 0)),
      (.inr, RShp.bot _, (.inr, RShp.bot _, (.any, recvSh, (.inl, recvSh,
        (.bot, LinB.const 0, (.bot, (LinB.const 0, LinB.const 0), (.bot, (), LinB.const 0)))))))))))

@[expose] def authQueryBaseShpH (S : Setup) : RShp (authCodec S).Q :=
  (.any, NatB.ofN, (.any, NatB.ofN, (.any, (NatB.ofN, NatB.ofN),
    (.any, (NatB.ofN, (NatB.ofN, NatB.ofN)),
      (.inr, RShp.bot _, (.inr, RShp.bot _, (.inr, RShp.bot _, (.inr, RShp.bot _,
        (.any, bMaxM, (.any, (bMaxM, bMaxM), (.any, (), bMaxM)))))))))))

@[expose] def authQueryRecvShortKemShpH (S : Setup) : RShp (authCodec S).Q :=
  let msgSh : RShp preKeyMsgT :=
    ((bMaxM, (bMaxM, ((), ((.any, ()), ((), LinB.const 164))))), (bMaxM, (bMaxM, bMaxM)))
  let recvSh := (NatB.ofN, (NatB.ofN, (NatB.ofN, msgSh)))
  (.inr, NatB.const 0, (.inr, NatB.const 0, (.inr, (NatB.const 0, NatB.const 0),
    (.inr, (NatB.const 0, (NatB.const 0, NatB.const 0)),
      (.inr, RShp.bot _, (.inr, RShp.bot _, (.any, recvSh, (.inl, recvSh,
        (.bot, LinB.const 0, (.bot, (LinB.const 0, LinB.const 0), (.bot, (), LinB.const 0)))))))))))

private theorem sat_bMaxM_of_linOfM {w nQ M : ℕ} {m : ℕ+} {bs : Bytes} (hM : nQ / 9 ≤ 116508)
    (h : AbsVal.Sat pqBaseAbs w (PB m) (PqAuthRegimeDomain.pbDom (linOfM.eval (nQ / 9))) bs) :
    AbsVal.Sat pqBaseAbs w (PB m) (PqAuthRegimeDomain.pbDom (bMaxM.eval M)) bs := by
  have h0 := h.1
  dsimp only [linOfM, LinB.eval, PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at h0
  exact sat_pbDom_const (by bound_solve)

private theorem bundle_to_bMaxM {w nQ idx N0 M : ℕ} (hM : nQ / 9 ≤ 116508)
    (bu : PreKeyBundleInput)
    (hb : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal (nQ / 9) idx N0 _ (bundleShp linOfM))
      (bu.ikB, bu.spkId, bu.spkB, bu.spkSig, bu.opkB?, bu.pqspkId, bu.pqspkB, bu.pqspkSig)) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M idx N0 _ (bundleShp bMaxM))
      (bu.ikB, bu.spkId, bu.spkB, bu.spkSig, bu.opkB?, bu.pqspkId, bu.pqspkB, bu.pqspkSig) := by
  have hup := @sat_bMaxM_of_linOfM w nQ M
  refine ⟨hup hM hb.1, hb.2.1, hup hM hb.2.2.1, hup hM hb.2.2.2.1, ?_, hb.2.2.2.2.2.1,
    hup hM hb.2.2.2.2.2.2.1, hup hM hb.2.2.2.2.2.2.2⟩
  cases ho : bu.opkB? with
  | none => trivial
  | some p => rw [ho] at hb; exact ⟨hb.2.2.2.2.1.1, hup hM hb.2.2.2.2.1.2⟩

private theorem preKeyMsg_to_shp3 {w nQ idx N0 M : ℕ} (hnQ : nQ ≤ 2 ^ 20) (msg : PreKeyMsg)
    (hsum : (BitCodec.encode msg.hdr.ikAPk).length + (BitCodec.encode msg.ephAPk).length +
      (BitCodec.encode msg.pqRatchetMsg).length ≤ nQ)
    (hm : AbsVal.Sat pqBaseAbs w preKeyMsgT
      (RShp.toAbsVal (nQ / 9) idx N0 preKeyMsgT (preKeyMsgShp linOfM linOfM))
      (_root_.SignalPqxdh.Costed.preKeyMsgV msg)) :
    AbsVal.Sat pqBaseAbs w preKeyMsgT
      (RShp.toAbsVal M idx N0 preKeyMsgT (preKeyMsgShp3 (LinB.const 58254) (LinB.const 58254) bMaxM))
      (_root_.SignalPqxdh.Costed.preKeyMsgV msg) ∨
    AbsVal.Sat pqBaseAbs w preKeyMsgT
      (RShp.toAbsVal M idx N0 preKeyMsgT (preKeyMsgShp3 (LinB.const 58254) bMaxM (LinB.const 58254)))
      (_root_.SignalPqxdh.Costed.preKeyMsgV msg) ∨
    AbsVal.Sat pqBaseAbs w preKeyMsgT
      (RShp.toAbsVal M idx N0 preKeyMsgT (preKeyMsgShp3 bMaxM (LinB.const 58254) (LinB.const 58254)))
      (_root_.SignalPqxdh.Costed.preKeyMsgV msg) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  rw [encode_bytes_len, encode_bytes_len, encode_bytes_len] at hsum
  have hup := @sat_bMaxM_of_linOfM w nQ M
  have h3 : (msg.hdr.ikAPk.length ≤ 58254 ∧ msg.ephAPk.length ≤ 58254) ∨
      (msg.hdr.ikAPk.length ≤ 58254 ∧ msg.pqRatchetMsg.length ≤ 58254) ∨
      (msg.ephAPk.length ≤ 58254 ∧ msg.pqRatchetMsg.length ≤ 58254) := by omega
  rcases h3 with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
  · exact Or.inl ⟨⟨sat_pbDom_const hA, hup hM hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2.1,
      hup hM hm.1.2.2.2.2.2⟩, sat_pbDom_const hB, hup hM hm.2.2.1, hup hM hm.2.2.2⟩
  · exact Or.inr (Or.inl ⟨⟨sat_pbDom_const hA, hup hM hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1,
      hm.1.2.2.2.2.1, hup hM hm.1.2.2.2.2.2⟩, hup hM hm.2.1, sat_pbDom_const hC, hup hM hm.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨⟨hup hM hm.1.1, hup hM hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2.1,
      hup hM hm.1.2.2.2.2.2⟩, sat_pbDom_const hB, sat_pbDom_const hC, hup hM hm.2.2.2⟩)

private theorem authQueryOnShp3_sendOPK_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hq : ((authGame S).encQ (.sendOPK u i bu m0 m1)).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S 0))
      ((authCodec S).qenc (.sendOPK u i bu m0 m1)) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  have h1 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 (.sendOPK u i bu m0 m1) rfl hq
  exact ⟨h1.1, h1.2.1, bundle_to_bMaxM hM bu h1.2.2.1,
    sat_bMaxM_of_linOfM (w := w) hM h1.2.2.2.1, sat_bMaxM_of_linOfM (w := w) hM h1.2.2.2.2⟩

private theorem authQueryOnShp3_sendNoOPK_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hq : ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S 0))
      ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  have h1 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 (.sendNoOPK u i bu m0 m1) rfl hq
  exact ⟨h1.1, h1.2.1, bundle_to_bMaxM hM bu h1.2.2.1,
    sat_bMaxM_of_linOfM (w := w) hM h1.2.2.2.1, sat_bMaxM_of_linOfM (w := w) hM h1.2.2.2.2⟩

private theorem authQueryOnShp3_recvOPK_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (hq : ((authGame S).encQ (.recvOPK k j o msg)).length ≤ nQ) :
    ∃ i : Fin 3, AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S i))
      ((authCodec S).qenc (.recvOPK k j o msg)) := by
  have h1 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 (.recvOPK k j o msg) rfl hq
  have hL : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
        BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
        BitCodec.encode msg.aeadCt)).length ≤ nQ := hq
  simp only [List.length_append] at hL
  rcases preKeyMsg_to_shp3 (M := M) hnQ msg (by bound_solve) h1.2.2.2 with hi | hi | hi
  · exact ⟨0, h1.1, h1.2.1, h1.2.2.1, hi⟩
  · exact ⟨1, h1.1, h1.2.1, h1.2.2.1, hi⟩
  · exact ⟨2, h1.1, h1.2.1, h1.2.2.1, hi⟩

private theorem authQueryOnShp3_recvNoOPK_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (hq : ((authGame S).encQ (.recvNoOPK k j l msg)).length ≤ nQ) :
    ∃ i : Fin 3, AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S i))
      ((authCodec S).qenc (.recvNoOPK k j l msg)) := by
  have h1 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 (.recvNoOPK k j l msg) rfl hq
  have hL : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
        BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
        BitCodec.encode msg.aeadCt)).length ≤ nQ := hq
  simp only [List.length_append] at hL
  rcases preKeyMsg_to_shp3 (M := M) hnQ msg (by bound_solve) h1.2.2.2 with hi | hi | hi
  · exact ⟨0, h1.1, h1.2.1, h1.2.2.1, hi⟩
  · exact ⟨1, h1.1, h1.2.1, h1.2.2.1, hi⟩
  · exact ⟨2, h1.1, h1.2.1, h1.2.2.1, hi⟩

private theorem authQueryOnShp3_registerKey_sat {S : Setup} {w nQ N0 idx M : ℕ}
    (hnQ : nQ ≤ 2 ^ 20) (sk : Bytes) (hq : ((authGame S).encQ (.registerKey sk)).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S 0))
      ((authCodec S).qenc (.registerKey sk)) := by
  have hL : (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ nQ := hq
  simp only [List.length_append] at hL
  exact sat_pbDom_const (w := w) ((bytes_le_div9 (n := nQ) (by bound_solve)).trans (by bound_solve))

theorem authQueryOnShp3_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (q : AuthQuery S) (hk : (authGame S).kind q = 0)
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    ∃ i : Fin 3, AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOnShp3 S i))
      ((authCodec S).qenc q) := by
  have hfin : ∀ {k : ℕ}, k ≤ 2 ^ 32 → ∀ x : Fin k, x.val ≤ NatB.ofN.eval idx N0 := fun hle x => by
    have := x.isLt; simp only [NatB.ofN, NatB.eval]; bound_solve
  cases q with
  | initPrin u | corruptIK u => exact ⟨0, hfin hS.1 u⟩
  | genSPK u j => exact ⟨0, hfin hS.1 u, hfin hS.2.1 j⟩
  | genOPK u j o => exact ⟨0, hfin hS.1 u, hfin hS.2.1 j, hfin hS.2.2.1 o⟩
  | revealDhSecrets => exact ⟨0, trivial⟩
  | registerKey sk => exact ⟨0, authQueryOnShp3_registerKey_sat hnQ sk hq⟩
  | sendOPK u i bu m0 m1 => exact ⟨0, authQueryOnShp3_sendOPK_sat hS hN0 hnQ u i bu m0 m1 hq⟩
  | sendNoOPK u i bu m0 m1 => exact ⟨0, authQueryOnShp3_sendNoOPK_sat hS hN0 hnQ u i bu m0 m1 hq⟩
  | recvOPK k j o msg => exact authQueryOnShp3_recvOPK_sat hS hN0 hnQ k j o msg hq
  | recvNoOPK k j l msg => exact authQueryOnShp3_recvNoOPK_sat hS hN0 hnQ k j l msg hq
  | roQuery _ | roRootQuery _ _ => cases hk

theorem authQueryOffShpC_sat {S : Setup} {w nQ N0 idx M : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (q : AuthQuery S) (hk : (authGame S).kind q = 1) (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryOffShpC S))
      ((authCodec S).qenc q) := by
  have h1 := authQueryOffShp_sat (w := w) (N0 := N0) (idx := idx) q hk hq
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  cases q with
  | roQuery _ => exact sat_bMaxM_of_linOfM (w := w) hM h1
  | roRootQuery _ _ => exact ⟨sat_bMaxM_of_linOfM (w := w) hM h1.1, sat_bMaxM_of_linOfM (w := w) hM h1.2⟩
  | _ => cases hk

theorem authQuerySendShpH_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (q : AuthQuery S)
    (hs : (∃ u i bu m0 m1, q = .sendOPK u i bu m0 m1 ∧ m0.length ≤ M ∧ m1.length ≤ M) ∨
      (∃ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 ∧ m0.length ≤ M ∧ m1.length ≤ M))
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQuerySendShpH S))
      ((authCodec S).qenc q) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  rcases hs with ⟨u, i, bu, m0, m1, rfl, h0, h1⟩ | ⟨u, i, bu, m0, m1, rfl, h0, h1⟩ <;>
  · have hq0 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 _ rfl hq
    exact ⟨hq0.1, hq0.2.1, bundle_to_bMaxM hM bu hq0.2.2.1,
      sat_pbDom (by simpa [linOfM, LinB.eval] using h0),
      sat_pbDom (by simpa [linOfM, LinB.eval] using h1)⟩

theorem authQueryRecvShpH_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (q : AuthQuery S)
    (hr : (∃ k j o msg, q = .recvOPK k j o msg ∧ msg.aeadCt.length ≤ M) ∨
      (∃ k j l msg, q = .recvNoOPK k j l msg ∧ msg.aeadCt.length ≤ M))
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryRecvShpH S))
      ((authCodec S).qenc q) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  have hup := @sat_bMaxM_of_linOfM w nQ M
  rcases hr with ⟨k, j, o, msg, rfl, hct⟩ | ⟨k, j, l, msg, rfl, hct⟩ <;>
  · have hq0 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 _ rfl hq
    have hm := hq0.2.2.2
    exact ⟨hq0.1, hq0.2.1, hq0.2.2.1,
      ⟨hup hM hm.1.1, hup hM hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2.1,
        hup hM hm.1.2.2.2.2.2⟩, hup hM hm.2.1, hup hM hm.2.2.1,
      sat_pbDom (by simpa [linOfM, LinB.eval, _root_.SignalPqxdh.Costed.preKeyMsgV] using hct)⟩

theorem authQueryRecvShortKemShpH_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (q : AuthQuery S)
    (hr : (∃ k j o msg, q = .recvOPK k j o msg ∧ msg.hdr.kemCt.length ≤ 164) ∨
      (∃ k j l msg, q = .recvNoOPK k j l msg ∧ msg.hdr.kemCt.length ≤ 164))
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryRecvShortKemShpH S))
      ((authCodec S).qenc q) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  have hup := @sat_bMaxM_of_linOfM w nQ M
  rcases hr with ⟨k, j, o, msg, rfl, hk⟩ | ⟨k, j, l, msg, rfl, hk⟩ <;>
  · have hq0 := authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 _ rfl hq
    have hm := hq0.2.2.2
    exact ⟨hq0.1, hq0.2.1, hq0.2.2.1,
      ⟨hup hM hm.1.1, hup hM hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2.1,
        sat_pbDom_const hk⟩, hup hM hm.2.1, hup hM hm.2.2.1, hup hM hm.2.2.2⟩

theorem authQueryBaseShpH_sat {S : Setup} {w nQ N0 idx M : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hnQ : nQ ≤ 2 ^ 20) (q : AuthQuery S)
    (hSnd : (∀ u i bu m0 m1, q ≠ .sendOPK u i bu m0 m1) ∧ (∀ u i bu m0 m1, q ≠ .sendNoOPK u i bu m0 m1))
    (hRcv : (∀ k j o msg, q ≠ .recvOPK k j o msg) ∧ (∀ k j l msg, q ≠ .recvNoOPK k j l msg))
    (hq : ((authGame S).encQ q).length ≤ nQ) :
    AbsVal.Sat pqBaseAbs w (authCodec S).Q
      (RShp.toAbsVal M idx N0 (authCodec S).Q (authQueryBaseShpH S))
      ((authCodec S).qenc q) := by
  have hM : nQ / 9 ≤ 116508 := by bound_solve
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets =>
      exact authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 _ rfl hq
  | registerKey _ =>
      exact sat_bMaxM_of_linOfM (w := w) hM
        (authQueryOnShp_sat (w := w) (N0 := N0) (idx := idx) hS hN0 _ rfl hq)
  | roQuery _ =>
      exact sat_bMaxM_of_linOfM (w := w) hM
        (authQueryOffShp_sat (w := w) (N0 := N0) (idx := idx) _ rfl hq)
  | roRootQuery _ _ =>
      have h1 := authQueryOffShp_sat (w := w) (N0 := N0) (idx := idx) _ rfl hq
      exact ⟨sat_bMaxM_of_linOfM (w := w) hM h1.1, sat_bMaxM_of_linOfM (w := w) hM h1.2⟩
  | sendOPK u i bu m0 m1 => exact absurd rfl (hSnd.1 u i bu m0 m1)
  | sendNoOPK u i bu m0 m1 => exact absurd rfl (hSnd.2 u i bu m0 m1)
  | recvOPK k j o msg => exact absurd rfl (hRcv.1 k j o msg)
  | recvNoOPK k j l msg => exact absurd rfl (hRcv.2 k j l msg)

@[expose] def respSendOutH (S : Setup) : RShp (authCodec S).R :=
  let bC (k : ℕ) := LinB.const k
  let dk := (bC 32, (bC 32, bC 32))
  let msg : RShp preKeyMsgT :=
    ((bC 32, (bC 32, ((), ((.any, ()), ((), bC 1568))))), (bC 32, (bC 8192, ⟨24, 1⟩)))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.any, msg, (.any, (dk, (bC 32, (bC 32, msg))),
      (.bot, (), (.bot, (dk, (bC 0, (bC 0, bC 0))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

@[expose] def respRecvOutH (S : Setup) : RShp (authCodec S).R :=
  let bC (k : ℕ) := LinB.const k
  let dk := (bC 32, (bC 32, bC 32))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.inr, RShp.bot _, (.inr, RShp.bot _, (.any, (),
      (.inl, (dk, (bC 32, (bC 32, linOfM))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

@[expose] def respBaseOutH (S : Setup) : RShp (authCodec S).R :=
  let bC (k : ℕ) := LinB.const k
  let dk := (bC 32, (bC 32, bC 32))
  let bu := (bC 32, ((), (bC 32, (bC 64, ((.any, ((), bC 32)), ((), (bC 1568, bC 64)))))))
  (.any, (), (.any, (bC 32, bC 32), (.any, bC 32, (.any, (bC 32, bC 32), (.any, bu,
    (.inr, RShp.bot _, (.inr, RShp.bot _, (.inr, (),
      (.inr, RShp.bot _, (.any, dk, (.inl, (bC 32, bC 32), RShp.bot _)))))))))))

@[expose] def respRecvShortKemOutH (S : Setup) : RShp (authCodec S).R :=
  let bC (k : ℕ) := LinB.const k
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.inr, RShp.bot _, (.inr, RShp.bot _, (.inl, (),
      (.bot, RShp.bot _, (.bot, RShp.bot _, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

private theorem pbLen_of_const {w M c : ℕ} {k : ℕ+} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.pbDom ((LinB.const c).eval M)) bs) :
    bs.length ≤ c := by
  have h0 := h.1
  dsimp only [LinB.const, LinB.eval, PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at h0
  bound_solve

theorem respSendOutH_to_respFitR {S : Setup} {w idx N0 : ℕ} {q : AuthQuery S} {M : ℕ}
    (hq : (∃ u i bu m0 m1, q = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
      (∃ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M))
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R (respSendOutH S)) rv) :
    RespFitR q (authRdec (projVal authRT rv)) := by
  have hM : ∀ (mv : preKeyMsgT.denote),
      AbsVal.Sat pqBaseAbs w preKeyMsgT
        (RShp.toAbsVal M idx N0 preKeyMsgT
          ((LinB.const 32, (LinB.const 32, ((), ((.any, ()), ((), LinB.const 1568))))),
            (LinB.const 32, (LinB.const 8192, ⟨24, 1⟩)))) mv →
      let m := SignalPqxdh.LegacyCosted.preKeyMsgOfV (projVal _ mv)
      m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧ m.hdr.kemCt.length ≤ 1568 ∧
      m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧ m.aeadCt.length ≤ M + 24 := by
    intro mv hm; have ha := hm.2.2.2.1
    dsimp only [RShp.toAbsVal, PqAuthRegimeDomain.BaseShp.toAbsVal, LinB.eval,
      PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at ha
    exact ⟨pbLen_of_const hm.1.1, pbLen_of_const hm.1.2.1, pbLen_of_const hm.1.2.2.2.2.2,
      pbLen_of_const hm.2.1, pbLen_of_const hm.2.2.1, show mv.2.2.2.length ≤ M + 24 by bound_solve⟩
  rcases hq with ⟨_, _, _, _, _, rfl, h0, h1⟩ | ⟨_, _, _, _, _, rfl, h0, h1⟩ <;>
  · rcases rv with _ | (_ | (_ | (_ | (_ | (m | (⟨_, _, _, m⟩ | (_ | (_ | (_ | (_ | _)))))))))) <;>
      first | trivial | exact False.elim hr | skip
    · obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hM m hr
      exact ⟨by bound_solve, h1', h2', h3', h4', h5', by bound_solve⟩
    · obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hM m hr.2.2.2
      exact ⟨by bound_solve, pbLen_of_const hr.1.1, pbLen_of_const hr.1.2.1, pbLen_of_const hr.1.2.2,
        pbLen_of_const hr.2.1, pbLen_of_const hr.2.2.1, h1', h2', h3', h4', h5', by bound_solve⟩

theorem respRecvOutH_to_respFitR {S : Setup} {w idx N0 M : ℕ} {q : AuthQuery S}
    (hq : (∃ k j o msg, q = .recvOPK k j o msg ∧ 165 ≤ msg.hdr.kemCt.length ∧ M ≤ msg.aeadCt.length) ∨
      (∃ k j l msg, q = .recvNoOPK k j l msg ∧ 165 ≤ msg.hdr.kemCt.length ∧ M ≤ msg.aeadCt.length))
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R (respRecvOutH S)) rv) :
    RespFitR q (authRdec (projVal authRT rv)) := by
  rcases hq with ⟨_, _, _, msg, rfl, hk, hm⟩ | ⟨_, _, _, msg, rfl, hk, hm⟩ <;>
  · rcases rv with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (⟨_, _, _, pt⟩ | (_ | (_ | _)))))))))) <;>
      first | trivial | exact False.elim hr | skip
    have hpt := hr.2.2.2.1
    dsimp only [RShp.toAbsVal, PqAuthRegimeDomain.BaseShp.toAbsVal, linOfM, LinB.eval,
      PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at hpt
    exact ⟨hk, pbLen_of_const hr.1.1, pbLen_of_const hr.1.2.1, pbLen_of_const hr.1.2.2,
      pbLen_of_const hr.2.1, pbLen_of_const hr.2.2.1, show pt.length ≤ msg.aeadCt.length by bound_solve⟩

theorem respBaseOutH_to_respFitR {S : Setup} {w idx N0 M : ℕ} {q : AuthQuery S}
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R (respBaseOutH S)) rv) :
    RespFitR q (authRdec (projVal authRT rv)) := by
  rcases rv with _ | (_ | (_ | (_ | (bu | (_ | (_ | (_ | (_ | (_ | (_ | _)))))))))) <;>
    first | exact False.elim hr | skip
  · cases q <;> trivial
  · cases q <;> exact ⟨pbLen_of_const hr.1, pbLen_of_const hr.2⟩
  · cases q <;> exact pbLen_of_const (w := w) hr
  · cases q <;> exact ⟨pbLen_of_const hr.1, pbLen_of_const hr.2⟩
  · have h' : let b := SignalPqxdh.LegacyCosted.bundleOfV (projVal _ bu)
        b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
        (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
        b.pqspkSig.length ≤ 64 :=
      ⟨pbLen_of_const hr.1, pbLen_of_const hr.2.2.1, pbLen_of_const hr.2.2.2.1,
        (fun p hp => by
          rcases bu with ⟨_, _, _, _, opk?, _, _, _⟩
          cases opk? with | none => cases hp | some _ => cases hp; exact pbLen_of_const hr.2.2.2.2.1.2),
        pbLen_of_const hr.2.2.2.2.2.2.1, pbLen_of_const hr.2.2.2.2.2.2.2⟩
    cases q <;> exact h'
  · cases q <;> exact ⟨pbLen_of_const hr.1, pbLen_of_const hr.2.1, pbLen_of_const hr.2.2⟩
  · cases q <;> exact ⟨pbLen_of_const hr.1, pbLen_of_const hr.2⟩

theorem respRecvShortKemOutH_to_respFitR {S : Setup} {w idx N0 M : ℕ} {q : AuthQuery S}
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R (respRecvShortKemOutH S)) rv) :
    RespFitR q (authRdec (projVal authRT rv)) := by
  rcases rv with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))))))) <;>
    first | exact False.elim hr | (cases q <;> trivial)

/-! ## §5. Cross-Wave Shared Helpers -/

theorem canonPrimReSamp_queries_unit (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw0 : SampFn pqAuthPrimIface)
      (canonAuthPrimC tightWidths cm)).queries (fun _ => 1) (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) (fun _ => 1) (fun _ => 0)
    (canonAuthPrimC tightWidths cm)).trans (canonAuthPrimC_queries tightWidths (fun _ => rfl) cm)

theorem authGame_kind_lt_two (S : Setup) (t : AuthQuery S) : (authGame S).kind t < 2 :=
  (_root_.SignalPqxdh.Security.authQueryKind t).isLt

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P₁ P₂ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂] (oa : OracleComp spec α) :
    ∀ {m₁ m₂ : ℕ}, IsQueryBoundP oa P₁ m₁ → IsQueryBoundP oa P₂ m₂ →
      IsQueryBoundP oa (fun q => P₁ q ∨ P₂ q) (m₁ + m₂) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      intro m₁ m₂ h1 h2; rw [isQueryBoundP_query_bind_iff] at h1 h2 ⊢
      by_cases hp1 : P₁ q
      · have hpos : 0 < m₁ := h1.1.resolve_left (not_not.mpr hp1)
        refine ⟨Or.inr (by bound_solve), fun u => ?_⟩
        by_cases hp2 : P₂ q
        · have hpos2 : 0 < m₂ := h2.1.resolve_left (not_not.mpr hp2)
          simpa [hp1] using (ih u (by simpa [hp1] using h1.2 u)
            (by simpa [hp2] using h2.2 u)).mono (by bound_solve)
        · simpa [hp1] using (ih u (by simpa [hp1] using h1.2 u)
            (by simpa [hp2] using h2.2 u)).mono (by bound_solve)
      · by_cases hp2 : P₂ q
        · have hpos2 : 0 < m₂ := h2.1.resolve_left (not_not.mpr hp2)
          refine ⟨Or.inr (by bound_solve), fun u => ?_⟩
          simpa [hp2] using (ih u (by simpa [hp1] using h1.2 u)
            (by simpa [hp2] using h2.2 u)).mono (by bound_solve)
        · refine ⟨Or.inl (by simp [hp1, hp2]), fun u => ?_⟩
          simpa [hp1, hp2] using ih u (by simpa [hp1] using h1.2 u) (by simpa [hp2] using h2.2 u)

private theorem isQueryBoundP_min_of {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P Q₁ Q₂ : ι → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    (h1 : ∀ q, P q → Q₁ q) (h2 : ∀ q, P q → Q₂ q) (oa : OracleComp spec α)
    {m₁ m₂ : ℕ} (hb1 : IsQueryBoundP oa Q₁ m₁) (hb2 : IsQueryBoundP oa Q₂ m₂) :
    IsQueryBoundP oa P (min m₁ m₂) := by
  by_cases hle : m₁ ≤ m₂
  · rw [Nat.min_eq_left hle]; exact isQueryBoundP_mono_pred oa h1 hb1
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact isQueryBoundP_mono_pred oa h2 hb2

theorem authAdv_isGameKindB_bounds {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ kk : Fin 2, IsQueryBoundP A.1.run (isGameKindB (authGame S) kk) (authKindCounts b kk) := by
  obtain ⟨hRo, _, _, hRoRoot, hTot0, hOn⟩ := A.2
  have hTot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred A.1.run (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl]) hTot0
  have hOff0 := isQueryBoundP_or_add A.1.run hRo hRoRoot
  rintro ⟨_ | _ | n, hlt⟩
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKindB] at hq
          cases t <;> trivial)
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl]) A.1.run hOn hTot
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKindB] at hq
          cases t <;> first | exact Or.inl trivial | exact Or.inr trivial |
            exact ((by decide : (0 : ℕ) ≠ 1) hq).elim)
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl]) A.1.run hOff0 hTot
  · bound_solve

theorem encode_rdec_le_of_respRecvOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {k' : Fin S.N_id} {j : Fin S.N_recv} {msg : PreKeyMsg}
    (hkem : 165 ≤ msg.hdr.kemCt.length)
    (htEq : (∃ o, t = .recvOPK k' j o msg) ∨ (∃ l, t = .recvNoOPK k' j l msg))
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (max (n / 18) msg.aeadCt.length) idx N0 (authCodec S).R (respRecvOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  by_cases hle : msg.aeadCt.length ≤ n / 18
  · rw [Nat.max_eq_left hle] at hr
    have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
    have hBE : ∀ {k : ℕ} {bs : Bytes}, bs.length ≤ k → (BitCodec.encode bs).length ≤ 9 * k + 1 :=
      fun h => by rw [encode_bytes_len]; bound_solve
    rcases rv with ⟨⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (⟨⟩ | (⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ |
        (_ | (_ | _)))))))))) <;> first | exact False.elim hr | skip
    · have := encode_nat_le12 (k := 0) (by decide)
      change (BitCodec.encode (0 : ℕ)).length ≤ n; bound_solve
    · have := encode_nat_le12 (k := 7) (by decide)
      change (BitCodec.encode (7 : ℕ)).length ≤ n; bound_solve
    · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hr
      have h1 := hBE (pbLen_of_const hd1); have h2 := hBE (pbLen_of_const hd2)
      have h3 := hBE (pbLen_of_const hd3); have h4 := hBE (pbLen_of_const hrk)
      have h5 := hBE (pbLen_of_const hck)
      have h6 := hBE (show pt.length ≤ 0 + 1 * (n / 18) from hpt.1)
      have := encode_nat_le12 (k := 8) (by decide)
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
        BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
        BitCodec.encode pt).length ≤ n
      simp only [List.length_append]; dsimp only at *; bound_solve
  · rw [Nat.max_eq_right (Nat.le_of_not_le hle)] at hr
    exact encode_rdec_le_of_respFitR hn t ht rv (respRecvOutH_to_respFitR (by
      rcases htEq with ⟨o, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl ⟨k', j, o, msg, rfl, hkem, le_rfl⟩
      · exact Or.inr ⟨k', j, l, msg, rfl, hkem, le_rfl⟩) hr)

theorem auth_sendQ_len_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → m0.length = m1.length → m0.length ≤ n / 18) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → m0.length = m1.length → m0.length ≤ n / 18) := by
  constructor
  · rintro u i bu m0 m1 rfl hm
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at hq
    simp only [List.length_append, encode_bytes_len] at hq; bound_solve
  · rintro u i bu m0 m1 rfl hm
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at hq
    simp only [List.length_append, encode_bytes_len] at hq; bound_solve

theorem auth_recvQ_ct_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ k' j o msg, t = .recvOPK k' j o msg → msg.aeadCt.length ≤ n / 9) ∧
    (∀ k' j l msg, t = .recvNoOPK k' j l msg → msg.aeadCt.length ≤ n / 9) := by
  constructor
  · rintro k' j o msg rfl
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k' ++ BitCodec.encode j ++
      BitCodec.encode o ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
        BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
        BitCodec.encode msg.aeadCt)).length ≤ n at hq
    simp only [List.length_append, encode_bytes_len] at hq; bound_solve
  · rintro k' j l msg rfl
    change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k' ++ BitCodec.encode j ++
      BitCodec.encode l ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
        BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
        BitCodec.encode msg.aeadCt)).length ≤ n at hq
    simp only [List.length_append, encode_bytes_len] at hq; bound_solve

/-! ## §6. `pqPrfHmacIface` Hooks (`Dom`, `Short`, & `Honest`) -/

@[expose] def PrfHmacDomSmall : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuthPTagDomSmall t x
  | .inr _, x => x.length ≤ 2 ^ 25

@[expose] def prfHmacArgChkDom : (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.dom g) → Bool
  | .inl t, a => authPTagArgChkDom t a
  | .inr _, _ => true

@[expose] def prfHmacArgChkShort : (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.dom g) → Bool
  | .inl t, a => auShortPTagChk t a
  | .inr _, _ => true

@[expose] def prfHmacBitCap : (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.dom g) → LinB
  | .inl t, a => let b := authPTagBitCap t a; ⟨b.c + 1, b.aM⟩
  | .inr _, a => ⟨2 + 9 * a.c, 9 * a.aM⟩

@[expose] def prfHmacWorstOut : (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.cod g)
  | .inl t => authPTagWorstOut t
  | .inr _ => LinB.const 14563

@[expose] def prfHmacShortOut : (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.cod g)
  | .inl t => authPTagShortOut t
  | .inr _ => LinB.const 14563

@[expose] def prfHmacHonestOut :
    (g : pqPrfHmacIface.Tag) → RShp (pqPrfHmacIface.dom g) → RShp (pqPrfHmacIface.cod g)
  | .inl t, a => authPTagHonestOut t a
  | .inr _, _ => LinB.const 32

@[expose] def prfHmacWorstEvalDom (g : pqPrfHmacIface.Tag) (a : RShp (pqPrfHmacIface.dom g)) :
    Option (RShp (pqPrfHmacIface.cod g) × WorkP) :=
  if prfHmacArgChkDom g a && RShp.capsOk (pqPrfHmacIface.dom g) a then
    let b := prfHmacBitCap g a
    some (prfHmacWorstOut g,
      WorkP.lin (49 * b.c + 68 * auPrfHmacCapG authAnsCap g + 192 + 14326) (49 * b.aM))
  else none

@[expose] def prfHmacShortEval (g : pqPrfHmacIface.Tag) (a : RShp (pqPrfHmacIface.dom g)) :
    Option (RShp (pqPrfHmacIface.cod g) × WorkP) :=
  if prfHmacArgChkShort g a then some (prfHmacShortOut g, WorkP.zero) else none

@[expose] def pqHmRawAns : AnsPred pqPrfHmacIface :=
  nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap)

@[expose] def pqHmShortRawAns : AnsPred pqPrfHmacIface := fun g x y =>
  ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
    (pqPrfHmacAnsBridge.toQ g x) (pqPrfHmacAnsBridge.ansFwd g x y) ∧ pqHmRawAns g x y

@[expose] def pqHmReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w hw0)) (auPrfHmacCapG authAnsCap)

@[expose] def pqHmShortReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) := fun g x y =>
  ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
    (pqPrfHmacAnsBridge.toQ g x) (pqPrfHmacAnsBridge.ansFwd g x y) ∧ pqHmReSampAns w hw0 g x y

@[expose] def HonestHmAnsR : AnsPred pqPrfHmacIface := fun g x y =>
  ∃ a : (primSpec + prfHmacSpec).Range (pqPrfHmacAnsBridge.toQ g x),
    IntAnsHonest (pqPrfHmacAnsBridge.toQ g x) a ∧ pqPrfHmacAnsBridge.ansBack g x a = y

@[expose] def pqHmBitsQ (w : ℕ) (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqPrfHmacAnsBridge.toQ g x)).length +
    68 * auPrfHmacCapG authAnsCap g + w + 14306

@[expose] def pqHmRawSiteD (w : ℕ) : SiteD pqAtomicOps pqPrfHmacIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, pqHmBitsQ w⟩

@[expose] def pqHmRawSiteDPlus (w : ℕ) : SiteD pqAtomicOps pqPrfHmacIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun g x => pqHmBitsQ w g x + 20⟩

@[expose] def pqHmHonestSiteD (w : ℕ) : SiteD pqAtomicOps pqPrfHmacIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun _ _ => 0⟩

@[expose] def pqHmHooksDom : RIfHooks pqPrfHmacIface := ⟨authAtomicSmpEval, prfHmacWorstEvalDom⟩
@[expose] def pqHmHooksShort : RIfHooks pqPrfHmacIface := ⟨authAtomicSmpEval, prfHmacShortEval⟩

@[expose] def pqHmHooksHonest : RIfHooks pqPrfHmacIface where
  smpEval := authAtomicSmpEval
  qryEval g a :=
    let o := prfHmacHonestOut g a
    if RShp.capsOk (pqPrfHmacIface.cod g) o then some (o, WorkP.zero) else none

theorem prfHmacWorstOut_ok {w M idx N0 : ℕ} (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (y : (pqPrfHmacIface.cod g).denote)
    (hy : pqHmRawAns g x y) :
    AbsVal.Sat pqBaseAbs w (pqPrfHmacIface.cod g)
      (RShp.toAbsVal M idx N0 (pqPrfHmacIface.cod g) (prfHmacWorstOut g)) y := by
  rcases g with t | m
  · exact authPTagWorstOut_ok t x y hy
  · exact sat_pb_cap (cap := 2 ^ 17) (by decide) hy

private theorem prfHmacBitCap_ok {w M idx N0 : ℕ} (g : pqPrfHmacIface.Tag)
    (a : RShp (pqPrfHmacIface.dom g)) (x : (pqPrfHmacIface.dom g).denote)
    (hx : AbsVal.Sat pqBaseAbs w (pqPrfHmacIface.dom g)
      (RShp.toAbsVal M idx N0 (pqPrfHmacIface.dom g) a) x) :
    (BitCodec.encode (pqPrfHmacAnsBridge.toQ g x)).length ≤ (prfHmacBitCap g a).eval M := by
  rcases g with t | _
  · have hb := authPTagBitCap_ok t a x hx
    change (false :: BitCodec.encode (t.enc x)).length ≤ _
    simp only [List.length_cons, prfHmacBitCap, LinB.eval] at hb ⊢; bound_solve
  · have hlen : x.length ≤ a.eval M := hx.1
    have hE : (@BitCodec.encode Bytes _ x).length = 9 * x.length + 1 := encode_bytes_len x
    change (true :: @BitCodec.encode Bytes _ x).length ≤ _
    simp only [List.length_cons, prfHmacBitCap, LinB.eval] at hlen ⊢
    have : 9 * a.aM * M = 9 * (a.aM * M) := by nat_ring
    bound_solve

theorem pqHmHooksDom_sound_plus {w M N0 : ℕ} {F : AuthKindFuels} (hw192 : w ≤ 192)
    (hM : M ≤ 116508) :
    RIfHooksSound pqPrfHmacIface pqHmHooksDom w M N0 F
      pqHmRawAns (fun g x => AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfHmacDomSmall g x)
      (pqHmRawSiteDPlus w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqHmHooksDom, prfHmacWorstEvalDom] at he
    split_ifs at he with harg
    simp only [Bool.and_eq_true] at harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hW := linWork_49_le (F := F) (cap := auPrfHmacCapG authAnsCap g) hw192 (prfHmacBitCap_ok g a x hx)
    rcases g with t | m
    · exact ⟨authPTagWorstOut_capsOk t,
        ⟨authPTagArgChkDom_ok hM t a harg.1 x hx, authPTagDomSmall_of_capsOk hM t a harg.2 x hx⟩,
        fun y hy => prfHmacWorstOut_ok (.inl t) x y hy, hW⟩
    · exact ⟨rfl, ⟨trivial, hx.1.trans (LinB.eval_le_of_fitsOk (by bound_solve) harg.2)⟩,
        fun y hy => prfHmacWorstOut_ok (.inr m) x y hy, hW⟩

theorem pqHmHooksShort_sound {w M N0 : ℕ} {F : AuthKindFuels} (hM : M ≤ 116508) :
    RIfHooksSound pqPrfHmacIface pqHmHooksShort w M N0 F
      pqHmShortRawAns AuHmShortDom (pqHmHonestSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqHmHooksShort, prfHmacShortEval] at he
    split_ifs at he with harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases g with t | m
    · have hDom := auShortPTagChk_ok hM t a harg x hx
      refine ⟨authPTagShortOut_capsOk t, hDom, fun y hy => authPTagShortOut_ok t x y hy.2 ?_, Nat.zero_le _⟩
      rintro p c rfl
      exact ⟨hDom.1, hDom.2, layEnc_le_of_shortAnsAt pqPrfHmacAnsBridge hy.1⟩
    · exact ⟨rfl, trivial, fun y hy => prfHmacWorstOut_ok (.inr m) x y hy.2, Nat.zero_le _⟩

theorem pqHmHooksHonest_sound {w M N0 : ℕ} {F : AuthKindFuels} :
    RIfHooksSound pqPrfHmacIface pqHmHooksHonest w M N0 F
      HonestHmAnsR (fun _ _ => True) (pqHmHonestSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx hidx he x hF hx := by
    dsimp only [pqHmHooksHonest] at he
    split_ifs at he with hcap
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases g with t | m
    · have hhe : pqPrimHooksHonest.qryEval t a = some (authPTagHonestOut t a, WorkP.zero) := by
        dsimp only [pqPrimHooksHonest]; dsimp only [prfHmacHonestOut] at hcap; simp only [hcap, ↓reduceIte]
      have hP := (pqPrimHooksHonest_sound (w := w) (M := M) (N0 := N0) (F := F)).qryOk
        t a (authPTagHonestOut t a) WorkP.zero idx hidx hhe x hF hx
      exact ⟨hP.1, trivial, fun y ⟨u, hu, heq⟩ => hP.2.2.1 y ⟨u, hu, heq⟩, hP.2.2.2⟩
    · cases m
      exact ⟨hcap, trivial, fun y ⟨_, hu, heq⟩ => sat_pbDom_const (by rw [← heq]; exact le_of_eq hu),
        by simp [pqHmHonestSiteD, WorkP.eval, WorkP.zero]⟩

theorem canonHmReSamp_queries_unit (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (reSampC (pqBaseSampFn w hw0 : SampFn pqPrfHmacIface)
      (canonPrfHmacC tightWidths cm)).queries (fun _ => 1) (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0) (fun _ => 1) (fun _ => 0)
    (canonPrfHmacC tightWidths cm)).trans
    (canonPrfHmacC_queries tightWidths (fun _ => rfl) (fun _ => rfl) cm)

/-! ## §7. `pqPrfMkIface` Hooks (`Dom`, `Short`, & `Honest`) -/

@[expose] def PrfMkDomSmall : (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuthPTagDomSmall t x
  | .inr _, none => True
  | .inr _, some bs => bs.length ≤ 2 ^ 25

@[expose] def prfMkArgChkDom : (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.dom g) → Bool
  | .inl t, a => authPTagArgChkDom t a
  | .inr _, _ => true

@[expose] def prfMkArgChkShort : (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.dom g) → Bool
  | .inl t, a => auShortPTagChk t a
  | .inr _, _ => true

@[expose] def prfMkBitCap : (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.dom g) → LinB
  | .inl t, a => let b := authPTagBitCap t a; ⟨b.c + 1, b.aM⟩
  | .inr _, _ => LinB.const 257

@[expose] def prfMkWorstOut : (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.cod g)
  | .inl t => authPTagWorstOut t
  | .inr _ => (LinB.const 14563, (LinB.const 14563, LinB.const 14563))

@[expose] def prfMkShortOut : (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.cod g)
  | .inl t => authPTagShortOut t
  | .inr _ => (LinB.const 14563, (LinB.const 14563, LinB.const 14563))

@[expose] def prfMkHonestOut :
    (g : pqPrfMkIface.Tag) → RShp (pqPrfMkIface.dom g) → RShp (pqPrfMkIface.cod g)
  | .inl t, a => authPTagHonestOut t a
  | .inr _, _ => (LinB.const 32, (LinB.const 32, LinB.const 16))

@[expose] def prfMkWorstEvalDom (g : pqPrfMkIface.Tag) (a : RShp (pqPrfMkIface.dom g)) :
    Option (RShp (pqPrfMkIface.cod g) × WorkP) :=
  if prfMkArgChkDom g a && RShp.capsOk (pqPrfMkIface.dom g) a then
    let b := prfMkBitCap g a
    let baseW := WorkP.lin (49 * b.c + 68 * auPrfMkCapG authAnsCap g + 192 + 14326) (49 * b.aM)
    let extraW := match g, a with
      | .inl _, _ => WorkP.zero
      | .inr _, (_, sb) => WorkP.lin (76 * sb.c + 120000) (76 * sb.aM)
    some (prfMkWorstOut g, WorkP.add baseW extraW)
  else none

@[expose] def prfMkShortEval (g : pqPrfMkIface.Tag) (a : RShp (pqPrfMkIface.dom g)) :
    Option (RShp (pqPrfMkIface.cod g) × WorkP) :=
  if prfMkArgChkShort g a then some (prfMkShortOut g, WorkP.zero) else none

@[expose] def pqMkRawAns : AnsPred pqPrfMkIface :=
  nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap)

@[expose] def pqMkShortRawAns : AnsPred pqPrfMkIface := fun g x y =>
  ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
    (pqPrfMkAnsBridge.toQ g x) (pqPrfMkAnsBridge.ansFwd g x y) ∧ pqMkRawAns g x y

@[expose] def pqMkReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0)) (auPrfMkCapG authAnsCap)

@[expose] def pqMkShortReSampAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) := fun g x y =>
  ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
    (pqPrfMkAnsBridge.toQ g x) (pqPrfMkAnsBridge.ansFwd g x y) ∧ pqMkReSampAns w hw0 g x y

@[expose] def HonestMkAnsR : AnsPred pqPrfMkIface := fun g x y =>
  ∃ a : (primSpec + prfMsgKeysSpec).Range (pqPrfMkAnsBridge.toQ g x),
    MkAnsHonest (pqPrfMkAnsBridge.toQ g x) a ∧ pqPrfMkAnsBridge.ansBack g x a = y

@[expose] def pqMkBitsQ (w : ℕ) (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqPrfMkAnsBridge.toQ g x)).length +
    68 * auPrfMkCapG authAnsCap g + w + 14306

@[expose] def pqMkCanonExtra : (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → ℕ
  | .inl _, _ => 20
  | .inr _, none => 120000
  | .inr _, some bs => 76 * bs.length + 120000

@[expose] def pqMkRawSiteD (w : ℕ) : SiteD pqAtomicOps pqPrfMkIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, pqMkBitsQ w⟩

@[expose] def pqMkRawSiteDPlus (w : ℕ) : SiteD pqAtomicOps pqPrfMkIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun g x => pqMkBitsQ w g x + pqMkCanonExtra g x⟩

@[expose] def pqMkHonestSiteD (w : ℕ) : SiteD pqAtomicOps pqPrfMkIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun _ _ => 0⟩

@[expose] def pqMkHooksDom : RIfHooks pqPrfMkIface := ⟨authAtomicSmpEval, prfMkWorstEvalDom⟩
@[expose] def pqMkHooksShort : RIfHooks pqPrfMkIface := ⟨authAtomicSmpEval, prfMkShortEval⟩

@[expose] def pqMkHooksHonest : RIfHooks pqPrfMkIface where
  smpEval := authAtomicSmpEval
  qryEval g a :=
    let o := prfMkHonestOut g a
    if RShp.capsOk (pqPrfMkIface.cod g) o then some (o, WorkP.zero) else none

theorem prfMkWorstOut_ok {w M idx N0 : ℕ} (g : pqPrfMkIface.Tag)
    (x : (pqPrfMkIface.dom g).denote) (y : (pqPrfMkIface.cod g).denote)
    (hy : pqMkRawAns g x y) :
    AbsVal.Sat pqBaseAbs w (pqPrfMkIface.cod g)
      (RShp.toAbsVal M idx N0 (pqPrfMkIface.cod g) (prfMkWorstOut g)) y := by
  rcases g with t | _
  · exact authPTagWorstOut_ok t x y hy
  · rcases y with ⟨y1, y2, y3⟩
    have hL : (layEnc (@sEnc pqAtomicSig _)
        (.prod (pbLay 32) (.prod (pbLay 32) (pbLay 16))) (y1, y2, y3)).length ≤ 2 ^ 17 := hy
    rw [layEnc_prod, layEnc_prod] at hL
    exact ⟨sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
      sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve),
      sat_pb_cap (cap := 2 ^ 17) (by decide) (by bound_solve)⟩

private theorem encode_vec_uint8_len {n : ℕ} (v : List.Vector UInt8 n) :
    (BitCodec.encode v).length = 8 * n := by
  have hfl : ∀ (l : List UInt8), (l.flatMap BitCodec.encode).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
        bound_solve
  change (v.toList.flatMap BitCodec.encode).length = 8 * n
  rw [hfl v.toList, List.Vector.toList_length]

private theorem prfMkBitCap_ok {w M idx N0 : ℕ} (g : pqPrfMkIface.Tag)
    (a : RShp (pqPrfMkIface.dom g)) (x : (pqPrfMkIface.dom g).denote)
    (hx : AbsVal.Sat pqBaseAbs w (pqPrfMkIface.dom g)
      (RShp.toAbsVal M idx N0 (pqPrfMkIface.dom g) a) x) :
    (BitCodec.encode (pqPrfMkAnsBridge.toQ g x)).length ≤ (prfMkBitCap g a).eval M := by
  rcases g with t | _
  · have hb := authPTagBitCap_ok t a x hx
    change (false :: BitCodec.encode (t.enc x)).length ≤ _
    simp only [List.length_cons, prfMkBitCap, LinB.eval] at hb ⊢; bound_solve
  · change (true :: BitCodec.encode (_root_.SignalPqxdh.effectiveHkdfSaltBytes x)).length ≤ _
    rw [List.length_cons, encode_vec_uint8_len]
    simp only [prfMkBitCap, LinB.const, LinB.eval]; bound_solve

theorem pqMkHooksDom_sound_plus {w M N0 : ℕ} {F : AuthKindFuels} (hw192 : w ≤ 192)
    (hM : M ≤ 116508) :
    RIfHooksSound pqPrfMkIface pqMkHooksDom w M N0 F
      pqMkRawAns (fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqMkHooksDom, prfMkWorstEvalDom] at he
    split_ifs at he with harg
    simp only [Bool.and_eq_true] at harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hBase := linWork_49_le (F := F) (cap := auPrfMkCapG authAnsCap g) hw192 (prfMkBitCap_ok g a x hx)
    rcases g with t | s
    · refine ⟨authPTagWorstOut_capsOk t,
        ⟨authPTagArgChkDom_ok hM t a harg.1 x hx, authPTagDomSmall_of_capsOk hM t a harg.2 x hx⟩,
        fun y hy => prfMkWorstOut_ok (.inl t) x y hy, ?_⟩
      rw [← WorkP.eval_add]; dsimp only [pqMkRawSiteDPlus, pqMkCanonExtra, pqMkBitsQ] at hBase ⊢
      bound_solve
    · rcases a with ⟨tg, sb⟩
      have hbl : ∀ bs, x = some bs → bs.length ≤ sb.eval M := fun bs hxs => by
        rw [hxs] at hx; cases tg with | bot | none => exact False.elim hx | some | any => exact hx.1
      have hEx : pqMkCanonExtra (.inr s) x ≤ (WorkP.lin (76 * sb.c + 120000) (76 * sb.aM)).eval F M := by
        cases hxs : x with
        | none => dsimp only [pqMkCanonExtra, WorkP.eval, WorkP.lin]; bound_solve
        | some bs =>
            have h1 := hbl bs hxs
            dsimp only [pqMkCanonExtra, WorkP.eval, WorkP.lin, LinB.eval] at h1 ⊢
            have : 76 * sb.aM * M = 76 * (sb.aM * M) := by nat_ring
            bound_solve
      refine ⟨rfl, ⟨trivial, ?_⟩, fun y hy => prfMkWorstOut_ok (.inr s) x y hy, ?_⟩
      · cases hxs : x with
        | none => trivial
        | some bs => exact (hbl bs hxs).trans (LinB.eval_le_of_fitsOk (by bound_solve) harg.2)
      · rw [← WorkP.eval_add]; dsimp only [pqMkRawSiteDPlus, pqMkBitsQ] at hBase ⊢; bound_solve

theorem pqMkHooksShort_sound {w M N0 : ℕ} {F : AuthKindFuels} (hM : M ≤ 116508) :
    RIfHooksSound pqPrfMkIface pqMkHooksShort w M N0 F
      pqMkShortRawAns AuMkShortDom (pqMkHonestSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx _ he x _ hx := by
    dsimp only [pqMkHooksShort, prfMkShortEval] at he
    split_ifs at he with harg
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases g with t | s
    · have hDom := auShortPTagChk_ok hM t a harg x hx
      refine ⟨authPTagShortOut_capsOk t, hDom, fun y hy => authPTagShortOut_ok t x y hy.2 ?_, Nat.zero_le _⟩
      rintro p c rfl
      exact ⟨hDom.1, hDom.2, layEnc_le_of_shortAnsAt pqPrfMkAnsBridge hy.1⟩
    · exact ⟨rfl, trivial, fun y hy => prfMkWorstOut_ok (.inr s) x y hy.2, Nat.zero_le _⟩

theorem pqMkHooksHonest_sound {w M N0 : ℕ} {F : AuthKindFuels} :
    RIfHooksSound pqPrfMkIface pqMkHooksHonest w M N0 F
      HonestMkAnsR (fun _ _ => True) (pqMkHonestSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx hidx he x hF hx := by
    dsimp only [pqMkHooksHonest] at he
    split_ifs at he with hcap
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases g with t | _
    · have hhe : pqPrimHooksHonest.qryEval t a = some (authPTagHonestOut t a, WorkP.zero) := by
        dsimp only [pqPrimHooksHonest]; dsimp only [prfMkHonestOut] at hcap; simp only [hcap, ↓reduceIte]
      have hP := (pqPrimHooksHonest_sound (w := w) (M := M) (N0 := N0) (F := F)).qryOk
        t a (authPTagHonestOut t a) WorkP.zero idx hidx hhe x hF hx
      exact ⟨hP.1, trivial, fun y ⟨u, hu, heq⟩ => hP.2.2.1 y ⟨u, hu, heq⟩, hP.2.2.2⟩
    · refine ⟨hcap, trivial, fun y ⟨_, hu, heq⟩ => ?_,
        by simp [pqMkHonestSiteD, WorkP.eval, WorkP.zero]⟩
      rw [← heq]
      exact ⟨sat_pbDom_const (le_of_eq hu.1), sat_pbDom_const (le_of_eq hu.2.1),
        sat_pbDom_const (le_of_eq hu.2.2)⟩

theorem canonMkReSamp_queries_unit (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (reSampC (pqBaseSampFn w hw0 : SampFn pqPrfMkIface)
      (canonPrfMkC tightWidths cm)).queries (fun _ => 1) (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw0) (fun _ => 1) (fun _ => 0)
    (canonPrfMkC tightWidths cm)).trans
    (canonPrfMkC_queries tightWidths (fun _ => rfl) (fun _ => rfl) cm)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
