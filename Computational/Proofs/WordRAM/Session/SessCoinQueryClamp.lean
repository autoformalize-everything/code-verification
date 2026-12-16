/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import coinSmallTag appears in exported RedQueriesIn transfers
public import Computational.Proofs.WordRAM.Session.SessCoinCapsOps  -- proof-setup: allow-public-import spkCapOpB, sessSmallHmacOpB, clampQueryCode, and liftSessCoinBaseRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import unqueryPtEqC, unqueryPtEqR, and PtEqTagWit appear in exported signatures
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Coin query-code clamp (`Session/SessCoinQueryClamp`)

**Not trusted.** Proof-side only. Congruence of `compReq` / `compileComp` / `compileRedB` under
`clampQueryCode U qc`, plus `RedQueriesIn coinSmallTag` transfers across `liftSessCoinBaseRed` and
`unqueryPtEqR`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty atomicSessionOps atomicSig
  coinOnlyIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SessCoinQueryClamp

open Compile.CodeSizeDepth (CompOps RedOps)
open Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Compile.CompCompileOn (QueriesIn)
open Compile.CompileRed (RedCode compilePhase)
open Compile.CompileSim (compileRedB)
open Compile.CompileSimOn (RedQueriesIn)
open Compile.ExprCompile (ExtCode)
open Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode asmExtCodeC)
open Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Compile.ReSamp (SampFn queriesIn_reSampC reSampI reSampR)
open Session.Fig8PhaseCodecs (clampQueryCode sessSmallHmacOpB)
open Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt liftSessCoinBaseRed noSamp
  ptStblC reSampEC sessCoinBaseIface sessCoinPtIface sessTblC withAtomicSmp withBaseSmp)
open Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB)
open Session.SessCoinQueryCaps (coinSmallTag)
open Session.SpkHop2PtEqKit (PtEqTagWit mkPtEqRet unqueryPtEqC unqueryPtEqR)
open Session.SpkWidthCapOps (spkCapOpB)

/-! ## §1. Generic `ExtCodeC` clamp congruences -/

section ClampCongr

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem compReq_ec_eq (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I)
    (hite : EC₁.iteReq = EC₂.iteReq) (hopt : EC₁.caseOptReq = EC₂.caseOptReq)
    (hsum : EC₁.caseSumReq = EC₂.caseSumReq) (hsmp : EC₁.sampleReq = EC₂.sampleReq)
    (hqry : EC₁.queryReq = EC₂.queryReq) (hitr : EC₁.iterReq = EC₂.iterReq)
    (hfnd : EC₁.findMReq = EC₂.findMReq) (hany : EC₁.anyMReq = EC₂.anyMReq)
    (hmap : EC₁.mapMReq = EC₂.mapMReq) (hcfm : EC₁.consumeFirstMReq = EC₂.consumeFirstMReq)
    (hfld : EC₁.foldMReq = EC₂.foldMReq) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E EC₁ cm = compReq E EC₂ cm := by
  intro Γ t cm
  induction cm <;> simp only [compReq, *]

private theorem compileComp_ec_eq (w : ℕ) (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I)
    (U : I.Tag → Prop)
    (hite : EC₁.ite = EC₂.ite ∧ EC₁.iteLen = EC₂.iteLen)
    (hopt : EC₁.caseOpt = EC₂.caseOpt ∧ EC₁.caseOptLen = EC₂.caseOptLen)
    (hsum : EC₁.caseSum = EC₂.caseSum ∧ EC₁.caseSumLen = EC₂.caseSumLen)
    (hsmp : EC₁.sample = EC₂.sample ∧ EC₁.sampleLen = EC₂.sampleLen)
    (hqry : ∀ g, U g → EC₁.query g = EC₂.query g ∧ EC₁.queryLen g = EC₂.queryLen g)
    (hitr : EC₁.iter = EC₂.iter ∧ EC₁.iterLen = EC₂.iterLen)
    (hfnd : EC₁.findM = EC₂.findM ∧ EC₁.findMLen = EC₂.findMLen)
    (hany : EC₁.anyM = EC₂.anyM ∧ EC₁.anyMLen = EC₂.anyMLen)
    (hmap : EC₁.mapM = EC₂.mapM ∧ EC₁.mapMLen = EC₂.mapMLen)
    (hcfm : EC₁.consumeFirstM = EC₂.consumeFirstM ∧ EC₁.consumeFirstMLen = EC₂.consumeFirstMLen)
    (hfld : EC₁.foldM = EC₂.foldM ∧ EC₁.foldMLen = EC₂.foldMLen) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn U cm →
      compLen E EC₁ cm = compLen E EC₂ cm ∧ compileComp w E EC₁ cm = compileComp w E EC₂ cm := by
  intro Γ t cm hU
  induction cm with
  | ret _ => exact ⟨rfl, rfl⟩
  | sample _ _ => exact ⟨by simp only [compLen, compileComp.compLen, hsmp.2],
      by simp only [compileComp, hsmp.1]⟩
  | query g _ =>
      obtain ⟨hq, hql⟩ := hqry g hU
      exact ⟨by simp only [compLen, compileComp.compLen, hql], by simp only [compileComp, hq]⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      obtain ⟨hl1, hc1⟩ := ih1 hU.1; obtain ⟨hl2, hc2⟩ := ih2 hU.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by simp only [compLen, compileComp.compLen, hite.2, hopt.2, hsum.2, hl1, hl2],
        by simp only [compileComp, hite.1, hopt.1, hsum.1, hl1, hl2, hc1, hc2]⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      obtain ⟨hl1, hc1⟩ := ih hU; dsimp only [compLen] at hl1
      exact ⟨by simp only [compLen, compileComp.compLen, hitr.2, hfnd.2, hany.2, hmap.2, hcfm.2,
          hfld.2, hl1],
        by simp only [compileComp, hitr.1, hfnd.1, hany.1, hmap.1, hcfm.1, hfld.1, hl1, hc1]⟩

end ClampCongr

/-- `compReq` agrees identically under `clampQueryCode U qc`. -/
theorem compReq_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (mc : CompMapCfmCode) (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O (reSampI J f) Γ t) :
    compReq E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compReq E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm :=
  compReq_ec_eq (I := reSampI J f) E
    (reSampEC f (asmExtCodeC (O := O) sc qc mc))
    (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl cm

/-- Under `QueriesIn (U · = true) cm`, `compLen` and `compileComp` agree under the clamp. -/
theorem compileComp_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (w : ℕ) (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J)
    (qc : QueryCode J) (mc : CompMapCfmCode) (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O (reSampI J f) Γ t) (h : QueriesIn (I := reSampI J f) (fun g => U g = true) cm) :
    compLen E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compLen E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm ∧
    compileComp w E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compileComp w E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm :=
  compileComp_ec_eq (I := reSampI J f) w E
    (reSampEC f (asmExtCodeC (O := O) sc qc mc))
    (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc))
    (fun g => U g = true)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun g hU => by
      dsimp only [reSampEC, asmExtCodeC, Compile.CodeSizeCompHoles.mkExtCodeC, clampQueryCode]
      simp only [hU, ↓reduceIte]; exact ⟨trivial, trivial⟩)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cm h

/-- Under `RedQueriesIn (U · = true) R`, `compileRedB` agrees under the clamp. -/
theorem compileRedB_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : ℕ) (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (mc : CompMapCfmCode) (E : ExtCode O)
    (R : CostedReduction O (reSampI J f) G Cd rIn aIn aOut out) (rc : RedCode)
    (hU : RedQueriesIn (I := reSampI J f) (fun g => U g = true) R) :
    compileRedB B w E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) R rc =
      compileRedB B w E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) R rc := by
  dsimp only [compileRedB, compilePhase]
  rw [(compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.init hU.init).2,
    (compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.handle hU.handle).2,
    (compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.finish hU.finish).2]

/-! ## §2. `coinSmallTag` across coin lift and `unqueryPtEqC` -/

private theorem queriesIn_all_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all_local hU c, queriesIn_all_local hU k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_all_local hU b

private theorem queriesIn_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_local c _ h.1, queriesIn_dropSamplePtC_local k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_local b _ h

/-- Transfer `RedOps sessSmallHmacOpB R` to `RedQueriesIn coinSmallTag` on `liftSessCoinBaseRed`. -/
theorem liftSessCoinBaseRed_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessSmallHmacOpB o = true) R) :
    RedQueriesIn (fun g => coinSmallTag g = true)
      (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) := by
  have hQU : ∀ o, sessSmallHmacOpB (K := K) (decT := decT) o = true →
      ∀ (ho : (sessTblC ℓ Pt C K Dh encPt encT decT lam o).isSome = true),
      coinSmallTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Sum.inl ⟨o, ho⟩) = true := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) hQ _ <;> first | rfl | (cases o <;> exact hQ)
  have hlift := fun {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ t) (hc : CompOps (fun o => sessSmallHmacOpB o = true) c) =>
    queriesIn_liftC (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
      (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
      (U := fun g => coinSmallTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g = true)
      (fun _ _ => rfl) c (CompOps.mono hQU c hc) (queriesIn_all_local (fun _ => rfl) c)
  exact ⟨queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.init h.1),
    queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.handle h.2.1),
    queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.finish h.2.2)⟩

private theorem queriesIn_mkPtEqRet_any {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)} (hp : PtEqTagWit td tc)
    (e : ReductionDsl.Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    QueriesIn U (mkPtEqRet (J := J) hp e) := by
  rcases hp with ⟨rfl, rfl⟩; trivial

/-- `unqueryPtEqC` only removes queries, so it preserves every `QueriesIn U`. -/
theorem queriesIn_unqueryPtEqC_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn U cm → QueriesIn U (unqueryPtEqC ptEqTag? cm)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, h => by
      dsimp only [unqueryPtEqC]
      split
      · exact queriesIn_mkPtEqRet_any _ e
      · exact h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h =>
      ⟨queriesIn_unqueryPtEqC_of ptEqTag? c h.1, queriesIn_unqueryPtEqC_of ptEqTag? k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_unqueryPtEqC_of ptEqTag? b h

/-- `RedOps spkCapOpB R` gives `RedQueriesIn coinSmallTag` on the Hop-2 coin chain. -/
theorem hop2Coin_redQueriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    (ptEqTag? : (g : (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).Tag) →
      Option (PtEqTagWit ((reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).dom g)
        ((reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).cod g)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedQueriesIn (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      (fun g => coinSmallTag g = true)
      (unqueryPtEqR ptEqTag? (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))) := by
  have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB h)
  exact ⟨queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.init),
    queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.handle),
    queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.finish)⟩

end Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
