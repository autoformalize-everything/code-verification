/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# Handle-Phase State & Response Invariant Preservation (`ActiveHandleInv`)

Untrusted, proof-side only (`std3` axioms only). Proves that ALL 14 arms of `hndlKemCcaHandleC`
and `hndlHkdfPrfHandleC` preserve `HndlStateInv S b maxChal B` (and `HndlStateHonest S useChal`)
and produce `HndlRespInv S b B` (and `HndlRespHonest S b`) along `gsupp` under both worst-case
`hndl*NativeAns keyIndAnsCap` (`B = 14563`, `isHon = false`) and honest `hndl*HonestAns`
(`B = 3168`, `isHon = true`), plus self-contained `reSampC (pqBaseSampFn w hw0)` transfer for
`gsupp` and `compFitsW`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr FinT Iface Ops PB PTag PU32 Sig Ty Var anyML
  bundleT bundleV consumeFirstML drKeyT findML foldML hdrT hdrV iterM keyIndCodec keyIndQenc
  keyIndQT keyIndRT mapML pqAtomicOps pqAtomicSig pqKeyIndCodec sidT sidV)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup kyberCtLen kyberPkLen)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireCoins
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  wkRen1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (KemCcaInHonest pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns
  hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMDh activeMId
  activeMOn activeMOpk activeMRecv activeMSend activeMSpk bindV buPqspkB caseOptV corruptIKArm
  deriveRealHkdfC eEmptyPb eFinVal eFindHonestPrin eFindPrfCache eFirstSlot eNat3Eq ePartnerKeysEq
  ePbEq ePbLen eU32Eq eU32OfNat eZero32 evalSlotKdfPrfC genNormalSlotsC genOPKArm genSpkArm
  guardOnline hdEkAPk hdIkAPk hdKemCt hdPqspkId hdSpkId hkdfPrfDecPlug hkdfPrfInitPlug
  hndlHkdfPrfHandleC hndlKemCcaHandleC hndlStateT incOnCtrl incOnState initPrinArm initSessT
  initiateCoreC isDkRand isDkReal isPKeys kemCcaDecPlug kemCcaInitPlug kemSlotT ksCt letV mkState
  oeOpkPk oeOpkPkP8 oeOpkSk opkEntryT partnerKeysT peIk peIkP8 peSec pqOp prfCacheEntryT prinEntryT
  qPrim rAcceptFresh rBundle rCorr rDrKey rHdr rInitPrin rInitUnfresh rNone rPk rSpkSk
  registerKeyArm respSessT revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm
  rsDkRand rsDkReal sampDRKey96 sampRandom64 sePqPk sePqSk seSpkPkP8 seSpkSk seenTripleT spkEntryT
  stAdv stBStar stChalIn stCtrl stCtrs stInitSess stKeys stOnCnt stOpks stPrfCache stPrins
  stRecvCnt stRemChal stReplay stRespSess stSStar stSecb stSeenTriples stSendCnt stSess stSpkCnt
  stSpks stUsedNoOpk stUsedOpk testSessionArm wkE wkV)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespHonest
  HndlRespInv HndlRespTagMatchesQuery HndlRespTagOK HndlStateHonest HndlStateInv PartnerKeysLenLe
  hkdfPrfAnsByteBound_of_native hndlHkdfPrfHonestAns hndlKemCcaHonestAns
  kemCcaAnsByteBound_of_native mem_gsupp_genChalSlotsC mem_gsupp_genChalSlotsC_honest
  mem_gsupp_genNormalSlotsC mem_gsupp_genNormalSlotsC_honest mem_gsupp_query mem_gsupp_sampBytes32
  mem_gsupp_sampDRKey96 vAdv vBStar vChalIn vInitSess vOnCnt vOpks vPrfCache vPrins vRecvCnt
  vRemChal vRespSess vSStar vSecb vSeenTriples vSendCnt vSpkCnt vSpks vUsedNoOpk vUsedOpk)

/-! ## §1. Unified Primitive-Oracle Answer Bounds & State/Response Bundles -/

/-- Parameterized primitive-oracle byte-length bounds shared across all 4 `(KemCca/HkdfPrf) ×
(native/honest)` instantiations. -/
structure PrimAnsBounds {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C))
    (B : ℕ) (isHon : Bool) : Prop where
  b3168 : 3168 ≤ B
  x25519 : ∀ x y, A (.inl (.inl .x25519)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  x25519Base : ∀ x y, A (.inl (.inl .x25519Base)) x y →
    y.length ≤ B ∧ (isHon = true → y.length = 32)
  pow8 : ∀ x y, A (.inl (.inl .pow8)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  sigPkGen : ∀ x y, A (.inl (.inl .sigPkGen)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  sigSign : ∀ m x y, A (.inl (.inl (.sigSign m))) x y →
    y.length ≤ B ∧ (isHon = true → y.length = 64)
  kemKeyGen : ∀ x y, A (.inl (.inl .kemKeyGen)) x y →
    y.1.length ≤ B ∧ y.2.length ≤ B ∧
    (isHon = true → y.1.length = kyberPkLen ∧ y.2.length = 3168)
  kemEncaps : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
    | none => True
    | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B ∧
        (isHon = true → ss.length = 32 ∧ ct.length = kyberCtLen)
  kemDecaps : ∀ x y, A (.inl (.inl .kemDecaps)) x y → match y with
    | none => True
    | some ss => ss.length ≤ B ∧ (isHon = true → ss.length = 32)
  hkdfDerive96 : ∀ m x y, A (.inl (.inl (.hkdfDerive96 m))) x y →
    DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y)

/-- Combined state invariant (`HndlStateInv` + conditional `HndlStateHonest`). -/
@[expose] def StateOK (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (useChal isHon : Bool)
    (st : (hndlStateT S).denote) : Prop :=
  HndlStateInv S b maxChal B st ∧ (isHon = true → HndlStateHonest S useChal st)

/-- Combined response invariant (`HndlRespInv` + conditional `HndlRespHonest`). -/
@[expose] def RespOK (S : Setup) (b : QueryBudget) (B : ℕ) (isHon : Bool)
    (r : (keyIndRT : Ty pqAtomicSig).denote) : Prop :=
  HndlRespInv S b B r ∧ (isHon = true → HndlRespHonest S b r)

private abbrev PTy := Ty pqAtomicSig
private abbrev PCtx := List PTy
private abbrev HExpr := Expr pqAtomicOps
private abbrev HComp (C : ChallengerOracle) := Comp pqAtomicOps (pqAuthChalIface C)
private abbrev St (S : Setup) := (hndlStateT S).denote
private abbrev CResp (S : Setup) := (keyIndRT : PTy).denote × St S
private abbrev DkOk (B : ℕ) (isHon : Bool) (dk : (drKeyT : PTy).denote) : Prop :=
  DrKeyLenLe B dk ∧ (isHon = true → DrKeyLenLe 32 dk)
private abbrev InvOK (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (useChal isHon : Bool)
    (v : CResp S) : Prop :=
  RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2
private abbrev WG {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C)) {Γ : PCtx} {t : PTy}
    (c : HComp C Γ t) (ρ : Env Γ) := gsupp (pqAuthChalIface C) A (wireEval c ρ)
private abbrev vE {Γ Δ : PCtx} [HExt Γ Δ] {τ : PTy} (v : Var Γ τ) : HExpr Δ τ := ActiveProgs.hv v

private theorem primAnsBounds_of_native {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (h : ∀ (t : PTag) x y, A (.inl (.inl t)) x y → match t, y with
      | .x25519, bs | .x25519Base, bs | .pow8, bs | .sigPkGen, bs | .sigSign _, bs => bs.length ≤ 14563
      | .kemKeyGen, (pk, sk) => pk.length ≤ 14563 ∧ sk.length ≤ 14563
      | .kemEncaps, some (ss, ct) => ss.length ≤ 14563 ∧ ct.length ≤ 14563
      | .kemDecaps, some ss => ss.length ≤ 14563
      | .hkdfDerive96 _, (r, c, p) => r.length ≤ 14563 ∧ c.length ≤ 14563 ∧ p.length ≤ 14563
      | _, _ => True) : PrimAnsBounds A 14563 false where
  b3168 := by decide
  x25519 x y ha := ⟨h .x25519 x y ha, fun hf => nomatch hf⟩
  x25519Base x y ha := ⟨h .x25519Base x y ha, fun hf => nomatch hf⟩
  pow8 x y ha := ⟨h .pow8 x y ha, fun hf => nomatch hf⟩
  sigPkGen x y ha := ⟨h .sigPkGen x y ha, fun hf => nomatch hf⟩
  sigSign m x y ha := ⟨h (.sigSign m) x y ha, fun hf => nomatch hf⟩
  kemKeyGen x y ha := let hb := h .kemKeyGen x y ha; ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemEncaps x y ha := by
    have hb := h .kemEncaps x y ha; cases y with | none => trivial | some _ => exact ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemDecaps x y ha := by
    have hb := h .kemDecaps x y ha; cases y with | none => trivial | some _ => exact ⟨hb, fun hf => nomatch hf⟩
  hkdfDerive96 m x y ha := ⟨h (.hkdfDerive96 m) x y ha, fun hf => nomatch hf⟩

private theorem primAnsBounds_of_honest {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (h : ∀ (t : PTag) x y, A (.inl (.inl t)) x y → match t, y with
      | .x25519, bs | .x25519Base, bs | .pow8, bs | .sigPkGen, bs => bs.length = 32
      | .sigSign _, bs => bs.length = 64
      | .kemKeyGen, (pk, sk) => pk.length = kyberPkLen ∧ sk.length = 3168
      | .kemEncaps, some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen
      | .kemDecaps, some ss => ss.length = 32
      | .hkdfDerive96 _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
      | _, _ => True) : PrimAnsBounds A 3168 true where
  b3168 := le_rfl
  x25519 x y ha := let hb : y.length = 32 := h .x25519 x y ha; ⟨by omega, fun _ => hb⟩
  x25519Base x y ha := let hb : y.length = 32 := h .x25519Base x y ha; ⟨by omega, fun _ => hb⟩
  pow8 x y ha := let hb : y.length = 32 := h .pow8 x y ha; ⟨by omega, fun _ => hb⟩
  sigPkGen x y ha := let hb : y.length = 32 := h .sigPkGen x y ha; ⟨by omega, fun _ => hb⟩
  sigSign m x y ha := let hb : y.length = 64 := h (.sigSign m) x y ha; ⟨by omega, fun _ => hb⟩
  kemKeyGen x y ha :=
    let hb : y.1.length = kyberPkLen ∧ y.2.length = 3168 := h .kemKeyGen x y ha
    ⟨by unfold kyberPkLen at hb; omega, by omega, fun _ => hb⟩
  kemEncaps x y ha := by
    have hb := h .kemEncaps x y ha
    cases y with | none => trivial | some p => exact ⟨by omega, by unfold kyberCtLen at hb; omega, fun _ => hb⟩
  kemDecaps x y ha := by
    have hb := h .kemDecaps x y ha; cases y with | none => trivial | some p => exact ⟨by omega, fun _ => hb⟩
  hkdfDerive96 m x y ha :=
    let hb : y.1.length = 32 ∧ y.2.1.length = 32 ∧ y.2.2.length = 32 := h (.hkdfDerive96 m) x y ha
    ⟨⟨by omega, by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩

theorem kemCcaNative_primAnsBounds :
    PrimAnsBounds (hndlKemCcaNativeAns keyIndAnsCap) 14563 false :=
  primAnsBounds_of_native fun t _ y h => by
    have hb := kemCcaAnsByteBound_of_native h
    cases t with | kemEncaps | kemDecaps => cases y <;> exact hb | _ => exact hb

theorem kemCcaHonest_primAnsBounds :
    PrimAnsBounds hndlKemCcaHonestAns 3168 true :=
  primAnsBounds_of_honest fun t _ y h => by
    cases t with | kemEncaps | kemDecaps => cases y <;> exact h | _ => exact h

theorem hkdfPrfNative_primAnsBounds :
    PrimAnsBounds (hndlHkdfPrfNativeAns keyIndAnsCap) 14563 false :=
  primAnsBounds_of_native fun t _ y h => by
    have hb := hkdfPrfAnsByteBound_of_native h
    cases t with | kemEncaps | kemDecaps => cases y <;> exact hb | _ => exact hb

theorem hkdfPrfHonest_primAnsBounds :
    PrimAnsBounds hndlHkdfPrfHonestAns 3168 true :=
  primAnsBounds_of_honest fun t _ y h => by
    cases t with | kemEncaps | kemDecaps => cases y <;> exact h | _ => exact h

/-! ## §2. Pure Expression, `stateOK_mk`, & Head-Only `gsupp` Helpers -/

private theorem envGet_zero {a : PTy} {Γ : PCtx} (x : a.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem envGet_succ {a b : PTy} {Γ : PCtx} (x : a.denote) (ρ : Env Γ) (v : Var Γ b) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

local macro "hv_dsimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [Expr.eval, vE, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ] $(loc)?)

local macro "st_dsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp only [Expr.eval, mkState, stKeys, stSess, stReplay, stCtrl, stCtrs, stPrins,
    stSpks, stOpks, stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples,
    stSecb, stBStar, stSStar, stChalIn, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
    stPrfCache, vE, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ, $ts,*])

section Helpers

private abbrev PrinWf (S : Setup) (B : ℕ) (e : ℕ × prinEntryT.denote) : Prop :=
  e.1 ≤ S.N_id ∧ e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B

private abbrev SpkWf (S : Setup) (b : QueryBudget) (B : ℕ)
    (e : (ℕ × ℕ) × spkEntryT.denote) : Prop :=
  e.1.1 ≤ S.N_id ∧ e.1.2 ≤ S.N_recv ∧ e.2.1.1 ≤ activeMSpk S b ∧
  e.2.1.2.1.length = 32 ∧ e.2.1.2.2.1.length ≤ B ∧ e.2.1.2.2.2.length ≤ B ∧
  e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B ∧ e.2.2.2.2.2.length ≤ activeMSend S b ∧
  (∀ sl ∈ e.2.2.2.2.2,
    sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)

private abbrev OpkWf (S : Setup) (B : ℕ) (e : (ℕ × ℕ × ℕ) × opkEntryT.denote) : Prop :=
  e.1.1 ≤ S.N_id ∧ e.1.2.1 ≤ S.N_recv ∧ e.1.2.2 ≤ S.N_opk ∧
  e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B

private abbrev PrfWf (S : Setup) (b : QueryBudget) (B : ℕ) (e : prfCacheEntryT.denote) : Prop :=
  e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
  e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
  (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2

private theorem expr_eval_and {Γ : PCtx} (a b : HExpr Γ .bool) (ρ : Env Γ) :
    (Expr.and a b).eval ρ = (a.eval ρ && b.eval ρ) := rfl

private theorem mem_gsupp_ite {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type} {c : Bool} {t e : OracleComp (unifSpec + wireSpec I) α} {v : α}
    (h : v ∈ gsupp I A (if c = true then t else e)) :
    (c = true ∧ v ∈ gsupp I A t) ∨ (c = false ∧ v ∈ gsupp I A e) := by
  cases c with
  | false => exact Or.inr ⟨rfl, by simpa using h⟩
  | true => exact Or.inl ⟨rfl, by simpa using h⟩

private theorem mem_gsupp_ret {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {t : PTy} {e : HExpr Γ t} {ρ : Env Γ} {v : t.denote}
    (h : v ∈ WG A (.ret e) ρ) : v = e.eval ρ := mem_gsupp_pure h

private theorem mem_gsupp_letV_ex {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {t₁ t₂ : PTy} {e : HExpr Γ t₁} {k : HComp C (t₁ :: Γ) t₂} {ρ : Env Γ} {v : t₂.denote}
    (h : v ∈ WG A (.bind (.ret e) k) ρ) : ∃ x, x = e.eval ρ ∧ v ∈ WG A k (.cons x ρ) := by
  obtain ⟨x, hx, hv⟩ := mem_gsupp_bind h; exact ⟨x, mem_gsupp_pure hx, hv⟩

private theorem mem_gsupp_bindV {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {t₁ t₂ : PTy} {c : HComp C Γ t₁} {k : HComp C (t₁ :: Γ) t₂} {ρ : Env Γ} {v : t₂.denote}
    (h : v ∈ WG A (.bind c k) ρ) : ∃ x ∈ WG A c ρ, v ∈ WG A k (.cons x ρ) := mem_gsupp_bind h

private theorem mem_gsupp_ite_c {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {t : PTy} {b : HExpr Γ .bool} {c d : HComp C Γ t} {ρ : Env Γ} {v : t.denote}
    (h : v ∈ WG A (.ite b c d) ρ) :
    (b.eval ρ = true ∧ v ∈ WG A c ρ) ∨ (b.eval ρ = false ∧ v ∈ WG A d ρ) := mem_gsupp_ite h

private theorem mem_gsupp_caseOptV {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {t₁ t₂ : PTy} {o : HExpr Γ (.opt t₁)} {kn : HComp C Γ t₂} {ks : HComp C (t₁ :: Γ) t₂}
    {ρ : Env Γ} {v : t₂.denote} (h : v ∈ WG A (.caseOpt o kn ks) ρ) :
    (o.eval ρ = none ∧ v ∈ WG A kn ρ) ∨ ∃ x, o.eval ρ = some x ∧ v ∈ WG A ks (.cons x ρ) := by
  dsimp only [WG, wireEval] at h; cases ho : o.eval ρ <;> rw [ho] at h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨_, rfl, h⟩

private theorem of_ite_eq {α : Type} {c : Bool} {a b x : α}
    (h : (if c = true then a else b) = x) : a = x ∨ b = x := by
  cases c with
  | false => exact Or.inr (by simpa using h)
  | true => exact Or.inl (by simpa using h)

private theorem ite_bool_intro {α : Type} {P : α → Prop} {c : Bool} {a b : α}
    (ha : P a) (hb : P b) : P (if c = true then a else b) := by
  cases c with | false => exact hb | true => exact ha

private theorem mem_gsupp_query_val {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {g : I.Tag} {x : (I.dom g).denote} {y : (I.cod g).denote}
    (h : y ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))) :
    A g x y :=
  Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A g x h

private theorem respOK_none {S : Setup} {b : QueryBudget} {B : ℕ} {isHon : Bool} :
    RespOK S b B isHon (.inl ()) :=
  ⟨trivial, fun _ => trivial⟩

private theorem length_take_le_self {α : Type} (n : ℕ) (l : List α) :
    (l.take n).length ≤ l.length := by
  rw [List.length_take]; exact Nat.min_le_right _ _

private theorem length_map_take_le {α β : Type} (n : ℕ) (l : List α) (f : α → β) :
    ((l.take n).map f).length ≤ l.length := by
  rw [List.length_map]; exact length_take_le_self n l

private theorem cons_wf {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl x)

private theorem map_take_ite_wf {α : Type} {P : α → Prop} {K : ℕ} {l : List α}
    {p : α → Bool} {f : α → α} (hl : ∀ x ∈ l, P x) (hf : ∀ x ∈ l, P (f x)) :
    ∀ x ∈ (l.take K).map fun e => if p e = true then f e else e, P x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨e0, he0, hEq⟩
  have hMem := List.mem_of_mem_take he0
  rcases of_ite_eq hEq with rfl | rfl
  · exact hf e0 hMem
  · exact hl e0 hMem

private theorem not_eOr_not_lt {a : Bool} {m k : ℕ}
    (h : (if a = true then true else !decide (m < k)) = false) : m < k := by
  cases a with | true => simp at h | false => simpa using h

private theorem dhSum_add1 {a b c d m : ℕ} (h : a + b + c + d ≤ m) :
    (a + 1) + b + c + d ≤ m + 1 ∧ a + (b + 1) + c + d ≤ m + 1 ∧
    a + b + (c + 1) + d ≤ m + 1 ∧ a + b + c + (d + 1) ≤ m + 1 := by omega

private theorem drKeyLenLe_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {dk : (drKeyT : Ty pqAtomicSig).denote}
    (hdk : DrKeyLenLe B₁ dk) : DrKeyLenLe B₂ dk :=
  ⟨le_trans hdk.1 h, le_trans hdk.2.1 h, le_trans hdk.2.2 h⟩

/-- Master `StateOK` constructor for online step updates: preserves all unchanged fields via
autoparams so every arm only supplies proofs for the fields it mutates. -/
private theorem stateOK_mk {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hOn : vOnCnt st < activeMOn S b)
    {prins : List (ℕ × prinEntryT.denote)} {spks : List ((ℕ × ℕ) × spkEntryT.denote)}
    {opks : List ((ℕ × ℕ × ℕ) × opkEntryT.denote)} {adv : List Bytes}
    {initSess : List (initSessT S).denote} {respSess : List (respSessT S).denote}
    {uOpk uNoOpk : List (ℕ × ℕ × ℕ)} {seen : List seenTripleT.denote}
    {spkCnt sendCnt recvCnt remChal : ℕ} {prfCache : List prfCacheEntryT.denote}
    (hSpk : spkCnt ≤ activeMSpk S b := by exact hSt.1.spkLe)
    (hSend : sendCnt ≤ activeMSend S b := by exact hSt.1.sendLe)
    (hRecv : recvCnt ≤ activeMRecv S b := by exact hSt.1.recvLe)
    (hRem : remChal ≤ maxChal := by exact hSt.1.remLe)
    (hPrinsLen : prins.length ≤ activeMId S b := by exact hSt.1.prinsLen)
    (hSpksLen : spks.length ≤ spkCnt := by exact hSt.1.spksLen)
    (hOpksLen : opks.length ≤ activeMOpk S b := by exact hSt.1.opksLen)
    (hAdvLen : adv.length ≤ vOnCnt st + 1 := by exact le_trans hSt.1.advLen (Nat.le_succ _))
    (hInitLen : initSess.length ≤ sendCnt := by exact hSt.1.initLen)
    (hRespLen : respSess.length ≤ recvCnt := by exact hSt.1.respLen)
    (hUOpkLen : uOpk.length ≤ recvCnt := by exact hSt.1.uOpkLen)
    (hUNoOpkLen : uNoOpk.length ≤ recvCnt := by exact hSt.1.uNoOpkLen)
    (hSeenLen : seen.length ≤ recvCnt := by exact hSt.1.seenLen)
    (hPrfLen : prfCache.length ≤ sendCnt + recvCnt := by exact hSt.1.prfLen)
    (hDhSum : prins.length + spks.length + opks.length + initSess.length ≤ vOnCnt st + 1 := by
      exact le_trans hSt.1.dhSum (Nat.le_succ _))
    (hSessSum : sendCnt + recvCnt ≤ vOnCnt st + 1 := by exact le_trans hSt.1.sessSum (Nat.le_succ _))
    (hPrinsWf : ∀ e ∈ prins, PrinWf S B e := by exact hSt.1.prinsWf)
    (hSpksWf : ∀ e ∈ spks, SpkWf S b B e := by exact hSt.1.spksWf)
    (hOpksWf : ∀ e ∈ opks, OpkWf S B e := by exact hSt.1.opksWf)
    (hAdvWf : ∀ p ∈ adv, p.length ≤ B := by exact hSt.1.advWf)
    (hInitWf : ∀ s ∈ initSess,
      PartnerKeysLenLe B s.2.1 ∧ s.2.2.1.length = 32 ∧
      DrKeyLenLe B s.2.2.2.1 ∧ DrKeyLenLe B s.2.2.2.2 := by exact hSt.1.initWf)
    (hRespWf : ∀ r ∈ respSess,
      PartnerKeysLenLe B r.2.1 ∧ DrKeyLenLe B r.2.2.1 ∧ DrKeyLenLe B r.2.2.2 := by exact hSt.1.respWf)
    (hUOpkWf : ∀ k ∈ uOpk, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_opk := by exact hSt.1.uOpkWf)
    (hUNoOpkWf : ∀ k ∈ uNoOpk, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_no_opk := by
      exact hSt.1.uNoOpkWf)
    (hSeenWf : ∀ t ∈ seen, t.1 ≤ S.N_id ∧ t.2.2.2.length ≤ 32 := by exact hSt.1.seenWf)
    (hPrfWf : ∀ e ∈ prfCache, PrfWf S b B e := by exact hSt.1.prfWf)
    (hPrinsIk : isHon = true → ∀ e ∈ prins, e.2.2.1.length = 32 := by exact fun hh => (hSt.2 hh).prinsIk32)
    (hSpksCt : isHon = true → ∀ e ∈ spks, ∀ sl ∈ e.2.2.2.2.2, sl.2.1.length = kyberCtLen := by
      exact fun hh => (hSt.2 hh).spksCt)
    (hInitDk : isHon = true → ∀ s ∈ initSess, DrKeyLenLe 32 s.2.2.2.1 ∧ DrKeyLenLe 32 s.2.2.2.2 := by
      exact fun hh => (hSt.2 hh).initDk32)
    (hRespDk : isHon = true → ∀ r ∈ respSess, DrKeyLenLe 32 r.2.2.1 ∧ DrKeyLenLe 32 r.2.2.2 := by
      exact fun hh => (hSt.2 hh).respDk32)
    (hPrfDk : isHon = true → ∀ e ∈ prfCache, DrKeyLenLe 32 e.2.2 := by exact fun hh => (hSt.2 hh).prfDk32) :
    StateOK S b maxChal B useChal isHon
      (((prins, spks, opks, adv), (initSess, respSess)),
       ((uOpk, uNoOpk, seen),
        (vSecb st, vBStar st, vSStar st, vChalIn st,
         (vOnCnt st + 1, spkCnt, sendCnt, recvCnt, remChal), prfCache))) :=
  ⟨{ onLe := Nat.succ_le_of_lt hOn, spkLe := hSpk, sendLe := hSend, recvLe := hRecv,
     remLe := hRem, bStarLe := hSt.1.bStarLe, sStarLe := hSt.1.sStarLe,
     prinsLen := hPrinsLen, spksLen := hSpksLen, opksLen := hOpksLen, advLen := hAdvLen,
     initLen := hInitLen, respLen := hRespLen, uOpkLen := hUOpkLen, uNoOpkLen := hUNoOpkLen,
     seenLen := hSeenLen, prfLen := hPrfLen, dhSum := hDhSum, sessSum := hSessSum,
     chalLen := hSt.1.chalLen, prinsWf := hPrinsWf, spksWf := hSpksWf, opksWf := hOpksWf,
     advWf := hAdvWf, initWf := hInitWf, respWf := hRespWf, uOpkWf := hUOpkWf,
     uNoOpkWf := hUNoOpkWf, seenWf := hSeenWf, prfWf := hPrfWf },
   fun hh =>
     { chalCt := (hSt.2 hh).chalCt, prinsIk32 := hPrinsIk hh, spksCt := hSpksCt hh,
       initDk32 := hInitDk hh, respDk32 := hRespDk hh, prfDk32 := hPrfDk hh }⟩

private theorem stateOK_incOn {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {Γ : PCtx} {e : HExpr Γ (hndlStateT S)} {ρ : Env Γ}
    (hSt : StateOK S b maxChal B useChal isHon (e.eval ρ))
    (hLt : vOnCnt (e.eval ρ) < activeMOn S b) :
    StateOK S b maxChal B useChal isHon ((incOnState e).eval ρ) := by
  have hInc : (incOnState e).eval ρ =
      ((e.eval ρ).1, ((e.eval ρ).2.1,
        ((e.eval ρ).2.2.1, ((e.eval ρ).2.2.2.1, ((e.eval ρ).2.2.2.2.1, ((e.eval ρ).2.2.2.2.2.1,
          ((((e.eval ρ).2.2.2.2.2.2.1.1 + 1, (e.eval ρ).2.2.2.2.2.2.1.2),
            (e.eval ρ).2.2.2.2.2.2.2)))))))) := by
    dsimp only [incOnState, incOnCtrl, stReplay, stCtrl, Expr.eval, envGet_zero, envGet_succ]
  rw [hInc]; exact stateOK_mk hSt hLt

private theorem ret_none_inv {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}
    {Γ : PCtx} {stv : Var Γ (hndlStateT S)} {ρ : Env Γ} {st : St S} {v : CResp S}
    (hv : v ∈ WG A (.ret (.pair rNone (incOnState (vE stv)))) ρ)
    (hSt : StateOK S b maxChal B useChal isHon st) (hOn : vOnCnt st < activeMOn S b)
    (hEq : ρ.get stv = st := by rfl) : InvOK S b maxChal B useChal isHon v := by
  have hRet := mem_gsupp_ret hv; subst hRet
  refine ⟨respOK_none, stateOK_incOn ?_ ?_⟩
  · simpa [Expr.eval, vE, ActiveProgs.hv, HExt.wk, hEq] using hSt
  · simpa [Expr.eval, vE, ActiveProgs.hv, HExt.wk, hEq] using hOn

private theorem mem_of_findB_some {Γ : PCtx} {a : PTy} {K : ℕ}
    {l : HExpr Γ (.list a)} {p : HExpr (a :: Γ) .bool} {ρ : Env Γ} {x : a.denote}
    (h : (Expr.findB K l p).eval ρ = some x) : x ∈ l.eval ρ :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some h)

private theorem mem_of_foldr_first {α : Type} {f : α → Option α → Option α}
    (hf : ∀ a acc, f a acc = some a ∨ f a acc = acc) :
    ∀ (l : List α) (y : α), l.foldr f none = some y → y ∈ l
  | [], _, h => nomatch h
  | a :: t, y, h => by
      dsimp only [List.foldr] at h
      rcases hf a (t.foldr f none) with hEq | hEq
      · rw [hEq] at h; injection h with h'; exact h' ▸ List.mem_cons_self
      · rw [hEq] at h; exact List.mem_cons_of_mem _ (mem_of_foldr_first hf t y h)

private theorem mem_of_eFirstSlot_some {Γ : PCtx} {M_send : ℕ}
    {revSlots : HExpr Γ (.list kemSlotT)} {ct : HExpr Γ (PB 1568)} {ρ : Env Γ} {sl : kemSlotT.denote}
    (h : (eFirstSlot M_send revSlots ct).eval ρ = some sl) : sl ∈ revSlots.eval ρ := by
  unfold eFirstSlot at h; dsimp only [Expr.eval] at h
  exact List.mem_of_mem_take (mem_of_foldr_first (fun _ acc => by
    cases acc <;> (try split_ifs) <;> simp) _ _ h)

private theorem mem_of_eFindPrfCache_some {Γ : PCtx} {M_sess : ℕ}
    {cache : HExpr Γ (.list prfCacheEntryT)} {bIdx sIdx : HExpr Γ .nat}
    {dh1 dh2 dh3 : HExpr Γ (PB 32)} {dh4? : HExpr Γ (.opt (PB 32))} {ρ : Env Γ}
    {dk : (drKeyT : PTy).denote}
    (h : (eFindPrfCache M_sess cache bIdx sIdx dh1 dh2 dh3 dh4?).eval ρ = some dk) :
    ∃ e ∈ cache.eval ρ, e.2.2 = dk := by
  unfold eFindPrfCache at h; dsimp only [Expr.eval] at h
  cases hF : ((cache.eval ρ).take M_sess).find? _ with
  | none => rw [hF] at h; cases h
  | some e =>
      rw [hF] at h; injection h with hEq
      exact ⟨e, List.mem_of_mem_take (List.mem_of_find?_eq_some hF), hEq⟩

private theorem guardOnline_inv {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool} {qT : PTy}
    {body : Var [qT, hndlStateT S, keyIndQT S] qT → Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
      HComp C [qT, hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S))}
    {qv : qT.denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hBody : vOnCnt st < activeMOn S b →
      ∀ v ∈ WG A (body .zero (.succ .zero)) (.cons qv (.cons st (.cons qRaw .nil))),
        InvOK S b maxChal B useChal isHon v)
    {v : CResp S} (hv : v ∈ WG A (guardOnline S b body) (.cons qv (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  unfold guardOnline at hv
  rcases mem_gsupp_ite_c hv with ⟨hlt, hv⟩ | ⟨_, hv⟩
  · exact hBody (of_decide_eq_true hlt) v hv
  · have hEq := mem_gsupp_ret hv; subst hEq; exact ⟨respOK_none, hSt⟩

private theorem mem_gsupp_deriveRealHkdfC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {isHon : Bool} (hA : PrimAnsBounds A B isHon) {Γ₀ Γ : PCtx} [HExt Γ₀ Γ]
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) (ρ : Env Γ)
    {dk : (drKeyT : PTy).denote} (h : dk ∈ WG A (deriveRealHkdfC (C := C) dh1 dh2 dh3 ss dh4?) ρ) :
    DkOk B isHon dk := by
  dsimp only [deriveRealHkdfC] at h
  rcases mem_gsupp_caseOptV h with ⟨_, hN⟩ | ⟨_, _, hS⟩
  · exact hA.hkdfDerive96 192 _ dk (mem_gsupp_query hN)
  · exact hA.hkdfDerive96 192 _ dk (mem_gsupp_query hS)

private theorem prod_pair_eval {Γ : PCtx} {a b : PTy} (e1 : HExpr Γ a) (e2 : HExpr Γ b) (ρ : Env Γ)
    {P : a.denote → Prop} {Q : b.denote → Prop} (h1 : P (e1.eval ρ)) (h2 : Q (e2.eval ρ)) :
    P ((Expr.pair e1 e2).eval ρ).1 ∧ Q ((Expr.pair e1 e2).eval ρ).2 := ⟨h1, h2⟩

private theorem mem_gsupp_ite_opt_bind {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {Γ : PCtx} {flag : Bool} {c : HComp C Γ (PB 32)} {ρ : Env Γ} {res? : Option Bytes}
    (hc : ∀ y ∈ WG A c ρ, y.length ≤ B)
    (h : res? ∈ WG A (if flag = true then bindV c fun y => .ret (.some (vE y)) else .ret .none) ρ) :
    ∀ x, res? = some x → x.length ≤ B := by
  cases flag with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have he := mem_gsupp_ret h; subst he; intro _ hm; cases hm
  | true =>
      simp only [↓reduceIte] at h; obtain ⟨y, hy, hret⟩ := mem_gsupp_bindV h
      have he : res? = some y := mem_gsupp_ret hret; subst he; intro x hx; cases hx; exact hc y hy

private theorem mem_gsupp_opt_bind {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {Γ : PCtx} {t : PTy} {o : HExpr Γ (.opt t)} {c : Var (t :: Γ) t → HComp C (t :: Γ) (PB 32)}
    {ρ : Env Γ} {res? : Option Bytes} (hc : ∀ a, ∀ y ∈ WG A (c .zero) (.cons a ρ), y.length ≤ B)
    (h : res? ∈ WG A (caseOptV o (.ret .none) fun a => bindV (c a) fun y => .ret (.some (vE y))) ρ) :
    ∀ x, res? = some x → x.length ≤ B := by
  rcases mem_gsupp_caseOptV h with ⟨_, hN⟩ | ⟨a, _, hS⟩
  · have he := mem_gsupp_ret hN; subst he; intro _ hm; cases hm
  · obtain ⟨y, hy, hret⟩ := mem_gsupp_bindV hS
    have he := mem_gsupp_ret hret; subst he
    intro x hx; injection hx with hx'; subst hx'; exact hc a y hy

private theorem mem_gsupp_dkRand_find {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {isHon : Bool} (hB32 : 32 ≤ B) {Γ : PCtx} {a : PTy} {K : ℕ}
    {l : HExpr Γ (.list a)} {p : HExpr (a :: Γ) .bool} {proj : Var (a :: Γ) a → HExpr (a :: Γ) drKeyT}
    {ρ : Env Γ} {dk : (drKeyT : PTy).denote}
    (hElem : ∀ x ∈ l.eval ρ, DkOk B isHon ((proj .zero).eval (.cons x ρ)))
    (h : dk ∈ WG A (caseOptV (.findB K l p) sampDRKey96 fun hit => .ret (proj hit)) ρ) :
    DkOk B isHon dk := by
  rcases mem_gsupp_caseOptV h with ⟨_, hN⟩ | ⟨x, hx, hS⟩
  · have h32 := mem_gsupp_sampDRKey96 hN; exact ⟨drKeyLenLe_mono hB32 h32, fun _ => h32⟩
  · have hEq := mem_gsupp_ret hS; subst hEq; exact hElem x (mem_of_findB_some hx)

private theorem stateOK_mapInit {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {st : St S} (hSt : StateOK S b maxChal B useChal isHon st)
    (hOn : vOnCnt st < activeMOn S b) (p : (initSessT S).denote → Bool)
    (f : (initSessT S).denote → (initSessT S).denote) (hf : ∀ s, (f s).2 = s.2) :
    StateOK S b maxChal B useChal isHon
      (((vPrins st, vSpks st, vOpks st, vAdv st),
        (((vInitSess st).take (activeMSend S b)).map (fun s => if p s = true then f s else s), vRespSess st)),
       ((vUsedOpk st, vUsedNoOpk st, vSeenTriples st),
        (vSecb st, vBStar st, vSStar st, vChalIn st,
         (vOnCnt st + 1, vSpkCnt st, vSendCnt st, vRecvCnt st, vRemChal st), vPrfCache st))) :=
  stateOK_mk hSt hOn (hInitLen := le_trans (length_map_take_le _ _ _) hSt.1.initLen)
    (hDhSum := le_trans (Nat.add_le_add_left (length_map_take_le _ _ _) _)
      (le_trans hSt.1.dhSum (Nat.le_succ _)))
    (hInitWf := map_take_ite_wf hSt.1.initWf fun s hs => by rw [hf]; exact hSt.1.initWf s hs)
    (hInitDk := fun hh => map_take_ite_wf (hSt.2 hh).initDk32 fun s hs => by rw [hf]; exact (hSt.2 hh).initDk32 s hs)

private theorem stateOK_mapResp {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {st : St S} (hSt : StateOK S b maxChal B useChal isHon st)
    (hOn : vOnCnt st < activeMOn S b) (p : (respSessT S).denote → Bool)
    (f : (respSessT S).denote → (respSessT S).denote) (hf : ∀ r, (f r).2 = r.2) :
    StateOK S b maxChal B useChal isHon
      (((vPrins st, vSpks st, vOpks st, vAdv st),
        (vInitSess st, ((vRespSess st).take (activeMRecv S b)).map (fun r => if p r = true then f r else r))),
       ((vUsedOpk st, vUsedNoOpk st, vSeenTriples st),
        (vSecb st, vBStar st, vSStar st, vChalIn st,
         (vOnCnt st + 1, vSpkCnt st, vSendCnt st, vRecvCnt st, vRemChal st), vPrfCache st))) :=
  stateOK_mk hSt hOn (hRespLen := le_trans (length_map_take_le _ _ _) hSt.1.respLen)
    (hRespWf := map_take_ite_wf hSt.1.respWf fun r hr => by rw [hf]; exact hSt.1.respWf r hr)
    (hRespDk := fun hh => map_take_ite_wf (hSt.2 hh).respDk32 fun r hr => by rw [hf]; exact (hSt.2 hh).respDk32 r hr)

end Helpers

/-! ## §3. Individual Arm Preservation Lemmas (Generic over `PrimAnsBounds A B isHon`) -/

section ArmLemmas

variable {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
  {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}

private theorem initPrinArm_inv (hA : PrimAnsBounds A B isHon)
    {u : (FinT S.N_id).denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hu : u.1 ≤ S.N_id) {v : CResp S}
    (hv : v ∈ WG A (initPrinArm S b) (.cons u (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [initPrinArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · exact ret_none_inv hv hSt hOn
  · have hLenLt : (vPrins st).length < activeMId S b := not_eOr_not_lt hRej
    obtain ⟨sk, hSk, hv⟩ := mem_gsupp_bindV hv
    obtain ⟨ik, hIk, hv⟩ := mem_gsupp_bindV hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bindV hv
    have hEq := mem_gsupp_ret hret; subst hEq
    st_dsimp [rInitPrin, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
    have hSkL := mem_gsupp_sampBytes32 hSk
    have hIkB := hA.x25519Base _ ik (mem_gsupp_query hIk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    refine ⟨⟨⟨hIkB.1, hIkB.1⟩, fun hh => ⟨by rw [hIkB.2 hh], by rw [hIkB.2 hh]⟩⟩,
      stateOK_mk hSt hOn (hPrinsLen := Nat.succ_le_of_lt hLenLt)
        (hDhSum := (dhSum_add1 hSt.1.dhSum).1)
        (hPrinsWf := cons_wf ⟨hu, hSkL, hIkB.1, hP8B.1⟩ hSt.1.prinsWf)
        (hPrinsIk := fun hh => cons_wf (hIkB.2 hh) (hSt.2 hh).prinsIk32)⟩

private theorem corruptIKArm_inv {u : (FinT S.N_id).denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hB32 : 32 ≤ B) {v : CResp S}
    (hv : v ∈ WG A (corruptIKArm S b) (.cons u (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [corruptIKArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨hit, hF, hv⟩
  · exact ret_none_inv hv hSt hOn
  · have hHitWf := hSt.1.prinsWf hit (mem_of_findB_some hF)
    have hEq := mem_gsupp_ret hv; subst hEq
    st_dsimp [rCorr, peSec, peIk, peIkP8]
    exact ⟨⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩,
      stateOK_mk hSt hOn
        (hPrinsLen := le_trans (length_map_take_le _ _ _) hSt.1.prinsLen)
        (hDhSum := le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (length_map_take_le _ _ _) _) _) _) (le_trans hSt.1.dhSum (Nat.le_succ _)))
        (hPrinsWf := map_take_ite_wf hSt.1.prinsWf hSt.1.prinsWf)
        (hPrinsIk := fun hh => map_take_ite_wf (hSt.2 hh).prinsIk32 (hSt.2 hh).prinsIk32)⟩

private theorem genOPKArm_inv (hA : PrimAnsBounds A B isHon)
    {q : (Ty.prod (FinT S.N_id) (Ty.prod (FinT S.N_recv) (FinT S.N_opk))).denote}
    {st : St S} {qRaw : (keyIndQT S).denote} (hSt : StateOK S b maxChal B useChal isHon st)
    (hq : q.1.1 ≤ S.N_id ∧ q.2.1.1 ≤ S.N_recv ∧ q.2.2.1 ≤ S.N_opk) {v : CResp S}
    (hv : v ∈ WG A (genOPKArm S b) (.cons q (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [genOPKArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · exact ret_none_inv hv hSt hOn
  · have hLenLt : (vOpks st).length < activeMOpk S b := not_eOr_not_lt hRej
    obtain ⟨sk, hSk, hv⟩ := mem_gsupp_bindV hv
    obtain ⟨pk, hPk, hv⟩ := mem_gsupp_bindV hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bindV hv
    have hEq := mem_gsupp_ret hret; subst hEq
    st_dsimp [rPk, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
    have hSkL := mem_gsupp_sampBytes32 hSk
    have hPkB := hA.x25519Base _ pk (mem_gsupp_query hPk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    refine ⟨⟨hPkB.1, fun hh => by dsimp only [HndlRespHonest]; rw [hPkB.2 hh]⟩,
      stateOK_mk hSt hOn (hOpksLen := Nat.succ_le_of_lt hLenLt)
        (hDhSum := (dhSum_add1 hSt.1.dhSum).2.2.1)
        (hOpksWf := cons_wf ⟨hq.1, hq.2.1, hq.2.2, hSkL, hPkB.1, hP8B.1⟩ hSt.1.opksWf)⟩

private theorem genSpkArm_inv (hA : PrimAnsBounds A B isHon)
    {q : (Ty.prod (FinT S.N_id) (FinT S.N_recv)).denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hq : q.1.1 ≤ S.N_id ∧ q.2.1 ≤ S.N_recv)
    {v : CResp S} (hv : v ∈ WG A (genSpkArm S b useChal) (.cons q (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberCtLen ≤ B := le_trans (by decide : kyberCtLen ≤ 3168) hA.b3168
  dsimp only [genSpkArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · exact ret_none_inv hv hSt hOn
  · have hSpkLt : vSpkCnt st < activeMSpk S b := not_eOr_not_lt hRej
    rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨uPair, hFU, hv⟩
    · exact ret_none_inv hv hSt hOn
    · have hUMem : uPair ∈ vPrins st := mem_of_findB_some hFU
      obtain ⟨spkSk, hSpkSk, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨spkPk, hSpkPk, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨spkP8, hSpkP8, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨_, -, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨spkSig, hSpkSig, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨kemTriple, hKem, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨_, -, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨pqSig, hPqSig, hret⟩ := mem_gsupp_bindV hv
      have hSpkSkL := mem_gsupp_sampBytes32 hSpkSk
      have hSpkPkB := hA.x25519Base _ spkPk (mem_gsupp_query hSpkPk)
      have hSpkP8B := hA.pow8 _ spkP8 (mem_gsupp_query hSpkP8)
      have hSpkSigB := hA.sigSign 1569 _ spkSig (mem_gsupp_query hSpkSig)
      have hPqSigB := hA.sigSign 1569 _ pqSig (mem_gsupp_query hPqSig)
      have hUWf := hSt.1.prinsWf uPair hUMem
      have hEncB : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
          | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B := fun x y h => by
        have hb := hA.kemEncaps x y h; cases y with | none => trivial | some _ => exact ⟨hb.1, hb.2.1⟩
      have hEncHon : isHon = true → ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
          | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen := fun hh x y h => by
        have hb := hA.kemEncaps x y h; cases y with | none => trivial | some _ => exact hb.2.2 hh
      let KemOk (kt : Bytes × Bytes × List kemSlotT.denote) : Prop :=
        kt.1.length ≤ B ∧ kt.2.1.length ≤ B ∧ kt.2.2.length ≤ activeMSend S b ∧
        (∀ sl ∈ kt.2.2, sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) ∧
        (isHon = true → kt.1.length ≤ kyberPkLen ∧ ∀ sl ∈ kt.2.2, sl.2.1.length = kyberCtLen)
      have hNormal : ∀ {Γ0 : PCtx} {ρ0 : Env Γ0},
          kemTriple ∈ WG A (bindV sampRandom64 fun seed => bindV (qPrim .kemKeyGen (vE seed)) fun kp =>
            letV (.fst (vE kp)) fun pqPk => bindV (genNormalSlotsC (activeMSend S b) pqPk) fun slots =>
            .ret (.pair (vE pqPk) (.pair (.snd (vE kp)) (vE slots)))) ρ0 →
          KemOk kemTriple := by
        intro _ _ hK
        obtain ⟨_, -, hK⟩ := mem_gsupp_bindV hK
        obtain ⟨kp, hKp, hK⟩ := mem_gsupp_bindV hK
        obtain ⟨pqPk, hPqEq, hK⟩ := mem_gsupp_letV_ex hK
        obtain ⟨slots, hSlots, hKRet⟩ := mem_gsupp_bindV hK
        have hKemEq := mem_gsupp_ret hKRet; hv_dsimp at hPqEq hKemEq
        subst hPqEq; subst hKemEq
        have hKpB := hA.kemKeyGen _ kp (mem_gsupp_query hKp)
        have hSlB := mem_gsupp_genNormalSlotsC hB32 hEncB (activeMSend S b) _ _ hSlots
        exact ⟨hKpB.1, hKpB.2.1, hSlB.1, hSlB.2, fun hh => ⟨by rw [(hKpB.2.2 hh).1],
          mem_gsupp_genNormalSlotsC_honest (hEncHon hh) (activeMSend S b) _ _ hSlots⟩⟩
      have hKemOK : KemOk kemTriple := by
        cases useChal with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hKem; exact hNormal hKem
        | true =>
            simp only [↓reduceIte] at hKem
            rcases mem_gsupp_ite_c hKem with ⟨_, hKem⟩ | ⟨_, hKem⟩
            · obtain ⟨pk0, hPk0, hKem⟩ := mem_gsupp_letV_ex hKem
              obtain ⟨ct0, hCt0, hKem⟩ := mem_gsupp_letV_ex hKem
              obtain ⟨ss0, hSs0, hKem⟩ := mem_gsupp_letV_ex hKem
              obtain ⟨_, -, hKem⟩ := mem_gsupp_letV_ex hKem
              obtain ⟨slots, hSlots, hKemRet⟩ := mem_gsupp_bindV hKem
              have hKemEq := mem_gsupp_ret hKemRet
              dsimp only [Expr.eval, stChalIn, stCtrl, vE, ActiveProgs.hv, HExt.wk,
                envGet_zero, envGet_succ, eEmptyPb, pqOp, pqAtomicOps, AtomicPureOp.eval] at hPk0 hCt0 hSs0 hKemEq
              subst hPk0; subst hCt0; subst hSs0; subst hKemEq
              have hSlB : slots.length ≤ activeMSend S b ∧ ∀ sl ∈ slots, sl.1 ≤ activeMSend S b ∧
                  sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B := by
                refine mem_gsupp_genChalSlotsC hB1568 hEncB _ _ _ _ _ _ ?_ ?_ hSlots
                · exact hSt.1.chalLen.2.1
                · exact hSt.1.chalLen.2.2
              exact ⟨le_trans hSt.1.chalLen.1 hB1568, Nat.zero_le _, hSlB.1, hSlB.2, fun hh =>
                ⟨hSt.1.chalLen.1, by
                  refine mem_gsupp_genChalSlotsC_honest (hEncHon hh) _ _ _ _ _ _ ?_ hSlots
                  exact (hSt.2 hh).chalCt rfl⟩⟩
            · exact hNormal hKem
      have hEq := mem_gsupp_ret hret; subst hEq
      st_dsimp [rBundle, peIk, eFinVal, eU32OfNat, pqOp, pqAtomicOps, AtomicPureOp.eval]
      obtain ⟨hPqPkB, hPqSkB, hSlLen, hSlWf, hKemHon⟩ := hKemOK
      refine ⟨⟨⟨hUWf.2.2.1, hSpkPkB.1, hSpkSigB.1, rfl, hPqPkB, hPqSigB.1⟩,
        fun hh => ⟨by rw [(hSt.2 hh).prinsIk32 uPair hUMem], by rw [hSpkPkB.2 hh],
          by rw [hSpkSigB.2 hh], rfl, (hKemHon hh).1, by rw [hPqSigB.2 hh]⟩⟩,
        stateOK_mk hSt hOn (hSpk := Nat.succ_le_of_lt hSpkLt)
          (hSpksLen := Nat.succ_le_succ hSt.1.spksLen)
          (hDhSum := (dhSum_add1 hSt.1.dhSum).2.1)
          (hSpksWf := cons_wf ⟨hq.1, hq.2, le_of_lt hSpkLt, hSpkSkL, hSpkPkB.1, hSpkP8B.1,
            hPqSkB, hPqPkB, hSlLen, hSlWf⟩ hSt.1.spksWf)
          (hSpksCt := fun hh => cons_wf (hKemHon hh).2 (hSt.2 hh).spksCt)⟩

private theorem testSessionArm_inv {sid : (sidT S).denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) {v : CResp S}
    (hv : v ∈ WG A (testSessionArm S b) (.cons sid (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [testSessionArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨e, hFI, hv⟩
  · rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨r, hFR, hv⟩
    · exact ret_none_inv hv hSt hOn
    · rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · have hEq := mem_gsupp_ret hv; subst hEq; st_dsimp [rDrKey, rsDkReal, rsDkRand]
        have hrMem := mem_of_findB_some hFR; have hrWf := hSt.1.respWf r hrMem
        exact ⟨⟨ite_bool_intro hrWf.2.1 hrWf.2.2, fun hh =>
            let hHr := (hSt.2 hh).respDk32 r hrMem; ite_bool_intro hHr.1 hHr.2⟩,
          stateOK_mapResp hSt hOn _ _ fun _ => rfl⟩
      · exact ret_none_inv hv hSt hOn
  · rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · have hEq := mem_gsupp_ret hv; subst hEq; st_dsimp [rDrKey, isDkReal, isDkRand]
      have heMem := mem_of_findB_some hFI; have heWf := hSt.1.initWf e heMem
      exact ⟨⟨ite_bool_intro heWf.2.2.1 heWf.2.2.2, fun hh =>
          let hHe := (hSt.2 hh).initDk32 e heMem; ite_bool_intro hHe.1 hHe.2⟩,
        stateOK_mapInit hSt hOn _ _ fun _ => rfl⟩
    · exact ret_none_inv hv hSt hOn

private theorem revealSessionKeyArm_inv {sid : (sidT S).denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) {v : CResp S}
    (hv : v ∈ WG A (revealSessionKeyArm S b) (.cons sid (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [revealSessionKeyArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨e, hFI, hv⟩
  · rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨r, hFR, hv⟩
    · exact ret_none_inv hv hSt hOn
    · rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact ret_none_inv hv hSt hOn
      · have hEq := mem_gsupp_ret hv; subst hEq; st_dsimp [rDrKey, rsDkReal]
        have hrMem := mem_of_findB_some hFR
        exact ⟨⟨(hSt.1.respWf r hrMem).2.1, fun hh => ((hSt.2 hh).respDk32 r hrMem).1⟩,
          stateOK_mapResp hSt hOn _ _ fun _ => rfl⟩
  · rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact ret_none_inv hv hSt hOn
    · have hEq := mem_gsupp_ret hv; subst hEq; st_dsimp [rDrKey, isDkReal]
      have heMem := mem_of_findB_some hFI
      exact ⟨⟨(hSt.1.initWf e heMem).2.2.1, fun hh => ((hSt.2 hh).initDk32 e heMem).1⟩,
        stateOK_mapInit hSt hOn _ _ fun _ => rfl⟩

private theorem roQueryArm_inv (hA : PrimAnsBounds A B isHon) (roMode : Bool)
    {sec : Bytes} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) {v : CResp S}
    (hv : v ∈ WG A (roQueryArm S roMode) (.cons sec (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  cases roMode with
  | false =>
      simp only [roQueryArm, Bool.false_eq_true, ↓reduceIte] at hv
      have hEq := mem_gsupp_ret hv; subst hEq; exact ⟨respOK_none, hSt⟩
  | true =>
      simp only [roQueryArm, ↓reduceIte] at hv
      obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hv
      have hEq := mem_gsupp_ret hret; subst hEq
      have hDkB := hA.hkdfDerive96 192 _ dk (mem_gsupp_query hDk)
      exact ⟨⟨hDkB.1, hDkB.2⟩, hSt⟩

private theorem revealDhSecretsArm_inv (allowRevealDh : Bool)
    {st : St S} {qRaw : (keyIndQT S).denote} (hSt : StateOK S b maxChal B useChal isHon st)
    {v : CResp S} (hv : v ∈ WG A (revealDhSecretsArm S b allowRevealDh) (.cons () (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [revealDhSecretsArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  cases allowRevealDh with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      exact ret_none_inv hv hSt hOn
  | true =>
      simp only [↓reduceIte] at hv
      have hEq := mem_gsupp_ret hv; subst hEq
      have hSum := hSt.1.dhSum_le_activeMDh
      have hMap32 : ∀ {α : Type} (K : ℕ) (l : List α) (f : α → Bytes),
          (∀ x ∈ l, (f x).length = 32) → ∀ y ∈ (l.take K).map f, y.length = 32 := fun _ _ _ hf _ hy =>
        let ⟨e, he, hEq⟩ := List.mem_map.mp hy; hEq ▸ hf e (List.mem_of_mem_take he)
      have hDhResp :
          ((((vPrins st).take (activeMId S b)).map fun e => e.2.1).length +
           (((vSpks st).take (activeMSpk S b)).map fun e => e.2.1.2.1).length +
           (((vOpks st).take (activeMOpk S b)).map fun e => e.2.1).length +
           (((vInitSess st).take (activeMSend S b)).map fun s => s.2.2.1).length ≤ activeMDh S b) ∧
          (∀ x ∈ ((vPrins st).take (activeMId S b)).map fun e => e.2.1, x.length = 32) ∧
          (∀ x ∈ ((vSpks st).take (activeMSpk S b)).map fun e => e.2.1.2.1, x.length = 32) ∧
          (∀ x ∈ ((vOpks st).take (activeMOpk S b)).map fun e => e.2.1, x.length = 32) ∧
          (∀ x ∈ ((vInitSess st).take (activeMSend S b)).map fun s => s.2.2.1, x.length = 32) :=
        ⟨by simp only [List.length_map]
            have := length_take_le_self (activeMId S b) (vPrins st)
            have := length_take_le_self (activeMSpk S b) (vSpks st)
            have := length_take_le_self (activeMOpk S b) (vOpks st)
            have := length_take_le_self (activeMSend S b) (vInitSess st); omega,
         hMap32 _ _ _ fun e he => (hSt.1.prinsWf e he).2.1,
         hMap32 _ _ _ fun e he => (hSt.1.spksWf e he).2.2.2.1,
         hMap32 _ _ _ fun e he => (hSt.1.opksWf e he).2.2.2.1,
         hMap32 _ _ _ fun s hs => (hSt.1.initWf s hs).2.1⟩
      exact ⟨⟨hDhResp, fun _ => hDhResp⟩, stateOK_incOn hSt hOn⟩

private theorem registerKeyArm_inv (hA : PrimAnsBounds A B isHon)
    {sk : Bytes} {st : St S} {qRaw : (keyIndQT S).denote} (hSt : StateOK S b maxChal B useChal isHon st)
    {v : CResp S} (hv : v ∈ WG A (registerKeyArm S b) (.cons sk (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [registerKeyArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · obtain ⟨pk, hPk, hv⟩ := mem_gsupp_bindV hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bindV hv
    have hEq := mem_gsupp_ret hret; subst hEq
    st_dsimp [rPk]
    have hPkB := hA.x25519Base _ pk (mem_gsupp_query hPk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    refine ⟨⟨hPkB.1, fun hh => by dsimp only [HndlRespHonest]; rw [hPkB.2 hh]⟩,
      stateOK_mk hSt hOn (hAdvLen := Nat.succ_le_succ hSt.1.advLen)
        (hAdvWf := cons_wf hP8B.1 hSt.1.advWf)⟩
  · exact ret_none_inv hv hSt hOn

private theorem revealSpkSkArm_inv {q : (Ty.prod (FinT S.N_id) (FinT S.N_recv)).denote}
    {st : St S} {qRaw : (keyIndQT S).denote} (hSt : StateOK S b maxChal B useChal isHon st)
    (hB32 : 32 ≤ B) {v : CResp S}
    (hv : v ∈ WG A (revealSpkSkArm S b) (.cons q (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  dsimp only [revealSpkSkArm] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨hit, hF, hv⟩
  · exact ret_none_inv hv hSt hOn
  · have hHitWf := hSt.1.spksWf hit (mem_of_findB_some hF)
    have hEq := mem_gsupp_ret hv; subst hEq
    st_dsimp [rSpkSk, seSpkSk]
    exact ⟨⟨by dsimp only [HndlRespInv]; omega, fun _ => by dsimp only [HndlRespHonest]; omega⟩,
      stateOK_mk hSt hOn
        (hSpksLen := le_trans (length_map_take_le _ _ _) hSt.1.spksLen)
        (hDhSum := le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (length_map_take_le _ _ _) _) _) _) (le_trans hSt.1.dhSum (Nat.le_succ _)))
        (hSpksWf := map_take_ite_wf hSt.1.spksWf hSt.1.spksWf)
        (hSpksCt := fun hh => map_take_ite_wf (hSt.2 hh).spksCt (hSt.2 hh).spksCt)⟩

private theorem respOK_init_ite {S : Setup} {b : QueryBudget} {B : ℕ} {isHon : Bool}
    {Γ : PCtx} {α : PTy} {ρ : Env Γ} {cond : HExpr Γ (.opt α)} {dkE : HExpr Γ drKeyT} {hdrE : HExpr Γ hdrT}
    (hDk : DrKeyLenLe B (dkE.eval ρ))
    (hIk : (hdrE.eval ρ).1.length ≤ B) (hEk : (hdrE.eval ρ).2.1.length ≤ B)
    (hCt : (hdrE.eval ρ).2.2.2.2.2.length ≤ B)
    (hHon : isHon = true → (hdrE.eval ρ).2.2.2.2.2.length ≤ kyberCtLen ∧ DrKeyLenLe 32 (dkE.eval ρ) ∧
      (hdrE.eval ρ).1.length = 32 ∧ (hdrE.eval ρ).2.1.length = 32) :
    RespOK S b B isHon ((Expr.caseOpt cond (rInitUnfresh dkE hdrE) (rHdr (wkE hdrE))).eval ρ) := by
  rw [Expr.eval]; cases cond.eval ρ with
  | none =>
      dsimp only [rInitUnfresh, Expr.eval, RespOK, HndlRespInv, HndlRespHonest]
      exact ⟨⟨hDk, hIk, hEk, hCt⟩, fun hh => let ⟨h1, h2, h3, h4⟩ := hHon hh; ⟨h2, by omega, by omega, h1⟩⟩
  | some _ =>
      dsimp only [rHdr, wkE, Expr.eval, RespOK, HndlRespInv, HndlRespHonest]
      rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval hdrE (fun {_} v => v.succ) ρ (.cons _ ρ) (fun _ => rfl)]
      exact ⟨⟨hIk, hEk, hCt⟩, fun hh => let ⟨h1, _, h3, h4⟩ := hHon hh; ⟨by omega, by omega, h1⟩⟩

private theorem respOK_accept_ite {S : Setup} {b : QueryBudget} {B : ℕ} {isHon : Bool}
    {Γ : PCtx} {ρ : Env Γ} {cond : HExpr Γ .bool} {dkE : HExpr Γ drKeyT}
    (hDk : DkOk B isHon (dkE.eval ρ)) :
    RespOK S b B isHon ((Expr.ite cond rAcceptFresh (rDrKey dkE)).eval ρ) := by
  rw [Expr.eval]; cases cond.eval ρ with
  | false => exact hDk
  | true => exact ⟨trivial, fun _ => trivial⟩

private theorem stateOK_mkState_none {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}
    {Γ : PCtx} {ρ : Env Γ} {st : St S} {stE : HExpr Γ (hndlStateT S)} {remE : HExpr Γ .nat}
    {prfE : HExpr Γ (.list prfCacheEntryT)} (hStE : stE.eval ρ = st)
    (hSt : StateOK S b maxChal B useChal isHon st) (hOn : vOnCnt st < activeMOn S b)
    (hRem : remE.eval ρ ≤ maxChal) (hPrf : prfE.eval ρ = vPrfCache st) :
    StateOK S b maxChal B useChal isHon
      ((mkState (stPrins stE) (stSpks stE) (stOpks stE) (stAdv stE)
        (stInitSess stE) (stRespSess stE) (stUsedOpk stE) (stUsedNoOpk stE) (stSeenTriples stE)
        (stSecb stE) (stBStar stE) (stSStar stE) (stChalIn stE)
        (.add (stOnCnt stE) (.nat 1)) (stSpkCnt stE) (stSendCnt stE) (stRecvCnt stE)
        remE prfE).eval ρ) := by
  st_dsimp []; rw [hStE, hPrf]; exact stateOK_mk hSt hOn (hRem := hRem)

private theorem mkState_eval_accept {S : Setup} {Γ : PCtx} {ρ : Env Γ} {st : St S}
    {stE : HExpr Γ (hndlStateT S)} (hStE : stE.eval ρ = st)
    {opksE respE uOpkE uNoOpkE tripleE remE prfE} :
    (mkState (stPrins stE) (stSpks stE) opksE (stAdv stE)
      (stInitSess stE) (.cons respE (stRespSess stE))
      uOpkE uNoOpkE (.cons tripleE (stSeenTriples stE))
      (stSecb stE) (stBStar stE) (stSStar stE) (stChalIn stE)
      (.add (stOnCnt stE) (.nat 1)) (stSpkCnt stE) (stSendCnt stE) (.add (stRecvCnt stE) (.nat 1))
      remE prfE).eval ρ =
    (((vPrins st, vSpks st, opksE.eval ρ, vAdv st), (vInitSess st, respE.eval ρ :: vRespSess st)),
     ((uOpkE.eval ρ, uNoOpkE.eval ρ, tripleE.eval ρ :: vSeenTriples st),
      (vSecb st, vBStar st, vSStar st, vChalIn st,
       (vOnCnt st + 1, vSpkCnt st, vSendCnt st, vRecvCnt st + 1, remE.eval ρ), prfE.eval ρ))) := by
  st_dsimp []; rw [hStE]; rfl

private abbrev InitPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : PCtx}, Var Δ (hndlStateT S) → Var Δ bundleT →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    HComp C Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : PCtx}, Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    HComp C Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

/-- Generic postcondition contract for an `initiateCoreC` KDF plug (`kemCcaInitPlug` / `hkdfPrfInitPlug`). -/
private def InitPlugPost (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool) (st : St S)
    (res? : Option (Bytes × (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote)) : Prop :=
  match res? with
  | none => True
  | some (ct, dk, rem', cache') =>
      ct.length ≤ B ∧ DrKeyLenLe B dk ∧ rem' ≤ maxChal ∧
      cache'.length ≤ (vSendCnt st + 1) + vRecvCnt st ∧ (∀ e ∈ cache', PrfWf S b B e) ∧
      (isHon = true → ct.length ≤ kyberCtLen ∧ DrKeyLenLe 32 dk ∧ ∀ e ∈ cache', DrKeyLenLe 32 e.2.2)

/-- Generic postcondition contract for an `acceptCoreC` decapsulation+KDF plug
(`kemCcaDecPlug` / `hkdfPrfDecPlug`). -/
private def DecPlugPost (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool) (st : St S)
    (res : Option (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote) : Prop :=
  res.2.1 ≤ maxChal ∧ (res.1 = none → res.2.2 = vPrfCache st) ∧
  res.2.2.length ≤ vSendCnt st + (vRecvCnt st + 1) ∧ (∀ e ∈ res.2.2, PrfWf S b B e) ∧
  (∀ dk, res.1 = some dk → DrKeyLenLe B dk) ∧
  (isHon = true → (∀ dk, res.1 = some dk → DrKeyLenLe 32 dk) ∧ ∀ e ∈ res.2.2, DrKeyLenLe 32 e.2.2)

private abbrev InitPlugOk {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C))
    (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool) (st : St S) (plug : InitPlugT C S) : Prop :=
  ∀ {Δ} (stv : Var Δ (hndlStateT S)) buv d1 d2 d3 d4? (ρ : Env Δ) res?,
    res? ∈ WG A (plug stv buv d1 d2 d3 d4?) ρ →
    ρ.get stv = st → (ρ.get d1).length ≤ B → (ρ.get d2).length ≤ B → (ρ.get d3).length ≤ B →
    (∀ x, ρ.get d4? = some x → x.length ≤ B) → InitPlugPost S b maxChal B isHon st res?

private abbrev DecPlugOk {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C))
    (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool) (st : St S) (plug : DecPlugT C S) : Prop :=
  ∀ {Δ} (stv : Var Δ (hndlStateT S)) bv hv0 d1 d2 d3 d4? (ρ : Env Δ) res,
    res ∈ WG A (plug stv bv hv0 d1 d2 d3 d4?) ρ →
    ρ.get stv = st → (∃ k, (k, ρ.get bv) ∈ vSpks st) → (ρ.get d1).length ≤ B →
    (ρ.get d2).length ≤ B → (ρ.get d3).length ≤ B →
    (∀ x, ρ.get d4? = some x → x.length ≤ B) → DecPlugPost S b maxChal B isHon st res

private theorem initiateCoreC_inv (hA : PrimAnsBounds A B isHon) (isOpk : Bool) {qT : PTy}
    {mkSid : ∀ {Δ}, HExpr Δ qT → HExpr Δ (sidT S)} {getU : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_id)}
    {getBu : ∀ {Δ}, HExpr Δ qT → HExpr Δ bundleT} {kdfPlug : InitPlugT C S}
    {q : qT.denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hPlug : InitPlugOk A S b maxChal B isHon st kdfPlug)
    {v : CResp S} (hv : v ∈ WG A (initiateCoreC S b isOpk mkSid getU getBu kdfPlug) (.cons q (.cons st (.cons qRaw .nil)))) :
    InvOK S b maxChal B useChal isHon v := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberPkLen ≤ B := le_trans (by decide : kyberPkLen ≤ 3168) hA.b3168
  dsimp only [initiateCoreC] at hv
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  obtain ⟨_, -, hv⟩ := mem_gsupp_letV_ex hv
  obtain ⟨bu, -, hv⟩ := mem_gsupp_letV_ex hv
  rcases mem_gsupp_ite_c hv with ⟨hPre, hv⟩ | ⟨_, hv⟩
  · have hPre' : bu.2.2.2.2.2.2.1.length = kyberPkLen ∧ vSendCnt st < activeMSend S b := by
      simp only [expr_eval_and, Bool.and_eq_true] at hPre
      have hLen := hPre.2.1.2.2.1; have hSend := hPre.2.2.1
      simp only [Expr.eval, buPqspkB, ePbLen, pqOp, ActiveProgs.hv, HExt.wk,
        envGet_zero, pqAtomicOps, AtomicPureOp.eval, decide_eq_true_eq] at hLen
      simp only [Expr.eval, stSendCnt, stCtrs, stCtrl, ActiveProgs.hv, HExt.wk,
        envGet_zero, envGet_succ, decide_eq_true_eq] at hSend
      exact ⟨hLen, hSend⟩
    rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨uPair, hFU, hv⟩
    · exact ret_none_inv hv hSt hOn
    · have hUMem : uPair ∈ vPrins st := mem_of_findB_some hFU
      obtain ⟨ikBP8, hIkP8, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨spkBP8, hSpkP8, hv⟩ := mem_gsupp_bindV hv
      obtain ⟨opkBP8?, hOpkP8, hv⟩ := mem_gsupp_bindV hv
      have hIkP8B := hA.pow8 _ ikBP8 (mem_gsupp_query hIkP8)
      have hSpkP8B := hA.pow8 _ spkBP8 (mem_gsupp_query hSpkP8)
      have hOpkP8B := mem_gsupp_opt_bind (fun _ y hy => (hA.pow8 _ y (mem_gsupp_query hy)).1) hOpkP8
      rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · obtain ⟨_, -, hv⟩ := mem_gsupp_letV_ex hv
        obtain ⟨_, -, hv⟩ := mem_gsupp_bindV hv
        obtain ⟨_, -, hv⟩ := mem_gsupp_bindV hv
        rcases mem_gsupp_ite_c hv with ⟨_, hv⟩ | ⟨_, hv⟩
        · obtain ⟨ekASk, hEkSk, hv⟩ := mem_gsupp_bindV hv
          obtain ⟨ekAPk, hEkPk, hv⟩ := mem_gsupp_bindV hv
          obtain ⟨dh1, hDh1, hv⟩ := mem_gsupp_bindV hv
          obtain ⟨dh2, hDh2, hv⟩ := mem_gsupp_bindV hv
          obtain ⟨dh3, hDh3, hv⟩ := mem_gsupp_bindV hv
          obtain ⟨dh4?, hDh4, hv⟩ := mem_gsupp_bindV hv
          have hEkSkL := mem_gsupp_sampBytes32 hEkSk
          have hEkPkB := hA.x25519Base _ ekAPk (mem_gsupp_query hEkPk)
          have hDh1B := hA.x25519 _ dh1 (mem_gsupp_query hDh1)
          have hDh2B := hA.x25519 _ dh2 (mem_gsupp_query hDh2)
          have hDh3B := hA.x25519 _ dh3 (mem_gsupp_query hDh3)
          have hDh4B := mem_gsupp_opt_bind (fun _ y hy => (hA.x25519 _ y (mem_gsupp_query hy)).1) hDh4
          obtain ⟨res?, hRes, hv⟩ := mem_gsupp_bindV hv
          have hPost := hPlug _ _ _ _ _ _ _ res? hRes rfl hDh1B.1 hDh2B.1 hDh3B.1 hDh4B
          rcases mem_gsupp_caseOptV hv with ⟨_, hv⟩ | ⟨⟨kemCt, drKeyReal, remChal', prfCache'⟩, hREq, hv⟩
          · exact ret_none_inv hv hSt hOn
          · dsimp only [Expr.eval, ActiveProgs.hv, HExt.wk, envGet_zero] at hREq
            subst hREq
            obtain ⟨hCtB, hDkB, hRemB, hCacheLen, hCacheWf, hPlugHon⟩ := hPost
            obtain ⟨ct0, hCt0, hv⟩ := mem_gsupp_letV_ex hv
            obtain ⟨dk0, hDk0, hv⟩ := mem_gsupp_letV_ex hv
            obtain ⟨rem0, hRem0, hv⟩ := mem_gsupp_letV_ex hv
            obtain ⟨cache0, hCache0, hv⟩ := mem_gsupp_letV_ex hv
            obtain ⟨pKeys, hPk0, hv⟩ := mem_gsupp_letV_ex hv
            dsimp only [Expr.eval, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ, peIkP8, buPqspkB]
              at hCt0 hDk0 hRem0 hCache0 hPk0
            obtain ⟨drKeyRand, hDkRand, hv⟩ := mem_gsupp_bindV hv
            have hDkRandB : DrKeyLenLe B drKeyRand ∧ (isHon = true → DrKeyLenLe 32 drKeyRand) := by
              refine mem_gsupp_dkRand_find hB32 (fun r hr => ?_) hDkRand
              exact ⟨(hSt.1.respWf r hr).2.2, fun hh => ((hSt.2 hh).respDk32 r hr).2⟩
            obtain ⟨_, -, hv⟩ := mem_gsupp_letV_ex hv
            obtain ⟨_, -, hret⟩ := mem_gsupp_letV_ex hv
            have hEq := mem_gsupp_ret hret; rw [hEq]
            have hUWf := hSt.1.prinsWf uPair hUMem
            have hPkLen : PartnerKeysLenLe B pKeys := by
              rw [hPk0, hCt0]; exact ⟨hUWf.2.2.2, hIkP8B.1, hSpkP8B.1, hOpkP8B, hEkPkB.1, by dsimp only; omega, hCtB⟩
            refine prod_pair_eval _ _ _ ?_ ?_
            · exact respOK_init_ite
                (by hv_dsimp; rw [hDk0]; exact hDkB) hUWf.2.2.1 hEkPkB.1
                (by hv_dsimp; rw [hCt0]; exact hCtB)
                (fun hh => ⟨by hv_dsimp; rw [hCt0]; exact (hPlugHon hh).1,
                  by hv_dsimp; rw [hDk0]; exact (hPlugHon hh).2.1,
                  (hSt.2 hh).prinsIk32 uPair hUMem, hEkPkB.2 hh⟩)
            · st_dsimp [peIkP8, buPqspkB]
              exact stateOK_mk hSt hOn
                (hSend := Nat.succ_le_of_lt hPre'.2) (hRem := hRem0 ▸ hRemB)
                (hInitLen := Nat.succ_le_succ hSt.1.initLen) (hPrfLen := hCache0 ▸ hCacheLen)
                (hDhSum := (dhSum_add1 hSt.1.dhSum).2.2.2)
                (hSessSum := Nat.add_right_comm (vSendCnt st) 1 (vRecvCnt st) ▸
                  Nat.succ_le_succ hSt.1.sessSum)
                (hInitWf := cons_wf ⟨hPkLen, hEkSkL, hDk0 ▸ hDkB, hDkRandB.1⟩ hSt.1.initWf)
                (hPrfWf := hCache0 ▸ hCacheWf)
                (hInitDk := fun hh => cons_wf ⟨hDk0 ▸ (hPlugHon hh).2.1, hDkRandB.2 hh⟩ (hSt.2 hh).initDk32)
                (hPrfDk := fun hh => hCache0 ▸ (hPlugHon hh).2.2)
        · exact ret_none_inv hv hSt hOn
      · exact ret_none_inv hv hSt hOn
  · exact ret_none_inv hv hSt hOn

section AcceptCore

attribute [local irreducible]
  ActiveProgs.eKoskSenderOk ActiveProgs.eFindHonestPrin ActiveProgs.ePartnerKeysEq
  ActiveProgs.eNat2Eq ActiveProgs.eNat3Eq ActiveProgs.ePbEq ActiveProgs.eU32Eq
  ActiveProgs.eU32OfNat ActiveProgs.eOptU32Eq ActiveProgs.eZero32
  ActiveProgs.sampDRKey96 incOnState mkState
  activeMOn activeMId activeMSpk activeMOpk activeMSend activeMRecv ActiveProgs.activeMSess activeMDh

private theorem acceptCoreC_inv (hA : PrimAnsBounds A B isHon) (isOpk : Bool) {qT : PTy}
    {mkSid : ∀ {Δ}, HExpr Δ qT → HExpr Δ (sidT S)} {getK : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_id)}
    {getJ : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_recv)} {getOL : ∀ {Δ}, HExpr Δ qT → HExpr Δ .nat}
    {getHdr : ∀ {Δ}, HExpr Δ qT → HExpr Δ hdrT} {decKdfPlug : DecPlugT C S}
    {q : qT.denote} {st : St S} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hPlug : DecPlugOk A S b maxChal B isHon st decKdfPlug)
    {v : CResp S} (hv : v ∈ WG A (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug) (.cons q (.cons st (.cons qRaw .nil))))
    (hOLL : ∀ {Δ} (vq : Var Δ qT) (ρ : Env Δ), ρ.get vq = q →
      (getOL (.var vq)).eval ρ ≤ if isOpk then S.N_opk else S.N_no_opk) :
    InvOK S b maxChal B useChal isHon v := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberCtLen ≤ B := le_trans (by decide : kyberCtLen ≤ 3168) hA.b3168
  dsimp only [acceptCoreC] at hv
  refine guardOnline_inv hSt (fun hOn v hv0 => ?_) hv
  clear hv
  obtain ⟨sid, -, hv1⟩ := mem_gsupp_letV_ex hv0; clear hv0
  obtain ⟨kN, hKN, hv2⟩ := mem_gsupp_letV_ex hv1; clear hv1
  obtain ⟨jN, hJN, hv3⟩ := mem_gsupp_letV_ex hv2; clear hv2
  obtain ⟨olN, hOLN, hv4⟩ := mem_gsupp_letV_ex hv3; clear hv3
  obtain ⟨hdr, -, hv5⟩ := mem_gsupp_letV_ex hv4; clear hv4
  have hKL' : kN ≤ S.N_id := by rw [hKN]; exact Nat.le_of_lt ((getK _).eval _).isLt
  have hJL' : jN ≤ S.N_recv := by rw [hJN]; exact Nat.le_of_lt ((getJ _).eval _).isLt
  have hOLL' : olN ≤ if isOpk then S.N_opk else S.N_no_opk := by rw [hOLN]; exact hOLL _ _ rfl
  have hIte1 := mem_gsupp_ite_c hv5; clear hv5
  rcases hIte1 with ⟨hPre, hv6⟩ | ⟨_, hv6⟩
  · have hPre' : hdr.2.1.length = 32 ∧ hdr.2.2.2.2.2.length = kyberCtLen ∧
        vRecvCnt st < activeMRecv S b := by
      simp only [expr_eval_and, Bool.and_eq_true] at hPre
      have h1 := hPre.1.2.2.2.2.1; have h2 := hPre.1.2.2.2.2.2.1; have h3 := hPre.1.2.2.2.2.2.2
      simp only [Expr.eval, hdEkAPk, hdKemCt, stRecvCnt, stCtrs, stCtrl, ePbLen, pqOp,
        ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ, pqAtomicOps, AtomicPureOp.eval,
        decide_eq_true_eq] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    clear hPre
    obtain ⟨ikAP8, hIkP8, hv7⟩ := mem_gsupp_bindV hv6; clear hv6
    have hIkP8B := hA.pow8 _ ikAP8 (mem_gsupp_query hIkP8); clear hIkP8
    have hIte2 := mem_gsupp_ite_c hv7; clear hv7
    rcases hIte2 with ⟨_, hv8⟩ | ⟨_, hv8⟩
    · have hOpt1 := mem_gsupp_caseOptV hv8; clear hv8
      rcases hOpt1 with ⟨_, hv9⟩ | ⟨kPair, hFK, hv9⟩
      · exact ret_none_inv hv9 hSt hOn
      · have hKMem : kPair ∈ vPrins st := mem_of_findB_some hFK; clear hFK
        have hOpt2 := mem_gsupp_caseOptV hv9; clear hv9
        rcases hOpt2 with ⟨_, hv10⟩ | ⟨bPair, hFB, hv10⟩
        · exact ret_none_inv hv10 hSt hOn
        · have hBMem : bPair ∈ vSpks st := mem_of_findB_some hFB; clear hFB
          obtain ⟨bE, hBE, hv11⟩ := mem_gsupp_letV_ex hv10; clear hv10
          hv_dsimp at hBE; subst hBE
          have hOpt3 := mem_gsupp_caseOptV hv11; clear hv11
          rcases hOpt3 with ⟨_, hv12⟩ | ⟨oEntry, hFO, hv12⟩
          · exact ret_none_inv hv12 hSt hOn
          · have hOWf : isOpk = true → oEntry.2.2.1.length ≤ B := fun ho => by
              subst ho; simp only [↓reduceIte, Expr.eval] at hFO
              split at hFO
              · cases hFO
              · rename_i opPair hF0
                have hOMem : opPair ∈ vOpks st := List.mem_of_mem_take (List.mem_of_find?_eq_some hF0)
                rcases of_ite_eq hFO with hO | hO
                · cases hO
                · rw [← Option.some.inj hO]; exact (hSt.1.opksWf opPair hOMem).2.2.2.2.2
            clear hFO
            have hBWf := hSt.1.spksWf bPair hBMem
            have hAbs : ∀ {Γ : PCtx} {t : PTy} {c : HComp C Γ t} {ρ : Env Γ} {v : t.denote} {P : Prop},
                v ∈ WG A c ρ → (∀ ρ' : Env Γ, ρ' = ρ → v ∈ WG A c ρ' → P) → P :=
              fun hv' k => k _ rfl hv'
            refine hAbs hv12 fun ρ₀ hρ₀ hv => ?_; clear hv12
            have hO0 : ρ₀.get .zero = oEntry := by rw [hρ₀]; rfl
            have hBE0 : ρ₀.get (.succ .zero) = bPair.2 := by rw [hρ₀]; rfl
            have hK0 : ρ₀.get (.succ (.succ (.succ .zero))) = kPair := by rw [hρ₀]; rfl
            have hIk0 : ρ₀.get (.succ (.succ (.succ (.succ .zero)))) = ikAP8 := by rw [hρ₀]; rfl
            have hHdr0 : ρ₀.get (.succ (.succ (.succ (.succ (.succ .zero))))) = hdr := by rw [hρ₀]; rfl
            have hOL0 : ρ₀.get (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) = olN := by rw [hρ₀]; rfl
            have hJ0 : ρ₀.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) = jN := by rw [hρ₀]; rfl
            have hKN0 : ρ₀.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) = kN := by rw [hρ₀]; rfl
            have hSt0 : ρ₀.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) = st := by
              rw [hρ₀]; rfl
            clear hρ₀
            have hIte3 := mem_gsupp_ite_c hv; clear hv
            rcases hIte3 with ⟨_, hv⟩ | ⟨_, hv⟩
            · obtain ⟨_, -, hv'⟩ := mem_gsupp_bindV hv; clear hv
              have hIte4 := mem_gsupp_ite_c hv'; clear hv'
              rcases hIte4 with ⟨_, hv⟩ | ⟨_, hv⟩
              · obtain ⟨dh1, hDh1, hv'⟩ := mem_gsupp_bindV hv; clear hv
                obtain ⟨dh2, hDh2, hv⟩ := mem_gsupp_bindV hv'; clear hv'
                obtain ⟨dh3, hDh3, hv'⟩ := mem_gsupp_bindV hv; clear hv
                obtain ⟨dh4?, hDh4, hv⟩ := mem_gsupp_bindV hv'; clear hv'
                have hDh1B := hA.x25519 _ dh1 (mem_gsupp_query hDh1); clear hDh1
                have hDh2B := hA.x25519 _ dh2 (mem_gsupp_query hDh2); clear hDh2
                have hDh3B := hA.x25519 _ dh3 (mem_gsupp_query hDh3); clear hDh3
                have hDh4B := mem_gsupp_ite_opt_bind (fun y hy => (hA.x25519 _ y (mem_gsupp_query hy)).1) hDh4; clear hDh4
                have hIte5 := mem_gsupp_ite_c hv; clear hv
                rcases hIte5 with ⟨_, hv⟩ | ⟨_, hv⟩
                · obtain ⟨decRes, hDec, hv'⟩ := mem_gsupp_bindV hv; clear hv
                  obtain ⟨hRemB, hNoneCache, hCacheLen, hCacheWf, hDkSome, hDecHon⟩ :=
                    hPlug _ _ _ _ _ _ _ _ decRes hDec hSt0
                      (by dsimp only [wkV, HExt.wk, envGet_succ]; rw [hBE0]; exact ⟨bPair.1, hBMem⟩)
                      hDh1B.1 hDh2B.1 hDh3B.1 hDh4B
                  clear hDec
                  obtain ⟨rem0, hRem0, hv⟩ := mem_gsupp_letV_ex hv'; clear hv'
                  obtain ⟨cache0, hCache0, hv'⟩ := mem_gsupp_letV_ex hv; clear hv
                  change rem0 = decRes.2.1 at hRem0; change cache0 = decRes.2.2 at hCache0
                  subst hRem0; subst hCache0
                  have hOpt4 := mem_gsupp_caseOptV hv'; clear hv'
                  rcases hOpt4 with ⟨hDR1, hv⟩ | ⟨dk, hDR1, hv⟩
                  · change decRes.1 = none at hDR1
                    have hEq := mem_gsupp_ret hv; rw [hEq]
                    exact prod_pair_eval _ _ _ respOK_none
                      (stateOK_mkState_none hSt0 hSt hOn hRemB (hNoneCache hDR1))
                  · change decRes.1 = some dk at hDR1
                    obtain ⟨pKeys, hPk0, hv'⟩ := mem_gsupp_letV_ex hv; clear hv
                    obtain ⟨drKeyRand, hDkRand, hv⟩ := mem_gsupp_bindV hv'; clear hv'
                    have hDkRandB : DkOk B isHon drKeyRand := by
                      refine mem_gsupp_dkRand_find hB32 (fun s hs => ?_) hDkRand
                      dsimp only [Expr.eval, stInitSess, stSess, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ] at hs
                      rw [hSt0] at hs
                      exact ⟨(hSt.1.initWf s hs).2.2.2, fun hh => ((hSt.2 hh).initDk32 s hs).2⟩
                    clear hDkRand
                    obtain ⟨_, -, hret⟩ := mem_gsupp_letV_ex hv; clear hv
                    have hEq := mem_gsupp_ret hret; rw [hEq]
                    have hKWf := hSt.1.prinsWf _ hKMem
                    have hPkLen : PartnerKeysLenLe B pKeys := by
                      rw [hPk0]
                      dsimp only [Expr.eval, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ,
                        peIkP8, seSpkPkP8, sePqPk, oeOpkPkP8, hdEkAPk, hdKemCt]
                      rw [hIk0, hK0, hBE0, hHdr0]
                      refine ⟨hIkP8B.1, hKWf.2.2.2, hBWf.2.2.2.2.2.1, ?_, by dsimp only; omega,
                        hBWf.2.2.2.2.2.2.2.1, by dsimp only; omega⟩
                      intro x hx; cases isOpk with
                      | false => simp [Expr.eval] at hx
                      | true =>
                          simp only [↓reduceIte, Expr.eval] at hx
                          injection hx with hx'; dsimp only [envGet_succ] at hx'; rw [hO0] at hx'; subst hx'; exact hOWf rfl
                    refine prod_pair_eval _ _ _ (respOK_accept_ite ⟨hDkSome dk hDR1, fun hh => (hDecHon hh).1 dk hDR1⟩) ?_
                    rw [mkState_eval_accept (st := st) ?hStE]; case hStE => exact hSt0
                    have hOpksOk := fun (opks : List ((ℕ × ℕ × ℕ) × opkEntryT.denote))
                        (uOpk uNoOpk : List (ℕ × ℕ × ℕ)) (sid0 : (sidT S).denote) (sHon0 : Bool)
                        (hOL : opks.length ≤ activeMOpk S b)
                        (hUO : uOpk.length ≤ vRecvCnt st + 1) (hUN : uNoOpk.length ≤ vRecvCnt st + 1)
                        (hDh : (vPrins st).length + (vSpks st).length + opks.length + (vInitSess st).length ≤ vOnCnt st + 1)
                        (hOW : ∀ e ∈ opks, OpkWf S B e)
                        (hUOW : ∀ k ∈ uOpk, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_opk)
                        (hUNW : ∀ k ∈ uNoOpk, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_no_opk) =>
                      stateOK_mk hSt hOn
                        (prins := vPrins st) (spks := vSpks st) (opks := opks) (adv := vAdv st)
                        (initSess := vInitSess st)
                        (respSess := ((sid0, sHon0, false, false), pKeys, dk, drKeyRand) :: vRespSess st)
                        (uOpk := uOpk) (uNoOpk := uNoOpk)
                        (seen := (kN, hdr.2.2.2.2.1, hdr.2.2.1, hdr.2.1) :: vSeenTriples st)
                        (spkCnt := vSpkCnt st) (sendCnt := vSendCnt st) (recvCnt := vRecvCnt st + 1)
                        (remChal := decRes.2.1) (prfCache := decRes.2.2)
                        (hRecv := Nat.succ_le_of_lt hPre'.2.2) (hRem := hRemB)
                        (hOpksLen := hOL) (hRespLen := Nat.succ_le_succ hSt.1.respLen)
                        (hUOpkLen := hUO) (hUNoOpkLen := hUN) (hSeenLen := Nat.succ_le_succ hSt.1.seenLen)
                        (hPrfLen := hCacheLen) (hDhSum := hDh)
                        (hSessSum := Nat.add_assoc (vSendCnt st) (vRecvCnt st) 1 ▸ Nat.succ_le_succ hSt.1.sessSum)
                        (hOpksWf := hOW)
                        (hRespWf := cons_wf ⟨hPkLen, hDkSome dk hDR1, hDkRandB.1⟩ hSt.1.respWf)
                        (hUOpkWf := hUOW) (hUNoOpkWf := hUNW)
                        (hSeenWf := cons_wf ⟨hKL', le_of_eq hPre'.1⟩ hSt.1.seenWf) (hPrfWf := hCacheWf)
                        (hRespDk := fun hh => cons_wf ⟨(hDecHon hh).1 dk hDR1, hDkRandB.2 hh⟩ (hSt.2 hh).respDk32)
                        (hPrfDk := fun hh => (hDecHon hh).2)
                    cases isOpk with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        dsimp only [Expr.eval, stOpks, stUsedOpk, stUsedNoOpk, stKeys, stReplay,
                          ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ, hdPqspkId, hdSpkId, hdEkAPk]
                        rw [hSt0, hKN0, hJ0, hOL0, hHdr0]
                        exact hOpksOk (vOpks st) (vUsedOpk st) ((kN, jN, olN) :: vUsedNoOpk st) _ _
                          hSt.1.opksLen (le_trans hSt.1.uOpkLen (Nat.le_succ _))
                          (Nat.succ_le_succ hSt.1.uNoOpkLen) (le_trans hSt.1.dhSum (Nat.le_succ _))
                          hSt.1.opksWf hSt.1.uOpkWf (cons_wf ⟨hKL', hJL', by simpa using hOLL'⟩ hSt.1.uNoOpkWf)
                    | true =>
                        simp only [↓reduceIte]
                        dsimp only [Expr.eval, stOpks, stUsedOpk, stUsedNoOpk, stKeys, stReplay,
                          ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ, hdPqspkId, hdSpkId, hdEkAPk,
                          oeOpkSk, oeOpkPk, oeOpkPkP8]
                        rw [hSt0, hKN0, hJ0, hOL0, hHdr0]
                        refine hOpksOk _ ((kN, jN, olN) :: vUsedOpk st) (vUsedNoOpk st) _ _
                          (le_trans (length_map_take_le _ _ _) hSt.1.opksLen)
                          (Nat.succ_le_succ hSt.1.uOpkLen) (le_trans hSt.1.uNoOpkLen (Nat.le_succ _))
                          (le_trans (Nat.add_le_add_right (Nat.add_le_add_left (length_map_take_le _ _ _) _) _)
                            (le_trans hSt.1.dhSum (Nat.le_succ _))) ?_
                          (cons_wf ⟨hKL', hJL', by simpa using hOLL'⟩ hSt.1.uOpkWf) hSt.1.uNoOpkWf
                        exact map_take_ite_wf hSt.1.opksWf hSt.1.opksWf
                · exact ret_none_inv hv hSt hOn hSt0
              · exact ret_none_inv hv hSt hOn hSt0
            · exact ret_none_inv hv hSt hOn hSt0
    · exact ret_none_inv hv8 hSt hOn
  · exact ret_none_inv hv6 hSt hOn

end AcceptCore

end ArmLemmas

/-! ## §4. Plug Invariants & Full `hndlKemCcaHandleC` / `hndlHkdfPrfHandleC` Theorems -/

section PlugsAndDispatch

private theorem prfLen_le_send_succ {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {st : St S} (h : HndlStateInv S b maxChal B st) :
    (vPrfCache st).length ≤ (vSendCnt st + 1) + vRecvCnt st :=
  Nat.add_right_comm (vSendCnt st) 1 (vRecvCnt st) ▸ Nat.le_succ_of_le h.prfLen

private theorem rem_sub_le {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {Δ : PCtx}
    {stv : Var Δ (hndlStateT S)} {ρ : Env Δ} {st : St S} {rem' : ℕ}
    (hSt : HndlStateInv S b maxChal B st) (hEqSt : ρ.get stv = st)
    (hRem' : rem' = (Expr.sub (stRemChal (vE stv)) (.nat 1)).eval ρ) : rem' ≤ maxChal := by
  rw [hRem']; exact Nat.le_trans (Nat.sub_le _ 1)
    (by simpa [Expr.eval, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv, HExt.wk, hEqSt, vRemChal] using hSt.remLe)

private theorem initPlug_none_post {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {isHon : Bool} (hA : PrimAnsBounds A B isHon)
    {S : Setup} {b : QueryBudget} {maxChal : ℕ} {useChal : Bool} {st : St S}
    (hSt : StateOK S b maxChal B useChal isHon st) {Δ : PCtx}
    (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) (hEqSt : ρ.get stv = st)
    {res? : Option (Bytes × (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote)}
    (hRes : res? ∈ WG A (bindV ActiveProgs.sampBytes32 fun coins =>
      bindV (qPrim .kemEncaps (.pair (buPqspkB (vE buv)) (vE coins))) fun enc? =>
      caseOptV (vE enc?) (.ret .none) fun p => letV (.fst (vE p)) fun ss =>
      bindV (deriveRealHkdfC (wkV d1) (wkV d2) (wkV d3) ss (wkV d4?)) fun dk =>
      .ret (.some (.pair (.snd (vE p)) (.pair (vE dk) (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))))) ρ) :
    InitPlugPost S b maxChal B isHon st res? := by
  obtain ⟨_, -, hRes⟩ := mem_gsupp_bindV hRes
  obtain ⟨enc?, hEnc, hRes⟩ := mem_gsupp_bindV hRes
  have hEncB := hA.kemEncaps _ enc? (mem_gsupp_query hEnc)
  rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨p, hPEq, hS⟩
  · have he := mem_gsupp_ret hN; subst he; trivial
  · hv_dsimp at hPEq; subst hPEq
    obtain ⟨_, -, hS⟩ := mem_gsupp_letV_ex hS
    obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hS
    have he := mem_gsupp_ret hret; subst he
    st_dsimp [InitPlugPost]; rw [hEqSt]
    have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
    exact ⟨hEncB.2.1, hDkB.1, hSt.1.remLe, prfLen_le_send_succ hSt.1, hSt.1.prfWf,
      fun hh => ⟨by rw [(hEncB.2.2 hh).2], hDkB.2 hh, (hSt.2 hh).prfDk32⟩⟩

private theorem decPlug_post_none {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}
    {st : St S} (hSt : StateOK S b maxChal B useChal isHon st) {rem' : ℕ} (hRem : rem' ≤ maxChal) :
    DecPlugPost S b maxChal B isHon st (none, rem', vPrfCache st) :=
  ⟨hRem, fun _ => rfl, Nat.le_succ_of_le hSt.1.prfLen, hSt.1.prfWf, (fun _ h => nomatch h),
    fun hh => ⟨(fun _ h => nomatch h), (hSt.2 hh).prfDk32⟩⟩

private theorem decPlug_post_some {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}
    {st : St S} (hSt : StateOK S b maxChal B useChal isHon st)
    {dk : (drKeyT : PTy).denote} {rem' : ℕ} (hDk : DkOk B isHon dk) (hRem : rem' ≤ maxChal) :
    DecPlugPost S b maxChal B isHon st (some dk, rem', vPrfCache st) :=
  ⟨hRem, (fun h => nomatch h), Nat.le_succ_of_le hSt.1.prfLen, hSt.1.prfWf,
    (fun _ h => Option.some.inj h ▸ hDk.1),
    fun hh => ⟨(fun _ h => Option.some.inj h ▸ hDk.2 hh), (hSt.2 hh).prfDk32⟩⟩

private theorem decPlug_kemDecaps_post {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {isHon : Bool} (hA : PrimAnsBounds A B isHon)
    {S : Setup} {b : QueryBudget} {maxChal : ℕ} {useChal : Bool} {st : St S}
    (hSt : StateOK S b maxChal B useChal isHon st) {Δ : PCtx}
    (stv : Var Δ (hndlStateT S)) (bv : Var Δ spkEntryT) (hv0 : Var Δ hdrT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) (hEqSt : ρ.get stv = st)
    {res : Option (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote}
    (hRes : res ∈ WG A (bindV (qPrim .kemDecaps (.pair (sePqSk (vE bv)) (hdKemCt (vE hv0)))) fun ss? =>
      caseOptV (vE ss?) (.ret (.pair .none (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))) fun ss =>
      bindV (deriveRealHkdfC (wkV d1) (wkV d2) (wkV d3) ss (wkV d4?)) fun dk =>
      .ret (.pair (.some (vE dk)) (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))) ρ) :
    DecPlugPost S b maxChal B isHon st res := by
  obtain ⟨ss?, -, hRes⟩ := mem_gsupp_bindV hRes
  rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨_, _, hS⟩
  · have he := mem_gsupp_ret hN; subst he
    change DecPlugPost S b maxChal B isHon st (none, vRemChal (ρ.get stv), vPrfCache (ρ.get stv))
    rw [hEqSt]; exact decPlug_post_none hSt hSt.1.remLe
  · obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hS
    have he := mem_gsupp_ret hret; subst he
    change DecPlugPost S b maxChal B isHon st (some dk, vRemChal (ρ.get stv), vPrfCache (ρ.get stv))
    rw [hEqSt]; exact decPlug_post_some hSt (mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk) hSt.1.remLe

private theorem kemCcaInitPlug_post {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : St S} (hSt : StateOK S b maxChal B true isHon st) :
    InitPlugOk A S b maxChal B isHon st (kemCcaInitPlug S b) :=
  fun stv buv d1 d2 d3 d4? ρ _ hRes hEqSt _ _ _ _ => by
  dsimp only [kemCcaInitPlug] at hRes
  rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨bHit, hFB, hS⟩
  · exact initPlug_none_post hA hSt stv buv d1 d2 d3 d4? ρ hEqSt hN
  · have hBMem : bHit ∈ vSpks st := by
      simpa [vSpks, stSpks, stKeys, Expr.eval, vE, ActiveProgs.hv, HExt.wk, hEqSt] using mem_of_findB_some hFB
    obtain ⟨bE, hBE, hS⟩ := mem_gsupp_letV_ex hS
    hv_dsimp at hBE; subst hBE
    rcases mem_gsupp_caseOptV hS with ⟨_, hN⟩ | ⟨slot, hFS, hS⟩
    · have he := mem_gsupp_ret hN; subst he; trivial
    · have hSlMem : slot ∈ bHit.2.2.2.2.2 := mem_of_findB_some hFS
      obtain ⟨ct0, hCt0, hS⟩ := mem_gsupp_letV_ex hS
      obtain ⟨_, -, hS⟩ := mem_gsupp_letV_ex hS
      obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hS
      have he := mem_gsupp_ret hret; subst he
      dsimp only [ksCt, Expr.eval, ActiveProgs.hv, HExt.wk, envGet_zero, envGet_succ] at hCt0
      subst hCt0; st_dsimp [InitPlugPost]; rw [hEqSt]
      have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
      have hSlWf := (hSt.1.spksWf bHit hBMem).2.2.2.2.2.2.2.2.2 slot hSlMem
      exact ⟨hSlWf.2.1, hDkB.1, hSt.1.remLe, prfLen_le_send_succ hSt.1, hSt.1.prfWf,
        fun hh => ⟨by rw [(hSt.2 hh).spksCt bHit hBMem slot hSlMem], hDkB.2 hh, (hSt.2 hh).prfDk32⟩⟩

private theorem kemCcaDecPlug_post {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : St S} (hSt : StateOK S b maxChal B true isHon st) :
    DecPlugOk A S b maxChal B isHon st (kemCcaDecPlug S b) :=
  fun stv bv hv0 d1 d2 d3 d4? ρ _ hRes hEqSt _ _ _ _ _ => by
  have hRetNone : ∀ {rem'}, rem' ≤ maxChal → DecPlugPost S b maxChal B isHon st (none, rem', vPrfCache (ρ.get stv)) :=
    fun hR => hEqSt.symm ▸ decPlug_post_none hSt hR
  have hRetSome : ∀ {dk rem'}, DkOk B isHon dk → rem' ≤ maxChal →
      DecPlugPost S b maxChal B isHon st (some dk, rem', vPrfCache (ρ.get stv)) :=
    fun hD hR => hEqSt.symm ▸ decPlug_post_some hSt hD hR
  have hStRem : vRemChal (ρ.get stv) ≤ maxChal := hEqSt.symm ▸ hSt.1.remLe
  dsimp only [kemCcaDecPlug] at hRes
  rcases mem_gsupp_caseOptV hRes with ⟨_, hRes⟩ | ⟨_, _, hRes⟩
  · rcases mem_gsupp_ite_c hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
    · rcases mem_gsupp_ite_c hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
      · obtain ⟨rem', hRem', hRes⟩ := mem_gsupp_letV_ex hRes
        have hRemLe := rem_sub_le hSt.1 hEqSt hRem'
        obtain ⟨ss?, -, hRes⟩ := mem_gsupp_bindV hRes
        rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨_, _, hS⟩
        · rw [mem_gsupp_ret hN]; exact hRetNone hRemLe
        · obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hS
          rw [mem_gsupp_ret hret]; exact hRetSome (mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk) hRemLe
      · rw [mem_gsupp_ret hRes]; exact hRetNone hStRem
    · exact decPlug_kemDecaps_post hA hSt stv bv hv0 d1 d2 d3 d4? ρ hEqSt hRes
  · obtain ⟨_, -, hRes⟩ := mem_gsupp_letV_ex hRes
    obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hRes
    rw [mem_gsupp_ret hret]; exact hRetSome (mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk) hStRem

private def SlotPrfPost (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool) (st : St S)
    (res : (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote) : Prop :=
  DrKeyLenLe B res.1 ∧ res.2.1 ≤ maxChal ∧ res.2.2.length ≤ vSendCnt st + vRecvCnt st + 1 ∧
  (∀ e ∈ res.2.2, PrfWf S b B e) ∧
  (isHon = true → DrKeyLenLe 32 res.1 ∧ ∀ e ∈ res.2.2, DrKeyLenLe 32 e.2.2)

private theorem evalSlotKdfPrfC_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) (hChal : ∀ c x y, A (.inr c) x y → DkOk B isHon y)
    {S : Setup} {b : QueryBudget} {maxChal : ℕ} {st : St S}
    (hSt : StateOK S b maxChal B false isHon st) {Δ : PCtx}
    (stv : Var Δ (hndlStateT S)) (bIdx sMin : Var Δ .nat)
    (randSs d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
    {res : (drKeyT : PTy).denote × ℕ × List prfCacheEntryT.denote}
    (hRes : res ∈ WG A (evalSlotKdfPrfC S b stv bIdx sMin randSs d1 d2 d3 d4?) ρ)
    (hEqSt : ρ.get stv = st) (hBIdx : ρ.get bIdx ≤ activeMSpk S b)
    (hSMin : ρ.get sMin ≤ activeMSend S b) (hD1 : (ρ.get d1).length ≤ B)
    (hD2 : (ρ.get d2).length ≤ B) (hD3 : (ρ.get d3).length ≤ B)
    (hD4 : ∀ x, ρ.get d4? = some x → x.length ≤ B) :
    SlotPrfPost S b maxChal B isHon st res := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hStay : ∀ dk rem', DkOk B isHon dk → rem' ≤ maxChal →
      SlotPrfPost S b maxChal B isHon st (dk, rem', vPrfCache st) :=
    fun _ _ hDk hRem => ⟨hDk.1, hRem, Nat.le_succ_of_le hSt.1.prfLen, hSt.1.prfWf,
      fun hh => ⟨hDk.2 hh, (hSt.2 hh).prfDk32⟩⟩
  have hReal : res ∈ WG A (bindV (deriveRealHkdfC d1 d2 d3 randSs d4?) fun dk =>
        .ret (.pair (vE dk) (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))) ρ →
      SlotPrfPost S b maxChal B isHon st res := fun hR => by
    obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hR
    have he := mem_gsupp_ret hret; subst he; st_dsimp []; rw [hEqSt]
    exact hStay _ _ (mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk) hSt.1.remLe
  dsimp only [evalSlotKdfPrfC] at hRes
  rcases mem_gsupp_ite_c hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
  · rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨_, hFC, hS⟩
    · obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hN
      have he := mem_gsupp_ret hret; subst he; st_dsimp []; rw [hEqSt]
      have hDk32 := mem_gsupp_sampDRKey96 hDk; have hDkB := drKeyLenLe_mono hB32 hDk32
      exact ⟨hDkB, hSt.1.remLe, Nat.succ_le_succ hSt.1.prfLen,
        cons_wf ⟨hBIdx, hSMin, hD1, hD2, hD3, hD4, hDkB⟩ hSt.1.prfWf,
        fun hh => ⟨hDk32, cons_wf hDk32 (hSt.2 hh).prfDk32⟩⟩
    · have he := mem_gsupp_ret hS; subst he; st_dsimp []; rw [hEqSt]
      obtain ⟨eHit, hEMem, hEEq⟩ := mem_of_eFindPrfCache_some hFC
      have hEMem' : eHit ∈ vPrfCache st := by
        simpa [vPrfCache, stPrfCache, stCtrl, Expr.eval, vE, ActiveProgs.hv, HExt.wk, hEqSt] using hEMem
      subst hEEq
      exact hStay _ _ ⟨(hSt.1.prfWf eHit hEMem').2.2.2.2.2.2, fun hh => (hSt.2 hh).prfDk32 eHit hEMem'⟩ hSt.1.remLe
  · rcases mem_gsupp_ite_c hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
    · rcases mem_gsupp_ite_c hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
      · obtain ⟨rem', hRem', hRes⟩ := mem_gsupp_letV_ex hRes
        have hRemLe := rem_sub_le hSt.1 hEqSt hRem'
        obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bindV hRes
        have he := mem_gsupp_ret hret; subst he; st_dsimp []; rw [hEqSt]
        have hDkB : DkOk B isHon dk := by
          rcases mem_gsupp_caseOptV hDk with ⟨_, hQ⟩ | ⟨_, _, hQ⟩ <;> exact hChal _ _ dk (mem_gsupp_query_val hQ)
        exact hStay _ _ hDkB hRemLe
      · exact hReal hRes
    · exact hReal hRes

section HkdfPrfPlugs

attribute [local irreducible] evalSlotKdfPrfC deriveRealHkdfC

private theorem hkdfPrfInitPlug_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) (hChal : ∀ c x y, A (.inr c) x y → DkOk B isHon y)
    {S : Setup} {b : QueryBudget} {maxChal : ℕ} {st : St S} (hSt : StateOK S b maxChal B false isHon st) :
    InitPlugOk A S b maxChal B isHon st (hkdfPrfInitPlug S b) :=
  fun stv buv d1 d2 d3 d4? ρ _ hRes hEqSt hD1 hD2 hD3 hD4 => by
  dsimp only [hkdfPrfInitPlug] at hRes
  rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨bHit, hFB, hS⟩
  · exact initPlug_none_post hA hSt stv buv d1 d2 d3 d4? ρ hEqSt hN
  · have hBMem : bHit ∈ vSpks st := by
      simpa [vSpks, stSpks, stKeys, Expr.eval, vE, ActiveProgs.hv, HExt.wk, hEqSt] using mem_of_findB_some hFB
    obtain ⟨bE, hBE, hS⟩ := mem_gsupp_letV_ex hS
    hv_dsimp at hBE; subst hBE
    rcases mem_gsupp_caseOptV hS with ⟨_, hN⟩ | ⟨slot, hFS, hS⟩
    · have he := mem_gsupp_ret hN; subst he; trivial
    · have hSlMem : slot ∈ bHit.2.2.2.2.2 := mem_of_findB_some hFS
      obtain ⟨ct0, hCt0, hS⟩ := mem_gsupp_letV_ex hS
      dsimp only [Expr.eval, ksCt, vE, ActiveProgs.hv, HExt.wk, envGet_zero] at hCt0; subst hCt0
      rcases mem_gsupp_caseOptV hS with ⟨_, hN⟩ | ⟨slotMin, hFM, hS⟩
      · have he := mem_gsupp_ret hN; subst he; trivial
      · have hMinMem : slotMin ∈ bHit.2.2.2.2.2 := mem_of_eFirstSlot_some hFM
        obtain ⟨bI, hBI, hS⟩ := mem_gsupp_letV_ex hS
        obtain ⟨sM, hSM, hS⟩ := mem_gsupp_letV_ex hS
        obtain ⟨_, -, hS⟩ := mem_gsupp_letV_ex hS
        obtain ⟨evRes, hEv, hret⟩ := mem_gsupp_bindV hS
        have he := mem_gsupp_ret hret; subst he
        st_dsimp [InitPlugPost]
        have hBWf := hSt.1.spksWf bHit hBMem
        have hSlWf := hBWf.2.2.2.2.2.2.2.2.2 slot hSlMem
        have hMinWf := hBWf.2.2.2.2.2.2.2.2.2 slotMin hMinMem
        have hEvP := evalSlotKdfPrfC_post hA hChal hSt _ _ _ _ _ _ _ _ _ hEv
          hEqSt (by rw [hBI]; exact hBWf.2.2.1) (by rw [hSM]; exact hMinWf.1) hD1 hD2 hD3 hD4
        exact ⟨hSlWf.2.1, hEvP.1, hEvP.2.1,
          Nat.add_right_comm (vSendCnt st) 1 (vRecvCnt st) ▸ hEvP.2.2.1, hEvP.2.2.2.1,
          fun hh => ⟨by rw [(hSt.2 hh).spksCt bHit hBMem slot hSlMem], (hEvP.2.2.2.2 hh).1,
            (hEvP.2.2.2.2 hh).2⟩⟩

private theorem hkdfPrfDecPlug_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) (hChal : ∀ c x y, A (.inr c) x y → DkOk B isHon y)
    {S : Setup} {b : QueryBudget} {maxChal : ℕ} {st : St S} (hSt : StateOK S b maxChal B false isHon st) :
    DecPlugOk A S b maxChal B isHon st (hkdfPrfDecPlug S b) :=
  fun stv bv hv0 d1 d2 d3 d4? ρ _ hRes hEqSt hBMem hD1 hD2 hD3 hD4 => by
  dsimp only [hkdfPrfDecPlug] at hRes
  rcases mem_gsupp_caseOptV hRes with ⟨_, hN⟩ | ⟨slotMin, hFM, hS⟩
  · exact decPlug_kemDecaps_post hA hSt stv bv hv0 d1 d2 d3 d4? ρ hEqSt hN
  · obtain ⟨kB, hBIn⟩ := hBMem
    have hMinMem : slotMin ∈ (ρ.get bv).2.2.2.2 := mem_of_eFirstSlot_some hFM
    obtain ⟨bI, hBI, hS⟩ := mem_gsupp_letV_ex hS
    obtain ⟨sM, hSM, hS⟩ := mem_gsupp_letV_ex hS
    obtain ⟨_, -, hS⟩ := mem_gsupp_letV_ex hS
    obtain ⟨⟨evDk, evRem, evCache⟩, hEv, hret⟩ := mem_gsupp_bindV hS
    have he := mem_gsupp_ret hret; subst he
    st_dsimp [DecPlugPost]
    have hBWf := hSt.1.spksWf (kB, ρ.get bv) hBIn
    have hMinWf := hBWf.2.2.2.2.2.2.2.2.2 slotMin hMinMem
    have hEvP := evalSlotKdfPrfC_post hA hChal hSt _ _ _ _ _ _ _ _ _ hEv
      hEqSt (by rw [hBI]; exact hBWf.2.2.1) (by rw [hSM]; exact hMinWf.1) hD1 hD2 hD3 hD4
    exact ⟨hEvP.2.1, (fun hm => nomatch hm), Nat.add_assoc (vSendCnt st) (vRecvCnt st) 1 ▸ hEvP.2.2.1,
      hEvP.2.2.2.1, (fun _ hEq => Option.some.inj hEq ▸ hEvP.1),
      fun hh => ⟨(fun _ hEq => Option.some.inj hEq ▸ (hEvP.2.2.2.2 hh).1), (hEvP.2.2.2.2 hh).2⟩⟩

end HkdfPrfPlugs

private theorem wireEval_wk1 {C : ChallengerOracle} {A B : PTy} {Γ : PCtx} {R : PTy}
    (c : HComp C (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (compRename wkRen1 c) (.cons a (.cons b ρ)) = wireEval c (.cons a ρ) :=
  wireEval_rename c wkRen1 (.cons a ρ) (.cons a (.cons b ρ)) (fun v => by cases v <;> rfl)

/-- Generic `dispatchKeyIndQ` projection onto the 14 arms under `wireEval`. -/
private theorem mem_gsupp_dispatchKeyIndQ {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (S : Setup) {R : PTy} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    {st : St S} (q : KeyIndQuery S) {v : R.denote}
    (hv : v ∈ WG A (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))) :
    let arm {qT} (a : HComp C [qT, hndlStateT S, keyIndQT S] R) (x : qT.denote) :=
      v ∈ WG A a (.cons x (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))
    match q with
    | .initPrin u => arm a1 u
    | .corruptIK u => arm a2 u
    | .genSPK u j => arm a3 (u, j)
    | .genOPK u j o => arm a4 (u, j, o)
    | .initiateOPK u i bu => arm a5 (u, i, bundleV bu)
    | .initiateNoOPK u i bu => arm a6 (u, i, bundleV bu)
    | .acceptOPK k j o hdr => arm a7 (k, j, o, hdrV hdr)
    | .acceptNoOPK k j l hdr => arm a8 (k, j, l, hdrV hdr)
    | .testSession sid => arm a9 (sidV sid)
    | .roQuery sec => arm a10 sec
    | .revealDhSecrets => arm a11 ()
    | .revealSessionKey sid => arm a12 (sidV sid)
    | .registerKey sk => arm a13 sk
    | .revealSpkSk u j => arm a14 (u, j) := by
  cases q <;> (
    dsimp only [WG, dispatchKeyIndQ, wireEval, pqKeyIndCodec, keyIndCodec, keyIndQenc, Expr.eval,
      envGet_zero, envGet_succ] at hv
    try simp only [wireEval_wk1] at hv
    exact hv)

private abbrev genericHandleC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) :
    HComp C [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b useChal) (genOPKArm S b)
    (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
      (fun q => .fst q) (fun q => .snd (.snd q)) initPlug)
    (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
      (fun q => .fst q) (fun q => .snd (.snd q)) initPlug)
    (acceptCoreC S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) decPlug)
    (acceptCoreC S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) decPlug)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b)

private theorem genericHandleC_inv_of {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {useChal isHon : Bool} (hA : PrimAnsBounds A B isHon)
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) {maxChal : ℕ} {st : St S}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (initPlug : InitPlugT C S) (decPlug : DecPlugT C S)
    (hInit : InitPlugOk A S b maxChal B isHon st initPlug)
    (hDec : DecPlugOk A S b maxChal B isHon st decPlug) (q : KeyIndQuery S) {v : CResp S}
    (hv : v ∈ WG A (genericHandleC S b useChal roMode allowRevealDh initPlug decPlug)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))) :
    InvOK S b maxChal B useChal isHon v := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  cases q with
  | initPrin u => exact initPrinArm_inv hA hSt (le_of_lt u.isLt) hD
  | corruptIK _ => exact corruptIKArm_inv hSt hB32 hD
  | genSPK u j => exact genSpkArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt⟩ hD
  | genOPK u j o => exact genOPKArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt, le_of_lt o.isLt⟩ hD
  | initiateOPK _ _ _ => exact initiateCoreC_inv hA true hSt hInit hD
  | initiateNoOPK _ _ _ => exact initiateCoreC_inv hA false hSt hInit hD
  | acceptOPK _ _ o _ =>
      exact acceptCoreC_inv hA true hSt hDec hD fun _ _ hq => by
        dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
        rw [hq]; exact le_of_lt o.isLt
  | acceptNoOPK _ _ l _ =>
      exact acceptCoreC_inv hA false hSt hDec hD fun _ _ hq => by
        dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
        rw [hq]; exact le_of_lt l.isLt
  | testSession _ => exact testSessionArm_inv hSt hD
  | roQuery _ => exact roQueryArm_inv hA roMode hSt hD
  | revealDhSecrets => exact revealDhSecretsArm_inv allowRevealDh hSt hD
  | revealSessionKey _ => exact revealSessionKeyArm_inv hSt hD
  | registerKey _ => exact registerKeyArm_inv hA hSt hD
  | revealSpkSk _ _ => exact revealSpkSkArm_inv hSt hB32 hD

/-- Full `handle` invariant preservation for `hndlKemCcaHandleC` (both native `B = 14563` and
honest `B = 3168`). -/
theorem hndlKemCcaHandleC_inv_of {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {maxChal : ℕ} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B true isHon st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B true isHon v.2 :=
  genericHandleC_inv_of hA S b roMode allowRevealDh hSt (kemCcaInitPlug S b) (kemCcaDecPlug S b)
    (kemCcaInitPlug_post hA hSt) (kemCcaDecPlug_post hA hSt) q hv

/-- Full `handle` invariant preservation for `hndlHkdfPrfHandleC` (both native `B = 14563` and
honest `B = 3168`). -/
theorem hndlHkdfPrfHandleC_inv_of {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon)
    (hChal : ∀ c x y, A (.inr c) x y → DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y))
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {maxChal : ℕ} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B false isHon st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B false isHon v.2 :=
  genericHandleC_inv_of hA S b roMode allowRevealDh hSt (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b)
    (hkdfPrfInitPlug_post hA hChal hSt) (hkdfPrfDecPlug_post hA hChal hSt) q hv

/-! ### 4.1. Concrete Native (`14563`) & Honest (`3168`) Specializations + `reSampC` Transfer -/

private theorem mem_gsupp_bind_iff_loc {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β} {v : β} :
    v ∈ gsupp I A (m >>= k) ↔ ∃ x ∈ gsupp I A m, v ∈ gsupp I A (k x) := by
  refine ⟨mem_gsupp_bind, fun ⟨x, hx, hv⟩ => ?_⟩
  change some v ∈ support (simulateQ (ansGuard I A) (m >>= k)).run
  simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨some x, hx, hv⟩

private theorem gsupp_wireCoins_eq_loc {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure _ =>
      intro _ hy
      cases Set.mem_singleton_iff.mp (by simpa [support_pure] using hy)
      simp [gsupp]
  | query_bind u mx ih =>
      intro y hy
      rw [mem_support_bind_iff] at hy; obtain ⟨v, _, hy'⟩ := hy
      change some y ∈ support (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
          fun z => simulateQ (wireCoins I) (mx z))).run
      rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
      exact ⟨v, by simp [support_liftM], ih v hy'⟩

private theorem gsupp_reSampC_search_eq {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {f : SampFn I} {A : AnsPred I} {α β : Type}
    {fl : α → OracleComp (unifSpec + wireSpec (reSampI I f)) Bool}
    {fr : α → OracleComp (unifSpec + wireSpec I) Bool}
    (hf : ∀ x, gsupp (reSampI I f) (fun g x y => A g x y) (fl x) = gsupp I A (fr x))
    {g : α → β} {nilVal : β}
    (rl : List α → OracleComp (unifSpec + wireSpec (reSampI I f)) β)
    (rr : List α → OracleComp (unifSpec + wireSpec I) β)
    (hNilL : rl [] = pure nilVal) (hNilR : rr [] = pure nilVal)
    (hConsL : ∀ x xs, rl (x :: xs) = fl x >>= fun b => if b then pure (g x) else rl xs)
    (hConsR : ∀ x xs, rr (x :: xs) = fr x >>= fun b => if b then pure (g x) else rr xs)
    (xs : List α) :
    gsupp (reSampI I f) (fun g x y => A g x y) (rl xs) = gsupp I A (rr xs) := by
  induction xs with
  | nil => ext; simp [hNilL, hNilR, gsupp]
  | cons x xs ihxs =>
      ext; rw [hConsL, hConsR]; simp only [mem_gsupp_bind_iff_loc, hf x]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, ihxs];
        simp only [↓reduceIte, gsupp, simulateQ_pure, OptionT.run_pure, support_pure]]

/-- Exact `gsupp` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem gsupp_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) (fun g x y => A g x y) (wireEval (reSampC f c) ρ) =
        gsupp I A (wireEval c ρ) := by
  intro Γ t c
  induction c with
  | ret _ => intro _; ext; simp [reSampC, wireEval, gsupp]
  | query _ _ => intro _; rfl
  | bind _ _ ihc ihk =>
      intro ρ; ext; dsimp only [reSampC, wireEval]; simp only [mem_gsupp_bind_iff_loc, ihc ρ, ihk]
  | ite b _ _ ihc ihd =>
      intro ρ; dsimp only [reSampC, wireEval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs =>
      intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr =>
      intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample s e =>
      intro ρ
      exact (gsupp_wireCoins_eq_loc (reSampI I f) (fun g x y => A g x y) (f s (e.eval ρ))).trans
        ((hsupp s (e.eval ρ)).trans (gsupp_wireCoins_eq_loc I A (I.smp.samp s (e.eval ρ))).symm)
  | iter n e body ih =>
      intro ρ; dsimp only [reSampC, wireEval]
      suffices ∀ k, gsupp (reSampI I f) (fun g x y => A g x y)
            (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) =
          gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) from this n
      intro k; induction k with
      | zero => ext; simp [iterM, gsupp]
      | succ _ ihk =>
          ext; rw [iterM_succ', iterM_succ']; simp only [mem_gsupp_bind_iff_loc, ihk, ih]
  | findM K l _ ih =>
      intro ρ; exact gsupp_reSampC_search_eq (fun x => ih (.cons x ρ)) (g := some) (nilVal := none)
        (findML _) (findML _) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) ((l.eval ρ).take K)
  | anyM K l _ ih =>
      intro ρ; exact gsupp_reSampC_search_eq (fun x => ih (.cons x ρ)) (g := fun _ => true) (nilVal := false)
        (anyML _) (anyML _) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) ((l.eval ρ).take K)
  | mapM K l _ ih =>
      intro ρ; dsimp only [reSampC, wireEval]
      induction (l.eval ρ).take K with
      | nil => ext; simp [mapML, gsupp]
      | cons x _ ihxs =>
          ext; dsimp only [mapML]; simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ), ihxs]
          exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
            and_congr_right fun _ => by simp [gsupp]
  | consumeFirstM K l _ _ ih =>
      intro ρ; dsimp only [reSampC, wireEval]
      induction (l.eval ρ).take K with
      | nil => ext; simp [consumeFirstML, gsupp]
      | cons x _ ihxs =>
          ext; dsimp only [consumeFirstML]; simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ)]
          refine exists_congr fun b => and_congr_right fun _ => ?_
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_gsupp_bind_iff_loc, ihxs]
            exact exists_congr fun _ => and_congr_right fun _ => by simp [gsupp]
          · simp [gsupp]
  | foldM K l z body ih =>
      intro ρ; dsimp only [reSampC, wireEval]
      suffices ∀ xs acc,
          gsupp (reSampI I f) (fun g x y => A g x y)
            (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ))) acc xs) =
          gsupp I A (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) acc xs)
        from this ((l.eval ρ).take K) (z.eval ρ)
      intro xs; induction xs with
      | nil => intro _; ext; simp [foldML, gsupp]
      | cons x _ ihxs =>
          intro acc; ext; dsimp only [foldML]
          simp only [mem_gsupp_bind_iff_loc, ih (.cons x (.cons acc ρ)), ihxs]

/-- Exact `compFitsW` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem compFitsW_reSampC_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc (fun g x y => A g x y) (reSampC f c) ρ ↔
        compFitsW w enc A c ρ := by
  intro Γ t c
  induction c with
  | ret _ | query _ _ => intro _; exact Iff.rfl
  | sample s e => intro ρ; dsimp only [reSampC, compFitsW, reSampI]; rw [hsupp s (e.eval ρ)]
  | bind c _ ihc ihk =>
      intro ρ; dsimp only [reSampC, compFitsW]; rw [ihc ρ, gsupp_reSampC_eq f hsupp A c ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
      intro ρ; dsimp only [reSampC, compFitsW]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs =>
      intro ρ; dsimp only [reSampC, compFitsW]
      cases e.eval ρ <;> [exact and_congr_right fun _ => ihn ρ; exact and_congr_right fun _ => ihs _]
  | caseSum e _ _ ihl ihr =>
      intro ρ; dsimp only [reSampC, compFitsW]
      cases e.eval ρ <;> [exact and_congr_right fun _ => ihl _; exact and_congr_right fun _ => ihr _]
  | iter _ e body ih =>
      intro ρ; dsimp only [reSampC, compFitsW]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => ?_
      rw [show gsupp (reSampI I f) (fun g x y => A g x y) _ = _ from
        by simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.iter j e body) ρ]
      exact forall₂_congr fun a _ => and_congr_right fun _ => ih (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro ρ; dsimp only [reSampC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ih (.cons x ρ)
  | consumeFirstM _ _ _ _ ih =>
      intro ρ; dsimp only [reSampC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun x _ => and_congr_left fun _ => ih (.cons x ρ)
  | foldM _ l z body ih =>
      intro ρ; dsimp only [reSampC, compFitsW]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun j _ => forall₂_congr fun x _ => ?_
      rw [show gsupp (reSampI I f) (fun g x y => A g x y) _ = _ from
        by simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.foldM j l z body) ρ]
      exact forall₂_congr fun acc _ => and_congr_right fun _ => ih (.cons x (.cons acc ρ))

theorem pqBaseSampFn_supp_kemCca {w : ℕ} (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) = support (pqKemCcaIface.smp.samp s x) := fun s x =>
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)

theorem pqBaseSampFn_supp_hkdfPrf {w : ℕ} (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) = support (pqHkdfPrfIface.smp.samp s x) := fun s x =>
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)

theorem hndlKemCcaHandleC_native_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespInv S b 14563 v.1 ∧ HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 v.2 :=
  let h := hndlKemCcaHandleC_inv_of kemCcaNative_primAnsBounds S b roMode allowRevealDh
    ⟨hSt, fun hf => nomatch hf⟩ q hv
  ⟨h.1.1, h.2.1⟩

theorem hndlKemCcaHandleC_honest_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : StateOK S b (hndlKemDecQueryBudget S b) 3168 true true st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface hndlKemCcaHonestAns
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespHonest S b v.1 ∧ StateOK S b (hndlKemDecQueryBudget S b) 3168 true true v.2 :=
  let h := hndlKemCcaHandleC_inv_of kemCcaHonest_primAnsBounds S b roMode allowRevealDh hSt q hv
  ⟨h.1.2 rfl, h.2⟩

theorem hndlHkdfPrfHandleC_native_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespInv S b 14563 v.1 ∧ HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 v.2 :=
  let h := hndlHkdfPrfHandleC_inv_of hkdfPrfNative_primAnsBounds
    (fun _ _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩)
    S b roMode allowRevealDh ⟨hSt, fun hf => nomatch hf⟩ q hv
  ⟨h.1.1, h.2.1⟩

theorem hndlHkdfPrfHandleC_honest_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface hndlHkdfPrfHonestAns
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespHonest S b v.1 ∧ StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true v.2 :=
  let h := hndlHkdfPrfHandleC_inv_of hkdfPrfHonest_primAnsBounds
    (fun c _ ⟨_, _, _⟩ h => by
      cases c <;> (
        dsimp only [hndlHkdfPrfHonestAns, DrKeyLenLe] at h ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩))
    S b roMode allowRevealDh hSt q hv
  ⟨h.1.2 rfl, h.2⟩

theorem gsupp_reSampC_kemCca_eq {w : ℕ} (hw0 : 0 < w) (A : AnsPred pqKemCcaIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqKemCcaIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqKemCcaIface (pqBaseSampFn w hw0)) A
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqKemCcaIface A (wireEval c ρ) :=
  gsupp_reSampC_eq (pqBaseSampFn w hw0) (pqBaseSampFn_supp_kemCca hw0) A c ρ

theorem gsupp_reSampC_hkdfPrf_eq {w : ℕ} (hw0 : 0 < w) (A : AnsPred pqHkdfPrfIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) A
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqHkdfPrfIface A (wireEval c ρ) :=
  gsupp_reSampC_eq (pqBaseSampFn w hw0) (pqBaseSampFn_supp_hkdfPrf hw0) A c ρ

theorem compFitsW_reSampC_kemCca_iff {w : ℕ} (hw0 : 0 < w)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqKemCcaIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqKemCcaIface Γ t) (ρ : Env Γ) :
    compFitsW (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) w enc A
        (reSampC (pqBaseSampFn w hw0) c) ρ ↔
      compFitsW w enc A c ρ :=
  compFitsW_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_supp_kemCca hw0) A c ρ

theorem compFitsW_reSampC_hkdfPrf_iff {w : ℕ} (hw0 : 0 < w)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqHkdfPrfIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) (ρ : Env Γ) :
    compFitsW (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) w enc A
        (reSampC (pqBaseSampFn w hw0) c) ρ ↔
      compFitsW w enc A c ρ :=
  compFitsW_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_supp_hkdfPrf hw0) A c ρ

/-! ### 4.2. Generic Syntactic Sum-Tag Soundness & Query-Matched Tag Theorems -/

/-- Semantic tag predicate along a right-nested sum type `t`. -/
@[expose] def valSumTagOK (allow : ℕ → Bool) :
    ℕ → (t : Ty pqAtomicSig) → t.denote → Prop
  | d, .sum _ _, .inl _ => allow d = true
  | d, .sum _ b, .inr y => valSumTagOK allow (d + 1) b y
  | d, .unit, _ | d, .bool, _ | d, .nat, _ | d, .base _, _
  | d, .prod _ _, _ | d, .opt _, _ | d, .list _, _ | d, .tbl _, _ => allow d = true

@[expose] def nonSumAllow (allow : ℕ → Bool) (d : ℕ) : Ty pqAtomicSig → Bool
  | .sum _ _ => false
  | _ => allow d

private theorem valSumTagOK_of_nonSum {allow : ℕ → Bool} {d : ℕ} {t : Ty pqAtomicSig}
    (x : t.denote) (h : nonSumAllow allow d t = true) :
    valSumTagOK allow d t x := by
  cases t with
  | sum _ _ => simp [nonSumAllow] at h
  | unit | bool | nat | base _ | prod _ _ | opt _ | list _ | tbl _ => exact h

/-- Semantic output-pair tag predicate for unrestricted type `t`. -/
@[expose] def ValOutTagOK (allow : ℕ → Bool) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .prod (.sum a b) _, (r, _) => valSumTagOK allow 0 (.sum a b) r
  | _, _ => True

private theorem valOutTagOK_pair {allow : ℕ → Bool} {a b : Ty pqAtomicSig}
    (x : a.denote) (y : b.denote) (h : valSumTagOK allow 0 a x) :
    ValOutTagOK allow (.prod a b) (x, y) := by
  cases a with
  | sum _ _ => exact h
  | unit | bool | nat | base _ | prod _ _ | opt _ | list _ | tbl _ => trivial

/-- Syntactic expression checker ensuring `e` only builds sum-chain tags satisfying `allow`. -/
@[expose] def exprSumTagOK (allow : ℕ → Bool) :
    ℕ → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | d, _, _, .ite _ a b | d, _, _, .caseOpt _ a b | d, _, _, .caseSum _ a b =>
      exprSumTagOK allow d a && exprSumTagOK allow d b
  | d, _, _, .letE _ b => exprSumTagOK allow d b
  | d, _, _, .inl _ => allow d
  | d, _, _, .inr x => exprSumTagOK allow (d + 1) x
  | d, _, t, _ => nonSumAllow allow d t

theorem exprSumTagOK_sound (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (d : ℕ) (ρ : Env Γ),
      exprSumTagOK allow d e = true → valSumTagOK allow d t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | ite c _ _ _ iha ihb =>
      intro d ρ h; simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases c.eval ρ <;> [exact ihb d ρ h.2; exact iha d ρ h.1]
  | caseOpt o _ _ _ iha ihb =>
      intro d ρ h; simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases o.eval ρ <;> [exact iha d ρ h.1; exact ihb d _ h.2]
  | caseSum s _ _ _ iha ihb =>
      intro d ρ h; simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases s.eval ρ <;> [exact iha d _ h.1; exact ihb d _ h.2]
  | letE _ _ _ ihb => intro d _ h; exact ihb d _ h
  | inl _ => intro _ _ h; exact h
  | inr _ ihx => intro d ρ h; exact ihx (d + 1) ρ h
  | _ => intro _ _ h; exact valSumTagOK_of_nonSum _ h

/-- Syntactic pair-expression checker ensuring `.fst` builds a sum tag satisfying `allow`. -/
@[expose] def exprOutTagOK (allow : ℕ → Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, _, .pair r _ => exprSumTagOK allow 0 r
  | _, _, .ite _ a b | _, _, .caseOpt _ a b | _, _, .caseSum _ a b =>
      exprOutTagOK allow a && exprOutTagOK allow b
  | _, _, .letE _ b => exprOutTagOK allow b
  | _, _, _ => false

theorem exprOutTagOK_sound (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprOutTagOK allow e = true → ValOutTagOK allow t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | pair r _ _ _ => intro ρ h; exact valOutTagOK_pair _ _ (exprSumTagOK_sound allow r 0 ρ h)
  | ite c _ _ _ iha ihb =>
      intro ρ h; simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases c.eval ρ <;> [exact ihb ρ h.2; exact iha ρ h.1]
  | caseOpt o _ _ _ iha ihb =>
      intro ρ h; simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases o.eval ρ <;> [exact iha ρ h.1; exact ihb _ h.2]
  | caseSum s _ _ _ iha ihb =>
      intro ρ h; simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; cases s.eval ρ <;> [exact iha _ h.1; exact ihb _ h.2]
  | letE _ _ _ ihb => intro _ h; exact ihb _ h
  | _ => intro _ h; simp [exprOutTagOK] at h

/-- Syntactic computation checker ensuring every returned `(r, st)` has sum tag in `allow`. -/
@[expose] def compOutTagOK {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (allow : ℕ → Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret e => exprOutTagOK allow e
  | _, _, .bind _ k => compOutTagOK allow k
  | _, _, .ite _ a b | _, _, .caseOpt _ a b | _, _, .caseSum _ a b =>
      compOutTagOK allow a && compOutTagOK allow b
  | _, _, _ => false

theorem compOutTagOK_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compOutTagOK allow c = true →
      ∀ v ∈ gsupp I A (wireEval c ρ), ValOutTagOK allow t v := by
  intro Γ t c
  induction c with
  | ret e => intro ρ h _ hv; rw [mem_gsupp_pure hv]; exact exprOutTagOK_sound allow e ρ h
  | bind _ _ _ ihk =>
      intro ρ h v hv; obtain ⟨x, _, hv'⟩ := mem_gsupp_bind hv; exact ihk (.cons x ρ) h v hv'
  | ite b _ _ ihc ihd =>
      intro ρ h v hv; simp only [compOutTagOK, Bool.and_eq_true] at h; dsimp only [wireEval] at hv
      cases hb : b.eval ρ <;> rw [hb] at hv
      · exact ihd ρ h.2 v (by simpa using hv)
      · exact ihc ρ h.1 v (by simpa using hv)
  | caseOpt o _ _ iha ihb =>
      intro ρ h v hv; simp only [compOutTagOK, Bool.and_eq_true] at h; dsimp only [wireEval] at hv
      cases ho : o.eval ρ <;> (rw [ho] at hv; dsimp only at hv)
      · exact iha ρ h.1 v hv
      · exact ihb _ h.2 v hv
  | caseSum s _ _ iha ihb =>
      intro ρ h v hv; simp only [compOutTagOK, Bool.and_eq_true] at h; dsimp only [wireEval] at hv
      cases hs : s.eval ρ <;> (rw [hs] at hv; dsimp only at hv)
      · exact iha _ h.1 v hv
      · exact ihb _ h.2 v hv
  | _ => intro _ h; simp [compOutTagOK] at h

@[expose] def keyIndAllowFn (allowBig allowDh : Bool) (d : ℕ) : Bool :=
  if d == 4 || d == 5 || d == 6 then allowBig
  else if d == 9 then allowDh
  else true

theorem valSumTagOK_to_hndlRespTagOK {allowBig allowDh : Bool}
    {r : (keyIndRT : Ty pqAtomicSig).denote}
    (h : valSumTagOK (keyIndAllowFn allowBig allowDh) 0 keyIndRT r) :
    HndlRespTagOK allowBig allowDh r := by
  rcases r with ⟨⟩ | _ | _ | _ | _ | _ | _ | ⟨⟩ | _ | _ | _ <;>
    simp only [valSumTagOK, keyIndAllowFn, HndlRespTagOK] at h ⊢ <;> exact h


private theorem respTag_of_comp {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : PCtx} {S : Setup} {allowBig allowDh : Bool}
    {c : HComp C Γ (.prod keyIndRT (hndlStateT S))} {ρ : Env Γ} {v : CResp S}
    (hc : compOutTagOK (keyIndAllowFn allowBig allowDh) c = true) (hv : v ∈ WG A c ρ) :
    HndlRespTagOK allowBig allowDh v.1 :=
  valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A (keyIndAllowFn allowBig allowDh) c ρ hc v hv)

private theorem genericHandleC_respTag {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (S : Setup) (b : QueryBudget) (useChal roMode allowRevealDh : Bool)
    (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) (st : St S) (q : KeyIndQuery S) {v : CResp S}
    (hv : v ∈ WG A (genericHandleC S b useChal roMode allowRevealDh initPlug decPlug)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))) :
    HndlRespTagMatchesQuery q v.1 := by
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  cases q with
  | initPrin _ | corruptIK _ | genOPK _ _ _ | testSession _ | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
      exact respTag_of_comp rfl hD
  | genSPK _ _ => exact respTag_of_comp (by cases useChal <;> rfl) hD
  | roQuery _ => exact respTag_of_comp (by cases roMode <;> rfl) hD
  | revealDhSecrets => exact respTag_of_comp (by cases allowRevealDh <;> rfl) hD

/-- Per-query response-tag match for `hndlKemCcaHandleC` (all 14 arms, arbitrary `AnsPred`). -/
theorem hndlKemCcaHandleC_respTag {A : AnsPred pqKemCcaIface} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (st : (hndlStateT S).denote) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespTagMatchesQuery q v.1 :=
  genericHandleC_respTag S b true roMode allowRevealDh (kemCcaInitPlug S b) (kemCcaDecPlug S b) st q hv

/-- Per-query response-tag match for `hndlHkdfPrfHandleC` (all 14 arms, arbitrary `AnsPred`). -/
theorem hndlHkdfPrfHandleC_respTag {A : AnsPred pqHkdfPrfIface} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (st : (hndlStateT S).denote) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespTagMatchesQuery q v.1 :=
  genericHandleC_respTag S b false roMode allowRevealDh (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b) st q hv

end PlugsAndDispatch

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv
