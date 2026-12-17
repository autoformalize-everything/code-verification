/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted  -- proof-setup: allow-public-import simFullT, keptT, simMirT, simBaseT, and ghostChainT appear in exported shape defs
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import sessSpqrDynKit1600, outerPrimCap, outerSess*, dfSessQueryCodeAll_tight, dfTightChalWeight, sLayPtK, tagQuerySlope, smRTFitsTS, GhostSnapWF, and outerPureHooks appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKit

/-!
# Base `1600`-Factor `SiteD`, Polymorphic Query-Weight & Answer Shapes, & Wide Ghost Snapshots (`OuterDFSimDFSOKBase`)

**Not trusted.** Foundation module shared by `OuterDFSimDFSOK*` (`SESS-ODF-2`) and
`OuterDFSimF8SOK*` (`SESS-ODF-1`):

* **§1 Constants, `renEnv`, & `SessOK.mapM`**:
  forwards `OuterDFSliceInst` budgets (`outerPrimCap`, `outerSess*`), defines `L_honest`, `L_inj`,
  `natCap`, `listCap`, `skCap`, `renEnv`, and `SessOK.mapM`.
* **§2 `1600`-Factor `spqrSiteD1600` & Pure-Op `pureCw1600` Gate**:
  forwards `sessSpqrExtCode_opTableOKSize_1600` / `sessSpqrDynKit1600` from `OuterDFSimBridge` and
  proves `sessPureOpWeight1600_le_of_gate`.
* **§3 Shape-Driven Domain Bit-Length (`tyDomBits`) & Polymorphic `smQueryWeightBound` Bounds**:
  forwards `primTagXQCap_XQ_le_gen` / `tagQuerySlope` / `mkSessQueryCodeAll_cap_prim_XQ_le_exact`
  from `OuterDFDeliverForgeLift`, proves polymorphic `smSessQueryCodeAll_XQ_le_of_sat`, and
  instantiates `dfSessQueryCodeAll_tight_XQ_le_of_sat`.
* **§4 `primAnsShp`, `fig8CrAnsShp`, Shared `.cr`/non-`.cr` Answer Lemmas, & `dfAnsShp`**.
* **§5 Wide `ghostJoinEval_wf_and_fits_wide`, Shared State Shapes, & `smRTFitsTS_none`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec)
open ReductionDsl (AtomicPureOp AtomicSort BV256 B Comp Env Expr GhostStT IdKey Iface Ops PK
  PlainT PtT SMTagDF Sig Ty U32 Var atomicPureOps atomicSessionOps atomicSig bits drRecvChainT
  drSenderChainT fig8CtOfV fig8CtT fig8SmIfaceDF fig8StOfV fig8StT fsRecvStT ghostJoinEval
  ghostPartsT lpubOfV lpubT mapML partyToBool recvResultDec recvResultT smRT smRrDec smRrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  simBaseT simFullT simMirT simRecT)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps OpHooks Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe bits_mono ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  sLay_fig8Ct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm
  spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  fig8SmDFChalPrefix fig8SmDFChalSer fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat grpOpDomSer
  grpOpDomSer_bits length_lt_layEncList mem_layEnc_le_layEncList prefixedFlatSer
  prefixedFlatSer_bits ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13
  samplePtDomSer samplePtDomSer_bits sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits
  sessOpTagBits_eq spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits
  tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFCod_adm_ne_cr)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface sessBaseWireBij
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFAnsFwd fig8DFToQ fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfChalQC_tight_XQ_le
  dfSessQueryCodeAll_tight dfTightChalWeight flatTimeConst_le_upper flatTimeUpper sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smRTFlatConst)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  natLeavesLt_of_layNoNatTag sat_ofCapAndNat_of_layEnc sessExc sessExcB sessLeaf sessLeafCap
  sessLeafLe_of_sat sessLeaf_io_le)

/-! ## §1. Canonical `OuterDFSlice` Constants, `renEnv`, & `SessOK.mapM` -/

export Computational.Proofs.WordRAM.Session.OuterDFSliceInst (
  outerPrimCap outerSessTD outerSessTS outerSessXI outerSessXS)
export Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerSessXF)

/-- Honest wire / `Fig8C` blob byte-length ceiling (`6 * ℓ + 2 ^ 22`, `0 * n` slope). -/
@[expose] def L_honest (ℓ : ℕ) : ℕ := 6 * ℓ + 2 ^ 22

/-- Top-level `.inject` wire blob byte-length ceiling (`n / 9 + L_honest ℓ`, `1 * n` bit slope). -/
@[expose] def L_inj (ℓ n : ℕ) : ℕ := n / 9 + L_honest ℓ

/-- Per-step `.nat` counter ceiling (`2 ^ 60 + j * 25010`, `< 2 ^ 61` for `j ≤ q < 2 ^ 31`). -/
@[expose] def natCap (j : ℕ) : ℕ := 2 ^ 60 + j * 25010

/-- Per-step flat state-list ceiling (`j * (q + 4) + 8`, `< 2 ^ 63` for `j ≤ q < 2 ^ 31`). -/
@[expose] def listCap (q j : ℕ) : ℕ := j * (q + 4) + 8

/-- Invariant `skippedKeys` list ceiling (`2 ^ 28 * (q + 2) + 50000 * q + 25000`, `< 2 ^ 60`). -/
@[expose] def skCap (q : ℕ) : ℕ := 2 ^ 28 * (q + 2) + 50000 * q + 25000

section MapMCombinator

/-- Pull back a runtime environment along `ξ`. -/
@[expose] def renEnv {S : Sig} :
    {Γ : List (Ty S)} → {Δ : List (Ty S)} → (∀ ⦃u⦄, Var Γ u → Var Δ u) → Env Δ → Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, ξ, ρ => .cons (ρ.get (ξ .zero)) (renEnv (fun ⦃_⦄ v => ξ (.succ v)) ρ)

private theorem mem_gsupp_mapML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β} {P : β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∀ y ∈ gsupp I A (f x), P y) →
      ∀ ys ∈ gsupp I A (mapML f xs), ys.length = xs.length ∧ ∀ y ∈ ys, P y
  | [], _, ys, hys => by
      cases mem_gsupp_pure hys
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, hf, ys, hys => by
      dsimp only [mapML] at hys
      obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, hpur⟩ := mem_gsupp_bind hrest
      cases mem_gsupp_pure hpur
      obtain ⟨hlen, hall⟩ :=
        mem_gsupp_mapML (fun a ha => hf a (List.mem_cons_of_mem x ha)) tl htl
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hf x List.mem_cons_self u hy
      · exact hall u hmem

private theorem sum_map_le_mul {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Bounded monadic `mapM` combinator for `SessOK`. -/
theorem SessOK.mapM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop} (K : ℕ) (l : Expr O Γ (.list a))
    (f : Comp O I (a :: Γ) b) (ElemIn : Env Γ → a.denote → Prop)
    (ElemOut : Env Γ → b.denote → Prop) {Bl Bf : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K, ElemIn ρ x)
    (hf : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemIn (envTl ρ') (envHd ρ')) f
      (fun ρ' y => ElemOut (envTl ρ') y) Bf) :
    SessOK w enc A W P (.mapM K l f)
      (fun ρ ys => ys.length = min K (l.eval ρ).length ∧ ∀ y ∈ ys, ElemOut ρ y)
      (Bl + K * Bf) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      hf.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
  post ρ hP hρ ys hys := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    obtain ⟨hlen, hall⟩ := mem_gsupp_mapML (P := fun y => ElemOut ρ y)
      (fun x hx y hy =>
        hf.post (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩ y hy)
      ys hys
    rw [List.length_take] at hlen
    exact ⟨hlen, hall⟩
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX, loopX]
    refine Nat.add_le_add hlw ?_
    have hsum := sum_map_le_mul Bf (fun x => dynX A W f (.cons x ρ)) ((l.eval ρ).take K)
      fun x hx => hf.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩
    have htake := List.length_take_le K (l.eval ρ)
    exact (hsum.trans (Nat.mul_le_mul_left Bf htake)).trans (Nat.mul_comm Bf K).le

end MapMCombinator

/-! ## §2. `1600`-Factor `spqrSiteD1600`, `sessSpqrDynKit1600`, & Pure-Op `pureCw1600` Gate -/

section SpqrSite1600

/-- Run-local `1600`-factor `SiteD` matching `InlineSpqrStateSplit.atomicSpqrStateSplitTbl_bnd0`. -/
@[expose] def spqrSiteD1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw0 : 0 < w) (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
  SiteD.ofSize 1600 1600
    (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6)

export Computational.Proofs.WordRAM.Session.OuterDFSimBridge (
  sessSpqrExtCode_opTableOKSize_1600 sessSpqrDynKit1600)

/-- Pure-operator excess (`min`-gated on `.bytesEq`/`.pbytesEq`, `dom + cod` elsewhere). -/
@[expose] def pureCallExc {ℓ : ℕ} {Pt : Type} (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (p : AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom p)) : ℕ :=
  match p, s with
  | .bytesEq m₁ m₂, s' =>
      min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .pbytesEq m₁ m₂, s' =>
      min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | p', s' =>
      sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp p' s')

/-- Gated `OpHooks` on `atomicPureOps ℓ Pt` (never gating tabled crypto/SPQR codomains). -/
@[expose] def pureGateHooks {ℓ : ℕ} {Pt : Type} (w L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) : OpHooks (atomicPureOps ℓ Pt) where
  opShp := H.opShp
  opIo p s := H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s

/-- Static `1600`-factor per-pure-op charge `1600 * (cost p + opCapL p)` at `(L, G, Nb, K)`. -/
@[expose] def pureCw1600 (ℓ : ℕ) (Pt : Type) (L G Nb K : ℕ) (p : AtomicPureOp) : ℕ :=
  let O := atomicPureOps ℓ Pt
  1600 * (O.cost p + opCapL O (sessLeafCap ℓ L G) Nb K p)

private theorem pureCallExc_zero_of_fits {ℓ : ℕ} {Pt : Type} (w L G Nb K : ℕ) (hw : 0 < w)
    (H : OpHooks (atomicPureOps ℓ Pt)) (p : AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (hf : Fits w (opFitsK * w * ((pureGateHooks w L G Nb K H).opIo p s + 1))) :
    pureCallExc L G Nb K H p s = 0 := by
  have hf' : opFitsK * w * (H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s + 1) < 2 ^ w := hf
  have hk : 1 ≤ opFitsK * w := Nat.mul_pos (by decide) hw
  rcases Nat.eq_zero_or_pos (pureCallExc L G Nb K H p s) with h0 | hpos
  · exact h0
  · exfalso
    have h1 := Nat.le_mul_of_pos_right (2 ^ w) hpos
    have h2 := Nat.le_mul_of_pos_left (H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s + 1) hk
    omega

private theorem blob_min_div_le {L w m₁ m₂ n₁ n₂ s11 s12 s21 s22 : ℕ}
    (hw64 : 64 ≤ w) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hb₁ : (n₁ + m₁ - 1) / m₁ ≤ s11) (he₁ : 9 * n₁ + 1 ≤ s12)
    (hb₂ : (n₂ + m₂ - 1) / m₂ ≤ s21) (he₂ : 9 * n₂ + 1 ≤ s22)
    (hx : min (min (m₁ * s11 - L) (s12 - (9 * L + 1)))
              (min (m₂ * s21 - L) (s22 - (9 * L + 1))) = 0) :
    min n₁ n₂ / w + 1 ≤ (L + 31) / 32 + 1 := by
  have blobLe : ∀ m n s1 s2, 0 < m → (n + m - 1) / m ≤ s1 → 9 * n + 1 ≤ s2 →
      min (m * s1 - L) (s2 - (9 * L + 1)) = 0 → n ≤ L := fun m n s1 s2 hm hb he h => by
    have := Nat.div_add_mod (n + m - 1) m
    have := Nat.mod_lt (n + m - 1) hm
    have := Nat.mul_le_mul_left m hb
    rcases Nat.min_eq_zero_iff.mp h with h1 | h2 <;> omega
  have hminL : min n₁ n₂ ≤ L := by
    rcases Nat.min_eq_zero_iff.mp hx with h1 | h2
    · exact (Nat.min_le_left _ _).trans (blobLe m₁ n₁ s11 s12 hm₁ hb₁ he₁ h1)
    · exact (Nat.min_le_right _ _).trans (blobLe m₂ n₂ s21 s22 hm₂ hb₂ he₂ h2)
  have h1 : min n₁ n₂ / w ≤ L / w := Nat.div_le_div_right hminL
  have h2 : L / w ≤ L / 64 := Nat.div_le_div_left hw64 (by norm_num)
  have h3 : L / 64 ≤ (L + 31) / 32 :=
    (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num)).trans
      (Nat.div_le_div_right (by omega))
  omega

private def isPureBlobEq : AtomicPureOp → Bool
  | .bytesEq _ _ | .pbytesEq _ _ => true
  | _ => false

/-- `1600`-factor site-weight bound on any gated pure operator call (`64 ≤ w`). -/
theorem sessPureOpWeight1600_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (x : ((atomicPureOps ℓ Pt).dom p).denote) (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((pureGateHooks w L G Nb K H).opIo p s + 1))) :
    let o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op := .inl (.inl (.inl (.inl p)))
    1600 * (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).cost o +
      1600 * sessPureOpSz ℓ Pt (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w o x ≤
      pureCw1600 ℓ Pt L G Nb K p := by
  intro o
  have hex := pureCallExc_zero_of_fits w L G Nb K (by omega) H p s hf
  by_cases hbe : isPureBlobEq p = true
  · cases p with
    | bytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        have ha := hx.1.2; rw [aEnc_bytes_length] at ha
        have hb := hx.2.2; rw [aEnc_bytes_length] at hb
        have hdiv := blob_min_div_le hw64 m₁.pos m₂.pos hx.1.1 ha hx.2.1 hb hex
        dsimp only at hdiv
        change 1600 * (atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) +
          1600 * (min a.length b.length / w + 1) ≤
          1600 * ((atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) +
            (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | pbytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        have ha := hx.1.2; rw [aEnc_pbytes_length] at ha
        have hb := hx.2.2; rw [aEnc_pbytes_length] at hb
        have hdiv := blob_min_div_le hw64 m₁.pos m₂.pos hx.1.1 ha hx.2.1 hb hex
        dsimp only at hdiv
        change 1600 * (atomicPureOps ℓ Pt).cost (.pbytesEq m₁ m₂) +
          1600 * (min a.length b.length / w + 1) ≤
          1600 * ((atomicPureOps ℓ Pt).cost (.pbytesEq m₁ m₂) +
            (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | _ => exact Bool.noConfusion hbe
  · have hEq : pureCallExc L G Nb K H p s =
        sessExc L G Nb K _ s + sessExc L G Nb K _ (H.opShp p s) := by
      cases p <;> first | exact absurd rfl hbe | rfl
    rw [hEq] at hex
    have hCall : CallLe (O := atomicPureOps ℓ Pt) (sessLeaf ℓ L G) Nb K p x :=
      ⟨sessLeafLe_of_sat L G Nb K _ s x hx (by omega),
       sessLeafLe_of_sat L G Nb K _ _ _ (hH p s x hx).1 (by omega)⟩
    have hio := ioW_le_opCapL (O := atomicPureOps ℓ Pt) (sessLeaf_io_le ℓ L G) p x hCall
    have hsz := sessPureOpSz_le_ioW (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw64 o x
    change 1600 * (atomicPureOps ℓ Pt).cost p + 1600 * sessPureOpSz ℓ Pt w o x ≤
      1600 * ((atomicPureOps ℓ Pt).cost p +
        opCapL (atomicPureOps ℓ Pt) (sessLeafCap ℓ L G) Nb K p)
    have hioEq : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).ioW o x =
        (atomicPureOps ℓ Pt).ioW p x := rfl
    rw [hioEq] at hsz
    omega

end SpqrSite1600

/-! ## §3. Shape-Driven `tyDomBits` & Polymorphic `smQueryWeightBound` Bounds -/

section QueryBounds

/-- Exact `sLayPt` bit-length upper bound extracted directly from `Sat (aEnc ℓ Pt) t sh x`. -/
@[expose] def tyDomBits {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, s => 2 * bits (show ℕ from s) + 2
  | .base _, s => (show ℕ × ℕ from s).2
  | .opt t, s => 1 + tyDomBits t s
  | .prod t u, s => tyDomBits t s.1 + tyDomBits u s.2
  | .sum t u, s => 1 + max (tyDomBits t s.1) (tyDomBits u s.2)
  | .list t, s => (show ℕ from s.1) * (1 + tyDomBits t s.2) + 1
  | .tbl _, _ => 0

private theorem layEncList_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {t : Ty (atomicSig ℓ Pt)}
    (L : Native.Layout.Lay t) (c : ℕ) :
    ∀ xs : List t.denote, (∀ x ∈ xs, (layEnc (aEnc ℓ Pt) L x).length ≤ c) →
      (layEncList (aEnc ℓ Pt) L xs).length ≤ xs.length * (1 + c) + 1
  | [], _ => by simp [layEncList]
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := layEncList_len_le L c l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [layEncList, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at hl ⊢
      omega

theorem layEnc_len_le_tyDomBits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (sh : Shp t) (x : t.denote),
      Sat (aEnc ℓ Pt) t sh x → (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) x).length ≤ tyDomBits t sh
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, _, none, _ => by
      simp [sLayPt, layEnc, tyDomBits]
  | .nat, h, sh, x, hx => by
      rw [sLayPt_layEnc .nat h x]
      have h1 := encode_nat_length_le x
      have h2 := bits_mono (show (x : ℕ) ≤ (show ℕ from sh) from hx)
      change (BitCodec.encode x).length ≤ 2 * bits (show ℕ from sh) + 2; omega
  | .base _, _, _, _, hx => by simpa [sLayPt, layEnc, tyDomBits] using hx.2
  | .opt t, h, sh, some a, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have := layEnc_len_le_tyDomBits t h sh a hx; omega
  | .prod t u, h, sh, (a, b), hx => by
      simp only [sLayPt, layEnc, List.length_append, tyDomBits]
      exact Nat.add_le_add (layEnc_len_le_tyDomBits t h.1 sh.1 a hx.1)
        (layEnc_len_le_tyDomBits u h.2 sh.2 b hx.2)
  | .sum t _, h, sh, .inl a, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have := layEnc_len_le_tyDomBits t h.1 sh.1 a hx; omega
  | .sum _ u, h, sh, .inr b, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have := layEnc_len_le_tyDomBits u h.2 sh.2 b hx; omega
  | .list t, h, sh, xs, hx => by
      simp only [sLayPt, layEnc, tyDomBits]
      exact (layEncList_len_le (sLayPt ℓ Pt t h) (tyDomBits t sh.2) xs
        (fun a ha => layEnc_len_le_tyDomBits t h sh.2 a (hx.2 a ha))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx.1) 1)
  | .tbl _, h, _, _, _ => h.elim

export Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (
  primTagXQCap_XQ_le_gen tagQuerySlope mkSessQueryCodeAll_cap_prim_XQ_le_exact)

theorem dom_noTbl_of_primTag_poly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) :
    ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).NoTbl := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  all_goals cases o <;> trivial

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  have go : ∀ (xs : List α) (acc : ℕ), List.findIdx.go (· == a) xs acc ≤ acc + xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp [List.findIdx.go]
    | cons x tl ih =>
        intro acc; simp only [List.findIdx.go, List.length_cons]
        split_ifs
        · omega
        · have := ih (acc + 1); omega
  simpa [List.idxOf, List.findIdx] using go l 0

@[expose] def opHmacTagExtra : SessOp → ℕ
  | .sym (.hmacSha256Op m) => 2 * bits m.1
  | _ => 0

theorem sessOpTagBits_len_le (op : SessOp) :
    ([false] ++ sessOpTagBits op).length ≤ 24 + opHmacTagExtra op := by
  rw [List.length_append, List.length_singleton, sessOpTagBits_eq]
  have hb4 : ∀ n : ℕ, n < 16 → (BitCodec.encode n).length ≤ 10 := fun n hn => by
    have := encode_nat_length_le n
    have := bits_mono (by omega : n ≤ 15)
    have : bits 15 = 4 := by decide
    omega
  have hpair : ∀ k i, k < 16 → i < 16 →
      1 + (BitCodec.encode k ++ BitCodec.encode i).length ≤ 24 := fun k i hk hi => by
    rw [List.length_append]; have := hb4 k hk; have := hb4 i hi; omega
  rcases op with o | o | o | _ | _ | o | _
  · cases o with
    | hmacSha256Op m =>
        have := encode_nat_length_le m.1; have := hb4 0 (by decide)
        change 1 + (BitCodec.encode (0 : ℕ) ++
          (BitCodec.encode (0 : ℕ) ++ BitCodec.encode m.1)).length ≤ 24 + 2 * bits m.1
        simp only [List.length_append]; omega
    | _ => exact hpair 0 _ (by decide) (by decide)
  · have := idxOf_le_length o grpOpList; have : grpOpList.length = 8 := rfl
    exact hpair 1 (grpOpList.idxOf o) (by decide) (by omega)
  · have := idxOf_le_length o spqrOpList; have : spqrOpList.length = 12 := rfl
    exact hpair 2 (spqrOpList.idxOf o) (by decide) (by omega)
  · have := hb4 3 (by decide); change 1 + (BitCodec.encode (3 : ℕ)).length ≤ 24 + 0; omega
  · have := hb4 4 (by decide); change 1 + (BitCodec.encode (4 : ℕ)).length ≤ 24 + 0; omega
  · have := idxOf_le_length o curveOpList; have : curveOpList.length = 2 := rfl
    exact hpair 5 (curveOpList.idxOf o) (by decide) (by omega)
  · have := hb4 6 (by decide); change 1 + (BitCodec.encode (6 : ℕ)).length ≤ 24 + 0; omega

/-- Polymorphic extra wire-tag bit allowance for `.hmacSha256Op m` (`0` on all other tags). -/
@[expose] def tagHmacBitsPoly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))), _⟩ => 2 * bits m.1
  | _ => 0

/-- Extra wire-tag bit allowance for `.hmacSha256Op m` on `Fig8DFG Pt ℓ`. -/
abbrev tagHmacBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag → ℕ :=
  tagHmacBitsPoly (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt)

private theorem sessDomSer_bits_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (op : SessOp) (hop : sessOpFlat op = true) (x : (sessDomTy ℓ Pt op).denote) :
    ((sessDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] op hop).bits x).length ≤
      24 + opHmacTagExtra op + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sessDomTy ℓ Pt op)
        (tyFlat_noTbl _ (sessDom_tyFlat op hop))) x).length := by
  rw [sessDomSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
  exact Nat.add_le_add_right (sessOpTagBits_len_le op) _

@[expose] def primHmacTagExtraPoly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) : ℕ :=
  match g₁.1 with
  | .inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))) => 2 * bits m.1
  | _ => 0

section PolyQueryLenAndWeight

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sEnc" => aEnc ℓ Pt

theorem toQ_prim_encode_len_le_poly [OracleRangeCodec W] [BitCodec W.Domain]
    (hI : WireBij W I)
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
    (qbits : ℕ) (x : ((sBaseI).dom (.inl g₁)).denote)
    (hx : (layEnc sEnc (sLayPt ℓ Pt _ (dom_noTbl_of_primTag_poly (I := I) g₁)) x).length ≤ qbits) :
    (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x)).length ≤
      24 + primHmacTagExtraPoly g₁ + qbits := by
  have flatOf := fun (op : SessOp) (hop : sessOpFlat op = true) (y : (sessDomTy ℓ Pt op).denote)
      (hlay : (layEnc sEnc (sLayPt ℓ Pt _ (tyFlat_noTbl _ (sessDom_tyFlat op hop))) y).length ≤ qbits)
      {bs : List Bool} (hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] op hop).bits y = bs) =>
    hb ▸ (sessDomSer_bits_len_le op hop y).trans (Nat.add_le_add_left hlay _)
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; exact flatOf .ptEnc rfl x hx (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x)
  · have htag : opHmacTagExtra (.sym o) = primHmacTagExtraPoly (W := W) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩ := by cases o <;> rfl
    exact htag ▸ flatOf (.sym o) rfl x hx (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o x)
  · exact flatOf (.grp o) rfl x hx (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o x)
  · cases o; exact flatOf .ptDec rfl x hx (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x)
  · cases o with
    | decEncCheck =>
        exact flatOf (.curve .decEncCheck) rfl x hx
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .decEncCheck x)
    | checkRatchetKeyOnCurve =>
        exact flatOf (.curve .checkRatchetKeyOnCurve) rfl x hx
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .checkRatchetKeyOnCurve x)
  · by_cases ho : spqrOpFlat o = true
    · exact flatOf (.spqr o) ho x hx (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o ho x)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      let gAdd : (sBaseI).Tag := .inl ⟨.inr .spqrChainAddEpoch, h⟩
      have hnt := dom_noTbl_of_primTag_poly (I := I) ⟨.inr .spqrChainAddEpoch, h⟩
      have heq : BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x) =
          [false] ++ sessOpTagBits (.spqr .spqrChainAddEpoch) ++
            ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).bitCodec hnt).encode x := rfl
      have hlay := (sLayPt_layEnc (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) hnt x).symm
      change (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x)).length ≤ _
      rw [heq, hlay, List.length_append]
      exact Nat.add_le_add (sessOpTagBits_len_le (.spqr .spqrChainAddEpoch)) hx

theorem toQ_samplePt_encode_len_le_poly [OracleRangeCodec W] [BitCodec W.Domain]
    (hI : WireBij W I) (g₂ : { s // (ptStbl ℓ Pt W I s).isSome = true })
    (sh : Shp ((sBaseI).dom (.inr (.inl g₂)))) (x : ((sBaseI).dom (.inr (.inl g₂))).denote)
    (hx : Sat sEnc _ sh x) :
    (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x)).length ≤
      24 + 0 + tyDomBits _ sh := by
  rcases g₂ with ⟨_ | _ | (_ | _ | _ | _), h⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · have hlay := layEnc_len_le_tyDomBits .unit trivial sh x hx
    have hb : (samplePtDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false]).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inr (.inl ⟨.base .pt, h⟩)) x) :=
      samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x
    rw [← hb]
    exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) .samplePt rfl x).trans
      (Nat.add_le_add_left hlay 24)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- Generic wire-length bound `≤ 24 + tyDomBits t sh` for any flat challenger serializer built via
`prefixedFlatSer`. -/
theorem prefixedChalSer_encode_len_le (pfx : List Bool) (hpfx : pfx.length ≤ 24)
    (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true) (sh : Shp t) (x : t.denote)
    (hx : Sat sEnc t sh x) {bs : List Bool}
    (hb : (prefixedFlatSer (w := 64) regQ_ge13 pfx t hf).bits x = bs) :
    bs.length ≤ 24 + tyDomBits t sh := by
  rw [← hb, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
  exact Nat.add_le_add hpfx (layEnc_len_le_tyDomBits t (tyFlat_noTbl t hf) sh x hx)

omit [BitCodec Pt] in
/-- Polymorphic shape-driven `XQ + 6` bound shared by `dfQueryWeightBound` and `f8QueryWeightBound`. -/
@[expose] def smQueryWeightBound (w : ℕ) (capPrimOf : (sBaseI).Tag → ℕ) (chalWeight : I.Tag → ℕ)
    (g : (sBaseI).Tag) (sh : Shp ((sBaseI).dom g)) : ℕ :=
  let tb := tyDomBits ((sBaseI).dom g) sh
  let hb := tagHmacBitsPoly g
  match g with
  | .inr (.inr g₀) => 97 * (24 + hb + tb) + chalWeight g₀
  | .inl ⟨.inr .spqrChainAddEpoch, h⟩ =>
      let K_cod := sLayPtK ((sBaseI).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      4097 * (24 + hb + tb) + (K_cod + 2) * capPrimOf (.inl ⟨.inr .spqrChainAddEpoch, h⟩) +
        K_cod + w + 33000
  | g' =>
      let K_cod := sLayPtK ((sBaseI).cod g')
      97 * (24 + hb + tb) + (K_cod + 2) * capPrimOf g' + K_cod + w + 33000

/-- Polymorphic shape-driven `XQ + 6 ≤ smQueryWeightBound` theorem shared by `DF` and `F8`. -/
theorem smSessQueryCodeAll_XQ_le_of_sat [OracleRangeCodec W] [BitCodec W.Domain]
    (hI : WireBij W I) (w : ℕ) (capPrimOf : (sBaseI).Tag → ℕ) (chalWeight : I.Tag → ℕ)
    (qc : QueryCode sBaseI)
    (hPrimXQ : ∀ g, (∀ g₀, g ≠ .inr (.inr g₀)) → ∀ x,
      let K_cod := sLayPtK ((sBaseI).cod g)
      let qlen := (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length
      qc.XQ g x + 6 ≤ tagQuerySlope g * qlen + (K_cod + 2) * capPrimOf g + K_cod + w + 33000)
    (hChalXQ : ∀ g₀ x, qc.XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length +
        chalWeight g₀)
    (hChalLen : ∀ g₀ sh x, Sat sEnc (I.dom g₀) sh x →
      (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length ≤
        24 + tyDomBits (I.dom g₀) sh)
    (g : (sBaseI).Tag) (sh : Shp ((sBaseI).dom g)) (x : ((sBaseI).dom g).denote) (hx : Sat sEnc _ sh x) :
    qc.XQ g x + 6 ≤ smQueryWeightBound w capPrimOf chalWeight g sh := by
  have hqlen : (BitCodec.encode
      ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length ≤
      24 + tagHmacBitsPoly g + tyDomBits ((sBaseI).dom g) sh := by
    rcases g with g₁ | (g₂ | g₀)
    · have hq := toQ_prim_encode_len_le_poly hI g₁ _ x
        (layEnc_len_le_tyDomBits _ (dom_noTbl_of_primTag_poly g₁) sh x hx)
      have htag : primHmacTagExtraPoly g₁ = tagHmacBitsPoly (I := I) (.inl g₁) := by
        rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
        · exact nomatch h
        all_goals (try cases o) <;> rfl
      rwa [htag] at hq
    · exact toQ_samplePt_encode_len_le_poly hI g₂ sh x hx
    · exact hChalLen g₀ sh x hx
  by_cases hchal : ∃ g₀, g = .inr (.inr g₀)
  · obtain ⟨g₀, rfl⟩ := hchal
    have hc := hChalXQ g₀ x
    have hm := Nat.mul_le_mul_left 97 hqlen
    dsimp only [smQueryWeightBound]
    exact hc.trans (Nat.add_le_add_right hm _)
  · have hprim : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => hchal ⟨g₀, hg⟩
    have hp := hPrimXQ g hprim x
    dsimp only at hp
    by_cases hadd : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
    · obtain ⟨h, rfl⟩ := hadd
      have hS : tagQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 4097 := rfl
      rw [hS] at hp
      have hm := Nat.mul_le_mul_left 4097 hqlen
      dsimp only [smQueryWeightBound]
      exact hp.trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hm _) _) _) _)
    · have hadd' : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩ := fun h hg => hadd ⟨h, hg⟩
      have hEq : tagQuerySlope g = 97 ∧
          smQueryWeightBound w capPrimOf chalWeight g sh =
            97 * (24 + tagHmacBitsPoly g + tyDomBits ((sBaseI).dom g) sh) +
              (sLayPtK ((sBaseI).cod g) + 2) * capPrimOf g + sLayPtK ((sBaseI).cod g) + w + 33000 := by
        rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (g₂ | g₀)
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · cases o <;> first | exact (hadd' h rfl).elim | exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact (hprim g₀ rfl).elim
      rw [hEq.1] at hp; rw [hEq.2]
      have hm := Nat.mul_le_mul_left 97 hqlen
      exact hp.trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hm _) _) _) _)

end PolyQueryLenAndWeight

/-- Exact shape-driven `XQ + 6` bound for `dfSessQueryCodeAll_tight` at tag `g` and shape `sh`. -/
abbrev dfQueryWeightBound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).dom g)) : ℕ :=
  smQueryWeightBound w (fun _ => capPrim) (dfTightChalWeight w capTag) g sh

theorem dfSessQueryCodeAll_tight_XQ_le_of_sat {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).dom g))
    (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).dom g).denote)
    (hx : Sat (aEnc ℓ Pt) _ sh x) :
    (dfSessQueryCodeAll_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 capPrim capTag capNat).XQ g x + 6 ≤
      dfQueryWeightBound w capPrim capTag g sh :=
  smSessQueryCodeAll_XQ_le_of_sat (fig8SmDFWireBij ℓ Pt) w (fun _ => capPrim)
    (dfTightChalWeight w capTag) _
    (fun g' hprim x' => mkSessQueryCodeAll_cap_prim_XQ_le_exact (cap := capPrim)
      (fig8SmDFWireBij ℓ Pt) hw0 (OuterDFDeliverForgeLift.dfChalQC_tight w hw0 capTag capNat)
      g' hprim x')
    (fun g₀ x' => dfChalQC_tight_XQ_le (capNat := capNat) hw0 hw192 capTag g₀ x')
    (fun g₀ sh' x' hx' => prefixedChalSer_encode_len_le ([true] ++ fig8SmDFChalPrefix g₀)
      (by cases g₀ <;> decide) _ (fig8SmDFDom_tyFlat g₀) sh' x' hx'
      (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x'))
    g sh x hx

end QueryBounds

/-! ## §4. `primAnsShp`, `fig8CrAnsShp`, Shared `.cr`/non-`.cr` Answer Lemmas, & `dfAnsShp` -/

section AnswerShapes

/-- Exact intrinsic shape on fixed base sorts and `capBits`-bounded shape on variable sorts. -/
@[expose] def primBaseShp (ℓ capBits : ℕ) : AtomicSort → ℕ × ℕ
  | .pu32 | .u32 => (1, 32)
  | .u8 => (1, 8)
  | .u64 => (1, 64)
  | .bv128 => (1, 128)
  | .bv256 => (1, 256)
  | .bv512 => (2, 512)
  | .pk | .idKey => (2, 256)
  | .pt => (1, 768)
  | .plain => (ℓ / 32 + 1, 8 * ℓ)
  | .bytes _ | .pbytes _ => (capBits / 9 + 1, capBits)
  | .fin _ | .ghostSt | .binSt => (capBits + 2, capBits)

/-- Tight shape for `adm` primitive/challenger answers (`|layEnc v| ≤ capBits`, `.nat ≤ capNat`). -/
@[expose] def primAnsShp (ℓ : ℕ) {Pt : Type} (capBits capNat : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base b => primBaseShp ℓ capBits b
  | .unit | .bool => ()
  | .nat => capNat
  | .opt t | .tbl t => primAnsShp ℓ capBits capNat t
  | .prod t u | .sum t u => (primAnsShp ℓ capBits capNat t, primAnsShp ℓ capBits capNat u)
  | .list t => (capBits, primAnsShp ℓ capBits capNat t)

theorem caps_primAnsShp {ℓ w capBits capNat : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hb : Fits w capBits) (hn : Fits w capNat) :
    ∀ t : Ty (atomicSig ℓ Pt), Caps w t (primAnsShp ℓ capBits capNat t)
  | .base b => by
      have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      cases b <;> dsimp only [Caps, primAnsShp, primBaseShp] <;>
        first | exact hb | exact lt_of_lt_of_le (by omega) h2pow
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => caps_primAnsShp hw64 hℓ hb hn t
  | .prod t u | .sum t u =>
      ⟨caps_primAnsShp hw64 hℓ hb hn t, caps_primAnsShp hw64 hℓ hb hn u⟩
  | .list t => ⟨hb, caps_primAnsShp hw64 hℓ hb hn t⟩

private theorem bytes_blocks_le_of_enc {m len capBits : ℕ} (hm : 0 < m)
    (hlen : 9 * len + 1 ≤ capBits) : (len + m - 1) / m ≤ capBits / 9 + 1 := by
  have hv : len ≤ capBits / 9 := by omega
  have hle : (len + m - 1) / m ≤ len :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2
      (by rw [Nat.succ_mul]; have := Nat.mul_le_mul_left len hm; omega))
  omega

theorem sat_primAnsShp_of_layEnc {ℓ capBits capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (v : t.denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length ≤ capBits →
      NatLeavesLt (capNat + 1) t v →
      Sat (aEnc ℓ Pt) t (primAnsShp ℓ capBits capNat t) v
  | .base b, ha, v, hlen, _ => by
      simp only [sLayPt, layEnc] at hlen
      cases b with
      | pu32 => exact ⟨le_rfl, by change (BitCodec.encode v.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
      | u8 | u32 | u64 | bv128 | bv256 | bv512 =>
          dsimp only [primAnsShp, primBaseShp, Sat, aEnc]; exact ⟨le_rfl, by rw [encode_bv_length]⟩
      | pk => exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [pk_len]⟩
      | idKey => exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_identityKey_len]⟩
      | pt => exact ⟨le_rfl, hPt v⟩
      | plain => exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | bytes m =>
          dsimp only [primAnsShp, primBaseShp, Sat, atomicSig, AtomicSort.blocks]
          rw [aEnc_bytes_length] at hlen ⊢
          exact ⟨bytes_blocks_le_of_enc m.pos hlen, hlen⟩
      | pbytes m =>
          dsimp only [primAnsShp, primBaseShp, Sat, atomicSig, AtomicSort.blocks]
          rw [aEnc_pbytes_length] at hlen ⊢
          exact ⟨bytes_blocks_le_of_enc m.pos hlen, hlen⟩
      | fin k =>
          exact sat_ofCapAndNat_of_layEnc (ℓ := ℓ) (Pt := Pt) (capBits := capBits)
            (capNat := capNat) (.base (.fin k)) ha v (by simpa [sLayPt, layEnc] using hlen) trivial
      | ghostSt | binSt => simp [adm, Native.SessLay.aFrame] at ha
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, _, _, _, hnl => Nat.lt_succ_iff.mp hnl
  | .opt t, ha, some a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt t ha a (Nat.le_of_succ_le hlen) hnl
  | .prod t u, ha, (a, b), hlen, hnl => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layEnc, List.length_append] at hlen
      exact ⟨sat_primAnsShp_of_layEnc hPt t hat a (by omega) hnl.1,
             sat_primAnsShp_of_layEnc hPt u hau b (by omega) hnl.2⟩
  | .sum t _, ha, .inl a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt t (Bool.and_eq_true_iff.1 ha).1 a
        (Nat.le_of_succ_le hlen) hnl
  | .sum _ u, ha, .inr b, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt u (Bool.and_eq_true_iff.1 ha).2 b
        (Nat.le_of_succ_le hlen) hnl
  | .list t, ha, l, hlen, hnl => by
      simp only [sLayPt, layEnc] at hlen
      refine ⟨(Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l)).trans hlen,
        fun x hx => sat_primAnsShp_of_layEnc hPt t ha x
          ((mem_layEnc_le_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l x hx).trans hlen) (hnl x hx)⟩
  | .tbl _, ha, _, _, _ => (adm_noTbl _ ha).elim

/-- Shape for `.cr` (`Option fig8StT`) answers under `dfChalAnsA_at` / `fig8ChalAnsA_at`. -/
@[expose] def fig8CrAnsShp (capCr capNat : ℕ) {ℓ : ℕ} {Pt : Type} :
    Shp (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) :=
  ((), ((1, 256), (((1, 256), capNat), (((1, 256), (capNat, (capCr, (capNat, (1, 256))))),
    (((1, 768), (1, 256)), ((1, 768), capNat))))))

theorem caps_fig8CrAnsShp {ℓ w capCr capNat : ℕ} {Pt : Type} (hw64 : 64 ≤ w)
    (hcapCr : Fits w capCr) (hcapNat : Fits w capNat) :
    Caps w (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8CrAnsShp capCr capNat) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h256 : Fits w 256 := lt_of_lt_of_le (by decide) h2pow
  have h768 : Fits w 768 := lt_of_lt_of_le (by decide) h2pow
  exact ⟨trivial, h256, ⟨h256, hcapNat⟩, ⟨h256, hcapNat, hcapCr, hcapNat, h256⟩,
    ⟨h768, h256⟩, h768, hcapNat⟩

/-- Per-tag answer shape table on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
@[expose] def dfAnsShp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) →
      Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod g)
  | .inl g₁ =>
      primAnsShp ℓ capPrim 0 ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁))
  | .inr (.inl g₂) =>
      primAnsShp ℓ capPrim 0 ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).cod (.inr (.inl g₂)))
  | .inr (.inr .cr) => fig8CrAnsShp (capTag .cr) capNat
  | .inr (.inr g₀) => primAnsShp ℓ (capTag g₀) capNat ((fig8SmIfaceDF ℓ Pt).cod g₀)

section AnsProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem caps_dfAnsShp {capPrim capNat : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hcapPrim : Fits w capPrim) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) :
    Caps w _ (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) := by
  rcases g with g₁ | (g₂ | g₀)
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · cases g₀ with
    | cr => exact caps_fig8CrAnsShp hw64 (hcapTag .cr) hcapNat
    | tr | ch | dl | ij | df => exact caps_primAnsShp hw64 hℓ (hcapTag _) hcapNat _

theorem prim_cod_adm_and_noNat_poly {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote)
    (y : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)).denote) :
    ∃ ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)) = true,
      (layEnc sEnc (sLayPt ℓ Pt _ (adm_noTbl _ ha)) y).length =
        (primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd (.inl g₁) x y)).length ∧
      NatLeavesLt 1 _ y := by
  rcases g₁ with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (o | o))) | o, h⟩
  · exact nomatch h
  · refine ⟨rfl, ?_, natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt PK trivial) rfl y⟩
    rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl
  · refine ⟨symCod_adm o, ?_,
        natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (symCod_adm o)))
          (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicSymOp.cod ℓ Pt o).denote := y
    change (layEnc sEnc (sLayPt ℓ Pt _ (adm_noTbl _ (symCod_adm o))) y').length = _
    rw [sLayPt_layEnc_eq_sLay, symCod_layEnc]; rfl
  · refine ⟨grpCod_adm o, ?_,
        natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (grpCod_adm o)))
          (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicGroupOp.cod ℓ Pt o).denote := y
    change (layEnc sEnc (sLayPt ℓ Pt _ (adm_noTbl _ (grpCod_adm o))) y').length = _
    rw [sLayPt_layEnc_eq_sLay, grpCod_layEnc]; rfl
  · refine ⟨rfl, ?_, natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt (.opt PtT) trivial) rfl y⟩
    rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl
  · refine ⟨rfl, ?_, trivial⟩; rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl
  · refine ⟨rfl, ?_, trivial⟩; rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; rfl
  · refine ⟨spqrCod_adm o, ?_,
        natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (spqrCod_adm o)))
          (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o).denote := y
    change (layEnc sEnc (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm o))) y').length = _
    rw [sLayPt_layEnc_eq_sLay, spqrCod_layEnc]; rfl

private theorem len_le_flatMap_cons_true {α : Type} [BitCodec α] :
    ∀ xs : List α, xs.length ≤ (xs.flatMap fun p => true :: BitCodec.encode p).length
  | [] => Nat.zero_le _
  | _ :: l => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := len_le_flatMap_cons_true l; omega

private theorem mem_len_le_flatMap {α : Type} (f : α → List Bool) (a : α) :
    ∀ xs : List α, a ∈ xs → (f a).length ≤ (xs.flatMap f).length
  | [], h => absurd h List.not_mem_nil
  | _ :: l, h => by
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_add_right _ _
      · exact (mem_len_le_flatMap f a l hm).trans (Nat.le_add_left _ _)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cr_vr_list_len_le_encode
    (st : CryptoGames.SM.Construction.PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      Pt (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)))
    {k : ℕ} (hk : k ≤ st.tcur)
    {rs : CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)}
    (hrs : st.vR k = some rs) :
    rs.skippedKeys.length ≤ (BitCodec.encode st).length := by
  have hmem : some rs ∈ (List.range (st.tcur + 1)).map st.vR :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), hrs⟩
  have h1 : rs.skippedKeys.length ≤ (BitCodec.encode rs).length := by
    change rs.skippedKeys.length ≤
      (BitCodec.encode rs.chainKey ++ (BitCodec.encode rs.lastIndex ++ BitCodec.encode rs.skippedKeys)).length
    have hsk : rs.skippedKeys.length ≤ (BitCodec.encode rs.skippedKeys).length := by
      rw [encodeList_eq_flatMap, List.length_append]
      exact (len_le_flatMap_cons_true rs.skippedKeys).trans (Nat.le_add_right _ _)
    simp only [List.length_append]; omega
  have h2 : (BitCodec.encode (some rs)).length ≤
      (BitCodec.encode ((List.range (st.tcur + 1)).map st.vR)).length := by
    rw [encodeList_eq_flatMap, List.length_append]
    have hm := mem_len_le_flatMap (fun o => true :: BitCodec.encode o) (some rs) _ hmem
    simp only [List.length_cons] at hm ⊢; omega
  cases st with
  | mk id0 rk0 vS0 vR0 γ0 cur0 tc0 =>
    change rs.skippedKeys.length ≤
      (BitCodec.encode id0 ++ (BitCodec.encode rk0 ++ (BitCodec.encode vS0 ++
        (BitCodec.encode ((List.range (tc0 + 1)).map vR0) ++
          (BitCodec.encode γ0 ++ (BitCodec.encode cur0 ++ BitCodec.encode tc0)))))).length
    dsimp only at h2
    have hrs1 : (BitCodec.encode rs).length < (BitCodec.encode (some rs)).length := by
      change (BitCodec.encode rs).length < (true :: BitCodec.encode rs).length; simp
    simp only [List.length_append]; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Shared `.cr` answer shape satisfaction proof for both `Fig8DFG` and `Fig8G`. -/
theorem sat_crAnsShp_of_ansA {capCr capNat : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (y : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hlen : (BitCodec.encode (y.map fig8StOfV)).length ≤ capCr)
    (hnl : NatLeavesLt (capNat + 1) (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) y)
    (htrunc : ∀ st, y.map fig8StOfV = some st → ∀ k, st.tcur < k → st.vR k = none) :
    Sat sEnc (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8CrAnsShp capCr capNat) y := by
  cases y with
  | none => exact trivial
  | some st =>
      rcases st with ⟨idB, rk, vs?, vrTbl, γv, cur?, tc⟩
      dsimp only [NatLeavesLt] at hnl
      obtain ⟨-, -, hvsNl, hvrNl, -, -, htcNl⟩ := hnl
      have hstLen : (BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt)
          (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capCr := by
        change (true :: BitCodec.encode (fig8StOfV
          (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capCr at hlen
        simp only [List.length_cons] at hlen; omega
      have hbv256 : ∀ b : BitVec 256, Sat sEnc BV256 (1, 256) b := fun b =>
        ⟨le_rfl, by change (BitCodec.encode b).length ≤ 256; rw [encode_bv_length]⟩
      refine ⟨trivial, hbv256 rk, ?_, ?_, ?_, ?_, Nat.lt_succ_iff.mp htcNl⟩
      · cases vs? with
        | none => exact trivial
        | some vs => exact ⟨hbv256 vs.1, Nat.lt_succ_iff.mp hvsNl.2⟩
      · intro k
        change Sat sEnc (.opt fsRecvStT) ((1, 256), (capNat, (capCr, (capNat, (1, 256))))) (vrTbl k)
        by_cases hktc : k ≤ tc
        · cases hvk : vrTbl k with
          | none => exact trivial
          | some rs =>
              have hvrk := hvrNl k; rw [hvk] at hvrk
              have hskLen : rs.2.2.length ≤ capCr := by
                have h1 := cr_vr_list_len_le_encode
                  (fig8StOfV (ℓ := ℓ) (Pt := Pt) (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))
                  hktc (rs := ReductionDsl.fsRecvStOfV rs) (by simp [fig8StOfV, hvk])
                have hmap : (ReductionDsl.fsRecvStOfV rs).skippedKeys.length = rs.2.2.length := by
                  rcases rs with ⟨ck, li, sk⟩; simp [ReductionDsl.fsRecvStOfV]
                omega
              exact ⟨hbv256 rs.1, Nat.lt_succ_iff.mp hvrk.2.1, hskLen,
                fun p hp => ⟨Nat.lt_succ_iff.mp (hvrk.2.2 p hp).1, hbv256 p.2⟩⟩
        · have hnone := htrunc _ rfl k (by dsimp only [fig8StOfV]; omega)
          dsimp only [fig8StOfV] at hnone
          cases hvk : vrTbl k with
          | none => exact trivial
          | some _ => rw [hvk] at hnone; cases hnone
      · cases γv with
        | inl p => exact ⟨le_rfl, hPt p⟩
        | inr kv => exact hbv256 kv
      · cases cur? with
        | none => exact trivial
        | some p => exact ⟨le_rfl, hPt p⟩

omit [DecidableEq Pt] [SampleableType Pt] in
/-- Shared `.tr`/`.ch` (`Option fig8CtT`) answer shape satisfaction for `Fig8DFG` and `Fig8G`. -/
theorem sat_smOpt_fig8Ct_of_len {cap capNat : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (y : (Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))).denote)
    (hlen : (BitCodec.encode (y.map fig8CtOfV)).length ≤ cap)
    (hnl : NatLeavesLt (capNat + 1) (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) y) :
    Sat sEnc (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      (primAnsShp ℓ cap capNat (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) y := by
  refine sat_primAnsShp_of_layEnc hPt (.opt fig8CtT) rfl y ?_ hnl
  rw [sLayPt_layEnc_eq_sLay,
    sLay_opt_map_layEnc (msgT := fig8CtT) (adm_noTbl fig8CtT rfl) fig8CtOfV
      (sLay_fig8Ct_layEnc (adm_noTbl fig8CtT rfl)) y]
  exact hlen

omit [DecidableEq Pt] [SampleableType Pt] in
/-- Shared `.dl`/`.ij`/`.df` (`Option (smRrT (lpubT × PlainT))`) answer shape satisfaction. -/
theorem sat_smOpt_smRr_of_len {cap capNat : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (y : (Ty.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))))).denote)
    (hlen : (BitCodec.encode (y.map (smRrDec (msgT := .prod lpubT PlainT)
      fun p => (lpubOfV p.1, p.2)))).length ≤ cap)
    (hnl : NatLeavesLt (capNat + 1)
      (.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))))) y) :
    Sat sEnc (.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))))
      (primAnsShp ℓ cap capNat
        (.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))))) y := by
  refine sat_primAnsShp_of_layEnc hPt _ rfl y ?_ hnl
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc sEnc (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl _ rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  rw [sLayPt_layEnc_eq_sLay,
    sLay_opt_map_layEnc (msgT := smRrT (.prod lpubT PlainT)) (adm_noTbl _ rfl)
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (msgT := .prod lpubT PlainT) (adm_noTbl _ rfl) _ hlpub) y]
  exact hlen

/-- Every `dfChalAnsA_at` answer satisfies `Sat (aEnc ℓ Pt) _ (dfAnsShp capPrim capTag capNat g) y`. -/
theorem sat_dfAnsShp_of_ansA {capPrim capNat : ℕ} [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod g).denote)
    (hy : dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat g x y) :
    Sat sEnc _ (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) y := by
  rcases g with g₁ | (⟨_ | _ | (_ | _ | _ | _), h⟩ | g₀)
  · obtain ⟨ha, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (fig8SmDFWireBij ℓ Pt) g₁ x y
    exact sat_primAnsShp_of_layEnc hPt _ ha y (hlenEq.trans_le hy) hnl
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨le_rfl, hPt y⟩
  · cases g₀ with
    | cr => exact sat_crAnsShp_of_ansA hPt y hy.1 hy.2.2.1 hy.2.2.2
    | tr | ch => exact sat_smOpt_fig8Ct_of_len hPt y hy.1 hy.2.2
    | dl | ij | df => exact sat_smOpt_smRr_of_len hPt y hy.1 hy.2.2

end AnsProofs

end AnswerShapes

/-! ## §5. Wide `ghostJoinEval_wf_and_fits_wide`, Shared State Shapes, & `smRTFitsTS_none` -/

section ReachAndPhaseOut

/-- Wide shape of `ghostPartsT` allowing `pqRatchetState` up to `27,000,000` encoded bits. -/
@[expose] def ghostCorrPartsWideShp {ℓ : ℕ} {Pt : Type} : Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) := (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (2 ^ 61, ((5, 2 ^ 61), (scShp, ((5, rcShp), (3000001, 27000000))))))))))))

section GhostSnapWide

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem length_flatMap_le_mul {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := length_flatMap_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem foldr_max_le {α : Type} (c z : ℕ) (f : α → ℕ) (hz : z ≤ c) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → xs.foldr (fun x acc => max acc (f x)) z ≤ c
  | [], _ => hz
  | a :: l, h =>
      Nat.max_le.mpr
        ⟨foldr_max_le c z f hz l (fun x hx => h x (List.mem_cons_of_mem a hx)),
         h a List.mem_cons_self⟩

/-- Direct `GhostSnapWF`, `ValFitsW`, and `Fits w (opFitsK * w * (ioW + 1))` bound for
`ghostJoinEval p` under `ghostCorrPartsWideShp` (`≤ 2 ^ 25` encoded bits). -/
theorem ghostJoinEval_wf_and_fits_wide {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostCorrPartsWideShp p) :
    GhostSnapWF (ghostJoinEval p) ∧
      ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (ghostJoinEval p) ∧
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin p ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin p + 1)) := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostCorrPartsWideShp, Sat, atomicSig] at hp
  obtain ⟨-, -, -, -, -, -, -, hep, ⟨hcEpsLen, hcEps⟩, -, ⟨hrcsLen, hrcsEl⟩, _, hpqEnc⟩ := hp
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hSnap : SnapWFProd g := by
    refine ⟨by dsimp only [g, ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc; dsimp only [g, ghostJoinEval] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := List.mem_map.mp hrc
    refine ⟨by rw [List.length_map]; exact (hrcsEl _ (List.mem_of_mem_take htake)).2.2.1, ?_⟩
    intro mk hmk; obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := List.mem_map.mp hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  have hb61 : bits (2 ^ 61) ≤ 62 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hpB : ([partyToBool g.party]).length = 1 := rfl
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]; omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : (((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc)).length ≤ 5 * 644548 := by
      have ht5 := List.length_take_le 5 g.session.receiverChains
      have hfl := length_flatMap_le_mul 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩; dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]; simp only [List.length_append, List.length_singleton]
            have hfl2 := length_flatMap_le_mul 322 (fun mk => true :: BitCodec.encode mk) mks
              fun ⟨sd, ctr⟩ hmk => by
                have hs := hmkS ⟨sd, ctr⟩ hmk; dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 :=
                  aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]; omega
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega
      omega
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length ≤ 27000000 := hpqEnc
    have hepB : (BitCodec.encode g.epoch).length ≤ 130 := by
      have := encode_nat_length_le g.epoch
      have := bits_mono (show g.epoch ≤ 2 ^ 61 from hep); omega
    have hcEpsB : ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e)).length ≤ 5 * 131 := by
      have hfl := length_flatMap_le_mul 131 (fun e : ℕ => true :: BitCodec.encode e) g.chainEpochs
        fun e he => by
          have := encode_nat_length_le e; have := bits_mono (hcEps e he)
          simp only [List.length_cons]; omega
      have : g.chainEpochs.length = cEps.length := rfl
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
  have hgWF : GhostSnapWF g := ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hvFit : ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) g :=
    lt_of_le_of_lt hencLen (lt_of_lt_of_le (by decide : 2 ^ 25 < 2 ^ 64) h2pow)
  have hpqLen : pqSt.length ≤ 3000000 := by have := aEnc_bytes_length ℓ Pt 32 pqSt; omega
  have hepIo : bits ep / 256 + 1 ≤ 2 := by have := bits_mono hep; omega
  have hcEpsSum : ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 10 := by
    have := sum_map_le_mul 2 (fun e : ℕ => bits e / 256 + 1) cEps
      fun e he => by have := bits_mono (hcEps e he); omega
    omega
  have hgio : ReductionDsl.ghostStIo g ≤ 2 ^ 20 := by
    have hrcSum : (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 30040 := by
      have := sum_map_le_mul 6008
        (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
        g.session.receiverChains fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc hrc
          have := sum_map_le_mul 3
            (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
              (mk.seed.length + 31) / 32 + 2)
            rc.messageKeys fun mk hmk => by rw [hmkS mk hmk]
          omega
      have := hSnap.1; omega
    change 16 + ((pqSt.length + 31) / 32 + 1) +
      (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum + (bits ep / 256 + 1) ≤ 2 ^ 20
    omega
  have optIo : ∀ {t : Ty (atomicSig ℓ Pt)} {c : ℕ} (o : Option t.denote),
      (∀ a, o = some a → t.io a ≤ c) → (Ty.opt t).io o ≤ 1 + c := fun o h => by
    cases o with | none => exact Nat.le_add_right 1 _ | some a => exact Nat.add_le_add_left (h a rfl) 1
  have prodIo : ∀ {a b : Ty (atomicSig ℓ Pt)} {x : (a.prod b).denote} {ca cb : ℕ},
      a.io x.1 ≤ ca → b.io x.2 ≤ cb → (a.prod b).io x ≤ 1 + ca + cb :=
    fun ha hb => Nat.add_le_add (Nat.add_le_add_left ha 1) hb
  have listIo : ∀ {a : Ty (atomicSig ℓ Pt)} (c m : ℕ) (xs : List a.denote),
      xs.length ≤ m → (∀ x ∈ xs, a.io x ≤ c) → a.list.io xs ≤ 1 + c * m := fun {a} c m xs hm h =>
    Nat.add_le_add_left ((sum_map_le_mul c (fun x => a.io x) xs h).trans (Nat.mul_le_mul_left c hm)) 1
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 20 := by
    have hrem := optIo (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) remId? fun _ _ => le_rfl
    have hsc := optIo (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8) sc? fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io cEps ≤ 1 + 2 * 5 :=
      listIo 2 5 cEps hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono (hcEps e he); omega
    have hrcsIo : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io rcs ≤ 1 + 6010 * 5 :=
      listIo 6010 5 rcs hrcsLen fun x hx =>
        (prodIo (ca := 2) le_rfl (prodIo (optIo (c := 3) x.2.1 fun _ _ => le_rfl)
          (listIo 3 2000 x.2.2 (hrcsEl x hx).2.2.1 fun _ _ => le_rfl))).trans (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io pqSt ≤ 93752 := by
      show (pqSt.length + 31) / 32 + 1 ≤ 93752; omega
    exact (prodIo (ca := 1) le_rfl (prodIo (ca := 1) le_rfl (prodIo (ca := 2) le_rfl
      (prodIo hrem (prodIo (ca := 1) le_rfl (prodIo (ca := 1) le_rfl (prodIo (ca := 1) le_rfl
        (prodIo hepIo (prodIo hcEpsIo (prodIo hsc (prodIo hrcsIo hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 22 := by
    change (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ReductionDsl.ghostStIo g ≤ 2 ^ 22; omega
  have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) +
      1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hioW 1)
    omega
  exact ⟨hgWF, hvFit, hioW, lt_of_lt_of_le hlt64 h2pow⟩

theorem sat_ghostSt_of_wf {g : GhostState Bytes} (hg : GhostSnapWF g) :
    Sat (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) g := by
  have heq := congrArg List.length (encode_ghostState_eq g)
  have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have hpqB : (BitCodec.encode g.session.pqRatchetState).length =
      9 * g.session.pqRatchetState.length + 1 :=
    aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  have hpqBlk : (g.session.pqRatchetState.length + 31) / 32 ≤ 2 ^ 25 := by omega
  have hrcBlk : g.session.receiverChains.foldr (fun rc acc => max acc (rc.messageKeys.foldr
        (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
      g.session.receiverChains.length ≤ 2 ^ 25 :=
    foldr_max_le (2 ^ 25) _ _ (hg.1.1.trans (by decide)) g.session.receiverChains fun rc hrc =>
      foldr_max_le (2 ^ 25) _ _ ((hg.1.2 rc hrc).1.trans (by decide)) rc.messageKeys fun mk hmk => by
        rw [(hg.1.2 rc hrc).2 mk hmk]; decide
  have hb61 : bits (2 ^ 61) ≤ 62 := by decide
  have hceBlk : g.chainEpochs.foldr (fun e acc => max acc (bits e)) g.chainEpochs.length ≤ 2 ^ 25 :=
    foldr_max_le (2 ^ 25) _ _ (hg.2.2.2.1.trans (by decide)) g.chainEpochs fun e he => by
      have := bits_mono (hg.2.2.1 e he); omega
  have hepBlk : bits g.epoch ≤ 2 ^ 25 := by have := bits_mono hg.2.1; omega
  exact ⟨Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨hpqBlk,
    Nat.max_le.mpr ⟨hrcBlk, Nat.max_le.mpr ⟨hceBlk, hepBlk⟩⟩⟩⟩, htot⟩

end GhostSnapWide

/-- Snapshot-list well-formedness on raw `scSnaps : List (Bool × (ℕ × GhostState Bytes))`. -/
@[expose] def RawSnapsWF (snaps : List (Bool × (ℕ × GhostState Bytes))) : Prop :=
  ∀ e ∈ snaps, GhostSnapWF e.2.2

/-- Shape of honest wire / `Fig8C` prefix bytes (`≤ L_honest ℓ = 6 * ℓ + 2 ^ 22` bytes). -/
@[expose] def honestBytesShp (ℓ : ℕ) : ℕ × ℕ := ((L_honest ℓ + 31) / 32, 9 * L_honest ℓ + 1)

/-- Shape of honest `fig8CtT` ciphertexts in `ssHonest`, `scSent`, and `ex`. -/
@[expose] def honestFig8CtShp (ℓ : ℕ) {Pt : Type} (nc : ℕ) : Shp (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  ((nc, (1, 768)), (nc, ((honestBytesShp ℓ, (1, 64)), (1, 256))))

/-- Shape of `simMirT ℓ Pt` after `j` handled queries (`nc = natCap j`, `lc = listCap q j`). -/
@[expose] def simMirShp (ℓ q j : ℕ) {Pt : Type} : Shp (simMirT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let posShp : Shp (posTy : Ty (atomicSig ℓ Pt)) := ((), (nc, nc))
  let recShp : Shp (simRecT ℓ Pt) := (posShp, ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
  ((), ((), ((nc, nc), ((nc, nc), (nc, (lc, recShp), (lc, posShp), (lc, posShp),
    (nc, nc), (lc, nc), (lc, ((), nc)))))))

/-- Shape of `simBaseT ℓ Pt` after `j` handled queries. -/
@[expose] def simBaseShp (ℓ q j : ℕ) {Pt : Type} : Shp (simBaseT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let chShp : Shp (ghostChainT ℓ Pt) := ((2, 256), (nc, (nc, (2000, nc))))
  (simMirShp ℓ q j, ((pqShp, pqShp), (((1, 32), (1, 32)), ((),
    ((lc, (honestBytesShp ℓ, honestFig8CtShp ℓ nc)),
     (((5, chShp), (5, chShp)), (nc, ())))))))

/-- Shape of `keptT ℓ Pt` after `j` handled queries. -/
@[expose] def keptShp (q j : ℕ) {ℓ : ℕ} {Pt : Type} : Shp (keptT ℓ Pt) :=
  let nc := natCap j
  let rsShp : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (nc, (skCap q, (nc, (1, 256)))))
  let f8Shp : Shp (fig8StT (ℓ := ℓ) (Pt := Pt)) :=
    ((), ((1, 256), (((1, 256), nc), (rsShp, (((1, 768), (1, 256)), ((1, 768), nc))))))
  (f8Shp, rsShp)

/-- Shape of `simFullT ℓ Pt` after `j` handled queries. -/
@[expose] def simFullShp (ℓ q j : ℕ) {Pt : Type} : Shp (simFullT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  (simBaseShp ℓ q j, ((keptShp q j, keptShp q j),
    ((lc, (honestFig8CtShp ℓ nc, ((1, 256), nc))), (lc, ((), (nc, (2 ^ 25, 2 ^ 25)))))))

theorem smRTFitsTS_none {ℓ : ℕ} (Pt : Type) [BitCodec Pt] (q_sess : (SessG ℓ).Domain) :
    smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess (none, (none, none)) := by
  have hfc : smRTFlatConst ℓ Pt ≤ 512 := by
    have h0 := flatTimeConst_le_upper (S := atomicSig ℓ Pt) (.opt (B 32)) []
    have h1 := flatTimeConst_le_upper (S := atomicSig ℓ Pt) (.opt recvResultT) []
    have h2 := flatTimeConst_le_upper (S := atomicSig ℓ Pt) (.opt GhostStT) []
    dsimp only [smRTFlatConst]; simp only [flatTimeUpper, List.length_nil] at h0 h1 h2; omega
  dsimp only [smRTFitsTS, outerSessTS]
  rcases q_sess with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) <;>
    (change 2 * (64 + 48 * 1 + smRTFlatConst ℓ Pt) ≤ _; omega)

end ReachAndPhaseOut

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
