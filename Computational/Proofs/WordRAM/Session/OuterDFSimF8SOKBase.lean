/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT, simFig8HaltedInitC, and simFig8HaltedFinishC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux  -- proof-setup: allow-public-import PolyPrimQuerySuite appears in exported f8QuerySuite_toPolyPrim
public import Computational.Proofs.WordRAM.Session.ChallSimQueryCerts  -- proof-setup: allow-public-import f8TightChalWeight and fig8ChalAnsA_at appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import simFullShp, kemTrackReachShp, RawSnapsWF, liftSessReC, and outerSessXI/outerSessXF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `F8QuerySuite`, `F8Reach`, Fast `SessOK` Combinators, Static Size/Cost, & `init`/`finish` `SessOK` (`OuterDFSimF8SOKBase`)

**Not trusted.** Thin `Fig8G Pt ℓ` (`SMTag`) specialization of the polymorphic query-weight,
answer-shape, draw, challenger-query, and init combinators from `OuterDFSimDFSOKBase` and
`OuterDFSimDFSOKInit` for `SESS-ODF-1` (`#51` — `simFig8`):

* **§1 `f8AnsShp`, `f8QueryWeightBound_opCap`, `F8QuerySuite`, & `f8SessQueryCodeAll_opCap_suite`**.
* **§2 Fast `SessOK` Combinators (`draw256`/`draw512`/`chalQuery`/`f8QuerySuite_toPolyPrim`)**.
* **§3 `f8ReachShp`, `F8Reach`, `f8Reach_valFitsW`, & `f8ReachShp_mono`**.
* **§4 Static `size`/`cost` Bounds & `simFig8InitHaltedC_sessOK`/`simFig8FinishHaltedC_sessOK`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (isSomeE orE)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp BV256 BV512 B Comp Env Expr GhostStT Iface Ops PlainT SMTag Sig
  Ty U32 atomicSessionOps atomicSig bits fig8CtT fig8SmIface lpubT reductionSizeBudget smQT smRT)
open SessionPrim (SessOp)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  findRevHonestIdxE_cost kemOnDeliverPostAtomicE kemOnDeliverPostAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initSimCAtomicE kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost (initKemTrackAtomicE_cost
  initSimCAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
  (stepKemFailSendAtomicC_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC mkPubAtomicC_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  haltedSendInpT isHaltedSendOrChallE liftCoinToFig8C simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simFig8RedProgHalted
  simFig8RedProgHaltedReal simFig8RedProgHalted_gRedBounded simHaltedStepDispatchC simHaltedT
  stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow cost_eLet
  cost_mEpMgmtE cost_mNoBobEpoch0E cost_mSafeChE cost_sOpPure eLet mEpMgmtE mEpoch mIdx
  mNoBobEpoch0E mSafeChE mWin scBase ssHonest ssMir ssPn ssStopped)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC
  simFig8StepCorrC_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C recvHookInpT
  recvHookOfBranchesC recvHookOfBranchesC_cost recvOutT wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE
  scPostSendAtomicE_cost simSendQueryC simSendQueryC_cost unpackSendQE)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer_bits_inr
  fig8SmDom_tyFlat regQ_ge13)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (initV1BraidSt_poly_sessOK
  spqrV1Init_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite
  polyPrimWeightBound_opCap)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8ChalQC_tight_XQ_le
  f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (RawSnapsWF caps_fig8CrAnsShp
  caps_primAnsShp fig8CrAnsShp mkSessQueryCodeAll_cap_prim_XQ_le_exact outerPrimCap outerSessXF
  outerSessXI prefixedChalSer_encode_len_le primAnsShp prim_cod_adm_and_noNat_poly
  sat_crAnsShp_of_ansA sat_primAnsShp_of_layEnc sat_smOpt_fig8Ct_of_len sat_smOpt_smRr_of_len
  simFullShp smQueryWeightBound smSessQueryCodeAll_XQ_le_of_sat spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (caps_dfReachShp dfReachShp_mono
  initKemTrackAtomicE_poly_sessOK initSimCE_poly_sessOK kemTrackReachShp
  liftSessReC_chalQuery_poly_sessOK liftSessReC_drawBV_poly_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK ratchetCostBudget_bits_le_89)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  fig8ChalAnsA_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)

/-! ## §1. `f8AnsShp`, `f8QueryWeightBound_opCap`, `F8QuerySuite`, & `f8SessQueryCodeAll_opCap_suite` -/

section QuerySuiteAndHooks

/-- Per-tag answer shape table on `sessBaseIface … (fig8SmIface ℓ Pt)`. -/
@[expose] def f8AnsShp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag) →
      Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g)
  | .inl g₁ =>
      primAnsShp ℓ capPrim 0 ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)).cod (.inl g₁))
  | .inr (.inl g₂) =>
      primAnsShp ℓ capPrim 0 ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)).cod (.inr (.inl g₂)))
  | .inr (.inr .cr) => fig8CrAnsShp (capTag .cr) capNat
  | .inr (.inr g₀) => primAnsShp ℓ (capTag g₀) capNat ((fig8SmIface ℓ Pt).cod g₀)

private theorem caps_f8AnsShp {ℓ w capPrim capNat : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hcapPrim : Fits w capPrim) (capTag : SMTag → ℕ)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag) :
    Caps w _ (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) := by
  rcases g with g₁ | (g₂ | g₀)
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · cases g₀ with
    | cr => exact caps_fig8CrAnsShp hw64 (hcapTag .cr) hcapNat
    | tr | ch | dl | ij => exact caps_primAnsShp hw64 hℓ (hcapTag _) hcapNat _

private theorem sat_f8AnsShp_of_ansA {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g).denote)
    (hy : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat g x y) :
    Sat (aEnc ℓ Pt) _ (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) y := by
  rcases g with g₁ | (⟨_ | _ | (_ | _ | _ | _), h⟩ | g₀)
  · obtain ⟨ha, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (fig8SmWireBij ℓ Pt) g₁ x y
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
    | dl | ij => exact sat_smOpt_smRr_of_len hPt y hy.1 hy.2.2

/-- Shape-driven `XQ + 6` bound for `f8SessQueryCodeAll_opCap` at `(sessOpAnsCap ℓ, capTag)`. -/
@[expose] def f8QueryWeightBound_opCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)).dom g)) : ℕ :=
  smQueryWeightBound w
    (fun g' => match sessOpOfBaseTag g' with | some o => sessOpAnsCap ℓ o | none => 0)
    (f8TightChalWeight w capTag) g sh

/-- Parametric `(A, qc)` query suite on `sessBaseIface … (fig8SmIface ℓ Pt)` for `#51` (`simFig8`). -/
structure F8QuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt))) : Prop where
  ans_at : ∀ g x y, A g x y →
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w (outerPrimCap ℓ) capTag fig8CapNat g x y
  xq_le : ∀ g sh x, Sat (aEnc ℓ Pt) _ sh x →
    qc.XQ g x + 6 ≤ f8QueryWeightBound_opCap w capTag g sh

private theorem sessOpAnsCap_le_outerPrimCap (ℓ : ℕ) (o : SessOp) :
    sessOpAnsCap ℓ o ≤ outerPrimCap ℓ := by
  have h14 : (2 : ℕ) ^ 14 ≤ 2 ^ 23 := by norm_num
  have h10 : (1024 : ℕ) ≤ 2 ^ 23 := by norm_num
  cases o with
  | sym s =>
      cases s <;> dsimp only [sessOpAnsCap, outerPrimCap] <;>
        first | exact Nat.add_le_add_left h14 _ | exact h10.trans (Nat.le_add_left _ _)
  | spqr s =>
      cases s with
      | spqrChainNextKey =>
          dsimp only [sessOpAnsCap, outerPrimCap]
          exact h10.trans (Nat.le_add_left _ _)
      | _ =>
          dsimp only [sessOpAnsCap, outerPrimCap]
          exact Nat.le_add_left _ _
  | grp _ | curve _ | ptEnc | ptDec | samplePt =>
      dsimp only [sessOpAnsCap, outerPrimCap]
      exact h10.trans (Nat.le_add_left _ _)

/-- Concrete `F8QuerySuite` instance for `(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`. -/
theorem f8SessQueryCodeAll_opCap_suite {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTag → ℕ) :
    F8QuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (fig8ChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (⟨_ | _ | (_ | _ | _ | _), hs⟩ | g₀)
    · dsimp only [fig8ChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_outerPrimCap ℓ o)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact le_trans hy (sessOpAnsCap_le_outerPrimCap ℓ .samplePt)
    · cases g₀ <;> exact hy
  xq_le g sh x hx :=
    smSessQueryCodeAll_XQ_le_of_sat (fig8SmWireBij ℓ Pt) w
      (fun g' => match sessOpOfBaseTag g' with | some o => sessOpAnsCap ℓ o | none => 0)
      (f8TightChalWeight w capTag) _
      (fun g' hprim x' => mkSessQueryCodeAll_cap_prim_XQ_le_exact
        (cap := match sessOpOfBaseTag g' with | some o => sessOpAnsCap ℓ o | none => 0)
        (fig8SmWireBij ℓ Pt) hw0 (f8ChalQC_tight35 w hw0 capTag fig8CapNat) g' hprim x')
      (fun g₀ x' => f8ChalQC_tight_XQ_le (capNat := fig8CapNat) hw0 hw192 capTag g₀ x')
      (fun g₀ sh' x' hx' => prefixedChalSer_encode_len_le ([true] ++ fig8SmChalPrefix g₀)
        (by cases g₀ <;> decide) _ (fig8SmDom_tyFlat g₀) sh' x' hx'
        (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x'))
      g sh x hx

end QuerySuiteAndHooks

/-! ## §2. Fast `SessOK` Combinators on `fig8SmIface ℓ Pt` -/

section FastCombinators

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv256) .unit` on `fig8SmIface`. -/
theorem liftSessReC_draw256_f8_sessOK (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIface ℓ Pt) (.base .bv256) .unit))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k) 16 :=
  liftSessReC_drawBV_poly_sessOK hw64 A qc .bv256 (.inl rfl)

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv512) .unit` on `fig8SmIface`. -/
theorem liftSessReC_draw512_f8_sessOK (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIface ℓ Pt) (.base .bv512) .unit))
      (fun _ k => Sat (aEnc ℓ Pt) BV512 (2, 512) k) 16 :=
  liftSessReC_drawBV_poly_sessOK hw64 A qc .bv512 (.inr rfl)

/-- Project `F8QuerySuite` onto the target-polymorphic `PolyPrimQuerySuite` interface. -/
theorem f8QuerySuite_toPolyPrim [Inhabited Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {hw0 : 0 < w} {capTag : SMTag → ℕ}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc) :
    PolyPrimQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc where
  ans_prim g₁ x y hy :=
    sat_f8AnsShp_of_ansA (fun p => (hPt p).trans (by decide)) capTag (.inl g₁) x y
      (hSuite.ans_at (.inl g₁) x y hy)
  xq_prim g₁ sh x hx := by
    have heq : f8QueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w capTag (.inl g₁) sh =
        polyPrimWeightBound_opCap (I := fig8SmIface ℓ Pt) w g₁ sh := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals cases o <;> rfl
    rw [← heq]; exact hSuite.xq_le (.inl g₁) sh x hx

/-- Fast `SessOK` combinator for challenger queries `Comp.query g₀ e` (`g₀ : SMTag`, `qFree e`). -/
theorem liftSessReC_chalQuery_f8_sessOK [Inhabited Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (g₀ : SMTag) (sh : Shp ((fig8SmIface ℓ Pt).dom g₀))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ((fig8SmIface ℓ Pt).dom g₀)}
    {Be : ℕ} (hqf : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) e = true)
    (he : SOKw A (WD16 (by omega) qc) P (.ret e)
      (fun _ ve => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom g₀) sh ve) Be) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.query (I := fig8SmIface ℓ Pt) g₀ e))
      (fun _ y => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod g₀)
        (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y)
      (Be + 97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh) + f8TightChalWeight w capTag g₀) :=
  liftSessReC_chalQuery_poly_sessOK hw64 A qc g₀ sh _ (f8TightChalWeight w capTag g₀)
    (caps_f8AnsShp hw64 hℓ
      (lt_of_lt_of_le (by dsimp only [outerPrimCap]; omega)
        (Nat.pow_le_pow_right (by decide) hw64))
      capTag hcapTag
      (lt_of_lt_of_le (by dsimp only [fig8CapNat]; decide) (Nat.pow_le_pow_right (by decide) hw64))
      (.inr (.inr g₀)))
    (fun x hx => by
      have hxq := hSuite.xq_le (.inr (.inr g₀)) sh x hx
      change qc.XQ (.inr (.inr g₀)) x + 6 ≤
        97 * (24 + 0 + tyDomBits _ sh) + f8TightChalWeight w capTag g₀ at hxq
      omega)
    (fun x y hy => sat_f8AnsShp_of_ansA (fun p => (hPt p).trans (by decide)) capTag
      (.inr (.inr g₀)) x y (hSuite.ans_at (.inr (.inr g₀)) x y hy))
    hqf he

end FastCombinators

/-! ## §3. `f8ReachShp`, `F8Reach`, `f8Reach_valFitsW`, & Step Monotonicity -/

section F8ReachSection

/-- Step-indexed shape of `simHaltedT ℓ Pt = .prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)`. -/
@[expose] def f8ReachShp (ℓ q j : ℕ) {Pt : Type} :
    Shp (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) :=
  (simFullShp ℓ q j, kemTrackReachShp ℓ q j)

/-- Step-indexed reachable-state invariant for `(v1SessionRedsHaltedClamped …).simFig8`. -/
@[expose] def F8Reach (ℓ q : ℕ) {Pt : Type} [BitCodec Pt]
    (k : ℕ) (s : (Ty.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) (f8ReachShp ℓ q (q - k)) s ∧
    RawSnapsWF s.1.2.2.2

theorem f8Reach_valFitsW {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {s : (Ty.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)).denote} (_hk : k ≤ q) (hR : F8Reach ℓ q k s) :
    ValFitsW w (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) s :=
  let hc := caps_dfReachShp (Pt := Pt) hw64 hℓ hq32 (Nat.sub_le q k)
  valFitsW_of_sat (aEnc ℓ Pt) w (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt))
    (f8ReachShp ℓ q (q - k)) s ⟨hc.1.1, hc.2⟩ hR.1

theorem f8ReachShp_mono {ℓ q j₁ j₂ : ℕ} {Pt : Type} (hj : j₁ ≤ j₂) :
    Shp.Le (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) (f8ReachShp ℓ q j₁) (f8ReachShp ℓ q j₂) :=
  let h := dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) hj
  ⟨h.1.1, h.2⟩

end F8ReachSection

/-! ## §4. Static `size`/`cost` Bounds & `init`/`finish` `SessOK` -/

section StaticAndInitFinish

theorem simFig8Clamped_size_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8).size ≤ 2 ^ 25 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  have hsz := (simFig8RedProgHalted_gRedBounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
    (min qep (q + 4)) q ((Nat.min_le_right qep (q + 4)).trans (by omega))).2.1
  have hbrcb := ratchetCostBudget_bits_le_89 (qep := qep) hq32
  have hred : reductionSizeBudget = 2 ^ 24 := rfl
  omega

private theorem liftCoinToFig8C_cost_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (c : Comp O' (ReductionDsl.coinOnlyIface ℓ Pt) Γ τ) : (liftCoinToFig8C c).cost = c.cost := by
  induction c with
  | query g _ => nomatch g
  | sample _ _ => rfl
  | _ => simp [liftCoinToFig8C, Comp.cost, *]

private theorem callSub2C_cost_local {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I' : Iface S T} {Γ : List (Ty S)} {A B_ty R : Ty S}
    (c : Comp O' I' [A, B_ty] R) (aE : Expr O' Γ A) (bE : Expr O' Γ B_ty) :
    (callSub2C c aE bE).cost = bE.cost + aE.cost + c.cost + 4 := by
  simp only [callSub2C, Comp.wkTop2, Comp.cost, Comp.renameM_cost, Expr.renameM_cost]; omega

private theorem simFig8HaltedInitC_cost_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4100 := by
  let Γ0 : List (Ty (atomicSig ℓ Pt)) := [BV256, .unit]
  have h1 := initSimCAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (Γ := Γ0) .v0
  have h2 := initKemTrackAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (Γ := Γ0) .v0
  dsimp only [simFig8HaltedInitC, ReductionDsl.AtomicUnifBase.sort, Γ0] at h1 h2 ⊢
  generalize initSimCAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ = e1 at h1 ⊢
  generalize initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ = e2 at h2 ⊢
  dsimp only [Comp.sample, fig8SmIface, ReductionDsl.atomicSamplers, ReductionDsl.unifSamplers,
    ReductionDsl.AtomicUnifBase.cost, Expr.v0, Comp.cost, Expr.cost] at h1 h2 ⊢
  omega

section F8StaticCost

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem simFig8HaltedSendHookC_cost_local (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty sSig)} (stE : Expr aSessOps Γ (simHaltedT ℓ Pt))
    (qBE : Expr aSessOps Γ .bool) (m0E : Expr aSessOps Γ PlainT)
    (chalE : Expr aSessOps Γ (.opt PlainT)) (rE : Expr aSessOps Γ (.opt BV512)) :
    (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE).cost ≤
      stE.cost + qBE.cost + m0E.cost + chalE.cost + rE.cost +
        16 * (ℓ / 32) + 4 * q + 2 * bits qep + 18000000 := by
  let Γ1 := haltedSendInpT ℓ Pt :: Γ; let Γ2 := simMirT ℓ Pt :: Γ1
  let Γ3 := BV512 (ℓ := ℓ) (Pt := Pt) :: Γ2
  let Γ4 := Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :: Γ3
  let Γ5 := Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt)) :: Γ4; let Γ6 := U32 (ℓ := ℓ) (Pt := Pt) :: Γ5
  let Γ7 := Ty.opt (.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))) :: Γ6
  let Γ8 := Ty.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt)) :: Γ7
  let Γ9 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ8
  let Γ10 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ9
  have hnb := cost_mNoBobEpoch0E (ℓ := ℓ) (Pt := Pt) (O' := aSessOps) (Γ := Γ1)
    (ssMir (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))
  have hep := cost_mEpMgmtE (ℓ := ℓ) (Pt := Pt) (O' := aSessOps) (Γ := Γ1) qep
    (ssMir (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)) (isSomeE (.snd (.snd (.snd (.snd .v0)))))
  have hsf := cost_mSafeChE (ℓ := ℓ) (Pt := Pt) (O' := aSessOps) (Γ := Γ2) .v0 (.fst (.snd .v1))
  have hkf : (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q (Γ := Γ3) (.snd (.fst .v2)) (.fst (.snd .v2)) .v0).cost ≤
      (Expr.snd (.fst (.v2 : Expr aSessOps Γ3 _))).cost +
        (Expr.fst (.snd (.v2 : Expr aSessOps Γ3 _))).cost +
        (Expr.v0 : Expr aSessOps Γ3 _).cost + 4 * q + 15180000 := by
    unfold stepKemFailSendFig8C; rw [liftCoinToFig8C_cost_local]
    exact stepKemFailSendAtomicC_cost q (.snd (.fst .v2)) (.fst (.snd .v2)) .v0
  let v5 : Expr aSessOps Γ6 (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hmk := mkPubAtomicC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB (Γ := Γ6)
    (scBase (.fst (.fst v5))) (.fst (.snd v5)) .v3 .v0
  let v7 : Expr aSessOps Γ8 (haltedSendInpT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have hsq := simSendQueryC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ8)
    (.fst (.snd v7)) (.snd .v0) (.fst (.snd (.snd v7))) (.fst (.snd (.snd (.snd v7)))) .v3
  let v4_pn : Expr aSessOps Γ10 U32 := .var (.succ (.succ (.succ (.succ .zero))))
  let v8_s1 : Expr aSessOps Γ10 (simMirT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let v9 : Expr aSessOps Γ10 (haltedSendInpT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have hps := scPostSendAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB (Γ := Γ10) (.fst (.fst v9)) v8_s1 (.fst (.snd v9))
    (.fst (.snd (.snd v9))) (isSomeE (.fst (.snd (.snd (.snd v9))))) (.fst .v2) v4_pn .v0
  have hb1 : bits 1 = 1 := rfl
  dsimp only [simFig8HaltedSendHookC, ReductionDsl.AtomicUnifBase.sort]
  dsimp only [Γ1, Γ2, Γ3, Γ4, Γ5, Γ6, Γ7, Γ8, Γ9, Γ10, haltedSendInpT,
    v5, v7, v4_pn, v8_s1, v9] at hnb hep hsf hkf hmk hsq hps ⊢
  generalize mNoBobEpoch0E (ℓ := ℓ) (Pt := Pt) (O' := _) _ _ = enb at hnb ⊢
  generalize mEpMgmtE (ℓ := ℓ) (Pt := Pt) (O' := _) qep _ _ _ = eep at hep ⊢
  generalize mSafeChE (ℓ := ℓ) (Pt := Pt) (O' := _) _ _ = esf at hsf ⊢
  generalize stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q _ _ _ = ckf at hkf ⊢
  generalize mkPubAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB _ _ _ _ = cmk at hmk ⊢
  generalize simSendQueryC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ _ _ _ _ = csq at hsq ⊢
  generalize scPostSendAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB _ _ _ _ _ _ _ _ = eps at hps ⊢
  dsimp only [Comp.sample, fig8SmIface, ReductionDsl.atomicSamplers, ReductionDsl.unifSamplers,
    ReductionDsl.AtomicUnifBase.cost, Comp.cost, Expr.cost, cost_eLet, cost_sOpPure,
    AtomicPureOp.cost, trE_cand, orE, isSomeE, CryptoGames.SM.pGet, scBase, ssMir, ssStopped,
    ssPn, mWin, mEpoch, mIdx, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hnb hep hsf hkf hmk hsq hps ⊢
  simp only [hb1] at hnb hep hsf hkf hmk hsq hps ⊢; omega

private theorem simFig8HaltedStepSendC_cost_local (idA idB : IdentityKey) (qep q : ℕ) :
    (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q).cost ≤
      16 * (ℓ / 32) + 4 * q + 2 * bits qep + 18000100 := by
  let Γu : List (Ty sSig) :=
    Ty.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hh := simFig8HaltedSendHookC_cost_local (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γu)
    .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  dsimp only [simFig8HaltedStepSendC]
  generalize simFig8HaltedSendHookC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γu) _ _ _ _ _ = ch at hh ⊢
  dsimp only [unpackSendQE, Comp.cost, Expr.cost, Expr.v0, Expr.v1] at hh ⊢
  simp only [Nat.reduceAdd, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte] at hh ⊢; omega

private theorem simHaltedStepDispatchC_cost_local {ι : Type} {T : OracleSpec ι} {I' : Iface sSig T}
    (q : ℕ) (cSend : Comp aSessOps I' [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)))
    (cCorr : Comp aSessOps I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp aSessOps I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q cSend cCorr cRecv).cost ≤
      max (max cSend.cost cCorr.cost) cRecv.cost + 152 * q + 8400 := by
  let Γr : List (Ty sSig) := Ty.prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γj := Ty.opt .nat :: Γr; let Γo := recvOutT ℓ Pt :: Γj
  have hf := findRevHonestIdxE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr)
    (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))
  have hk := kemOnDeliverPostAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γo) (.fst .v2) .v1 (.fst .v0) (.snd .v3)
  dsimp only [simHaltedStepDispatchC]
  generalize findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr) _ _ _ = ef at hf ⊢
  generalize kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γo) _ _ _ _ = ek at hk ⊢
  simp only [extractHaltedRecvOptE, isHaltedSendOrChallE, callSub1C, wkTop1Comp,
    callSub2C_cost_local, Comp.cost, Comp.renameM_cost, Expr.cost, scBase, ssHonest,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hf hk ⊢; omega

end F8StaticCost

private theorem simFig8HaltedRawStepC_cost_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  unfold simFig8HaltedRawStepC
  let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
    idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
  let cS := simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
  let cC := simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q
  let cR := recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp
  have h0 : (simHaltedStepDispatchC q cS cC cR).cost ≤ _ :=
    simHaltedStepDispatchC_cost_local (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q cS cC cR
  have hS : cS.cost ≤ _ := simFig8HaltedStepSendC_cost_local (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
  have hC : cC.cost ≤ _ := simFig8StepCorrC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q hℓ
  have hR : cR.cost ≤ _ :=
    recvHookOfBranchesC_cost C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp
  have hN := newSpec.hcost hℓ; have hSm := sameSpec.hcost hℓ
  have hbqep : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  exact h0.trans (by
    generalize cS.cost = aS at hS ⊢; generalize cC.cost = aC at hC ⊢
    generalize cR.cost = aR at hR ⊢; generalize sameSpec.comp.cost = aSm at hSm hR ⊢
    generalize newSpec.comp.cost = aN at hN hR ⊢; omega)

theorem simFig8Clamped_cost_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8
    R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2) := by
  intro R; dsimp only [R]; rw [v1SessionRedsHaltedClamped_simFig8_eq]
  by_cases hℓ : ℓ < 10 ^ 6
  · have hEq : simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q =
        simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
      unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    have hi := simFig8HaltedInitC_cost_le_local (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf : (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
      dsimp only [simFig8HaltedFinishC, Comp.cost, Expr.cost]; omega
    have hbqep : bits (min qep (q + 4) + 1) ≤ 32 :=
      bits_le_of_lt_pow (by decide) (by have := Nat.min_le_right qep (q + 4); omega)
    have hs := simFig8HaltedRawStepC_cost_local C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q hℓ
    dsimp only [simFig8RedProgHaltedReal]; exact ⟨by omega, by omega, by omega⟩
  · have hEq : simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q =
        dummyBoolSessionRed (fig8SmIface ℓ Pt) .unit := by
      unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]
    rw [hEq]; dsimp only [dummyBoolSessionRed, Comp.cost, Expr.cost]
    exact ⟨by omega, by omega, by omega⟩

/-- **`SessOK` certificate for `simFig8HaltedInitC`** (`xInit ≤ outerSessXI ℓ`). -/
theorem simFig8InitHaltedC_sessOK {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ => True)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (simFig8HaltedInitC C K Dh encPt encT decT lam))
      (fun _ v => F8Reach ℓ q q v.2) (outerSessXI ℓ) := by
  let P1 : Env [BV256, .unit] → Prop := fun ρ => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ)
  let hPoly := f8QuerySuite_toPolyPrim hPt hSuite
  dsimp only [simFig8HaltedInitC]
  rw [liftSessReC_bind]
  have hDraw := liftSessReC_draw256_f8_sessOK (P := fun _ : Env [.unit] => True)
    hw64 C K Dh encPt encT decT lam A qc
  have hVar : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.var .zero))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact hp)
      (fun _ _ _ => le_rfl)
  have hSimC : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (initSimCAtomicE .v0))
      (fun _ s => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q 0) s ∧ s.2.2.2 = [])
      (4 * 10 ^ 9 + 2 ^ 20) := by
    dsimp only [initSimCAtomicE, eLet, Expr.v0]
    exact (liftSessReE_letE_sessOK hVar (initSimCE_poly_sessOK (q := q) hw64 hw192 A qc fun b =>
      (spqrV1Init_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc hPoly
        (Γ := [BV256, .unit]) b).conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
  have hTr := initKemTrackAtomicE_poly_sessOK (q := q) (I := fig8SmIface ℓ Pt) hw64 hw192 A qc
    fun b => initV1BraidSt_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc hPoly
      (Γ := [BV256, .unit]) b
  have hUnit : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.unit : Expr _ [BV256, .unit] .unit)) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  refine (SessOK.bind hDraw ((liftSessReE_pair_sessOK hUnit (liftSessReE_pair_sessOK hSimC hTr)).conseq
    (fun _ hp => hp.2) (fun _ v _ hpost => ?_) le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) ?_
  · dsimp only [F8Reach]; rw [Nat.sub_self q]
    exact ⟨⟨hpost.2.1.1, hpost.2.2⟩,
      by change RawSnapsWF v.2.1.2.2.2; rw [hpost.2.1.2]; intro _ hm; cases hm⟩
  · dsimp only [outerSessXI]; clear * - hℓ; omega

/-- **`SessOK` certificate for `simFig8HaltedFinishC`** (`xFin ≤ outerSessXF`). -/
theorem simFig8FinishHaltedC_sessOK {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ => F8Reach ℓ q k (envHd ρ))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedFinishC C K Dh encPt encT decT lam))
      (fun _ _ => True) outerSessXF :=
  SessOK.ret A (spqrSiteD1600 (w := w) hw0 qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => Nat.zero_le _)

end StaticAndInitFinish

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
