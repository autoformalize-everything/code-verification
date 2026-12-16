/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import RAMWordWindow, RAMWidthOK, sessionRAMTimeMax, Fits appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij -- proof-setup: allow-public-import fig8SmDFWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend -- proof-setup: allow-public-import dfSendStepHaltedC, dfHaltedT, dfSendArgTH appear in exported signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# [H6] `compQFit` for the DF halted send `tr`/`ch` arm (`dfSendStepHaltedC`)

The only challenger queries in `dfSendStepHaltedC` are the final `.tr`/`.ch` queries; every other
sub-computation is query-free. `compFitsW` (from `dfStepHaltedC_send_sessOK.fits`) is threaded down
the walk, and the `lpubT` shape of the queried public key is the `WireSnapMkPubDFSessOK`
postcondition instantiated at the singleton env predicate.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 BV512 Comp Env Expr Iface SMTagDF Ty U32 atomicSessionOps atomicSig
  fig8SmIfaceDF lpubT smQT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfSendArgTH
  dfSendStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (scBase ssPq ssUnackA)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmDFChalPrefix fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (dfCryptoQuerySuite_opCap
  wireSnapMkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (dfSessQueryCodeAll_tight_XQ_le_of_sat
  layEnc_len_le_tyDomBits outerPrimCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach
  liftSessReE_ite_sessOK liftSessReE_pair_sessOK optBytesLitE_sessOK sessOpAnsCapLocal
  sessOpOfBaseTagLocal)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_query_qFree liftSessReE
  liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK
  bytes_len_le_of_sat dfStepHaltedC_send_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (sat_bv256 sat_plain)
open Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 (compQFit_mono
  liftSessReC_qpred_of_queriesIn_false queriesIn_liftCompEmpty_loc)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted

/-- Wire-length bound for a `fig8SmIfaceDF` challenger query: `encode (fig8DFToQ g₀ x)` is at most
`24 + tyDomBits` of any shape `x` satisfies. -/
theorem fig8DFToQ_encode_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (sh : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀))
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (hx : Sat (aEnc ℓ Pt) _ sh x) :
    (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length ≤ 24 + tyDomBits _ sh := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀)
    (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀)) sh x hx
  have hb := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).dom g₀)
          (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀))) x).length := by
    rw [fig8SmDFChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    have htag : ([true] ++ fig8SmDFChalPrefix g₀).length ≤ 24 := by
      cases g₀ <;> decide
    exact Nat.add_le_add_right htag _
  have hsum : (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length =
      (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length + 1 := rfl
  rw [hb, hsum] at hl
  omega

/-! ## `DFQuerySuite` inhabitation & generic `compQFit` walk steps -/

private theorem sessOpAnsCapLocal_eq' (ℓ : ℕ) (o : SessOp) :
    sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;> (try cases o) <;> rfl

private theorem sessOpOfBaseTagLocal_eq' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
  rcases g with ⟨(((_ | (⟨⟩ | _)) | _) | (⟨⟩ | _)) | _, h⟩ | (⟨s, h⟩ | _)
  · exact nomatch h
  case inr.inl => rcases s with _ | _ | (_ | _ | _ | _) <;> rfl
  all_goals rfl

theorem dfQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g _ _ hy := by
    rcases g with g₁ | (_ | _)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hcapEq : (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [sessOpOfBaseTagLocal_eq' g]
      cases sessOpOfBaseTag g with
      | none => rfl
      | some o => exact (sessOpAnsCapLocal_eq' ℓ o).symm
    have hxqEq : (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag
          fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0
            capTag fig8CapNat)).XQ g x
      rw [hcapEq]; rfl
    rw [hxqEq]; exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

section QFitWalkSteps

variable {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}

private theorem qfitW_bind {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {ρ : Env Γ} (hF : compFitsW w enc A (.bind c k) ρ)
    (hc : compQFit A Q c ρ)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc a x →
      compFitsW w enc A k (.cons x ρ) → compQFit A Q k (.cons x ρ)) :
    compQFit A Q (.bind c k) ρ :=
  ⟨hc, fun x hx => hk x hx (hF.2 x hx).1 (hF.2 x hx).2⟩

private theorem qfitW_ite {Γ : List (Ty S)} {t : Ty S} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {ρ : Env Γ} (hF : compFitsW w enc A (.ite b c d) ρ)
    (hc : b.eval ρ = true → compFitsW w enc A c ρ → compQFit A Q c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ → compQFit A Q d ρ) :
    compQFit A Q (.ite b c d) ρ := by
  have h2 := hF.2; revert h2; unfold compQFit
  cases hb : b.eval ρ
  · intro h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact hd hb h2
  · intro h2; simp only [↓reduceIte] at h2 ⊢; exact hc hb h2

private theorem qfitW_caseOpt {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t} {ρ : Env Γ} (hE : EnvFitsW w enc ρ)
    (hF : compFitsW w enc A (.caseOpt e n s) ρ)
    (hn : e.eval ρ = none → compFitsW w enc A n ρ → compQFit A Q n ρ)
    (hs : ∀ x, e.eval ρ = some x → ValFitsW w enc a x →
      compFitsW w enc A s (.cons x ρ) → compQFit A Q s (.cons x ρ)) :
    compQFit A Q (.caseOpt e n s) ρ := by
  have hv := exprFitsW_val w enc e ρ hE hF.1; have h2 := hF.2; revert hv h2; unfold compQFit
  cases hx : e.eval ρ with
  | none => intro _ h2; exact hn hx h2
  | some x => intro hv h2; exact hs x hx hv h2

end QFitWalkSteps

local macro "noq_tac" : tactic =>
  `(tactic| first | trivial | ((dsimp only [QueriesIn]) <;> trivial))

/-! ## Private DF Send Walk & `mkPub` Precondition -/

section SendWalkPriv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfQD" N => sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N

omit [BitCodec Pt] [SampleableType Pt] in
private theorem queriesIn_stepKemFailSendPolyC {q : ℕ} {ι : Type} {T : OracleSpec ι}
    {I' : Iface sSig T} (U : I'.Tag → Prop) {Γ : List (Ty sSig)}
    (trE : Expr aSessOps Γ (kemTrackT ℓ Pt)) (qBE : Expr aSessOps Γ .bool)
    (rqE : Expr aSessOps Γ BV512) :
    QueriesIn U (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.stepKemFailSendPolyC
      q (I := I') trE qBE rqE) := by noq_tac

omit [BitCodec Pt] [SampleableType Pt] in
private theorem queriesIn_mkPubAtomicDF {ι : Type} {T : OracleSpec ι} (I' : Iface sSig T)
    (U : I'.Tag → Prop) {Γ : List (Ty sSig)}
    (inpE : Expr aSessOps Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))) :
    QueriesIn U (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC I' inpE) := by
  refine ⟨trivial, ⟨⟨trivial, ?_⟩, trivial⟩⟩
  dsimp only [wk1Comp]; rw [renComp_eq_renameM]
  exact (queriesIn_renameM _ _).mpr (queriesIn_liftCompEmpty_loc _ _)

private theorem dfQ_send_le {N : ℕ} (hN : 16 * ℓ + 3750 ≤ N) {g₀ : SMTagDF} (hg : g₀ = .tr ∨ g₀ = .ch)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (hpub : match g₀, x with
      | .tr, (_, (pub, _), _) => SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) pub
      | .ch, (_, (pub0, _), (pub1, _), _) =>
          SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) pub0 ∧
          SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) pub1
      | _, _ => False) :
    (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length ≤ N := by
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  rcases hg with rfl | rfl
  · rcases x with ⟨qb, ⟨pub, m0⟩, rc⟩
    let sh : Shp ((fig8SmIfaceDF ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .tr sh (qb, ((pub, m0), rc))
      ⟨trivial, ⟨hpub, sat_plain m0⟩, by rcases rc with _ | r <;> [exact trivial; exact sat_bv256 r]⟩
    have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .tr) sh =
        1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)) := rfl
    rw [htb] at hl; omega
  · rcases x with ⟨qb, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rc⟩
    let sh : Shp ((fig8SmIfaceDF ℓ Pt).dom .ch) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .ch sh (qb, ((pub0, m0), ((pub1, m1), rc)))
      ⟨trivial, ⟨hpub.1, sat_plain m0⟩, ⟨hpub.2, sat_plain m1⟩,
        by rcases rc with _ | r <;> [exact trivial; exact sat_bv256 r]⟩
    have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .ch) sh =
        1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
          (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))) := rfl
    rw [htb] at hl; omega

private theorem mkPubDF_inp_sessOK {q k : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey)
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI) {Γ₀ : List (Ty sSig)}
    (st : (dfHaltedT ℓ Pt).denote) (hR : DFReach ℓ q k st) (qB : Bool) (m0 : Plain ℓ)
    (chal : Option (Plain ℓ)) (rOpt : Option (BitVec 512)) (ρ_in : Env Γ₀)
    (mep : (simMirT ℓ Pt).denote) (r : BitVec 512)
    (kout : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) (rc : Option (BitVec 256)) (pn : BitVec 32) :
    let inpT := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt
    let Γ₅ : List (Ty sSig) := [U32, .opt BV256, .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt), BV512, simMirT ℓ Pt, inpT] ++ Γ₀
    let ρ₅ : Env Γ₅ := .cons pn (.cons rc (.cons kout (.cons r (.cons mep (.cons (st, qB, m0, chal, rOpt) ρ_in)))))
    let inp5 : Expr aSessOps Γ₅ inpT := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
    let base5 := scBase (.fst (.fst (.fst inp5))); let q5 := Expr.fst (.snd inp5)
    let addr5 := Expr.ite (.and (.not q5) (ssUnackA base5))
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE (paramsV1 C K idA idB).addrAB) .none
    SessOK w sEnc A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (lDFE hw0 (.pair (pGet (ssPq base5) q5) (.pair .v3 (.pair .v0 addr5))))
      (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
      (0 + (0 + (0 + (0 + 2 ^ 20)))) := by
  intro inpT Γ₅ ρ₅ inp5 base5 q5 addr5
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64)
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have p0 := fun {t : Ty sSig} {B : ℕ} {Q : Env Γ₅ → t.denote → Prop} (e : Expr aSessOps Γ₅ t)
      (hno : AutoSessOuterdfSimPolyBase.exprNoOpArithCons 10 e)
      (hp : ∀ ρ, ρ = ρ₅ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) =>
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons (I := fig8SmIfaceDF ℓ Pt)
      (B := B) A (WD16 hw0 qc) e h10 hno hp
  have hOptLit : SessOK w sEnc A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (lDFE hw0 (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
        (paramsV1 C K idA idB).addrAB))
      (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) := by
    rw [liftSessReE_of_qFree]
    · have hBaseLit := optBytesLitE_sessOK hw64 hw192 hPt A qc (Γ := Γ₅) (paramsV1 C K idA idB).addrAB
        (fun v hv => (serializedPartyAddresses_len_le_36 .A .B v hv).trans (by decide))
      exact SessOK.ret A _ (fun ρ' _ hρ' => hBaseLit.fits ρ' trivial hρ')
        (fun _ _ _ addr haddr => by
          rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE_eval] at haddr
          exact (serializedPartyAddresses_len_le_36 .A .B addr haddr).trans (by decide))
        (fun ρ' _ hρ' => hBaseLit.dyn ρ' trivial hρ')
    · cases (paramsV1 C K idA idB).addrAB <;> rfl
  exact (liftSessReE_pair_sessOK
    (p0 (B := 0) (Q := fun _ (pq : Bytes) => pq.length ≤ 3000000) (pGet (ssPq base5) q5) (by trivial) fun _ h _ => by
      subst h; have hdiv : (outerPrimCap ℓ - 1) / 9 ≤ 3000000 :=
        (Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num)
      cases qB
      · exact (bytes_len_le_of_sat (m := 32) hR.1.1.1.1.2.1.1).trans hdiv
      · exact (bytes_len_le_of_sat (m := 32) hR.1.1.1.1.2.1.2).trans hdiv)
    (liftSessReE_pair_sessOK (p0 (B := 0) (Q := fun _ _ => True) .v3 trivial fun _ _ _ => trivial)
      (liftSessReE_pair_sessOK (p0 (B := 0) (Q := fun _ _ => True) .v0 trivial fun _ _ _ => trivial)
        (liftSessReE_ite_sessOK (p0 (B := 0) (Q := fun _ _ => True) (.and (.not q5) (ssUnackA base5))
            (by trivial) fun _ _ _ => trivial) hOptLit
          (p0 (B := 2 ^ 20) (Q := fun _ (y : Option Bytes) => ∀ addr, y = some addr → addr.length ≤ 64)
            (.none : Expr aSessOps Γ₅ (.opt (B 32))) (by trivial) fun _ _ _ _ h => nomatch h))))).conseq
    (Q' := fun _ (p : Bytes × BitVec 512 × BitVec 32 × Option Bytes) =>
      p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
    (fun _ h => h) (fun _ _ _ ⟨h1, _, _, h4⟩ => ⟨h1, h4⟩) le_rfl

private theorem qfit_mkPubDF_bind {N Be : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc)
    {Γ' : List (Ty sSig)} {t : Ty sSig}
    (inpE : Expr aSessOps Γ' (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    (k : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (.opt (.prod (B 32) lpubT) :: Γ') t)
    (ρ' : Env Γ') (hE : EnvFitsW w sEnc ρ')
    (hF : compFitsW w sEnc A (lDFC hw0 (.bind
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
        (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) inpE) k)) ρ')
    (hin : SessOK w sEnc A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ') (lDFE hw0 inpE)
      (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be)
    (hk : ∀ y, (∀ out, y = some out →
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2) →
      ValFitsW w sEnc (.opt (.prod (B 32) lpubT)) y →
      compFitsW w sEnc A (lDFC hw0 k) (.cons y ρ') →
      compQFit A (dfQD N) (lDFC hw0 k) (.cons y ρ')) :
    compQFit A (dfQD N) (lDFC hw0 (.bind
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
        (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) inpE) k)) ρ' := by
  rw [liftSessReC_bind] at hF ⊢
  refine qfitW_bind hF (compQFit_mono (by rintro (_ | _ | _) _ h <;> exact h) _ _
    (liftSessReC_qpred_of_queriesIn_false (qPredOut := fun q => (BitCodec.encode q).length ≤ N)
      (fig8SmDFWireBij ℓ Pt) A _ (queriesIn_mkPubAtomicDF _ _ inpE) ρ')) fun y hy hvy hFk =>
    hk y ((hMkPub inpE hin).post ρ' rfl hE y hy) hvy hFk

private theorem dfSendStepHaltedC_walk_qfit {qep q k N : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hN : 16 * ℓ + 3750 ≤ N) (idA idB : IdentityKey)
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc)
    (ρ : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    (hR : DFReach ℓ q k (envHd (envTl ρ))) (hE : EnvFitsW w sEnc ρ)
    (hF : compFitsW w sEnc A (lDFC hw0
      (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
        (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))) ρ) :
    compQFit A (dfQD N) (lDFC hw0
      (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
        (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))) ρ := by
  have noQ : ∀ {Γ' : List (Ty sSig)} {t : Ty sSig} (c : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ' t),
      QueriesIn (fun _ => False) c → ∀ ρ' : Env Γ', compQFit A (dfQD N) (lDFC hw0 c) ρ' :=
    fun c hc ρ' => compQFit_mono (by rintro (_ | _ | _) _ h <;> exact h) _ _
      (liftSessReC_qpred_of_queriesIn_false (qPredOut := fun q => (BitCodec.encode q).length ≤ N)
        (fig8SmDFWireBij ℓ Pt) A c hc ρ')
  rcases ρ with _ | ⟨⟨qB, m0, chal, rOpt⟩, _ | ⟨st, _ | ⟨qv, ρ0⟩⟩⟩
  change DFReach ℓ q k st at hR
  have hret : ∀ {Γ' : List (Ty sSig)} {t : Ty sSig} (e : Expr aSessOps Γ' t),
      qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true →
      lDFC hw0 (.ret e) = .ret e :=
    fun e he => liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e he
  dsimp only [dfSendStepHaltedC] at hF ⊢
  rw [liftSessReC_bind, hret _ rfl] at hF ⊢
  refine qfitW_bind hF trivial fun x hx hvx hF1 => ?_
  have hxe : x = (st, (qB, (m0, (chal, rOpt)))) := mem_gsupp_pure hx; subst hxe
  rw [liftSessReC_ite_qFree] at hF1 ⊢ <;> try rfl
  refine qfitW_ite hF1 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF2 => ?_
  rw [liftSessReC_caseOpt_qFree] at hF2 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvx, hE⟩ hF2 (fun _ _ => noQ _ (by noq_tac) _) fun mep _ hvm hF3 => ?_
  rw [liftSessReC_ite_qFree] at hF3 ⊢ <;> try rfl
  refine qfitW_ite hF3 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF4 => ?_
  rw [liftSessReC_bind] at hF4 ⊢
  refine qfitW_bind hF4 (noQ _ (by noq_tac) _) fun r _ hvr hF5 => ?_
  rw [liftSessReC_bind] at hF5 ⊢
  refine qfitW_bind hF5 (noQ _ (queriesIn_stepKemFailSendPolyC _ _ _ _) _) fun kout _ hvk hF6 => ?_
  rw [liftSessReC_ite_qFree] at hF6 ⊢ <;> try rfl
  refine qfitW_ite hF6 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF7 => ?_
  rw [liftSessReC_bind] at hF7 ⊢
  refine qfitW_bind hF7 (noQ _ (by noq_tac) _) fun rc _ hvrc hF8 => ?_
  rw [liftSessReC_bind] at hF8 ⊢
  refine qfitW_bind hF8 (noQ _ (by noq_tac) _) fun pn _ hvpn hF9 => ?_
  let ρ_in : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons (qB, m0, chal, rOpt) (.cons st (.cons qv ρ0))
  let ρ₅ := Env.cons (t := U32) pn (.cons (t := .opt BV256) rc (.cons (t := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt))
    kout (.cons (t := BV512) r (.cons (t := simMirT ℓ Pt) mep (.cons
      (t := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt)
      (st, qB, m0, chal, rOpt) ρ_in)))))
  have hE9 : EnvFitsW w sEnc ρ₅ := ⟨hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩
  refine qfit_mkPubDF_bind (Be := 0 + (0 + (0 + (0 + 2 ^ 20)))) hw0 A qc hMkPub _ _ ρ₅ hE9 hF9
    (mkPubDF_inp_sessOK hw0 hw64 hw192 hPt hℓ idA idB A qc st hR qB m0 chal rOpt ρ_in mep r kout rc pn)
    fun y hpost hvy hF10 => ?_
  rw [liftSessReC_caseOpt_qFree] at hF10 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvy, hE9⟩ hF10 (fun _ _ => noQ _ (by noq_tac) _) fun out hout _ _ => ?_
  have hpub := (hpost out hout).2
  rw [liftSessReC_bind]
  rw [liftSessReC_caseOpt_qFree] <;> try rfl
  rw [liftSessReC_query_qFree] <;> try rfl
  rw [liftSessReC_query_qFree] <;> try rfl
  refine ⟨?_, fun _ _ => noQ _ (by noq_tac) _⟩
  rcases chal with _ | m1
  · dsimp only [compQFit, sessChalQDom, Expr.eval, Expr.v0, Expr.v3, Env.get]
    exact dfQ_send_le hN (Or.inl rfl) (qB, (out.2, m0), rc) hpub
  · dsimp only [compQFit, sessChalQDom, Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact dfQ_send_le hN (Or.inr rfl) (qB, (out.2, m0), (out.2, m1), rc) ⟨hpub, hpub⟩

end SendWalkPriv

/-! ## Public Halted Send `compQFit` Theorems -/

/-- **[H6] DF send `tr`/`ch` arm, generic query budget `N ≥ 16ℓ + 3750`.** -/
theorem dfStepHaltedC_send_qfitN {ℓ w n qep q k N : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (hN : 16 * ℓ + 3750 ≤ N)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {P : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → DFReach ℓ q k (envHd (envTl ρ))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
            (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))) ρ := by
  intro hw0 J A _Qd ρ hp hE
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  have hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc := by
    intro _ _ inpE _ hinp
    exact (wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc
      (dfCryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n)) inpE
      (hinp.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2⟩) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩)
      (by have : (2 ^ 20 : ℕ) + 2 ^ 39 ≤ 2 ^ 40 := by norm_num
          omega)
  have hSOK := dfStepHaltedC_send_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq
    (fits_mono (Nat.le_succ qep) hqep) idA idB (fig8DFAnsCap ℓ q n)
    (fits_fig8DFAnsCap hWin hℓ hq32 hW) ⟨le_rfl, le_rfl⟩ A qc
    (dfQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hw192 (fig8DFAnsCap ℓ q n))
    hMkPub (Sum.inl (Sum.inl (Sum.inr (Party.A, ([] : Bytes)))))
  exact dfSendStepHaltedC_walk_qfit hw0 hw64 hw192 hPt hℓ hN idA idB A qc hMkPub ρ
    (hP ρ hp) hE (hSOK.fits ρ (hP ρ hp) hE)

/-- **[H6] DF send `tr`/`ch` arm** (frozen signature; budget `sessQueryMaxF8 ℓ n`). -/
theorem dfStepHaltedC_send_qfit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {P : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → DFReach ℓ q k (envHd (envTl ρ))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
            (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))) ρ :=
  dfStepHaltedC_send_qfitN hWin hPt hℓ hq32 hk0 hkq hW hqep
    (by dsimp only [sessQueryMaxF8]; omega) C K idA idB Dh encPt encT decT lam hP

end Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
