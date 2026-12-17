/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs  -- proof-setup: allow-public-import hop2LookupE, auxConsLazy, hasSenderChainE2EE, needsDHE2EE, sendHalfRealE2EE, prepHop2DHStateE2EE, dhTargetPtAtomicE, hop2BadAtE2EE, hop2CommitE, hop2AuxTy, hop2UpdTy, and hop2EntryTy appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in ok_prepHop2DHStateE2EE_tight
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, and noPtEqE appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2LiftCtx appears in ok_hop2LookupE
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkHop2PureKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

/-!
# Hop-2 Receive-Expression `SessOK` Certificates (`Session/SpkHop2RecvExprSOK`)

**Not trusted.** Mode-generic `Hop2LiftCtx.OK` and `SpkLiftCtx.OK` certificates for the Hop-2
receive-side sub-expressions in `SpkHop2RInDefs` (`#28` `hop2PrgRedK` and `#29` `hop2PrfRedK`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.SM (isSomeE orE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV256 Comp Env Expr GhostStT IdKey PK PtT Ty Var
  atomicPureOps atomicSessionOps atomicSig bits drRecvChainT drSenderChainT ghostPartsT
  ghostSplitEval ghostStIo liftRen signalParsedT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpRcs gpRemId gpSc gpVer pushEvict5E)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCryptoOpExpr liftCtx
  liftExpr liftOpExpr liftPureOpExpr liftVar sessPureOp sessSymOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (dhTargetPtAtomicE
  hasSenderChainE2EE hop2AuxTy hop2BadAtE2EE hop2EntryTy hop2LookupE needsDHE2EE
  prepHop2DHStateE2EE sCurveOp sGroupOp sPtDecOp sendHalfRealE2EE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW
  fitsW_of_lt64 fw_scalarPureOp ok_pureE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (fw_pushEvict5E lExprDr)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (ok_decEncCheck ok_ghostStateJoin
  ok_ptDecPk ok_ptIsZero ok_sessionKeyPairGen ok_sessionRootCreateChain ok_signalMsgParse)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt (ok_letE ok_pairE)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bool ok_caseOptE
  ok_fstE ok_iteE ok_none ok_notE ok_pureOpE ok_sndE ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx oPtEq unqueryPtEqC
  unqueryPtEqC_renameM_eq)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (sat_ghostJoinPartsShpW_of_invs)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx ghostJoinPartsShpW
  ghostSnapPartsShpW ghostSnapWFW_ioW_split ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts
  liftE_renameM_eq noPtEqE noSamp_liftE_local spkPureOnlyE)

namespace Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK

/-! ## §1. Tight `.ghostStateSplit`, `.pkEq`, & `Hop2AuxCoreInv` Helpers -/

section Helpers

private theorem sum_map_le_mul_local {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

private theorem opt_io_le_local {S : ReductionDsl.Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with | none => exact Nat.le_add_right 1 c | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le_local {S : ReductionDsl.Sig} {a b : Ty S} {x : (a.prod b).denote}
    {ca cb : ℕ} (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le_local {S : ReductionDsl.Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul_local c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

private theorem ghostSnapWFW_ioW_split_300k {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hep144 : epMax ≤ 2 ^ 144) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 300000 := by
  have heq := congrArg List.length (encode_ghostState_eq g); have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have h9 := aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  have hpqBytes : g.session.pqRatchetState.length ≤ 3728271 := by
    change (BitCodec.encode g.session.pqRatchetState).length = _ at h9; omega
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by have := bits_mono (hep.trans hep144); omega
  have hcEpsSum : ((g.chainEpochs : List ℕ).map fun e => bits e / 256 + 1).sum ≤
      2 * g.chainEpochs.length :=
    sum_map_le_mul_local 2 _ g.chainEpochs fun e he => by have := bits_mono ((hcEps e he).trans hep144); omega
  have hrcSum : (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
      5 * (8 + 2000 * 3) := by
    have := sum_map_le_mul_local 6008
      (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
      g.session.receiverChains fun rc hrc => by
        obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
        have := sum_map_le_mul_local 3
          (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
            (mk.seed.length + 31) / 32 + 2)
          rc.messageKeys fun mk hmk => by rw [hmkS mk hmk]
        omega
    omega
  have hgio : ghostStIo g ≤ 148000 := by unfold ghostStIo; omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 148000 := by
    have hrem := opt_io_le_local (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2)
      g.session.remoteIdentity fun _ _ => le_rfl
    have hsc := opt_io_le_local (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8)
      (g.session.senderChain.map fun sc => ((sc.ratchetKey.publicKey,
        CryptoGames.HKDF.bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
        (sc.chainKey.key, sc.chainKey.index))) fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io g.chainEpochs ≤ 1 + 2 * 5 :=
      list_io_le_local (a := Ty.nat (S := atomicSig ℓ Pt)) 2 5 g.chainEpochs hcEpsLen
        fun e he => by
          show bits e / 256 + 1 ≤ 2
          have := bits_mono ((hcEps e he).trans hep144); omega
    have hrcs : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io
        ((g.session.receiverChains.take 5).map fun rc => (rc.senderRatchetKey,
          (rc.chainKey.map fun ck => (ck.key, ck.index),
           rc.messageKeys.map fun mk => (CryptoGames.HKDF.bytesToKey32 mk.seed, mk.counter)))) ≤
        1 + 6010 * 5 :=
      list_io_le_local 6010 5 _
        (by rw [List.length_map]; exact List.length_take_le 5 _) fun x hx => by
        obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hx
        exact (prod_io_le_local (ca := 2) le_rfl
          (prod_io_le_local (opt_io_le_local (c := 3) _ fun _ _ => le_rfl)
            (list_io_le_local 3 2000 _
              (by rw [List.length_map]; exact (hrcEl rc (List.mem_of_mem_take hrc)).1)
              fun _ _ => le_rfl))).trans (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io g.session.pqRatchetState ≤ 116510 := by
      show (g.session.pqRatchetState.length + 31) / 32 + 1 ≤ 116510; omega
    exact (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
      (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local hrem (prod_io_le_local (ca := 1) le_rfl
        (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
          (prod_io_le_local hepIo (prod_io_le_local hcEpsIo
            (prod_io_le_local hsc (prod_io_le_local hrcs hpqIo))))))))))).trans (by decide)
  change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 300000; omega

/-- Dynamic invariant on encoded `Hop2Aux Pt`. -/
@[expose] def Hop2AuxCoreInv {ℓ : ℕ} {Pt : Type} (done : ℕ)
    (aux : (hop2AuxTy ℓ Pt).denote) : Prop :=
  aux.1.length ≤ done ∧ aux.2.1.length ≤ done + 1 ∧
  (∀ j, aux.2.2.1.1 = some j → j ≤ 2 * done + 1) ∧
  (∀ j, aux.2.2.1.2 = some j → j ≤ 2 * done + 1)

theorem hop2AuxCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} (hd : d₁ ≤ d₂)
    {aux : (hop2AuxTy ℓ Pt).denote} (h : Hop2AuxCoreInv d₁ aux) : Hop2AuxCoreInv d₂ aux :=
  ⟨h.1.trans hd, h.2.1.trans (Nat.add_le_add_right hd 1),
    (fun j hj => (h.2.2.1 j hj).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 1)),
    fun j hj => (h.2.2.2 j hj).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 1)⟩

end Helpers

/-! ## §2. Mode-Generic Receive-Expression Certificates (`#1`–`#7`) -/

section RecvExprs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private theorem ok_ghostStateSplit_481M (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (eg : Expr AOps Γ GhostStT)
    {Qg : Env Γ → GhostState Bytes → Prop} {Ba : ℕ}
    (hg : ctx.OK P (.ret eg) (fun ρ g => GhostSnapWFW epMax g ∧ Qg ρ g) Ba) :
    ctx.OK P (.ret (sessPureOp .ghostStateSplit eg))
      (fun ρ parts => Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax) parts ∧
        ∃ g, parts = ghostSplitEval g ∧ GhostSnapWFW epMax g ∧ Qg ρ g) (Ba + 481000000) :=
  ok_pureOpE ctx .ghostStateSplit eg hg
    (fun _ _ _ ⟨hwf, _⟩ => ghostSnapWFW_valFitsW_parts ctx.hw64 hepFit hwf)
    (fun _ _ _ ⟨hwf, _⟩ => (ghostSnapWFW_ioW_split ctx.hw64 ctx.hw192 hep144 hwf).2)
    (fun _ g _ ⟨hwf, _⟩ => by
      have := ghostSnapWFW_ioW_split_300k (ℓ := ℓ) (Pt := Pt) hep144 hwf
      have hc : AtomicPureOp.cost ℓ .ghostStateSplit = 16 := rfl; rw [hc]; omega)
    (fun _ g _ ⟨hwf, hqg⟩ => ⟨ghostSnapWFW_sat_parts hwf, g, rfl, hwf, hqg⟩)

private theorem pkEq_fits_work (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (x : PublicKey × PublicKey) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .pkEq x + 1)) ∧
    (0 + 0) + ctx.W.f (.inl (.inl (.inl (.inl .pkEq)))) x ≤ 2 ^ 19 :=
  ⟨fitsW_of_lt64 ctx.hw64 (by show 16 * w * (((1 + 2 + 2) + 1) + 1) < 2 ^ 64; have := ctx.hw192; omega),
   by have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl .pkEq)))) (by rintro ⟨⟩) x
      change ctx.W.f (.inl (.inl (.inl (.inl .pkEq)))) x ≤ 1600 * 2 + 1600 * ((1 + 2 + 2) + 1) at h1; omega⟩

private theorem ghostSplit_work_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    ctx.W.f (.inl (.inl (.inl (.inl .ghostStateSplit)))) g ≤ 481000000 := by
  have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl .ghostStateSplit)))) (by rintro ⟨⟩) g
  have hio := ghostSnapWFW_ioW_split_300k (ℓ := ℓ) (Pt := Pt) hep144 hg
  change ctx.W.f (.inl (.inl (.inl (.inl .ghostStateSplit)))) g ≤
    1600 * 16 + 1600 * (atomicPureOps ℓ Pt).ioW .ghostStateSplit g at h1; omega

private theorem liftReE_congr_local (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t)
    {c₂ : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    ctx.liftReE e =
      reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  cases heq; rfl

private theorem noSamp_wk_e_local (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ Δ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true,
      reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
      (ctx.liftReE e).renameM ξ := by
  have heq := liftE_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e ξ
  have h0 := noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (e.renameM ξ)
  refine ⟨heq ▸ h0, (liftReE_congr_local ctx (e.renameM ξ) heq _).symm.trans (ctx.liftReE_renameM e ξ)⟩

/-- **`Hop2LiftCtx.OK` for `hop2LookupE` (`#1`)**. -/
theorem ok_hop2LookupE (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (L : ℕ) (hLFit : Fits w L) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt))) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hnoL : noPtEqE lE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true)
    {Bl Bt Bq : ℕ}
    (hl : hctx.base.OK P (.ret lE) (fun _ _ => True) Bl)
    (ht : hctx.base.OK P (.ret tE) (fun _ _ => True) Bt)
    (hq : hctx.base.OK P (.ret qE) (fun _ _ => True) Bq) :
    hctx.OK P (.ret (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L lE tE qE))
      (fun _ _ => True) (Bl + Bt + Bq + L * 2 ^ 26 + 2 ^ 25) := by
  dsimp only [hop2LookupE]
  have harg : hctx.OK P (.ret (.pair lE (.pair tE qE))) (fun _ _ => True) (Bl + (Bt + Bq)) :=
    (ok_pairE hctx lE (.pair tE qE) (hctx.of_noPtEqC hnoL hl)
      (ok_pairE hctx tE qE (hctx.of_noPtEqC hnoT ht) (hctx.of_noPtEqC hnoQ hq))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  let Γ1 : List (Ty ASig) := .prod (.list (hop2EntryTy ℓ Pt)) (.prod .nat PtT) :: Γ
  let Γ3 : List (Ty ASig) := hop2EntryTy ℓ Pt :: .opt BV256 :: Γ1
  let eqNE : Expr AOps Γ3 .bool := .eqN (.fst (.snd .v2)) (.fst (.fst .v0))
  let ptArgE : Expr AOps Γ3 (.prod PtT PtT) := .pair (.snd (.snd .v2)) (.snd (.fst .v0))
  let ptEqE : Expr AOps Γ3 .bool := sGroupOp .ptEq ptArgE
  let condE : Expr AOps Γ3 .bool := .and eqNE ptEqE
  let fBody : Expr AOps Γ3 (.opt BV256) := .ite condE (.some (.snd .v0)) .v1
  let foldE : Expr AOps Γ1 (.opt BV256) := .foldrB L (.fst .v0) .none fBody
  refine (ok_letE (Bb := L * 2 ^ 26 + 2 ^ 25) hctx (.pair lE (.pair tE qE)) foldE harg ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hqPtEq : qFree hctx.base.tbl ptEqE = false := by
    dsimp only [ptEqE, sGroupOp, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessGroupOp, qFree]
    change (!(hctx.base.tbl oPtEq).isSome && _) = false; rw [hctx.hSomPtEq]; rfl
  have hqCond : qFree hctx.base.tbl condE = false := by dsimp only [condE, qFree]; rw [hqPtEq, Bool.and_false]
  have hqBody : qFree hctx.base.tbl fBody = false := by dsimp only [fBody, qFree]; rw [hqCond, Bool.false_and, Bool.false_and]
  have hqFold : qFree hctx.base.tbl foldE = false := by dsimp only [foldE, qFree]; rw [hqBody, Bool.and_false]
  have hCondOK : hctx.OK (fun _ : Env Γ3 => True) (.ret condE) (fun _ _ => True) 8192 := by
    let ξ_b : ∀ ⦃u⦄, Var Γ3 u → Var (.bool :: Γ3) u := fun ⦃_⦄ v => .succ v
    have hlC : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl condE =
        .bind (.ret eqNE) (.bind ((liftE _ _ _ _ ptEqE).renameM ξ_b) (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
      change guardQ hctx.base.tbl condE _ = _; dsimp only [guardQ]; rw [hqCond]; rfl
    obtain ⟨_, hwkPt⟩ := noSamp_wk_e_local hctx.base ptEqE ξ_b
    change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W _
      (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE condE)) _ 8192
    rw [liftReE_congr_local hctx.base condE hlC
      (hlC ▸ noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb
        hctx.base.tbl hctx.base.stbl isSamplePt condE)]
    dsimp only [dropSamplePtC, reSampC, unqueryPtEqC, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret]
    rw [hwkPt, unqueryPtEqC_renameM_eq hctx.ptEqTag? _ ξ_b]
    have hPtOK := hctx.ok_ptEq (P := fun _ => True) ptArgE rfl
      (ok_pureE (P := fun _ => True) (Q := fun _ _ => True) (B := 0) hctx.base ptArgE rfl rfl
        fun _ _ _ => ⟨⟨trivial, trivial⟩, le_rfl, trivial⟩)
    exact (SessOK.bind
      (SessOK.ret hctx.base.A hctx.base.W (e := eqNE) (Q := fun _ _ => True) (B := 0)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
      (SessOK.bind (SessOK.renameM (Q' := fun _ _ => True) ξ_b hPtOK fun ρ' _ hρ' => by
          rcases ρ' with _ | ⟨_, ρ0⟩
          exact ⟨ρ0, trivial, hρ'.2, (fun _ _ => rfl), fun _ _ => trivial⟩)
        (SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
          (e := .and (.var (.succ .zero)) (.var .zero)) (Q := fun _ _ => True) (B := 0)
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hBodyOK : hctx.OK (fun _ : Env Γ3 => True) (.ret fBody) (fun _ _ => True) (2 ^ 26) := by
    have hlB : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl fBody =
        .bind (liftE _ _ _ _ condE)
          (.ite (.var .zero) (.ret (.some (.snd (.var (.succ .zero)))))
            (.ret (.var (.succ (.succ .zero))))) := by
      change guardQ hctx.base.tbl fBody _ = _; dsimp only [guardQ]; rw [hqBody]; rfl
    change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W _
      (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE fBody)) _ (2 ^ 26)
    rw [liftReE_congr_local hctx.base fBody hlB
      (hlB ▸ noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb
        hctx.base.tbl hctx.base.stbl isSamplePt fBody)]
    exact (SessOK.bind hCondOK (SessOK.ite (b := .var .zero) (Bb := 0) (Bbody := 0)
      (fun _ _ _ => ⟨trivial, le_rfl⟩)
      (SessOK.ret hctx.base.A hctx.base.W (e := .some (.snd (.var (.succ .zero))))
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
      (SessOK.ret hctx.base.A hctx.base.W (e := .var (.succ (.succ .zero)))
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  let ξ_f : ∀ ⦃u⦄, Var Γ3 u → Var (hop2EntryTy ℓ Pt :: .opt BV256 :: .opt BV256 ::
      .list (hop2EntryTy ℓ Pt) :: .list (hop2EntryTy ℓ Pt) :: Γ1) u :=
    liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))
  have hlF : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl foldE =
      .bind (.ret (.fst .v0))
        (.bind (.foldM L (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind (.ret .none)
            (.foldM L (.var (.succ .zero)) (.var .zero) ((liftE _ _ _ _ fBody).renameM ξ_f)))) := by
    change guardQ hctx.base.tbl foldE _ = _; dsimp only [guardQ]; rw [hqFold]; rfl
  obtain ⟨_, hwkB⟩ := noSamp_wk_e_local hctx.base fBody ξ_f
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W _
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE foldE)) _ (L * 2 ^ 26 + 2 ^ 25)
  rw [liftReE_congr_local hctx.base foldE hlF
    (hlF ▸ noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb
      hctx.base.tbl hctx.base.stbl isSamplePt foldE)]
  dsimp only [dropSamplePtC, reSampC, unqueryPtEqC, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret]
  rw [hwkB, unqueryPtEqC_renameM_eq hctx.ptEqTag? _ ξ_f]
  refine SessOK.conseq (Q := fun _ _ => True) (B' := L * 2 ^ 26 + 2 ^ 25)
    (SessOK.bind
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
        (e := .fst (.var .zero)) (Q := fun _ _ => True) (B := 0)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
      (SessOK.bind
        (SessOK.foldM (Bl := 0) (Bz := 0) (Bf := 0) L (.var .zero) .nil
          (.ret (.cons (.var .zero) (.var (.succ .zero)))) (fun _ _ => True)
          (fun _ j acc => acc.length ≤ j) hLFit
          (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial⟩)
          (fun _ _ _ => ⟨trivial, le_rfl, le_rfl⟩)
          (fun j hj => SessOK.ret hctx.base.A hctx.base.W
            (e := .cons (.var .zero) (.var (.succ .zero)))
            (fun ρa ⟨_, _, hacc⟩ _ => by
              rcases ρa with _ | ⟨_, _ | ⟨acc0, _⟩⟩
              change acc0.length ≤ j at hacc
              exact ⟨trivial, trivial, fits_mono (by show acc0.length + 1 ≤ L; omega) hLFit⟩)
            (fun ρa ⟨_, _, hacc⟩ _ => by
              rcases ρa with _ | ⟨x0, _ | ⟨acc0, _⟩⟩
              change acc0.length ≤ j at hacc
              show (x0 :: acc0).length ≤ j + 1; rw [List.length_cons]; omega)
            (fun _ _ _ => le_rfl)))
        (SessOK.bind
          (SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
            (e := (.none : Expr AOps _ (.opt BV256))) (Q := fun _ _ => True) (B := 0)
            (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
          (SessOK.foldM (Bl := 0) (Bz := 0) (Bf := 2 ^ 26) L (.var (.succ .zero)) (.var .zero)
            ((hctx.liftUqC (.ret fBody)).renameM ξ_f) (fun _ _ => True) (fun _ _ _ => True) hLFit
            (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial⟩)
            (fun _ _ _ => ⟨trivial, le_rfl, trivial⟩)
            (fun _ _ => SessOK.renameM (Q' := fun _ _ => True) ξ_f hBodyOK fun ρa _ hρa => by
              rcases ρa with _ | ⟨e0, _ | ⟨a0, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ1⟩⟩⟩⟩⟩
              exact ⟨.cons e0 (.cons a0 ρ1), trivial, ⟨hρa.1, hρa.2.1, hρa.2.2.2.2.2⟩,
                (fun ⦃_⦄ v => by dsimp only [Γ3] at v; rcases v with _ | (_ | _) <;> rfl),
                fun _ _ => trivial⟩)))))
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`SpkLiftCtx.OK` for `hasSenderChainE2EE` (`#2`)**. -/
theorem ok_hasSenderChainE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {P : Env [GhostStT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ)) :
    ctx.OK P (.ret (LE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ _ => True) (2 ^ 29) := by
  dsimp only [hasSenderChainE2EE, isSomeE, gpSc, e2ePureOp, liftExpr, liftOpExpr, liftPureOpExpr, liftVar, Expr.v0]
  refine (ok_caseOptE (Be := 0 + 481000000) (Bbody := 0) ctx _ _ _
    (ok_fstE ctx _ (ok_sndE ctx _ (ok_sndE ctx _ (ok_sndE ctx _ (ok_sndE ctx _
      (ok_sndE ctx _ (ok_sndE ctx _ (ok_sndE ctx _ (ok_sndE ctx _ (ok_sndE ctx _
        (ok_ghostStateSplit_481M (Qg := fun _ _ => True) ctx hepFit hep144 (.var .zero)
          ((ok_var ctx .zero).conseq (fun _ h => h)
            (fun ρ g hp hg => by cases ρ with | cons g0 _ => subst hg; exact ⟨hP _ hp, trivial⟩) le_rfl))))))))))))
    ((ok_bool ctx false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((ok_bool ctx true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)

/-- **`SpkLiftCtx.OK` for `needsDHE2EE` (`#3`)**. -/
theorem ok_needsDHE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {P : Env [.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (PK (ℓ := ℓ) (Pt := Pt))] → Prop}
    (hP : ∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ).1) :
    ctx.OK P (.ret (LE (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ _ => True) (2 ^ 29) := by
  have hf5 := fitsW_of_lt64 ctx.hw64 (by decide : 5 < 2 ^ 64)
  exact ok_pureE ctx _ rfl rfl fun ρ hp _ => by
    rcases ρ with _ | ⟨⟨g0, srk0⟩, _ | _⟩
    have hg : GhostSnapWFW epMax g0 := hP (.cons (g0, srk0) .nil) hp
    have hws := ghostSplit_work_le ctx hep144 hg
    dsimp only [needsDHE2EE, gpRcs, e2ePureOp, liftExpr, liftOpExpr, liftPureOpExpr, liftVar,
      Expr.v0, Expr.v1]
    refine ⟨⟨hf5, ⟨trivial, ghostSnapWFW_valFitsW_parts ctx.hw64 hepFit hg,
      (ghostSnapWFW_ioW_split ctx.hw64 ctx.hw192 hep144 hg).2⟩,
      fun rc _ => ⟨⟨trivial, trivial⟩, trivial, (pkEq_fits_work ctx (rc.1, srk0)).1⟩⟩, ?_, trivial⟩
    have hloop := loopX_le_mul 5 (2 ^ 19)
      ((ghostSplitEval (ℓ := ℓ) (Pt := Pt) g0).2.2.2.2.2.2.2.2.2.2.1)
      fun rc => (pkEq_fits_work ctx (rc.1, srk0)).2
    dsimp only [exprWork, Expr.eval, Env.get]
    change (0 + ctx.W.f (.inl (.inl (.inl (.inl .ghostStateSplit)))) g0) +
      loopX 5 ((ghostSplitEval (ℓ := ℓ) (Pt := Pt) g0).2.2.2.2.2.2.2.2.2.2.1)
        (fun rc => (0 + 0) + ctx.W.f (.inl (.inl (.inl (.inl .pkEq)))) (rc.1, srk0)) ≤ 2 ^ 29
    omega

/-- **`SpkLiftCtx.OK` for `sendHalfRealE2EE` (`#4`)**. -/
theorem ok_sendHalfRealE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {P : Env [.prod BV256 (.prod (PK (ℓ := ℓ) (Pt := Pt)) BV256)] → Prop} :
    ctx.OK P (.ret (LE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ _ => True) (2 ^ 28) := by
  dsimp only [sendHalfRealE2EE, e2eCryptoOp, liftExpr, liftOpExpr, liftCryptoOpExpr, liftVar, Expr.v0]
  exact (ok_sessionRootCreateChain ctx _
    ((ctx.ok_pairE _ _ (ok_fstE ctx _ (ok_var ctx .zero))
      (ctx.ok_pairE _ _ (ok_fstE ctx _ (ok_sndE ctx _ (ok_var ctx .zero)))
        (ok_sndE ctx _ (ok_sessionKeyPairGen ctx _ ((ok_sndE ctx _ (ok_sndE ctx _ (ok_var ctx .zero))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)

/-- **`SpkLiftCtx.OK` for `dhTargetPtAtomicE` (`#6`)**. -/
theorem ok_dhTargetPtAtomicE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (srkE : Expr AOps Γ PK) (_hno : noPtEqE srkE = true)
    {Bsrk : ℕ} (hsrk : ctx.OK P (.ret srkE) (fun _ _ => True) Bsrk) :
    ctx.OK P (.ret (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) srkE))
      (fun _ _ => True) (Bsrk + 2 ^ 26) := by
  dsimp only [dhTargetPtAtomicE, orE, sPtDecOp, sGroupOp, sCurveOp, Expr.v0, Expr.v1]
  refine (ctx.ok_letE (Qu := fun _ _ => True) (Bb := (0 + 2 ^ 21) + ((0 + 2 ^ 21 + (0 + 2 ^ 21)) + 0))
    srkE _ hsrk ?_).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine ok_caseOptE (Be := 0 + 2 ^ 21) (Bbody := (0 + 2 ^ 21 + (0 + 2 ^ 21)) + 0) ctx _ _ _
    (ok_ptDecPk ctx (.var .zero) ((ok_var ctx .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    ((ok_none ctx).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) ?_
  exact ok_iteE (Bc := 0 + 2 ^ 21 + (0 + 2 ^ 21)) (Bbody := 0) ctx _ _ _
    (ok_iteE (Q := fun _ _ => True) (Bc := 0 + 2 ^ 21) (Bbody := 0 + 2 ^ 21) ctx _ _ _
      (ok_ptIsZero ctx (.var .zero) ((ok_var ctx .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
      ((ok_bool ctx true).conseq (fun _ h => h) (fun _ _ _ _ _ => trivial) (by decide))
      ((ok_notE ctx _ (ok_decEncCheck ctx (.var (.succ .zero))
        ((ok_var ctx (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ _ _ => trivial) le_rfl))
    ((ok_none ctx).conseq (fun _ h => h) (fun _ _ _ _ _ => trivial) le_rfl)
    ((ctx.ok_someE (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ => trivial) le_rfl)

private theorem ok_prepHop2DHStateE2EE_of_pqLe (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {P : Env [.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (.prod (PK (ℓ := ℓ) (Pt := Pt))
        (.prod BV256 (.prod BV256 (.prod BV256 BV256))))] → Prop}
    (hP : ∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ).1 ∧ (envHd ρ).1.session.pqRatchetState.length ≤ 352000) :
    ctx.OK P (.ret (LE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ out => ∀ g', out = some g' → GhostSnapWFW (epMax + 1) g' ∧ g'.session.pqRatchetState.length ≤ 352000)
      (2 ^ 33) := by
  have hepFit0 : Fits w epMax := fits_mono (Nat.le_succ epMax) hepFit
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  dsimp only [prepHop2DHStateE2EE]
  change ctx.OK P (.ret (.letE (sessPureOp .ghostStateSplit (.fst (.var .zero))) _)) _ (2 ^ 33)
  have hsplit : ctx.OK P (.ret (sessPureOp .ghostStateSplit (.fst (.var .zero))))
      (fun _ parts => Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax) parts ∧
        parts.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000) (0 + 481000000) :=
    (ok_ghostStateSplit_481M (Qg := fun _ g => g.session.pqRatchetState.length ≤ 352000)
      ctx hepFit0 hep144_0 (.fst (.var .zero))
      ((ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h)
        (fun ρ _ hp ⟨_, hx, hp0⟩ => by cases ρ with | cons _ _ => subst hp0 hx; exact hP _ hp) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ ⟨hsat, _, hpeq, _, hpq⟩ => ⟨hsat, hpeq ▸ hpq⟩) le_rfl
  refine (ctx.ok_letE (sessPureOp .ghostStateSplit (.fst (.var .zero))) _ hsplit ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (show (0 + 481000000) + (0 + (2 ^ 24 + 2 ^ 32)) ≤ 2 ^ 33 by decide)
  let tInE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT (.prod CryptoVerification.E2E.Costed.PK
      (.prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV256
        (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256))))
  let Γ2E : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [CryptoVerification.E2E.Costed.drSenderChainT, CryptoVerification.E2E.Costed.ghostPartsT, tInE]
  let z32E : Expr EOps Γ2E _ := e2ePureOp (.u32Lit 0#32) .unit
  let o32E : Expr EOps Γ2E _ := e2ePureOp (.u32Lit 1#32) .unit
  let curE : Expr EOps Γ2E _ := .snd (.snd .v0)
  let prevCtrE : Expr EOps Γ2E _ :=
    .ite (e2ePureOp .u32Eq (.pair curE z32E)) z32E (e2ePureOp .u32Sub (.pair curE o32E))
  let newRcE : Expr EOps Γ2E CryptoVerification.E2E.Costed.drRecvChainT :=
    .pair (.fst (.snd .v2))
      (.pair (.some (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) z32E)) .nil)
  let ep1E : Expr EOps Γ2E .nat := .add (gpEp .v1) (.nat 1)
  let bodyJoinE := gpMk (gpIsB .v1) (gpVer .v1) (gpLocId .v1) (gpRemId .v1) (.fst (.snd (.snd (.snd .v2))))
    prevCtrE (gpPend .v1) ep1E (pushEvict5E (gpCEps .v1) ep1E)
    (.some (.pair (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd .v2))))
      (.pair (.snd (.snd (.snd (.snd (.snd .v2))))) z32E)))
    (pushEvict5E (gpRcs .v1) newRcE) (gpPqSt .v1)
  change ctx.OK _ (.ret (.caseOpt (lExprDr (gpSc .v0)) .none (.some (sessPureOp .ghostStateJoin (lExprDr bodyJoinE))))) _ _
  refine ok_caseOptE (Qe := fun _ _ => True) (Be := 0) (Bbody := 2 ^ 24 + 2 ^ 32) ctx _ _ _
    (ok_pureE ctx _ rfl rfl fun _ _ _ => ⟨trivial, le_rfl, trivial⟩)
    ((ok_none ctx).conseq (fun _ h => h) (fun _ _ _ hn _ hs => by rw [hn] at hs; exact nomatch hs) (by decide)) ?_
  let P2 : Env (liftCtx (Pt := Pt) Γ2E) → Prop := fun ρ2 =>
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax) (envHd (envTl ρ2)) ∧
    (envHd (envTl ρ2)).2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000
  have hprevCtr : ctx.OK P2 (.ret (lExprDr prevCtrE)) (fun _ _ => True) (4 * 2 ^ 19) :=
    ok_pureE ctx _ rfl rfl fun ρ2 _ hρ2 => by
      have hz := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ2 hρ2 trivial
      have ho := fw_scalarPureOp ctx (.u32Lit 1#32) rfl .unit ρ2 hρ2 trivial
      have heq := fw_scalarPureOp ctx .u32Eq rfl (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (.pair curE z32E)) ρ2 hρ2 ⟨trivial, hz.1⟩
      have hsub := fw_scalarPureOp ctx .u32Sub rfl (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (.pair curE o32E)) ρ2 hρ2 ⟨trivial, ho.1⟩
      dsimp only [prevCtrE, curE, z32E, o32E, e2ePureOp, lExprDr, liftExpr, liftOpExpr, liftPureOpExpr, liftVar, Expr.v0] at heq hsub ⊢
      refine ⟨⟨heq.1, by split <;> [exact hz.1; exact hsub.1]⟩, ?_, trivial⟩
      dsimp only [exprWork, Expr.eval, liftVar] at hz ho heq hsub ⊢; simp only [Nat.max_def]; split <;> omega
  have hep1 : ctx.OK P2 (.ret (lExprDr ep1E)) (fun _ e => e ≤ epMax + 1) 0 :=
    ok_pureE ctx _ rfl rfl fun ρ2 ⟨hsat, _⟩ _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨p0, _ | ⟨_, _⟩⟩⟩
      have hle : (p0.2.2.2.2.2.2.2.1 : ℕ) ≤ epMax := hsat.2.2.2.2.2.2.2.1
      exact ⟨⟨trivial, hf1, fits_mono (Nat.add_le_add_right hle 1) hepFit⟩, le_rfl, Nat.add_le_add_right hle 1⟩
  have hcEps' : ctx.OK P2 (.ret (lExprDr (pushEvict5E (gpCEps .v1) ep1E)))
      (fun _ out => out.length ≤ 5 ∧ ∀ e ∈ out, e ≤ epMax + 1) 0 :=
    ok_pureE ctx _ rfl rfl fun ρ2 ⟨hsat, _⟩ _ => by
      rcases ρ2 with _ | ⟨sc0, _ | ⟨p0, _ | ⟨inp0, _ | _⟩⟩⟩
      have hle : (p0.2.2.2.2.2.2.2.1 : ℕ) ≤ epMax := hsat.2.2.2.2.2.2.2.1
      have hfw := fw_pushEvict5E ctx (gpCEps .v1) ep1E (.cons sc0 (.cons p0 (.cons inp0 .nil)))
        (fun e => e ≤ epMax + 1) (Bxs := 0) (Bx := 0)
        ⟨trivial, le_rfl, fun e he => (hsat.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩
        ⟨⟨trivial, hf1, fits_mono (Nat.add_le_add_right hle 1) hepFit⟩, le_rfl, Nat.add_le_add_right hle 1⟩
      exact ⟨hfw.1, hfw.2.1, hfw.2.2.1, hfw.2.2.2⟩
  have hrcs' : ctx.OK P2 (.ret (lExprDr (pushEvict5E (gpRcs .v1) newRcE)))
      (fun _ out => out.length ≤ 5 ∧ ∀ rc ∈ out, rc.2.2.length ≤ 2000) (2 ^ 19) :=
    ok_pureE ctx _ rfl rfl fun ρ2 ⟨hsat, _⟩ hρ2 => by
      rcases ρ2 with _ | ⟨sc0, _ | ⟨p0, _ | ⟨inp0, _ | _⟩⟩⟩
      have hz := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit (.cons sc0 (.cons p0 (.cons inp0 .nil))) hρ2 trivial
      have hfw := fw_pushEvict5E ctx (gpRcs .v1) newRcE (.cons sc0 (.cons p0 (.cons inp0 .nil)))
        (fun rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote => rc.2.2.length ≤ 2000) (Bxs := 0) (Bx := 2 ^ 19)
        ⟨trivial, le_rfl, fun rc hrc => (hsat.2.2.2.2.2.2.2.2.2.2.1.2 rc hrc).2.2.1⟩
        ⟨⟨trivial, ⟨trivial, hz.1⟩, trivial⟩,
          by dsimp only [newRcE, z32E, e2ePureOp, lExprDr, liftExpr, liftOpExpr, liftPureOpExpr, liftVar, Expr.v2, exprWork] at hz ⊢; omega,
          Nat.zero_le 2000⟩
      exact ⟨hfw.1, hfw.2.1.trans (by decide), hfw.2.2.1, hfw.2.2.2⟩
  have hsc' : ctx.OK P2 (.ret (lExprDr (.some (.pair (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd .v2))))
      (.pair (.snd (.snd (.snd (.snd (.snd .v2))))) z32E))))) (fun _ _ => True) (2 ^ 21 + 2 ^ 19) := by
    dsimp only [z32E, e2eCryptoOp, e2ePureOp, lExprDr, liftExpr, liftOpExpr, liftCryptoOpExpr, liftPureOpExpr, liftVar, Expr.v2]
    refine SessOK.conseq (ctx.ok_someE (P := P2) _ (ctx.ok_pairE (P := P2) _ _
      (ok_sessionKeyPairGen ctx _ (ok_pureE (P := P2) (B := 0) ctx _ rfl rfl fun _ _ _ => ⟨trivial, le_rfl, trivial⟩))
      (ok_pureE (P := P2) (Q := fun _ _ => True) (B := 2 ^ 19) ctx _ rfl rfl fun ρ2 _ hρ2 => by
        have hz := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ2 hρ2 trivial
        exact ⟨⟨trivial, hz.1⟩, by dsimp only [exprWork] at hz ⊢; omega, trivial⟩)))
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hpq' : ctx.OK P2 (.ret (lExprDr (gpPqSt .v1)))
      (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq ∧ pq.length ≤ 352000) 0 :=
    ok_pureE ctx _ rfl rfl fun ρ2 ⟨_, hpqLen⟩ _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨p0, _ | ⟨_, _⟩⟩⟩
      change p0.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000 at hpqLen
      have h9 := aEnc_bytes_length ℓ Pt 32 p0.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨trivial, le_rfl,
        ⟨by show (p0.2.2.2.2.2.2.2.2.2.2.2.length + 31) / 32 ≤ 11000; omega,
         by show (aEnc ℓ Pt (.bytes 32) p0.2.2.2.2.2.2.2.2.2.2.2).length ≤ 9 * 352000 + 1; omega⟩,
        hpqLen⟩
  have htriv : ∀ {t} (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ2E t),
      noPtEqE (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) e) = true →
      spkPureOnlyE (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) e) = true →
      (∀ ρ2, exprFitsW w (aEnc ℓ Pt) (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) e) ρ2) →
      (∀ ρ2, exprWork ctx.W.f (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) e) ρ2 = 0) →
      ctx.OK P2 (.ret (lExprDr e)) (fun _ _ => True) 0 := fun e hno hpure hf hw =>
    ok_pureE ctx (lExprDr e) hno hpure fun ρ2 _ _ => ⟨hf ρ2, le_of_eq (hw ρ2), trivial⟩
  have hpartsJoin : ctx.OK P2 (.ret (lExprDr bodyJoinE))
      (fun _ p => Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW (epMax + 1)) p ∧
        p.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000) (2 ^ 24) := by
    dsimp only [bodyJoinE, gpMk]
    exact (ctx.ok_pairE _ _ (htriv (gpIsB .v1) rfl rfl (fun _ => trivial) (fun _ => rfl))
      (ctx.ok_pairE _ _ (htriv (gpVer .v1) rfl rfl (fun _ => trivial) (fun _ => rfl))
        (ctx.ok_pairE _ _ (htriv (gpLocId .v1) rfl rfl (fun _ => trivial) (fun _ => rfl))
          (ctx.ok_pairE _ _ (htriv (gpRemId .v1) rfl rfl (fun _ => trivial) (fun _ => rfl))
            (ctx.ok_pairE _ _ (htriv (.fst (.snd (.snd (.snd .v2)))) rfl rfl (fun _ => trivial) (fun _ => rfl))
              (ctx.ok_pairE _ _ hprevCtr
                (ctx.ok_pairE _ _ (htriv (gpPend .v1) rfl rfl (fun _ => trivial) (fun _ => rfl))
                  (ctx.ok_pairE _ _ hep1 (ctx.ok_pairE _ _ hcEps'
                    (ctx.ok_pairE _ _ hsc' (ctx.ok_pairE _ _ hrcs' hpq'))))))))))).conseq
      (fun _ h => h)
      (fun _ p _ ⟨_, _, _, _, _, _, _, hep_v, ⟨hcL, hcE⟩, _, ⟨hrL, hrE⟩, hpqSat, hpqL⟩ =>
        ⟨sat_ghostJoinPartsShpW_of_invs p hep_v hcL hcE hrL hrE hpqSat, hpqL⟩) (by decide)
  exact (ctx.ok_someE _ (ok_ghostStateJoin ctx hep144 _ hpartsJoin)).conseq
    (fun ρ2 ⟨⟨_, hsat, hpqLen⟩, _⟩ => ⟨hsat, hpqLen⟩)
    (fun _ out _ ⟨g', hout, hwf, _, hgEq, hpqLen⟩ g1 hs => by
      rw [hout] at hs; cases Option.some.inj hs; exact ⟨hwf, hgEq ▸ hpqLen⟩) (by decide)

/-- `GhostSnapTightW` specialization of `prepHop2DHStateE2EE` (`2 ^ 33`). -/
theorem ok_prepHop2DHStateE2EE_tight (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {P : Env [.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (.prod (PK (ℓ := ℓ) (Pt := Pt))
        (.prod BV256 (.prod BV256 (.prod BV256 BV256))))] → Prop}
    (hP : ∀ ρ, P ρ → GhostSnapTightW ℓ Pt epMax (envHd ρ).1) :
    ctx.OK P (.ret (LE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ out => ∀ g', out = some g' → GhostSnapTightW ℓ Pt (epMax + 1) g') (2 ^ 33) :=
  (ok_prepHop2DHStateE2EE_of_pqLe ctx hepFit hep144 fun ρ hp => by
    obtain ⟨hwf, _, hpqEnc⟩ := hP ρ hp
    have h9 := aEnc_bytes_length ℓ Pt 32 (envHd ρ).1.session.pqRatchetState
    change (aEnc ℓ Pt (.bytes 32) _).length ≤ 9 * 352000 + 1 at hpqEnc; exact ⟨hwf, by omega⟩).conseq
    (fun _ h => h)
    (fun _ _ _ h g' hs => by
      obtain ⟨hwf', hpqLen'⟩ := h g' hs; have h9 := aEnc_bytes_length ℓ Pt 32 g'.session.pqRatchetState
      exact ⟨hwf', by show (g'.session.pqRatchetState.length + 31) / 32 ≤ 11000; omega,
        by show (aEnc ℓ Pt (.bytes 32) g'.session.pqRatchetState).length ≤ 9 * 352000 + 1; omega⟩) le_rfl

/-- **`SpkLiftCtx.OK` for `hop2BadAtE2EE` (`#7`)**. -/
theorem ok_hop2BadAtE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    (B_wire : ℕ) (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {P : Env [.prod BV256 (.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (B 32))] → Prop}
    (hP : ∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    ctx.OK P (.ret (LE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      (fun _ _ => True) (32 * B_wire + 256 * ℓ + 2 ^ 30) := by
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf5 := fitsW_of_lt64 ctx.hw64 (by decide : 5 < 2 ^ 64)
  dsimp only [hop2BadAtE2EE, gpIsB, gpCEps, e2eCryptoOp, e2ePureOp, liftExpr, liftOpExpr,
    liftCryptoOpExpr, liftPureOpExpr, liftVar, Expr.v0, Expr.v1]
  refine (ctx.ok_letE (Qu := fun _ _ => True) (Bb := 24 * B_wire + 256 * ℓ + 970000000)
    (.fst (sessSymOp .sessionKeyPairGen (.fst (.var .zero)))) _
    (ok_fstE ctx _ (ok_sessionKeyPairGen ctx _
      ((ok_fstE ctx _ (ok_var ctx .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)))
    ?_).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let parseE : Expr AOps [PK, .prod BV256 (.prod GhostStT (B 32))] (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))) :=
    sessPureOp .signalMsgParse (.snd (.snd (.var (.succ .zero))))
  have hparse : ctx.OK (fun ρ1 : Env [PK, .prod BV256 (.prod GhostStT (B 32))] => P (envTl ρ1))
      (.ret parseE) (fun _ _ => True) (0 + 24 * B_wire + 256 * ℓ + 2 ^ 20) :=
    (ok_signalMsgParse (Qc := fun _ _ => True) ctx B_wire hWireFit _
      (ok_pureE ctx _ rfl rfl fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | _⟩⟩; exact ⟨trivial, le_rfl, (hP _ hp1).2, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hparse' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ1 => P (envTl ρ1)) (.ret parseE)
      (fun _ _ => True) (0 + 24 * B_wire + 256 * ℓ + 2 ^ 20) := by
    simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree parseE (ctx.qFree_of_pure parseE rfl rfl)] using hparse
  exact ok_pureE (B := 24 * B_wire + 256 * ℓ + 970000000) ctx _ rfl rfl fun ρ1 ⟨hp1, _⟩ hρ1 => by
    rcases ρ1 with _ | ⟨pk0, _ | ⟨⟨s0, g0, c0⟩, _ | _⟩⟩
    have hg : GhostSnapWFW epMax g0 := (hP _ hp1).1
    have hioFit := (ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 hep144 hg).2
    have hvparts := ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) ctx.hw64 hepFit hg
    have hws := ghostSplit_work_le ctx hep144 hg
    let ρ1' : Env [PK (ℓ := ℓ) (Pt := Pt), .prod BV256 (.prod GhostStT (B 32))] :=
      .cons pk0 (.cons (s0, (g0, c0)) .nil)
    have hpFits := hparse'.fits ρ1' hp1 hρ1
    have hpDyn :
        0 + ctx.W.f (.inl (.inl (.inl (.inl .signalMsgParse)))) c0 ≤
          0 + 24 * B_wire + 256 * ℓ + 2 ^ 20 := hparse'.dyn ρ1' hp1 hρ1
    refine ⟨⟨⟨trivial, hvparts, hioFit⟩,
      ⟨hf5, ⟨trivial, hvparts, hioFit⟩, fun _ _ => ⟨trivial, hf0⟩⟩,
      ⟨hpFits, by
        dsimp only [exprFitsW]
        split
        · exact trivial
        · exact ⟨⟨trivial, trivial⟩, trivial, (pkEq_fits_work ctx _).1⟩⟩⟩, ?_, trivial⟩
    have hloop0 :
        loopX 5 ((ghostSplitEval (ℓ := ℓ) (Pt := Pt) g0).2.2.2.2.2.2.2.2.1) (fun _ => 0 + 0) ≤
          5 * 0 := loopX_le_mul 5 0 _ fun _ => le_rfl
    have hcaseW : Option.elim (AtomicPureOp.eval ℓ Pt .signalMsgParse c0) 0
        (fun p => (0 + 0) + ctx.W.f (.inl (.inl (.inl (.inl .pkEq)))) (p.1.2.1, pk0)) ≤ 2 ^ 19 := by
      cases AtomicPureOp.eval ℓ Pt .signalMsgParse c0 with
      | none => exact Nat.zero_le _
      | some p => exact (pkEq_fits_work ctx (p.1.2.1, pk0)).2
    dsimp only [exprWork, Expr.eval, Env.get, sessPureOp]
    change (0 + ctx.W.f (.inl (.inl (.inl (.inl .ghostStateSplit)))) g0) +
      (((0 + ctx.W.f (.inl (.inl (.inl (.inl .ghostStateSplit)))) g0) +
        loopX 5 ((ghostSplitEval (ℓ := ℓ) (Pt := Pt) g0).2.2.2.2.2.2.2.2.1) (fun _ => 0 + 0)) +
       ((0 + ctx.W.f (.inl (.inl (.inl (.inl .signalMsgParse)))) c0) +
        Option.elim (AtomicPureOp.eval ℓ Pt .signalMsgParse c0) 0
          (fun p => (0 + 0) + ctx.W.f (.inl (.inl (.inl (.inl .pkEq)))) (p.1.2.1, pk0)))) ≤
      24 * B_wire + 256 * ℓ + 970000000
    omega

end RecvExprs

end Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK
