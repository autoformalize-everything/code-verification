/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs -- proof-setup: allow-public-import
public import Computational.Specifications.Session.StatementIdsModel
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tier-2 SPK Table Bookkeeping Expressions

`ReductionDsl` expressions for `Tier2Gs` ciphertext and `Hop2Aux` table operations, together with
their wire-length and `spkTier2Budget` cost bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping

open ReductionDsl (Ty Env Ops Expr bits atomicSig atomicSessionOps BV256 PtT GhostStT B)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (Pos Record maxN maxN_eval leN partyEnc posTy posEnc posSender posEpoch posIdx
  pGet pSet letE_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr sessionSchemeU spkTier2Budget)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (params_send_wire_length_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (spkMaxWireLen ptKeyVal ptKeyE
  eval_ptKeyE cost_ptKeyE spkWireKeyVal spkWireKeyE eval_spkWireKeyE cost_spkWireKeyE_of_lt)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (dllPushPrev dllPushNext
  dllUnlinkHead dllUnlinkPrev dllUnlinkNext Tier2Gs updParty updTbl1 updPosTbl)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs (hop2TblGet hop2TblSet)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase (tbl1GetE eval_tbl1GetE
  cost_tbl1GetE tbl1SetE eval_tbl1SetE cost_tbl1SetE posTblGetE eval_posTblGetE cost_posTblGetE
  posTblSetE eval_posTblSetE cost_posTblSetE tier2RecTy tier2RecEnc tier2RecPos tier2RecCt
  tier2GsTy tier2GsEnc gsStTier2E gsEpochTier2E gsIdxTier2E gsTLTier2E gsMaxAccTier2E
  gsNextIdTier2E gsHeadTblTier2E gsNodeRecTier2E gsNodeKeyTier2E gsNodePrevTier2E gsNodeNextTier2E
  gsPosNodeTier2E gsChallTblTier2E gsChallCountTier2E gsCompTblTier2E gsUncompCountTier2E
  safeChTier2E eval_safeChTier2E cost_safeChTier2E)

private theorem ite_eval {S : ReductionDsl.Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (c : Expr O Γ .bool) (a b : Expr O Γ t) (ρ : Env Γ) :
    (Expr.ite c a b).eval ρ = if c.eval ρ then a.eval ρ else b.eval ρ := rfl

private theorem pair_eval {S : ReductionDsl.Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (x : Expr O Γ a) (y : Expr O Γ b) (ρ : Env Γ) :
    (Expr.pair x y).eval ρ = (x.eval ρ, y.eval ρ) := rfl

/-! ## Ciphertext deletion and acceptance -/

section DeleteAndAccept

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "S" => atomicSig ℓ Pt
local notation "GsT" => tier2GsTy ℓ Pt
local notation "GsEnc" => tier2GsEnc Pt
local notation "E" => Expr O Γ

@[expose] def deleteCiphertextTier2E (s : E GsT) (pos : E posTy) : E GsT :=
  let Γ₀ : List (Ty S) := .prod GsT posTy :: Γ
  let Γ₁ : List (Ty S) := .prod .nat (.prod .bool .bool) :: Γ₀
  let Γ₂ : List (Ty S) := .prod .nat (.prod .nat .nat) :: Γ₁
  .letE (.pair s pos)
    (let s0 : Expr O Γ₀ GsT := .fst .v0
     let pos0 : Expr O Γ₀ posTy := .snd .v0
     .letE (.pair (posTblGetE (gsPosNodeTier2E s0) pos0)
             (.pair (posTblGetE (gsChallTblTier2E s0) pos0)
                    (posTblGetE (gsCompTblTier2E s0) pos0)))
       (let s1 : Expr O Γ₁ GsT := .fst .v1
        let pos1 : Expr O Γ₁ posTy := .snd .v1
        let sender1 : Expr O Γ₁ .bool := posSender pos1
        let idDel : Expr O Γ₁ .nat := .fst .v0
        let wasChall : Expr O Γ₁ .bool := .fst (.snd .v0)
        let challTbl' := posTblSetE (gsChallTblTier2E s1) pos1 (.bool false)
        let challCount' :=
          Expr.ite wasChall
            (pSet (gsChallCountTier2E s1) sender1
              (.sub (pGet (gsChallCountTier2E s1) sender1) (.nat 1)))
            (gsChallCountTier2E s1)
        let compTbl' := posTblSetE (gsCompTblTier2E s1) pos1 (.bool false)
        .ite (.eqN idDel (.nat 0))
          (.pair (.fst s1)
            (.pair (.fst (.snd s1))
              (.pair (gsPosNodeTier2E s1)
                (.pair (.pair challTbl' challCount')
                       (.pair compTbl' (gsUncompCountTier2E s1))))))
          (.letE (.pair (.tget (gsNodeKeyTier2E s1) idDel)
                   (.pair (.tget (gsNodePrevTier2E s1) idDel)
                          (.tget (gsNodeNextTier2E s1) idDel)))
            (let s2 : Expr O Γ₂ GsT := .fst .v2
             let pos2 : Expr O Γ₂ posTy := .snd .v2
             let sender2 : Expr O Γ₂ .bool := posSender pos2
             let wasChall2 : Expr O Γ₂ .bool := .fst (.snd .v1)
             let wasComp2 : Expr O Γ₂ .bool := .snd (.snd .v1)
             let kE : Expr O Γ₂ .nat := .fst .v0
             let pE : Expr O Γ₂ .nat := .fst (.snd .v0)
             let nE : Expr O Γ₂ .nat := .snd (.snd .v0)
             let oldHead := tbl1GetE (gsHeadTblTier2E s2) sender2 kE
             let newHead := Expr.ite (.eqN pE (.nat 0)) nE oldHead
             let headTbl' := tbl1SetE (gsHeadTblTier2E s2) sender2 kE newHead
             let prev' := Expr.ite (.eqN nE (.nat 0)) (gsNodePrevTier2E s2)
               (.tset (gsNodePrevTier2E s2) nE pE)
             let next' := Expr.ite (.eqN pE (.nat 0)) (gsNodeNextTier2E s2)
               (.tset (gsNodeNextTier2E s2) pE nE)
             let posNode' := posTblSetE (gsPosNodeTier2E s2) pos2 (.nat 0)
             let challTbl2 := posTblSetE (gsChallTblTier2E s2) pos2 (.bool false)
             let challCount2 :=
               Expr.ite wasChall2
                 (pSet (gsChallCountTier2E s2) sender2
                   (.sub (pGet (gsChallCountTier2E s2) sender2) (.nat 1)))
                 (gsChallCountTier2E s2)
             let compTbl2 := posTblSetE (gsCompTblTier2E s2) pos2 (.bool false)
             let uncompCount2 :=
               Expr.ite wasComp2 (gsUncompCountTier2E s2)
                 (pSet (gsUncompCountTier2E s2) sender2
                   (.sub (pGet (gsUncompCountTier2E s2) sender2) (.nat 1)))
             .pair (.fst s2)
               (.pair
                 (.pair (.pair (gsNextIdTier2E s2) headTbl')
                        (.pair (.fst (.snd (.fst (.snd s2)))) (.pair prev' next')))
                 (.pair posNode'
                   (.pair (.pair challTbl2 challCount2) (.pair compTbl2 uncompCount2))))))))

@[simp] theorem eval_deleteCiphertextTier2E (s : E GsT) (pos : E posTy) (ρ : Env Γ) (d : Tier2Gs ℓ)
    (p0 : Pos) (hs : s.eval ρ = GsEnc d) (hpos : pos.eval ρ = posEnc p0) :
    (deleteCiphertextTier2E s pos).eval ρ = GsEnc (d.delete p0) := by
  unfold deleteCiphertextTier2E Tier2Gs.delete
  rw [letE_eval, show (Expr.pair s pos).eval ρ = (GsEnc d, posEnc p0) by simp [Expr.eval, hs, hpos], letE_eval]
  set ρ₁ : Env (.prod GsT posTy :: Γ) := .cons (GsEnc d, posEnc p0) ρ
  rw [show (Expr.pair (O := O) (posTblGetE _ _) (.pair (posTblGetE _ _) (posTblGetE _ _))).eval ρ₁ =
      (d.posNode p0.sender p0.epoch p0.idx, (d.challTbl p0.sender p0.epoch p0.idx, d.compTbl p0.sender p0.epoch p0.idx)) by
    dsimp only [Expr.eval]
    rw [eval_posTblGetE _ _ ρ₁ d.posNode p0 rfl rfl, eval_posTblGetE _ _ ρ₁ d.challTbl p0 rfl rfl,
      eval_posTblGetE _ _ ρ₁ d.compTbl p0 rfl rfl]]
  set idDel := d.posNode p0.sender p0.epoch p0.idx
  set wasChall := d.challTbl p0.sender p0.epoch p0.idx
  set wasComp := d.compTbl p0.sender p0.epoch p0.idx
  set ρ₂ : Env (.prod .nat (.prod .bool .bool) :: _) := .cons (idDel, (wasChall, wasComp)) ρ₁
  rw [ite_eval]
  by_cases hid0 : idDel = 0
  · rw [show ((Expr.eqN (O := O) (.fst .v0) (.nat 0)).eval ρ₂) = true from decide_eq_true hid0]
    simp only [hid0, ↓reduceIte, pair_eval, ite_eval,
      eval_posTblSetE (gsChallTblTier2E (.fst (Expr.v1 (O := O)))) (.snd .v1) (.bool false) ρ₂ d.challTbl p0 rfl rfl,
      eval_posTblSetE (gsCompTblTier2E (.fst (Expr.v1 (O := O)))) (.snd .v1) (.bool false) ρ₂ d.compTbl p0 rfl rfl]
    rcases p0 with ⟨ps, _, _⟩
    cases ps <;> cases hwc : wasChall <;>
      simp [hwc, pSet, pGet, posSender, posEnc, updParty, partyEnc, gsPosNodeTier2E,
        gsChallCountTier2E, gsUncompCountTier2E, tier2GsEnc, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v1]
  · rw [show ((Expr.eqN (O := O) (.fst .v0) (.nat 0)).eval ρ₂) = false from decide_eq_false hid0]
    simp only [Bool.false_eq_true, hid0, ↓reduceIte]; rw [letE_eval]
    set k0 := d.nodeKey idDel; set pv := d.nodePrev idDel; set nx := d.nodeNext idDel
    rw [show (Expr.pair (O := O) (.tget _ _) (.pair (.tget _ _) (.tget _ _))).eval ρ₂ = (k0, (pv, nx)) from rfl]
    set ρ₃ : Env (.prod .nat (.prod .nat .nat) :: _) := .cons (k0, (pv, nx)) ρ₂
    have hsender2 : (posSender (.snd (Expr.v2 (O := O)))).eval ρ₃ = partyEnc p0.sender := by
      rcases p0 with ⟨_, _, _⟩; rfl
    have hhdTbl : (tbl1SetE (gsHeadTblTier2E (.fst (Expr.v2 (O := O)))) (posSender (.snd .v2)) (.fst .v0)
        (.ite (.eqN (.fst (.snd .v0)) (.nat 0)) (.snd (.snd .v0))
          (tbl1GetE (gsHeadTblTier2E (.fst .v2)) (posSender (.snd .v2)) (.fst .v0)))).eval ρ₃ =
        (updTbl1 d.headTbl p0.sender k0 (dllUnlinkHead (d.headTbl p0.sender k0) pv nx) .A,
         updTbl1 d.headTbl p0.sender k0 (dllUnlinkHead (d.headTbl p0.sender k0) pv nx) .B) := by
      rw [eval_tbl1SetE _ _ _ _ ρ₃ d.headTbl p0.sender rfl hsender2, ite_eval,
        eval_tbl1GetE _ _ _ ρ₃ d.headTbl p0.sender rfl hsender2]
      dsimp [dllUnlinkHead, Expr.eval, Expr.v0, Env.get, ρ₃]; by_cases hpv : pv = 0 <;> simp [hpv]
    have hprev : (Expr.ite (.eqN (.snd (.snd (Expr.v0 (O := O)))) (.nat 0))
        (gsNodePrevTier2E (.fst .v2))
        (.tset (gsNodePrevTier2E (.fst .v2)) (.snd (.snd .v0)) (.fst (.snd .v0)))).eval ρ₃ =
        dllUnlinkPrev pv nx d.nodePrev := by
      rw [ite_eval]; dsimp [dllUnlinkPrev, gsNodePrevTier2E, tier2GsEnc, ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v2, Env.get]
      by_cases hnx : nx = 0 <;> (simp only [hnx, ↓reduceIte]; try (funext j; by_cases hj : j = nx <;> simp [hj]))
    have hnext : (Expr.ite (.eqN (.fst (.snd (Expr.v0 (O := O)))) (.nat 0))
        (gsNodeNextTier2E (.fst .v2))
        (.tset (gsNodeNextTier2E (.fst .v2)) (.fst (.snd .v0)) (.snd (.snd .v0)))).eval ρ₃ =
        dllUnlinkNext pv nx d.nodeNext := by
      rw [ite_eval]; dsimp [dllUnlinkNext, gsNodeNextTier2E, tier2GsEnc, ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v2, Env.get]
      by_cases hpv : pv = 0 <;> (simp only [hpv, ↓reduceIte]; try (funext j; by_cases hj : j = pv <;> simp [hj]))
    simp only [pair_eval, ite_eval, hhdTbl, hprev, hnext,
      eval_posTblSetE (gsPosNodeTier2E (.fst (Expr.v2 (O := O)))) (.snd .v2) (.nat 0) ρ₃ d.posNode p0 rfl rfl,
      eval_posTblSetE (gsChallTblTier2E (.fst (Expr.v2 (O := O)))) (.snd .v2) (.bool false) ρ₃ d.challTbl p0 rfl rfl,
      eval_posTblSetE (gsCompTblTier2E (.fst (Expr.v2 (O := O)))) (.snd .v2) (.bool false) ρ₃ d.compTbl p0 rfl rfl]
    rcases p0 with ⟨ps, _, _⟩; cases ps <;> cases hwc : wasChall <;> cases hwcp : wasComp <;>
      simp [hwc, hwcp, pSet, pGet, posSender, posEnc, updParty, partyEnc, gsNextIdTier2E,
        gsChallCountTier2E, gsUncompCountTier2E, tier2GsEnc, ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v1, Expr.v2]

private theorem cost_deleteCiphertextTier2E (s : E GsT) (pos : E posTy) :
    (deleteCiphertextTier2E s pos).cost ≤ s.cost + pos.cost + 2800 := by
  rdsl_ub [deleteCiphertextTier2E, pSet, pGet, posSender, gsNextIdTier2E, gsHeadTblTier2E,
    gsNodeKeyTier2E, gsNodePrevTier2E, gsNodeNextTier2E, gsPosNodeTier2E, gsChallTblTier2E,
    gsChallCountTier2E, gsCompTblTier2E, gsUncompCountTier2E]
    using [cost_posTblGetE, cost_posTblSetE, cost_tbl1GetE, cost_tbl1SetE]

@[expose] def acceptCiphertextTier2E (s : E GsT) (p : E .bool) (st' : E GhostStT)
    (pos : E posTy) : E GsT :=
  .letE (.pair (deleteCiphertextTier2E s pos) (.pair p (.pair st' pos)))
    (let d1 : Expr O _ GsT := .fst .v0
     let p0 : Expr O _ .bool := .fst (.snd .v0)
     let st0 : Expr O _ GhostStT := .fst (.snd (.snd .v0))
     let pos0 : Expr O _ posTy := .snd (.snd (.snd .v0))
     let epNew := maxN (pGet (gsEpochTier2E d1) p0) (posEpoch pos0)
     let maOld := tbl1GetE (gsMaxAccTier2E d1) p0 (posEpoch pos0)
     let maNew := maxN maOld (posIdx pos0)
     .pair
       (.pair (.pair (pSet (gsStTier2E d1) p0 st0) (.snd (.fst (.fst d1))))
              (.pair (.pair (pSet (gsEpochTier2E d1) p0 epNew) (gsIdxTier2E d1))
                     (.pair (gsTLTier2E d1)
                            (tbl1SetE (gsMaxAccTier2E d1) p0 (posEpoch pos0) maNew))))
       (.snd d1))

@[simp] theorem eval_acceptCiphertextTier2E (s : E GsT) (p : E .bool) (st' : E GhostStT)
    (pos : E posTy) (ρ : Env Γ) (d : Tier2Gs ℓ) (P : Party) (p0 : Pos)
    (hs : s.eval ρ = GsEnc d) (hp : p.eval ρ = partyEnc P) (hpos : pos.eval ρ = posEnc p0) :
    (acceptCiphertextTier2E s p st' pos).eval ρ = GsEnc (d.accept P (st'.eval ρ) p0) := by
  unfold acceptCiphertextTier2E Tier2Gs.accept
  rw [letE_eval, show (Expr.pair (deleteCiphertextTier2E s pos) (.pair p (.pair st' pos))).eval ρ =
      (GsEnc (d.delete p0), (partyEnc P, (st'.eval ρ, posEnc p0))) by
    simp [Expr.eval, eval_deleteCiphertextTier2E s pos ρ d p0 hs hpos, hp, hpos]]
  set d1 := d.delete p0
  set ρ₁ := Env.cons (t := .prod GsT (.prod .bool (.prod GhostStT posTy)))
    (GsEnc d1, (partyEnc P, (st'.eval ρ, posEnc p0))) ρ
  have hma_set : (tbl1SetE (gsMaxAccTier2E (.fst (Expr.v0 (O := O)))) (.fst (.snd .v0))
      (posEpoch (.snd (.snd (.snd .v0))))
      (maxN (tbl1GetE (gsMaxAccTier2E (.fst .v0)) (.fst (.snd .v0))
        (posEpoch (.snd (.snd (.snd .v0)))))
        (posIdx (.snd (.snd (.snd .v0)))))).eval ρ₁ =
      (updTbl1 d1.maxAcc P p0.epoch (max (d1.maxAcc P p0.epoch) p0.idx) .A,
       updTbl1 d1.maxAcc P p0.epoch (max (d1.maxAcc P p0.epoch) p0.idx) .B) := by
    rw [eval_tbl1SetE _ _ _ _ ρ₁ d1.maxAcc P rfl rfl, maxN_eval,
      eval_tbl1GetE _ _ _ ρ₁ d1.maxAcc P rfl rfl]; rcases p0 with ⟨_, _, _⟩; rfl
  dsimp only [Expr.eval]; rw [hma_set]; rcases p0 with ⟨_, _, _⟩
  cases P <;> simp [pSet, pGet, maxN_eval, posEpoch, posEnc, updParty, partyEnc,
    gsStTier2E, gsEpochTier2E, gsIdxTier2E, gsTLTier2E, tier2GsEnc, ρ₁, Expr.eval, Expr.v0]

theorem cost_acceptCiphertextTier2E (s : E GsT) (p : E .bool) (st' : E GhostStT) (pos : E posTy) :
    (acceptCiphertextTier2E s p st' pos).cost ≤ s.cost + p.cost + 2 * pos.cost + st'.cost + 3400 := by
  rdsl_ub [acceptCiphertextTier2E, pSet, pGet, maxN, leN, posEpoch, posIdx,
    gsStTier2E, gsEpochTier2E, gsIdxTier2E, gsTLTier2E, gsMaxAccTier2E]
    using [cost_deleteCiphertextTier2E, cost_tbl1GetE, cost_tbl1SetE]

end DeleteAndAccept

/-! ## In-transit lookup and ciphertext recording -/

section WireAndHop2Ops

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "S" => atomicSig ℓ Pt
local notation "OO" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "GsT" => tier2GsTy ℓ Pt
local notation "RecT" => tier2RecTy ℓ Pt
local notation "GsEnc" => tier2GsEnc Pt

section WireCtx
variable {Γ : List (Ty (atomicSig ℓ Pt))}
local notation "E" => Expr OO Γ

@[expose] def inTransitTier2E (s : E GsT) (qParty : E .bool) (c : E (B 32)) : E (.opt RecT) :=
  .letE (.pair s (.pair qParty (spkWireKeyE c)))
    (.caseOpt (.snd (.snd .v0))
      .none
      (.tget (gsNodeRecTier2E (.fst .v1))
        (tbl1GetE (gsHeadTblTier2E (.fst .v1)) (.fst (.snd .v1)) .v0)))

private theorem caseOpt_eval {a b : Ty S} (scr : E (.opt a)) (n : E b)
    (sm : Expr OO (a :: Γ) b) (ρ : Env Γ) :
    (Expr.caseOpt scr n sm).eval ρ =
      match scr.eval ρ with | none => n.eval ρ | some x => sm.eval (.cons x ρ) := by
  dsimp only [Expr.eval]; cases scr.eval ρ <;> rfl

@[simp] theorem eval_inTransitTier2E (s : E GsT) (qParty : E .bool) (c : E (B 32)) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (Q : Party) (hs : s.eval ρ = GsEnc d) (hq : qParty.eval ρ = partyEnc Q) :
    (inTransitTier2E s qParty c).eval ρ = (d.inTransit Q (c.eval ρ)).map tier2RecEnc := by
  unfold inTransitTier2E Tier2Gs.inTransit; rw [letE_eval]
  rw [show (Expr.pair s (.pair qParty (spkWireKeyE c))).eval ρ =
      (GsEnc d, (partyEnc Q, spkWireKeyVal ℓ (c.eval ρ))) by
    simp [Expr.eval, hs, hq, eval_spkWireKeyE]]
  cases spkWireKeyVal ℓ (c.eval ρ) with
  | none => rfl
  | some k0 =>
    rw [caseOpt_eval]
    change ((gsNodeRecTier2E (.fst (Expr.v1 (O := OO)))).tget
      (tbl1GetE (gsHeadTblTier2E (.fst .v1)) (.fst (.snd .v1)) .v0)).eval
      (Env.cons k0 (Env.cons (t := .prod GsT (.prod .bool (.opt .nat)))
        (GsEnc d, (partyEnc Q, some k0)) ρ)) = _
    dsimp only [Expr.eval]
    rw [eval_tbl1GetE (gsHeadTblTier2E (.fst (Expr.v1 (O := OO)))) (.fst (.snd .v1)) .v0 _
      d.headTbl Q rfl rfl]; rfl

theorem cost_inTransitTier2E (hℓ : ℓ < 10 ^ 6) (s : E GsT) (qParty : E .bool) (c : E (B 32)) :
    (inTransitTier2E s qParty c).cost ≤ s.cost + qParty.cost + c.cost + 30 * ℓ + 14300 := by
  rdsl_ub [inTransitTier2E, gsNodeRecTier2E, gsHeadTblTier2E]
    using [cost_spkWireKeyE_of_lt (Pt := Pt) hℓ, cost_tbl1GetE]

@[expose] def recordCiphertextTier2E (Δ : ℕ) (s : E GsT) (p : E .bool) (st' : E GhostStT)
    (recE : E RecT) (isChall : E .bool) : E GsT :=
  .letE (.pair s (.pair p (.pair st' (.pair recE isChall))))
    (let s0 : Expr OO _ GsT := .fst .v0
     let r0 : Expr OO _ RecT := .fst (.snd (.snd (.snd .v0)))
     .caseOpt (spkWireKeyE (tier2RecCt r0))
       s0
       (let s1 : Expr OO _ GsT := .fst .v1
        let p1 : Expr OO _ .bool := .fst (.snd .v1)
        let st1 : Expr OO _ GhostStT := .fst (.snd (.snd .v1))
        let r1 : Expr OO _ RecT := .fst (.snd (.snd (.snd .v1)))
        let ch1 : Expr OO _ .bool := .snd (.snd (.snd (.snd .v1)))
        let k0 : Expr OO _ .nat := .v0
        let rPos := tier2RecPos r1
        let safe := safeChTier2E Δ s1 p1
        let idNew := gsNextIdTier2E s1
        let oldHead := tbl1GetE (gsHeadTblTier2E s1) p1 k0
        let prev1 := Expr.tset (gsNodePrevTier2E s1) idNew (.nat 0)
        let prev' := Expr.ite (.eqN oldHead (.nat 0)) prev1 (.tset prev1 oldHead idNew)
        let next' := Expr.tset (gsNodeNextTier2E s1) idNew oldHead
        let nodeRec' := Expr.tset (gsNodeRecTier2E s1) idNew (.some r1)
        let nodeKey' := Expr.tset (gsNodeKeyTier2E s1) idNew k0
        let headTbl' := tbl1SetE (gsHeadTblTier2E s1) p1 k0 idNew
        let posNode' := posTblSetE (gsPosNodeTier2E s1) rPos idNew
        let challTbl' :=
          Expr.ite ch1 (posTblSetE (gsChallTblTier2E s1) rPos (.bool true)) (gsChallTblTier2E s1)
        let challCount' :=
          Expr.ite ch1
            (pSet (gsChallCountTier2E s1) p1 (.add (pGet (gsChallCountTier2E s1) p1) (.nat 1)))
            (gsChallCountTier2E s1)
        let compTbl' :=
          Expr.ite safe (gsCompTblTier2E s1) (posTblSetE (gsCompTblTier2E s1) rPos (.bool true))
        let uncompCount' :=
          Expr.ite safe
            (pSet (gsUncompCountTier2E s1) p1 (.add (pGet (gsUncompCountTier2E s1) p1) (.nat 1)))
            (gsUncompCountTier2E s1)
        .pair
          (.pair (.pair (pSet (gsStTier2E s1) p1 st1) (.snd (.fst (.fst s1))))
                 (.pair (.pair (gsEpochTier2E s1) (pSet (gsIdxTier2E s1) p1 (posIdx rPos)))
                        (.snd (.snd (.fst s1)))))
          (.pair
            (.pair (.pair (.add idNew (.nat 1)) headTbl')
                   (.pair (.pair nodeRec' nodeKey') (.pair prev' next')))
            (.pair posNode'
              (.pair (.pair challTbl' challCount') (.pair compTbl' uncompCount'))))))

@[simp] theorem eval_recordCiphertextTier2E (Δ : ℕ) (s : E GsT) (p : E .bool) (st' : E GhostStT)
    (recE : E RecT) (isChall : E .bool) (ρ : Env Γ) (d : Tier2Gs ℓ) (P : Party)
    (r : Record (Plain ℓ) Bytes) (hs : s.eval ρ = GsEnc d) (hp : p.eval ρ = partyEnc P)
    (hrec : recE.eval ρ = tier2RecEnc r) :
    (recordCiphertextTier2E Δ s p st' recE isChall).eval ρ =
      GsEnc (d.record Δ P (st'.eval ρ) r (isChall.eval ρ)) := by
  unfold recordCiphertextTier2E Tier2Gs.record; generalize hch : isChall.eval ρ = ch; rw [letE_eval]
  rw [show (Expr.pair s (.pair p (.pair st' (.pair recE isChall)))).eval ρ =
      (GsEnc d, (partyEnc P, (st'.eval ρ, (tier2RecEnc r, ch)))) by
    simp [Expr.eval, hs, hp, hrec, hch]]
  set ρ₁ : Env (.prod GsT (.prod .bool (.prod GhostStT (.prod RecT .bool))) :: Γ) :=
    .cons (GsEnc d, (partyEnc P, (st'.eval ρ, (tier2RecEnc r, ch)))) ρ
  rw [caseOpt_eval, eval_spkWireKeyE]
  rw [show (tier2RecCt (.fst (.snd (.snd (.snd (Expr.v0 (O := OO))))))).eval ρ₁ = r.ct from rfl]
  cases spkWireKeyVal ℓ r.ct with
  | none => rfl
  | some k0 =>
    dsimp only; set ρ₂ : Env (.nat :: _) := .cons k0 ρ₁
    have hrPos : (tier2RecPos (.fst (.snd (.snd (.snd (Expr.v1 (O := OO))))))).eval ρ₂ = posEnc r.pos := rfl
    have holdHd : (tbl1GetE (gsHeadTblTier2E (.fst (Expr.v1 (O := OO)))) (.fst (.snd .v1)) .v0).eval ρ₂ =
        d.headTbl P k0 :=
      eval_tbl1GetE (gsHeadTblTier2E (.fst (Expr.v1 (O := OO)))) (.fst (.snd .v1)) .v0 ρ₂ d.headTbl P rfl rfl
    have hprev : (Expr.ite
        (.eqN (tbl1GetE (gsHeadTblTier2E (.fst (Expr.v1 (O := OO)))) (.fst (.snd .v1)) .v0) (.nat 0))
        (.tset (gsNodePrevTier2E (.fst .v1)) (gsNextIdTier2E (.fst .v1)) (.nat 0))
        (.tset (.tset (gsNodePrevTier2E (.fst .v1)) (gsNextIdTier2E (.fst .v1)) (.nat 0))
          (tbl1GetE (gsHeadTblTier2E (.fst .v1)) (.fst (.snd .v1)) .v0) (gsNextIdTier2E (.fst .v1)))).eval ρ₂ =
        dllPushPrev (d.headTbl P k0) d.nextId d.nodePrev := by
      simp only [Expr.eval, dllPushPrev, holdHd]
      dsimp only [gsNodePrevTier2E, gsNextIdTier2E, tier2GsEnc, ρ₂, ρ₁, Expr.eval, Expr.v1, Env.get]
      by_cases hhd0 : d.headTbl P k0 = 0 <;>
        (simp only [hhd0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; funext j; split_ifs <;> rfl)
    have hnext : (Expr.tset (gsNodeNextTier2E (.fst (Expr.v1 (O := OO)))) (gsNextIdTier2E (.fst .v1))
        (tbl1GetE (gsHeadTblTier2E (.fst .v1)) (.fst (.snd .v1)) .v0)).eval ρ₂ =
        dllPushNext (d.headTbl P k0) d.nextId d.nodeNext := by
      dsimp only [Expr.eval, dllPushNext]; rw [holdHd]; rfl
    have hnodeRec : (Expr.tset (gsNodeRecTier2E (.fst (Expr.v1 (O := OO)))) (gsNextIdTier2E (.fst .v1))
        (.some (.fst (.snd (.snd (.snd .v1)))))).eval ρ₂ =
        (fun j => (if j = d.nextId then some r else d.nodeRec j).map tier2RecEnc) := by
      dsimp [gsNodeRecTier2E, gsNextIdTier2E, tier2GsEnc, ρ₂, ρ₁, Expr.eval, Expr.v1, Env.get]
      funext j; by_cases hj : j = d.nextId <;> simp [hj]
    have hnodeKey : (Expr.tset (gsNodeKeyTier2E (.fst (Expr.v1 (O := OO)))) (gsNextIdTier2E (.fst .v1)) .v0).eval ρ₂ =
        (fun j => if j = d.nextId then k0 else d.nodeKey j) := by
      dsimp [gsNodeKeyTier2E, gsNextIdTier2E, tier2GsEnc, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v1, Env.get]
      funext j; by_cases hj : j = d.nextId <;> simp [hj]
    simp only [pair_eval, ite_eval,
      eval_safeChTier2E Δ (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1)) ρ₂ d P rfl rfl,
      eval_tbl1SetE (gsHeadTblTier2E (.fst (Expr.v1 (O := OO)))) (.fst (.snd .v1)) .v0
        (gsNextIdTier2E (.fst .v1)) ρ₂ d.headTbl P rfl rfl,
      eval_posTblSetE (gsPosNodeTier2E (.fst (Expr.v1 (O := OO)))) _ _ ρ₂ d.posNode r.pos rfl hrPos,
      eval_posTblSetE (gsChallTblTier2E (.fst (Expr.v1 (O := OO)))) _ _ ρ₂ d.challTbl r.pos rfl hrPos,
      eval_posTblSetE (gsCompTblTier2E (.fst (Expr.v1 (O := OO)))) _ _ ρ₂ d.compTbl r.pos rfl hrPos,
      hprev, hnext, hnodeRec, hnodeKey]
    rcases r with ⟨⟨_, _, _⟩, _, _⟩
    cases P <;> cases ch <;> cases d.safeCh Δ .A <;> cases d.safeCh Δ .B <;>
      simp [pSet, pGet, posIdx, posEnc, tier2RecPos, tier2RecEnc, updParty, partyEnc,
        gsStTier2E, gsEpochTier2E, gsIdxTier2E, gsNextIdTier2E, gsChallTblTier2E,
        gsChallCountTier2E, gsCompTblTier2E, gsUncompCountTier2E, tier2GsEnc, ρ₂, ρ₁,
        Expr.eval, Expr.v0, Expr.v1]

theorem cost_recordCiphertextTier2E (hℓ : ℓ < 10 ^ 6) (Δ : ℕ) (s : E GsT) (p : E .bool)
    (st' : E GhostStT) (recE : E RecT) (isChall : E .bool) :
    (recordCiphertextTier2E Δ s p st' recE isChall).cost ≤
      s.cost + p.cost + st'.cost + recE.cost + isChall.cost + 2 * bits Δ + 30 * ℓ + 17000 := by
  rdsl_ub [recordCiphertextTier2E, pSet, pGet, posIdx, tier2RecPos, tier2RecCt,
    gsStTier2E, gsEpochTier2E, gsIdxTier2E, gsNextIdTier2E, gsHeadTblTier2E, gsNodeRecTier2E,
    gsNodeKeyTier2E, gsNodePrevTier2E, gsNodeNextTier2E, gsPosNodeTier2E, gsChallTblTier2E,
    gsChallCountTier2E, gsCompTblTier2E, gsUncompCountTier2E]
    using [cost_spkWireKeyE_of_lt (Pt := Pt) hℓ, cost_safeChTier2E, cost_tbl1GetE, cost_tbl1SetE, cost_posTblSetE]

end WireCtx

/-! ## `Hop2Aux` table operations -/

/-- `ReductionDsl` table type for `Hop2Aux.lazy` and `Hop2Aux.made`. -/
@[expose, reducible] def hop2TblTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .tbl (.tbl (.opt BV256))

section Hop2Ops
variable {Γ : List (Ty (atomicSig ℓ Pt))}
local notation "E" => Expr OO Γ
local notation "HT" => hop2TblTy ℓ Pt
local notation "PT" => ReductionDsl.PtT (ℓ := ℓ) (Pt := Pt)

@[expose] def hop2TblInitE : E HT := .tconst (.tconst .none)

@[simp] theorem eval_hop2TblInitE (ρ : Env Γ) :
    (hop2TblInitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)).eval ρ = (fun _ _ => none) := rfl

@[simp] theorem cost_hop2TblInitE :
    (hop2TblInitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost = 3 := rfl

@[expose] def hop2TblGetE (tblE : E HT) (tE : E .nat) (qE : E PT) : E (.opt BV256) :=
  .tget (.tget tblE tE) (ptKeyE qE)

@[simp] theorem eval_hop2TblGetE (tblE : E HT) (tE : E .nat) (qE : E PT) (ρ : Env Γ) :
    (hop2TblGetE tblE tE qE).eval ρ = hop2TblGet encT (tblE.eval ρ) (tE.eval ρ) (qE.eval ρ) := by
  simp [hop2TblGetE, hop2TblGet, eval_ptKeyE, Expr.eval]

theorem cost_hop2TblGetE (tblE : E HT) (tE : E .nat) (qE : E PT) :
    (hop2TblGetE tblE tE qE).cost ≤ tblE.cost + tE.cost + qE.cost + 1300 := by
  rdsl_ub [hop2TblGetE] using [cost_ptKeyE]

@[expose] def hop2TblSetE (tblE : E HT) (tE : E .nat) (qE : E PT) (vE : E BV256) : E HT :=
  .letE (.pair tblE (.pair tE (.pair (ptKeyE qE) vE)))
    (let tbl0 : Expr OO _ HT := .fst .v0
     let t0 : Expr OO _ .nat := .fst (.snd .v0)
     let k0 : Expr OO _ .nat := .fst (.snd (.snd .v0))
     let v0 : Expr OO _ BV256 := .snd (.snd (.snd .v0))
     .tset tbl0 t0 (.tset (.tget tbl0 t0) k0 (.some v0)))

@[simp] theorem eval_hop2TblSetE (tblE : E HT) (tE : E .nat) (qE : E PT) (vE : E BV256) (ρ : Env Γ) :
    (hop2TblSetE tblE tE qE vE).eval ρ =
      hop2TblSet encT (tblE.eval ρ) (tE.eval ρ) (qE.eval ρ) (vE.eval ρ) := by
  unfold hop2TblSetE hop2TblSet
  rw [letE_eval, show (Expr.pair tblE (.pair tE (.pair (ptKeyE qE) vE))).eval ρ =
      (tblE.eval ρ, (tE.eval ρ, (ptKeyVal encT (qE.eval ρ), vE.eval ρ))) by simp [Expr.eval, eval_ptKeyE]]
  dsimp only [Expr.eval, Expr.v0, Env.get]; funext t k
  by_cases ht : t = tE.eval ρ
  · subst ht; by_cases hk : k = ptKeyVal encT (qE.eval ρ) <;> simp [hk]
  · simp [ht]

theorem cost_hop2TblSetE (tblE : E HT) (tE : E .nat) (qE : E PT) (vE : E BV256) :
    (hop2TblSetE tblE tE qE vE).cost ≤ tblE.cost + tE.cost + qE.cost + vE.cost + 1550 := by
  rdsl_ub [hop2TblSetE] using [cost_ptKeyE]

end Hop2Ops

end WireAndHop2Ops

/-! ## Wire-length and budget bounds -/

theorem sessionSchemeU_send_wire_length_le {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (g : GhostState Bytes) (m : Plain ℓ) (r : BitVec 512) :
    ((sessionSchemeU (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ).send
      g m r).2.length ≤ spkMaxWireLen ℓ :=
  params_send_wire_length_le C K idA idB g m r

theorem spk_totalCost_le_spkTier2Budget (q qep ℓ initCost finishCost stepBound : ℕ)
    (hinit : initCost + finishCost ≤ 2 ^ 9 * maxForwardJumps + 64 * 512)
    (hstep : 16 + stepBound ≤
      64 * (ℓ + 512) + 64 * bits (q + 1) + 64 * bits qep + 2 ^ 9 * maxForwardJumps) :
    initCost + finishCost + q * (16 + stepBound) ≤ spkTier2Budget q qep ℓ := by
  set B := 64 * (ℓ + 512) + 64 * bits (q + 1) + 64 * bits qep + 2 ^ 9 * maxForwardJumps
  calc initCost + finishCost + q * (16 + stepBound)
      ≤ 1 * B + q * B := Nat.add_le_add (by omega) (Nat.mul_le_mul_left q hstep)
    _ = (q + 1) * B := by ring

end Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
