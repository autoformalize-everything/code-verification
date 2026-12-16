/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step  -- proof-setup: allow-public-import findHonestWireIdxE appears in exported theorem ok_findHonestWireIdxE
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub  -- proof-setup: allow-public-import kemOnDeliverPostAtomicE appears in exported theorem ok_kemOnDeliverPostAtomicE
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase  -- proof-setup: allow-public-import kemTrackT, sessionEmbed, and stepKemFailSendPairC appear in exported definitions and theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, noPtEqC, and noPtEqE appear in exported theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem

/-!
# Hop-2 KEM-Failure Session Tracker `SpkLiftCtx.OK` Certificates (`Session/SpkHop2KemTrackSOK`)

**Not trusted.** Mode-generic `SpkLiftCtx.OK` and `noPtEq` certificates for the KEM-failure
session tracker sub-programs inside `hop2StepTrackC` (`#28` `hop2PrgRedK` and `#29` `hop2PrfRedK`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq otherE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV256 BV512 Env Expr Iface Ty atomicPureOps atomicSessionOps atomicSig
  recvResultT)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (findHonestWireIdxE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (
  kemOnDeliverPostAtomicE kemTrackDeliverAtomicE listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT nextKemCandC
  sessionEmbed stepKemFailSendPairC stepPostKemSendE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (ok_bind ok_caseOptE ok_letE
  ok_monoB ok_pairE ok_postQ ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl (ok_caseSumE ok_kemTrackDeliver_core)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (fits_of_lt64 ok_nextKemCandC
  ok_stepPostKemSendE_core)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noPtEqE)

namespace Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK

/-! ## §1. Tracker Invariants & `noPtEq` Lemmas -/

section DefsAndNoPtEq

@[expose] def KemTrInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 2 ^ 20 ∧
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 2 ^ 20 ∧
  (∀ e ∈ tr.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
  (∀ i, tr.2.2.2.2.1.1 i ≤ done ∧ tr.2.2.2.2.1.2 i ≤ done)

@[expose] def KemWiresInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (wires : List (Bytes × Bool)) : Prop :=
  wires.length ≤ done ∧
  (∀ wp ∈ wires, (aEnc ℓ Pt (.bytes 32) wp.1).length ≤ 18 * ℓ + 2 ^ 20)

private theorem kemTrInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {tr : (kemTrackT ℓ Pt).denote} (h : KemTrInv ℓ Pt d₁ tr) : KemTrInv ℓ Pt d₂ tr :=
  ⟨h.1, h.2.1, h.2.2.1, fun i => ⟨(h.2.2.2 i).1.trans hd, (h.2.2.2 i).2.trans hd⟩⟩

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

theorem noPtEqC_stepKemFailSendPairC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (q : ℕ) {Γ : List (Ty ASig)} (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (htr : noPtEqE trE = true) (hqB : noPtEqE qBE = true) (hrq : noPtEqE rqE = true) :
    noPtEqC (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
      (I := I) q trE qBE rqE) = true := by
  have hcand : noPtEqC (I := I)
      (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
        (Γ := .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ)
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) = true := rfl
  have hpost : noPtEqE (stepPostKemSendE (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q
      (Γ := .opt (.prod BV512 BV256) :: .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ)
      (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0) = true := rfl
  dsimp only [stepKemFailSendPairC, noPtEqC, noPtEqE]; rw [htr, hqB, hrq, hcand, hpost]; rfl

theorem noPtEqE_findHonestWireIdxE [SampleableType Pt] (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (hwires : noPtEqE wiresE = true) (hqB : noPtEqE qBE = true) (hw : noPtEqE wE = true) :
    noPtEqE (findHonestWireIdxE C K Dh encPt encT decT lam q wiresE qBE wE) = true := by
  dsimp only [findHonestWireIdxE, eLet, noPtEqE]; rw [hwires, hqB, hw]; rfl

theorem noPtEqE_kemOnDeliverPostAtomicE [SampleableType Pt] (q : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (hqB : noPtEqE qBE = true) (hj : noPtEqE jOptE = true)
    (hrr : noPtEqE rrOptE = true) (htr : noPtEqE trE = true) :
    noPtEqE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q qBE jOptE rrOptE trE) = true := by
  dsimp only [kemOnDeliverPostAtomicE, kemTrackDeliverAtomicE, listNthOptB, eLet, noPtEqE]
  rw [hqB, hj, hrr, htr]; rfl

end DefsAndNoPtEq

/-! ## §2. `ok_stepKemFailSendPairC`, `ok_findHonestWireIdxE`, & `ok_kemOnDeliverPostAtomicE` -/

section TrackerOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEmb" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

/-- Mode-generic `ctx.OK` certificate for `stepKemFailSendPairC`. -/
theorem ok_stepKemFailSendPairC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Btr Bq Brq : ℕ}
    (htr : ctx.OK P (.ret trE) (fun _ tr => KemTrInv ℓ Pt done tr) Btr)
    (hqB : ctx.OK P (.ret qBE) (fun _ _ => True) Bq)
    (hrq : ctx.OK P (.ret rqE) (fun _ _ => True) Brq) :
    ctx.OK P (stepKemFailSendPairC sEmb (I := withAtomicSmp ctx.I₀) q trE qBE rqE)
      (fun _ out => KemTrInv ℓ Pt (done + 1) out.1 ∧ KemTrInv ℓ Pt (done + 1) out.2)
      (Btr + Bq + Brq + q * 2 ^ 28 + 2 ^ 38) := by
  unfold stepKemFailSendPairC
  refine ok_bind ctx (Qa := fun _ (v : (kemTrackT ℓ Pt).denote × (Bool × BitVec 512)) =>
      KemTrInv ℓ Pt done v.1)
    (Bc := Btr + (Bq + Brq)) (Bk := 72000000000)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB hrq)) (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True)
    (Bc := 0 + 0 + 0 + 55000000000) (Bk := 0 + 0 + 0 + 0 + 10500000000)
    (ok_nextKemCandC ℓ w Pt C K Dh encPt encT decT lam ctx ctx.hPt768
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) (Ba := 0) (Bb := 0) (Bc := 0)
      (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp.2.1, hp.2.2.1⟩)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial) (ok_trivE ctx _ rfl fun _ _ _ => trivial))
    (ok_postQ ctx
      (ok_stepPostKemSendE_core ℓ w Pt C K Dh encPt encT decT lam ctx ctx.hPt768
        (L := q) (N := done)
        (lt_of_le_of_lt (by omega) h2qFit) (lt_of_le_of_lt (by omega) h2qFit)
        (fun _ => True) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0 (Ba := 0) (Bb := 0) (Bc := 0) (Bd := 0)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
          obtain ⟨hb1, hb2, hsent, hctr⟩ := hp.1.2
          exact ⟨trivial, hb1, hb2, hsent, fun i => (hctr i).1, fun i => (hctr i).2⟩)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial) (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial))
      (fun _ _ _ ⟨⟨_, _, hb1, hb2, hs1, hc1a, hc1b⟩, ⟨_, _, hb3, hb4, hs2, hc2a, hc2b⟩⟩ =>
        ⟨⟨hb1, hb2, hs1, fun i => ⟨hc1a i, hc1b i⟩⟩, ⟨hb3, hb4, hs2, fun i => ⟨hc2a i, hc2b i⟩⟩⟩)
      le_rfl)
    (by omega)

private theorem foldrX_le_of_mem_kt {α β : Type} (f : α → β → β) {g : α → β → ℕ} (K c : ℕ)
    (xs : List α) (z : β) (hg : ∀ x ∈ xs.take K, ∀ acc, g x acc ≤ c) :
    foldrX f g (xs.take K) z ≤ K * c := by
  have haux : ∀ (ys : List α), (∀ x ∈ ys, ∀ acc, g x acc ≤ c) → foldrX f g ys z ≤ ys.length * c := by
    intro ys hys; induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      have hy := hys y List.mem_cons_self (ys.foldr f z)
      have htl := ih (fun u hu => hys u (List.mem_cons_of_mem y hu))
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega
  exact (haux (xs.take K) hg).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem foldr_snd_add_one {α β : Type} (f : α → β × ℕ → β × ℕ)
    (hf : ∀ x acc, (f x acc).2 = acc.2 + 1) (b0 : β) :
    ∀ ys : List α, (ys.foldr f (b0, 0)).2 = ys.length
  | [] => rfl
  | x :: ys => by rw [List.foldr_cons, hf, foldr_snd_add_one f hf b0 ys, List.length_cons]

/-- `0 * B_wire`-slope `ctx.OK` certificate for `findHonestWireIdxE`. -/
theorem ok_findHonestWireIdxE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (B_wire : ℕ) {q done : ℕ} (_hd : done < q) (h2qFit : Fits w (2 * q + 32))
    (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) {Bwires Bq Bw : ℕ}
    (hwires : ctx.OK P (.ret wiresE) (fun _ ws => KemWiresInv ℓ Pt done ws) Bwires)
    (hqB : ctx.OK P (.ret qBE) (fun _ _ => True) Bq)
    (hw : ctx.OK P (.ret wE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bw) :
    ctx.OK P (.ret (findHonestWireIdxE C K Dh encPt encT decT lam q wiresE qBE wE))
      (fun _ _ => True) (Bwires + Bq + Bw + q * (1600 * ℓ + 2 ^ 26) + 2 ^ 26) := by
  unfold findHonestWireIdxE eLet
  let tupT : Ty ASig := .prod (.list (.prod (B 32) .bool)) (.prod .bool (B 32))
  let accT : Ty ASig := .prod (.opt .nat) .nat; let elT : Ty ASig := .prod (B 32) .bool
  refine ok_letE ctx _ _
    (Qa := fun _ (v : tupT.denote) =>
      KemWiresInv ℓ Pt done v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ B_wire)
    (Ba := Bwires + (Bq + Bw)) (Bb := q * (1600 * ℓ + 2 ^ 26) + 2 ^ 26)
    (ok_postQ ctx (ok_pairE ctx _ _ hwires (ok_pairE ctx _ _ hqB hw)) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl)
    ?_ (by omega)
  refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
  rcases ρ with _ | ⟨⟨ws, qb, c⟩, ρ0⟩
  have hws : KemWiresInv ℓ Pt done ws := hp.2.1
  have hcEnc : (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire := hp.2.2
  let ρ1 := Env.cons (t := tupT) (ws, (qb, c)) ρ0
  let stepBody : Expr AOps (elT :: accT :: tupT :: Γ) accT :=
    .pair (Expr.caseOpt (.fst .v1)
      (.ite (Expr.and (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v2))))
        (boolEq (.snd .v0) (otherE (.fst (.snd .v2))))) (.some (.snd .v1)) .none)
      (.some .v0)) (.add (.snd .v1) (.nat 1))
  let oEq : (AOps).Op := .inl (.inl (.inl (.inl (.bytesEq 32 32))))
  have hstep : ∀ (x : Bytes × Bool) (acc : Option ℕ × ℕ),
      (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 18 * ℓ + 2 ^ 20 → @LE.le ℕ _ acc.2 q →
      exprFitsW w (aEnc ℓ Pt) stepBody (.cons (t := elT) x (.cons (t := accT) acc ρ1)) ∧
        exprWork ctx.W.f stepBody (.cons (t := elT) x (.cons (t := accT) acc ρ1)) ≤
          1600 * ℓ + 2 ^ 26 := by
    intro x acc hxEnc haccLe
    have ha1 := aEnc_bytes_length ℓ Pt 32 x.1; have ha2 := aEnc_bytes_length ℓ Pt 32 c
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x.1, c) + 1 ≤
        x.1.length / 32 + c.length / 32 + 7 := by
      show ((1 + ((x.1.length + 31) / 32 + 1) + ((c.length + 31) / 32 + 1)) + 1) + 1 ≤ _; omega
    have hm : opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x.1, c) + 1) ≤
        256 * B_wire + 512 * ℓ + 2 ^ 24 := by
      dsimp only [opFitsK]
      have hm0 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ctx.hw192) hio
      have : 16 * 192 * (x.1.length / 32 + c.length / 32 + 7) ≤ 256 * B_wire + 512 * ℓ + 2 ^ 24 := by omega
      omega
    have hwf := ctx.wf_le_nonPtEq oEq (by dsimp only [oEq]; rintro ⟨⟩) (x.1, c)
    have hsz : sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w oEq (x.1, c) ≤ ℓ + 2 ^ 12 := by
      show min x.1.length c.length / w + 1 ≤ ℓ + 2 ^ 12
      have := (Nat.div_le_div_right (Nat.min_le_left x.1.length c.length)).trans
        (Nat.div_le_div_left ctx.hw64 (by decide))
      omega
    have hcost : (AOps).cost oEq = 64 := rfl; rw [hcost] at hwf
    refine ⟨⟨⟨trivial, ?_⟩, trivial, fits_of_lt64 ctx.hw64 (by norm_num),
      lt_of_le_of_lt (by show acc.2 + 1 ≤ 2 * q + 32; omega) h2qFit⟩, ?_⟩
    · cases hopt : acc.1 with
      | some _ =>
        have h : (Expr.fst (O := AOps) .v1).eval (.cons (t := elT) x (.cons (t := accT) acc ρ1)) = some _ := hopt
        rw [h]; exact trivial
      | none =>
        have h : (Expr.fst (O := AOps) .v1).eval (.cons (t := elT) x (.cons (t := accT) acc ρ1)) = none := hopt
        rw [h]; refine ⟨⟨⟨⟨trivial, trivial⟩, trivial, lt_of_le_of_lt hm hWireFit⟩,
          ⟨trivial, by split <;> trivial⟩⟩, ?_⟩
        split <;> trivial
    · change (0 + Option.elim acc.1 ((((0 + 0) + ctx.W.f oEq (x.1, c)) + (0 + max 0 0)) + max 0 0)
        (fun _ => 0)) + (0 + 0) ≤ 1600 * ℓ + 2 ^ 26
      cases acc.1 <;> dsimp only [Option.elim] <;> omega
  let fStep : Bytes × Bool → Option ℕ × ℕ → Option ℕ × ℕ :=
    fun y acc => stepBody.eval (.cons (t := elT) y (.cons (t := accT) acc ρ1))
  refine ⟨⟨lt_of_le_of_lt (by omega : q ≤ 2 * q + 32) h2qFit, trivial,
    ⟨trivial, fits_of_lt64 ctx.hw64 (by norm_num)⟩, fun j x hget => ?_⟩, ?_, trivial⟩
  · have hxEnc := hws.2 x (List.mem_of_mem_take (List.mem_of_getElem? hget))
    have haccLe : @LE.le ℕ _ (((ws.take q).drop (j + 1)).foldr fStep (none, 0)).2 q := by
      rw [foldr_snd_add_one fStep (fun _ _ => rfl) none]
      exact (List.length_drop ..).trans_le ((Nat.sub_le _ _).trans (List.length_take_le q ws))
    exact (hstep x _ hxEnc haccLe).1
  · have hfX := foldrX_le_of_mem_kt fStep (g := fun y acc =>
        exprWork ctx.W.f stepBody (.cons (t := elT) y (.cons (t := accT) acc ρ1)))
      q (1600 * ℓ + 2 ^ 26) ws (none, 0) fun y hy acc => by
        have hy0 := (hstep y (acc.1, 0) (hws.2 y (List.mem_of_mem_take hy)) (Nat.zero_le q)).2
        have hEq : exprWork ctx.W.f stepBody (.cons (t := elT) y (.cons (t := accT) acc ρ1)) =
            exprWork ctx.W.f stepBody (.cons (t := elT) y (.cons (t := accT) (acc.1, 0) ρ1)) := by
          rcases acc with ⟨_ | _, _⟩ <;> rfl
        rw [hEq]; exact hy0
    change 0 + (0 + 0) + foldrX fStep
        (fun y acc => exprWork ctx.W.f stepBody (.cons (t := elT) y (.cons (t := accT) acc ρ1)))
        (ws.take q) (none, 0) ≤ q * (1600 * ℓ + 2 ^ 26) + 2 ^ 26
    omega

/-- Mode-generic `ctx.OK` certificate for `kemOnDeliverPostAtomicE`. -/
theorem ok_kemOnDeliverPostAtomicE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) {Bq Bj Brr Btr : ℕ}
    (hqB : ctx.OK P (.ret qBE) (fun _ _ => True) Bq)
    (hj : ctx.OK P (.ret jOptE) (fun _ _ => True) Bj)
    (hrr : ctx.OK P (.ret rrOptE) (fun _ _ => True) Brr)
    (htr : ctx.OK P (.ret trE) (fun _ tr => KemTrInv ℓ Pt done tr) Btr) :
    ctx.OK P (.ret (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) q qBE jOptE rrOptE trE))
      (fun _ tr' => KemTrInv ℓ Pt (done + 1) tr') (Bq + Bj + Brr + Btr + q * 2 ^ 28 + 2 ^ 38) := by
  unfold kemOnDeliverPostAtomicE eLet
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hqB (ok_pairE ctx _ _ hj (ok_pairE ctx _ _ hrr htr)))
    (Qu := fun _ t => KemTrInv ℓ Pt (done + 1) t) (Bb := 0 + 2 ^ 35) ?_ (by omega)
  refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Q := fun _ t => KemTrInv ℓ Pt (done + 1) t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun ρ' hp _ => by rcases ρ' with _ | ⟨⟨_, _, _, _⟩, _⟩; exact kemTrInv_mono (Nat.le_succ _) hp.1.2.2.2.2)
    (ok_monoB ctx (B := 0 + 2 ^ 35) (ok_caseSumE ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Q := fun _ t => KemTrInv ℓ Pt (done + 1) t) (Be := 0) (Bbody := 2 ^ 35)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
      (ok_trivE ctx _ rfl fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩; exact kemTrInv_mono (Nat.le_succ _) hp.1.1.2.2.2.2)
      (ok_monoB ctx (B := 0 + 2 ^ 35) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
        (Q := fun _ t => KemTrInv ℓ Pt (done + 1) t) (Be := 0) (Bbody := 2 ^ 35)
        (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
        (ok_trivE ctx _ rfl fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩; exact kemTrInv_mono (Nat.le_succ _) hp.1.1.1.2.2.2.2)
        (ok_monoB ctx (B := 0 + 0 + 0 + 2 ^ 35) (ok_postQ ctx
          (ok_kemTrackDeliver_core ctx q (lt_of_le_of_lt (by omega) h2qFit)
            (fun r => ∀ i, r.2.1.1 i ≤ done ∧ r.2.1.2 i ≤ done) _ _ _ (Bt := 0) (Bq := 0) (Bj := 0)
            (ok_trivE ctx _ rfl fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩; exact hp.1.1.1.2.2.2.2)
            (ok_trivE ctx _ rfl fun _ _ _ => trivial) (ok_trivE ctx _ rfl fun _ _ _ => trivial))
          (fun _ _ _ ⟨_, hb1, hb2, hs, hc⟩ => kemTrInv_mono (Nat.le_succ _) ⟨hb1, hb2, hs, hc⟩) le_rfl))))))

end TrackerOK

end Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK
