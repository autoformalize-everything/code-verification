/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.FSAEAD.HybridInv -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.ReductionDsl.Notation
public import Computational.Proofs.ReductionDsl.SimRel -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Tables
import Computational.Proofs.GameHop.StateSim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Computational.Proofs.CryptoGames.FSAEAD.HybridProofDefs
public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs

/-!
# Two-stage simulation infrastructure for ACD19 Theorem 5 reductions

Query bounds, state encodings, handler evaluation lemmas, and generic two-stage simulation
theorems connecting `HybridCosted` programs to `multiImplWith`.
-/

public section

set_option autoImplicit false

namespace CryptoGames.FSAEAD.Thm5.Costed

open ReductionDsl CryptoGames.FSAEAD.Costed CryptoGames.PRG.Costed CryptoGames.OTCCA.Costed
open OracleComp OracleSpec
open scoped Computational.Proofs.ReductionDsl.Notation

local notation "HSamp" CK:arg MK:arg AD:arg M:arg C:arg =>
  unifSamplers (S := fsSig CK MK AD Unit M C) fsStateSampleSort (fun _ => 1)

local notation "hybOps" CK:arg MK:arg AD:arg M:arg C:arg ae:arg G:arg kPRG:arg kAEAD:arg =>
  Ops.sum
    (prgOps (S := fsSig CK MK AD Unit M C)
      (Ty.prod Ty.nat (bt FSort.ss)) (Ty.prod (bt FSort.ss) (bt FSort.rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) kPRG)
    (otccaOps (S := fsSig CK MK AD Unit M C)
      (bt FSort.rs) (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.ad)
      (bt FSort.msg) (bt FSort.ct) ae kAEAD Ty.unit (fun _ => ()))

local notation "prgRedZeroIface" CK:arg MK:arg AD:arg M:arg C:arg ideal:arg kIdeal:arg =>
  Iface.withSamp
    (Iface.withSamp (prgIface (fsSig CK MK AD Unit M C))
      (idealSamplers (S := fsSig CK MK AD Unit M C)
        (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.ct) ideal kIdeal))
    (HSamp CK MK AD M C)

local notation "multiRedIface" CK:arg MK:arg AD:arg M:arg C:arg ideal:arg kIdeal:arg =>
  Iface.withSamp
    (otccaIface (S := fsSig CK MK AD Unit M C)
      (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.msg) (bt FSort.ct) ideal kIdeal)
    (HSamp CK MK AD M C)

section QueryHelpers

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  (ideal : ℕ × AD → ProbComp C) (kIdeal : ℕ)

local notation "OtSpec" => AEADScheme.otccaSpec (ℕ × AD) M C
local notation "RSpec" => spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "MRI" => multiRedIface CK MK AD M C ideal kIdeal
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "mProg" => multiRedProg ae G kPRG kAEAD ideal kIdeal

theorem multiRedProg_eval1_queries (q maxSkip N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C) :
    ((mProg q maxSkip N la).eval1 (fun _ => A) () q false).IsQueryBoundP
      (isGameQuery (G := OtSpec)) q := by
  have h := (mProg q maxSkip N la).eval1_queryBound
    (isGameQuery (G := OtSpec)) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun _ => by simp [Iface.withSamp, otccaIface, isGameQuery]) (fun _ => A) () q false
  refine h.mono (le_of_eq ?_)
  simp [multiRedProg, hybHandlePreC, hybChDoneC, transmitBody, challengeBody, corruptSenderBody,
    deliverBody, injectBody, receiveBody, genUpToC, genUpToBody, genStepKcBody, encIdxBody,
    decIdxBody, prependNewSkippedBody, senderKeyBody, revealBody, chainFromC, chainFromBody,
    otSpecialEncC, otSpecialDecC, callC, Comp.queries]

theorem multiRed_eval2_queries_gen (q maxSkip N : ℕ) (la : Bool)
    (finC : Comp HO MRI [stTy', .bool, .unit] .bool)
    (hfin : finC.queries (fun _ => 1) (fun _ => 0) = 0)
    (m : Mid RSpec Bool Unit (stTy').denote Unit) :
    (({ mProg q maxSkip N la with finish := finC }).eval2 m () q false).IsQueryBoundP
      (isGameQuery (G := OtSpec)) 0 := by
  have h := ({ mProg q maxSkip N la with finish := finC }).eval2_queryBound
    (isGameQuery (G := OtSpec)) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun _ => by simp [Iface.withSamp, otccaIface, isGameQuery]) m () q false
  refine h.mono (le_of_eq ?_)
  simp [multiRedProg, hybResumeC, hybHandlePostC, hfin, corruptReceiverResumeBody,
    corruptReceiverDBody, senderKeyBody, revealBody, chainFromC, chainFromBody,
    callC, Comp.queries]

theorem multiRedProg_eval2_queries (q maxSkip N : ℕ) (la : Bool)
    (m : Mid RSpec Bool Unit (stTy').denote Unit) :
    ((mProg q maxSkip N la).eval2 m () q false).IsQueryBoundP (isGameQuery (G := OtSpec)) 0 :=
  multiRed_eval2_queries_gen ae G kPRG kAEAD ideal kIdeal q maxSkip N la
    (hybFinishC ae G kPRG kAEAD la) (by simp [hybFinishC, Comp.queries]) m

end QueryHelpers

section Soundness

section Encodings

variable {CK MK AD M C : Type}

local notation "HSig'" => fsSig CK MK AD Unit M C
local notation "HT'" => Ty HSig'
local notation "slotTy'" => slotTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "hsTy'" => hsTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)

@[expose] def encRec (r : Record AD M (ℕ × C)) : ℕ × (AD × (M × (ℕ × C))) :=
  (r.idx, (r.ad, (r.msg, r.ct)))

@[expose] def encSlot : Slot CK MK → (slotTy').denote
  | .unknown => .inl ()
  | .seed w => .inr (.inl w)
  | .mat pos mt => .inr (.inr (pos, mt))

@[expose] def encKc (ks : List MK) : ℕ × (ℕ → Option MK) := (ks.length, fun p => ks[p]?)
@[expose] def encSkipped (sk : List ℕ) : ℕ → Bool := fun i => decide (i ∈ sk)

@[expose] def encHS (st : HState CK MK AD M C) : (hsTy').denote :=
  ((((st.b, st.lastSentIdx), (st.senderCorruptedAt, st.receiverIdx)),
    (st.ended, (st.win, st.lf))),
   ((st.inTransit.map encRec, st.challengesInTransit),
    (encKc st.keys, (st.corrKey, encSkipped st.skipped))))

@[expose] def encSt (s : HSt CK MK AD M C) : (stTy').denote := (encHS s.1, encSlot s.2)

@[simp] theorem encSt_fst (s : HSt CK MK AD M C) : (encSt s).1 = encHS s.1 := rfl
@[simp] theorem encSt_snd (s : HSt CK MK AD M C) : (encSt s).2 = encSlot s.2 := rfl

@[simp] theorem callE_eval {O : Ops HSig'} {Γ : List HT'} {a b : HT'}
    (arg : Expr O Γ a) (body : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (callE arg body).eval ρ = body.eval (.cons (arg.eval ρ) ρ) := rfl

@[simp] theorem callC_eval {O : Ops HSig'} {ι : Type} {T : OracleSpec ι} {I : Iface HSig' T}
    {Γ : List HT'} {a b : HT'} (arg : Expr O Γ a) (body : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (callC arg body).eval ρ = body.eval (.cons (arg.eval ρ) ρ) := by simp [Comp.eval]

end Encodings

section PureEval

variable {CK MK AD M C : Type}
  {O : Ops (fsSig CK MK AD Unit M C)} {Γ : List (Ty (fsSig CK MK AD Unit M C))} (ρ : Env Γ)

local notation "hsTy'" => hsTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)

@[simp] theorem initHSE_eval (b : Expr O Γ .bool) :
    (initHSE (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b).eval ρ =
      encHS ({ b := b.eval ρ } : HState CK MK AD M C) := by
  have hsk : (fun _ : ℕ => false) = encSkipped [] := funext fun _ => rfl
  simp [Expr.eval, encHS, encKc, hsk]

private theorem cond_true_left (a b : Bool) : (if a = true then true else b) = (a || b) := by
  cases a <;> rfl

private theorem ite_lt_succ_max (a b : ℕ) :
    (if decide (a < b + 1) = true then b else a) = max a b := by
  by_cases h : a ≤ b
  · simp [h, show a < b + 1 by omega]
  · simp [show ¬(a < b + 1) by omega, Nat.max_eq_left (by omega : b ≤ a)]

@[expose] def isCompAt (corrAt : Option ℕ) (i : ℕ) : Bool :=
  match corrAt with | some j => decide (j < i) | none => false

@[simp] theorem isCompromisedE_eval (st : Expr O Γ hsTy') (i : Expr O Γ .nat) :
    (isCompromisedE st i).eval ρ = isCompAt (st.eval ρ).1.1.2.1 (i.eval ρ) := by
  cases h : (st.eval ρ).1.1.2.1 <;>
    simp [isCompromisedE, isCompromisedBody, hsCorrAt, isCompAt, Expr.v0, Expr.v1,
      Expr.eval, Env.get, h]

private theorem keys_append_getElem? (xs : List MK) (K : MK) :
    (fun p => if p = xs.length then some K else xs[p]?) = (fun p => (xs ++ [K])[p]?) := by
  funext p
  by_cases hp : p < xs.length
  · simp [hp, show p ≠ xs.length by omega, List.getElem?_append_left hp]
  · by_cases heq : p = xs.length
    · subst heq; simp
    · simp [heq, List.getElem?_eq_none (by omega : xs.length ≤ p),
        List.getElem?_eq_none (by simp; omega : (xs ++ [K]).length ≤ p)]

private theorem encSkipped_eq_contains : ∀ (sk : List ℕ) (i : ℕ), encSkipped sk i = sk.contains i
  | [], _ => rfl
  | x :: xs, i => by
    by_cases h : i = x
    · subst h; simp [encSkipped]
    · simp [encSkipped, h]

private theorem tset_false_encSkipped (sk : List ℕ) (i : ℕ) :
    (fun j => if j = i then false else encSkipped sk j) = encSkipped (sk.filter (· != i)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [encSkipped, List.mem_filter]
  · simp [encSkipped, List.mem_filter, hj, bne_iff_ne]

private theorem skippedRemoveBody_eval (h : HState CK MK AD M C) (i : ℕ) :
    (skippedRemoveBody (O := O)).eval (.cons (t := .prod hsTy' .nat) (encHS h, i) ρ) =
      encHS { h with skipped := h.skipped.filter (· != i) } := by
  simp only [skippedRemoveBody, withSkippedE, hsSkipped, Expr.v0, Expr.eval, Env.get,
    encHS, tset_false_encSkipped]

private theorem foldr_filter_recIdx' (i : ℕ) :
    ∀ xs : List (Record AD M (ℕ × C)),
      List.foldr (fun x acc => if x.1 = i then acc else x :: acc) [] (List.map encRec xs) =
        List.map encRec (List.filter (fun x => x.idx != i) xs)
  | [] => rfl
  | r :: xs => by
    simp only [List.map_cons, List.foldr_cons, foldr_filter_recIdx' i xs, List.filter_cons,
      encRec, bne, beq_eq_decide]
    split <;> simp_all [encRec]

private theorem foldr_filter_nat' (i : ℕ) :
    ∀ xs : List ℕ,
      List.foldr (fun x acc => if x = i then acc else x :: acc) [] xs =
        List.filter (fun x => x != i) xs
  | [] => rfl
  | x :: xs => by
    simp only [List.foldr_cons, foldr_filter_nat' i xs, List.filter_cons, bne, beq_eq_decide]
    split <;> simp_all

private theorem removeFromTransitBody_eval (q : ℕ) (h : HState CK MK AD M C) (i : ℕ)
    (htr : h.inTransit.length ≤ q) (hch : h.challengesInTransit.length ≤ q) :
    (removeFromTransitBody (O := O) q).eval (.cons (t := .prod hsTy' .nat) (encHS h, i) ρ) =
      encHS (h.removeFromTransit i) := by
  have h1 : (h.inTransit.map encRec).take q = h.inTransit.map encRec :=
    List.take_of_length_le (by simpa using htr)
  have h2 : h.challengesInTransit.take q = h.challengesInTransit := List.take_of_length_le hch
  simp [removeFromTransitBody, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, recIdx, Expr.v0, Expr.v1,
    Expr.v2, Expr.eval, Env.get, encHS, encKc, h1, h2, foldr_filter_recIdx', foldr_filter_nat',
    HState.removeFromTransit]

private theorem anyUncompInTransit_eval (q : ℕ) (h : HState CK MK AD M C)
    (htr : h.inTransit.length ≤ q) :
    (anyUncompInTransitBody (O := O) q).eval (.cons (t := hsTy') (encHS h) ρ) =
      h.inTransit.any (fun r => !h.isCompromised r.idx) := by
  have htr' : (h.inTransit.map encRec).take q = h.inTransit.map encRec :=
    List.take_of_length_le (by simpa using htr)
  simp only [anyUncompInTransitBody, hsInTransit, isCompromisedE_eval, recIdx, Expr.v0, Expr.v1,
    Expr.eval, Env.get, encHS, htr', List.any_map]
  rfl

end PureEval

section HybOpsPureEval

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  {ae : AEADScheme MK (ℕ × AD) M C} {G : ℕ → PRGScheme CK (CK × MK)} {kPRG kAEAD : ℕ}
  {Γ : List (Ty (fsSig CK MK AD Unit M C))} (ρ : Env Γ)

local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "hsTy'" => hsTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "adCtTy'" => Ty.prod (bt FSort.ad) (Ty.prod Ty.nat (bt FSort.ct))

private theorem findInTransitBody_eval (q : ℕ) (h : HState CK MK AD M C)
    (qry : AD × (ℕ × C)) (htr : h.inTransit.length ≤ q) :
    (findInTransitBody ae G kPRG kAEAD q).eval
      (.cons (t := .prod hsTy' adCtTy') (encHS h, qry) ρ) =
      (h.inTransit.find? (fun r => r.ad == qry.1 && r.ct == qry.2)).map encRec := by
  have htr' : (h.inTransit.map encRec).take q = h.inTransit.map encRec :=
    List.take_of_length_le (by simpa using htr)
  simp only [findInTransitBody, hsInTransit, Expr.v0, Expr.v1, Expr.eval, Env.get,
    encHS, htr', List.find?_map]
  congr 1

private theorem anyInTransitBody_eval (q : ℕ) (h : HState CK MK AD M C)
    (qry : AD × (ℕ × C)) (htr : h.inTransit.length ≤ q) :
    (anyInTransitBody ae G kPRG kAEAD q).eval
      (.cons (t := .prod hsTy' adCtTy') (encHS h, qry) ρ) =
      h.inTransit.any (fun r => r.ad == qry.1 && r.ct == qry.2) := by
  have htr' : (h.inTransit.map encRec).take q = h.inTransit.map encRec :=
    List.take_of_length_le (by simpa using htr)
  simp only [anyInTransitBody, hsInTransit, Expr.v0, Expr.v1, Expr.eval, Env.get,
    encHS, htr', List.any_map]
  congr 1

end HybOpsPureEval

/-! ## Monadic subroutine evaluation -/

section Subroutines

private theorem iterM_step_eq {m : Type → Type} [Monad m] {α : Type}
    {f g : α → m α} (hfg : ∀ a, f a = g a) :
    ∀ (n : ℕ) (a : α), iterM f n a = iterM g n a
  | 0, _ => rfl
  | n + 1, a => by simp only [iterM, hfg a]; exact congrArg _ (funext (iterM_step_eq hfg n))

@[simp] theorem liftP_withSamp {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (X : Samplers S) {α : Type} (p : ProbComp α) :
    (I.withSamp X).liftP p = I.liftP p := rfl

@[simp] theorem samp_withSamp_inl {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (X : Samplers S) (s : I.smp.Samp) (x : (I.smp.sDom s).denote) :
    (I.withSamp X).smp.samp (Sum.inl s) x = I.smp.samp s x := rfl

section IterHelpers

variable {CK MK : Type} {ι : Type} {T : OracleSpec.{0, 0} ι}

private theorem chainFrom_iterM (G : ℕ → PRGScheme CK (CK × MK)) (c : ℕ) (w : CK) (m : ℕ) :
    ∀ (fuel k : ℕ), k ≤ m → m - k ≤ fuel →
      iterM (fun a : ℕ × CK =>
        (pure (if a.1 < m then (a.1 + 1, ((G (c + a.1)).gen a.2).1) else a) :
          OracleComp T (ℕ × CK))) fuel (k, chainFrom G c w k) =
      pure (m, chainFrom G c w m)
  | 0, k, hkm, hle => by obtain rfl : k = m := (by omega); simp [iterM]
  | fuel + 1, k, hkm, hle => by
    simp only [iterM]
    by_cases hlt : k < m <;> simp only [hlt, ↓reduceIte, pure_bind]
    · exact chainFrom_iterM G c w m fuel (k + 1) (by omega) (by omega)
    · exact chainFrom_iterM G c w m fuel k hkm (by omega)

private theorem prependNewSkipped_iterM (i : ℕ) :
    ∀ (fuel k : ℕ) (acc : ℕ → Bool), i - k ≤ fuel →
      iterM (fun a : ℕ × (ℕ → Bool) =>
        (pure (if a.1 < i then (a.1 + 1, fun j => if j = a.1 then true else a.2 j) else a) :
          OracleComp T (ℕ × (ℕ → Bool)))) fuel (k, acc) =
      pure (max k i, fun j => if k ≤ j ∧ j < i then true else acc j)
  | 0, k, acc, hle => by
    have hfn : (fun j => if k ≤ j ∧ j < i then true else acc j) = acc :=
      funext fun j => by simp only [show ¬(k ≤ j ∧ j < i) by omega, ↓reduceIte]
    simp only [iterM, Nat.max_eq_left (by omega : i ≤ k), hfn]
  | fuel + 1, k, acc, hle => by
    simp only [iterM]
    by_cases hlt : k < i <;> simp only [hlt, ↓reduceIte, pure_bind]
    · rw [prependNewSkipped_iterM i fuel (k + 1) (fun j => if j = k then true else acc j)
        (by omega), show max (k + 1) i = max k i by omega]
      congr 2; funext j
      by_cases h1 : j = k
      · subst h1; simp [hlt]
      · simp only [h1, show (k + 1 ≤ j ∧ j < i) ↔ (k ≤ j ∧ j < i) by omega, ↓reduceIte]
    · exact prependNewSkipped_iterM i fuel k acc (by omega)

private def buildDUp (c : ℕ) (sk : ℕ → Bool) (kt : ℕ → Option MK) : ℕ → List (ℕ × MK)
  | 0 => []
  | m + 1 =>
    let acc := buildDUp c sk kt m
    if c < m + 1 then
      if sk (m + 1) = true then match kt m with | none => acc | some K => (m + 1, K) :: acc
      else acc
    else acc

private theorem corruptReceiverD_iterM (c : ℕ) (sk : ℕ → Bool) (kt : ℕ → Option MK) :
    ∀ (fuel k : ℕ),
      iterM (fun p : ℕ × List (ℕ × MK) =>
        (pure (p.1 + 1,
          if c < p.1 + 1 then
            if sk (p.1 + 1) = true then
              match kt p.1 with | none => p.2 | some K => (p.1 + 1, K) :: p.2
            else p.2
          else p.2) : OracleComp T (ℕ × List (ℕ × MK))))
        fuel (k, buildDUp c sk kt k) =
      pure (k + fuel, buildDUp c sk kt (k + fuel))
  | 0, _ => by simp [iterM]
  | fuel + 1, k => by
    simp only [iterM, pure_bind]
    simpa [buildDUp, show k + 1 + fuel = k + (fuel + 1) by omega] using
      corruptReceiverD_iterM c sk kt fuel (k + 1)

private theorem buildDUp_congr (c : ℕ) {sk₁ sk₂ : ℕ → Bool} (kt : ℕ → Option MK) :
    ∀ {m : ℕ}, (∀ j, 1 ≤ j → j ≤ m → sk₁ j = sk₂ j) → buildDUp c sk₁ kt m = buildDUp c sk₂ kt m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [buildDUp, buildDUp_congr c kt (m := m) (fun j hj1 hjm => h j hj1 (by omega)),
      h (m + 1) (by omega) le_rfl]

private theorem buildDUp_eq_filterMap (c : ℕ) (kt : ℕ → Option MK) :
    ∀ (m : ℕ) (L : List ℕ), L.Pairwise (· > ·) → (∀ i ∈ L, 1 ≤ i) → (∀ i ∈ L, i ≤ m) →
      buildDUp c (encSkipped L) kt m =
        (L.filter (fun i => decide (c < i))).filterMap (fun i => (kt (i - 1)).map (i, ·))
  | 0, [], _, _, _ => rfl
  | 0, a :: _, _, hpos, hle => by
    have := hpos a List.mem_cons_self; have := hle a List.mem_cons_self; omega
  | m + 1, [], _, _, _ => by
    simp [buildDUp, encSkipped, buildDUp_eq_filterMap c kt m [] List.Pairwise.nil (by simp) (by simp)]
  | m + 1, a :: rest, hs, hpos, hle => by
    rw [List.pairwise_cons] at hs
    by_cases ha : a = m + 1
    · subst ha
      have hcg : buildDUp c (encSkipped ((m + 1) :: rest)) kt m = buildDUp c (encSkipped rest) kt m :=
        buildDUp_congr c kt fun j _ hjm => by simp [encSkipped, show j ≠ m + 1 by omega]
      have ih := buildDUp_eq_filterMap c kt m rest hs.2
        (fun i hi => hpos i (List.mem_cons_of_mem _ hi)) (fun i hi => by have := hs.1 i hi; omega)
      simp only [buildDUp, hcg, ih, show encSkipped ((m + 1) :: rest) (m + 1) = true by simp [encSkipped],
        ↓reduceIte, List.filter_cons]
      by_cases hc : c < m + 1
      · simp only [hc, decide_true, ↓reduceIte, List.filterMap_cons, Nat.add_sub_cancel]
        cases kt m <;> rfl
      · simp [hc]
    · have hle_all : ∀ i ∈ a :: rest, i ≤ m := fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hmem
        · have := hle i List.mem_cons_self; omega
        · have := hs.1 i hmem; have := hle a List.mem_cons_self; omega
      have hsk0 : encSkipped (a :: rest) (m + 1) = false := by
        simp only [encSkipped, decide_eq_false_iff_not]; intro hm; have := hle_all _ hm; omega
      simp only [buildDUp, hsk0, Bool.false_eq_true, ↓reduceIte, ite_self,
        buildDUp_eq_filterMap c kt m (a :: rest) (List.pairwise_cons.mpr hs) hpos hle_all]

end IterHelpers

section RelDefs

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  {ι : Type} {T : OracleSpec.{0, 0} ι}

local notation "HS" => fsSig CK MK AD Unit M C
local notation "HT'" => Ty HS
local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "SpecOps" => Option (SpecialOps AD M C (OracleComp T))
local notation "nAdTy" => Ty.prod Ty.nat (bt FSort.ad)

@[expose, reducible] def SpecialDecRel {I : Iface HS T}
    (specialDec : Option (∀ {Δ : List HT'}, Expr HO Δ (.prod nAdTy (bt .ct)) → Comp HO I Δ (.opt (bt .msg))))
    (ops : SpecOps) : Prop :=
  match specialDec, ops with
  | none, none => True
  | some sDec, some o =>
    ∀ {Δ : List HT'} (ρ' : Env Δ) (iae : Expr HO Δ (.prod nAdTy (bt .ct))),
      (sDec iae).eval ρ' = o.dec (iae.eval ρ').1 (iae.eval ρ').2
  | _, _ => False

@[expose, reducible] def SpecialEncRel {I : Iface HS T}
    (specialEnc : Option (∀ {Δ : List HT'}, Expr HO Δ (.prod nAdTy (bt .msg)) → Comp HO I Δ (bt .ct)))
    (ops : SpecOps) : Prop :=
  match specialEnc, ops with
  | none, none => True
  | some sEnc, some o =>
    ∀ {Δ : List HT'} (ρ' : Env Δ) (iam : Expr HO Δ (.prod nAdTy (bt .msg))),
      (sEnc iam).eval ρ' = o.enc (iam.eval ρ').1 (iam.eval ρ').2
  | _, _ => False

@[expose, reducible] def SampleIdealRel [MonadLiftT ProbComp (OracleComp T)] {I : Iface HS T}
    (sampleIdeal : ∀ {Δ : List HT'}, Expr HO Δ nAdTy → Comp HO I Δ (bt .ct))
    (ideal : ℕ × AD → ProbComp C) : Prop :=
  ∀ {Δ : List HT'} (ρ' : Env Δ) (ia : Expr HO Δ nAdTy),
    (sampleIdeal ia).eval ρ' = (liftM (ideal (ia.eval ρ')) : OracleComp T C)

end RelDefs

section PrivSub

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  {ae : AEADScheme MK (ℕ × AD) M C} {G : ℕ → PRGScheme CK (CK × MK)} {kPRG kAEAD : ℕ}
  {ι : Type} {T : OracleSpec.{0, 0} ι} [MonadLiftT ProbComp (OracleComp T)]
  {I₀ : Iface (fsSig CK MK AD Unit M C) T}
  (hliftP : ∀ {α : Type} (p : ProbComp α), I₀.liftP p = (liftM p : OracleComp T α))
  {Γ : List (Ty (fsSig CK MK AD Unit M C))} (ρ : Env Γ)

local notation "HS" => fsSig CK MK AD Unit M C
local notation "HT'" => Ty HS
local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "HI" => I₀.withSamp (HSamp CK MK AD M C)
local notation "St" => HSt CK MK AD M C
local notation "SpecOps" => Option (SpecialOps AD M C (OracleComp T))
local notation "recTy'" => recTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "kcTy'" => kcTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "slotTy'" => slotTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "hsTy'" => hsTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "nAdTy" => Ty.prod Ty.nat (bt FSort.ad)
local notation "IdealFn" I:arg Δ:arg => Expr HO Δ nAdTy → Comp HO I Δ (bt FSort.ct)
local notation "EncFn" I:arg Δ:arg => Expr HO Δ (Ty.prod nAdTy (bt FSort.msg)) → Comp HO I Δ (bt FSort.ct)
local notation "DecFn" I:arg Δ:arg =>
  Expr HO Δ (Ty.prod nAdTy (bt FSort.ct)) → Comp HO I Δ (Ty.opt (bt FSort.msg))
local notation "RCodec" =>
  ratchetCodec (CK := CK) (MK := MK) (AD := AD) (Pub := Unit) (M := M) (C := C)

local macro "simp_st" : tactic =>
  `(tactic| simp only [getH, onH, modifyH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    StateT.run_modify, map_pure, pure_bind])

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] [SampleableType MK] [SampleableType CK] in
include hliftP in
private theorem liftP_map_eq {α β : Type} (f : α → β) (p : ProbComp α) :
    (liftM (f <$> p) : OracleComp T β) = f <$> (liftM p : OracleComp T α) := by
  rw [← hliftP, ← hliftP]; simp [Iface.liftP]

include hliftP in
private theorem genStepKcBody_eval (P : Params) (tIdx : ℕ) (s : St) :
    (genStepKcBody (I₀ := I₀) ae G kPRG kAEAD).eval
      (.cons (t := .prod kcTy' slotTy') (encKc s.1.keys, encSlot s.2)
        (.cons (t := .prod .nat .nat) (tIdx, P.j) ρ)) =
      (fun z => (encKc z.2.1.keys, encSlot z.2.2)) <$>
        (genStep (m := OracleComp T) G P (DG G)).run s := by
  rcases s with ⟨h, sl⟩
  cases sl with
  | unknown =>
    simp only [genStepKcBody, genStep, StateT.run_mk, encSlot, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.eval, Env.get, encKc, liftP_withSamp, hliftP]
    dsimp only [Iface.withSamp, Samplers.sum, Sum.elim, unifSamplers, fsStateSampleSort]
    by_cases hlt : h.keys.length < P.j
    · simp only [hlt, decide_true, ↓reduceIte, map_bind, map_pure]
      exact bind_congr fun _ => by simp [Env.get, keys_append_getElem?]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, DG, liftP_map_eq hliftP,
        bind_map_left, map_bind, map_pure]
      exact bind_congr fun _ => by
        simp [Ops.sum, prgOps, Sum.elim, Env.get, keys_append_getElem?]
  | seed w =>
    simp only [genStepKcBody, genStep, StateT.run_mk, encSlot, Comp.eval, prgGenE, Ops.sum,
      prgOps, Sum.elim, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get,
      List.length_append, List.length_singleton, keys_append_getElem?, encKc, map_pure]
  | mat pos mt =>
    simp only [genStepKcBody, genStep, StateT.run_mk, encSlot, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.eval, Env.get, encKc, liftP_withSamp, hliftP]
    dsimp only [Iface.withSamp, Samplers.sum, Sum.elim, unifSamplers, fsStateSampleSort]
    by_cases hlt : h.keys.length < pos
    · simp only [hlt, decide_true, ↓reduceIte, map_bind, map_pure]
      exact bind_congr fun _ => by simp [Env.get, keys_append_getElem?]
    · simp [hlt, keys_append_getElem?]

include hliftP in
private theorem genUpTo_kc_iterM (P : Params) (i : ℕ) :
    ∀ (fuel : ℕ) (s : St), i - s.1.keys.length ≤ fuel →
      iterM (fun a : (ℕ × (ℕ → Option MK)) × (slotTy').denote =>
        if a.1.1 < i then
          (genStepKcBody (I₀ := I₀) ae G kPRG kAEAD).eval
            (.cons (t := .prod kcTy' slotTy') a (.cons (t := .prod .nat .nat) (i, P.j) ρ))
        else pure a) fuel (encKc s.1.keys, encSlot s.2) =
      (fun z => (encKc z.2.1.keys, encSlot z.2.2)) <$>
        (genN (m := OracleComp T) G P (DG G) (i - s.1.keys.length)).run s
  | 0, s, hle => by simp [iterM, show i - s.1.keys.length = 0 by omega, genN]
  | fuel + 1, s, hle => by
    simp only [iterM]
    by_cases hlt : s.1.keys.length < i
    · have hsub : i - s.1.keys.length = (i - (s.1.keys.length + 1)) + 1 := by omega
      have hcond : (encKc s.1.keys).1 < i := hlt
      simp only [hcond, ↓reduceIte]
      rw [genStepKcBody_eval hliftP ρ P i s, bind_map_left, hsub]
      simp only [genN, StateT.run_bind, map_bind]
      refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
      obtain ⟨_, hK⟩ := genStep_support G P (DG G) s z hz
      have hlen : z.2.1.keys.length = s.1.keys.length + 1 := by simp [hK]
      rw [← hlen]
      exact genUpTo_kc_iterM P i fuel z.2 (by omega)
    · have hcond : ¬ (encKc s.1.keys).1 < i := hlt
      simp only [hcond, ↓reduceIte, pure_bind]; exact genUpTo_kc_iterM P i fuel s (by omega)

include hliftP in
private theorem genUpToC_eval (maxSkip : ℕ) (P : Params)
    (iE : Expr HO Γ .nat) (sE : Expr HO Γ stTy') (s : St)
    (hs : sE.eval ρ = encSt s) (hfuel : iE.eval ρ - s.1.keys.length ≤ maxSkip + 1) :
    (genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j iE sE).eval ρ =
      (fun z => encSt z.2) <$> (genUpTo (m := OracleComp T) G P (DG G) (iE.eval ρ)).run s := by
  dsimp only [genUpToC, callC, genUpToBody, Comp.eval]
  simp only [pure_bind, Expr.v0, Expr.v1, Expr.eval, Env.get, hs, genUpTo]; simp_st
  change iterM _ (maxSkip + 1) (encKc s.1.keys, encSlot s.2) >>= _ = _
  rw [iterM_step_eq (g := fun a : (ℕ × (ℕ → Option MK)) × (slotTy').denote =>
      if a.1.1 < iE.eval ρ then
        (genStepKcBody (I₀ := I₀) ae G kPRG kAEAD).eval
          (.cons (t := .prod kcTy' slotTy') a
            (.cons (t := .prod .nat .nat) (iE.eval ρ, P.j)
              (.cons (t := .prod .nat stTy') (iE.eval ρ, encSt s) ρ)))
      else pure a) (fun _ => by simp only [decide_eq_true_eq]),
    genUpTo_kc_iterM hliftP (.cons (t := .prod .nat stTy') (iE.eval ρ, encSt s) ρ)
      P (iE.eval ρ) (maxSkip + 1) s hfuel, bind_map_left, map_eq_bind_pure_comp]
  refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
  obtain ⟨_, _, hst⟩ := genN_support G P (DG G) (iE.eval ρ - s.1.keys.length) s z hz
  simp only [Expr.v2, Expr.eval, Env.get, Function.comp]
  exact congrArg (fun hs' => (pure (hs', encSlot z.2.2) : OracleComp T _))
    (by rw [show z.2.1 = { s.1 with keys := z.2.1.keys } by rw [hst]]; rfl)

include hliftP in
private theorem revealBody_eval (s : St) :
    (revealBody (I₀ := I₀) ae G kPRG kAEAD).eval (.cons (encSt s) ρ) =
      Prod.map id encSt <$> (reveal (m := OracleComp T) (CK := CK) (MK := MK)).run s := by
  rcases s with ⟨h, sl⟩
  cases sl <;> (
    simp only [revealBody, reveal, StateT.run_mk, encSt, encSlot, Comp.eval, Expr.v0,
      Expr.v2, Expr.v3, Expr.eval, Env.get, liftP_withSamp, hliftP,
      map_bind, map_pure, Prod.map, id_eq]
    try (dsimp only [Iface.withSamp, Samplers.sum, Sum.elim, unifSamplers, fsStateSampleSort]
         simp only [Env.get]; rfl))

omit [SampleableType MK] [SampleableType CK] [MonadLiftT ProbComp (OracleComp T)] in
private theorem chainFromC_eval {I : Iface HS T} (fuel : ℕ)
    (cE : Expr HO Γ .nat) (wE : Expr HO Γ (bt .ss)) (mE : Expr HO Γ .nat)
    (hm : mE.eval ρ ≤ fuel) :
    (chainFromC (I := I) ae G kPRG kAEAD fuel cE wE mE).eval ρ =
      pure (chainFrom G (cE.eval ρ) (wE.eval ρ) (mE.eval ρ)) := by
  dsimp only [chainFromC, callC, chainFromBody, Comp.eval]
  simp only [pure_bind, Expr.v0, Expr.eval, Env.get]
  rw [iterM_step_eq (g := fun a : ℕ × CK =>
      pure (if a.1 < mE.eval ρ then (a.1 + 1, ((G (cE.eval ρ + a.1)).gen a.2).1) else a))
    (fun _ => by simp only [Ops.sum, prgOps, Sum.elim, Expr.v1, Expr.eval, Env.get,
      decide_eq_true_eq]; rfl)]
  have hiter := chainFrom_iterM (T := T) G (cE.eval ρ) (wE.eval ρ) (mE.eval ρ)
    fuel 0 (Nat.zero_le _) (by omega)
  dsimp only [chainFrom] at hiter; rw [hiter]; simp only [pure_bind]

include hliftP in
private theorem senderKeyBody_eval (q : ℕ) (s : St) (hsent : s.1.lastSentIdx ≤ q) :
    (senderKeyBody (I₀ := I₀) ae G kPRG kAEAD q).eval (.cons (encSt s) ρ) =
      Prod.map id encSt <$> (senderKey (m := OracleComp T) G).run s := by
  rcases s with ⟨h, sl⟩
  dsimp only [senderKeyBody, senderKey, Comp.eval]; simp_st
  rw [show (hsCorrAt (.fst (Expr.v0 (O := HO)))).eval (.cons (encSt (h, sl)) ρ) = h.senderCorruptedAt from rfl]
  cases h.senderCorruptedAt with
  | none => exact revealBody_eval hliftP ρ (h, sl)
  | some c =>
    dsimp only
    rw [show (hsCorrKey (.fst (Expr.v1 (O := HO)))).eval
      (.cons (t := .nat) c (.cons (encSt (h, sl)) ρ)) = h.corrKey from rfl]
    cases h.corrKey with
    | none => exact revealBody_eval hliftP (.cons (t := .nat) c (.cons (encSt (h, sl)) ρ)) (h, sl)
    | some w =>
      dsimp only
      let ρ2 : Env (bt .ss :: .nat :: stTy' :: Γ) := .cons w (.cons c (.cons (encSt (h, sl)) ρ))
      have hcf := chainFromC_eval (ae := ae) (G := G) (kPRG := kPRG) (kAEAD := kAEAD) (I := HI)
        ρ2 q .v1 .v0 (.sub (hsLastSent (.fst .v2)) .v1)
        (by simp only [ρ2, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS]
            change h.lastSentIdx - c ≤ q; simp only at hsent; omega)
      dsimp only [ρ2] at hcf; rw [hcf]
      simp [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get, encSt, encHS, Prod.map]

omit [SampleableType MK] [SampleableType CK] [MonadLiftT ProbComp (OracleComp T)] in
private theorem prependNewSkippedBody_eval {I : Iface HS T} (maxSkip : ℕ)
    (iBE iE : Expr HO Γ .nat) (skE : Expr HO Γ (.tbl .bool))
    (sk : List ℕ) (hskE : skE.eval ρ = encSkipped sk) (hskip : iE.eval ρ - iBE.eval ρ - 1 ≤ maxSkip) :
    (callC (.pair iBE (.pair iE skE))
      (prependNewSkippedBody (I := I) ae G kPRG kAEAD maxSkip)).eval ρ =
      pure (encSkipped (newSkipped (iBE.eval ρ) (iE.eval ρ) ++ sk)) := by
  dsimp only [callC, prependNewSkippedBody, Comp.eval]
  simp only [pure_bind, Expr.v0, Expr.v1, Expr.eval, Env.get, hskE]
  rw [iterM_step_eq (g := fun a : ℕ × (ℕ → Bool) =>
      pure (if a.1 < iE.eval ρ then
        (a.1 + 1, fun j => if j = a.1 then true else a.2 j) else a))
    (fun _ => by simp only [decide_eq_true_eq]),
    prependNewSkipped_iterM (T := T) (iE.eval ρ) maxSkip (iBE.eval ρ + 1) (encSkipped sk) (by omega)]
  simp only [pure_bind]; congr 1; funext j
  set iB : ℕ := iBE.eval ρ; set iV : ℕ := iE.eval ρ
  have hns : j ∈ newSkipped iB iV ↔ iB + 1 ≤ j ∧ j < iV := by
    simp only [newSkipped, List.mem_reverse, List.mem_range'_1]; omega
  by_cases hj : iB + 1 ≤ j ∧ j < iV
  · simp [hj, encSkipped, hns.mpr hj]
  · simp only [hj, ↓reduceIte, encSkipped, List.mem_append, hns, false_or]

omit [SampleableType MK] [SampleableType CK] [MonadLiftT ProbComp (OracleComp T)] in
private theorem corruptReceiverDBody_eval {I : Iface HS T} (maxSkip q : ℕ)
    (h : HState CK MK AD M C) (hs : h.skipped.Pairwise (· > ·))
    (hpos : ∀ i ∈ h.skipped, 1 ≤ i) (hle : ∀ i ∈ h.skipped, i ≤ (maxSkip + 1) * q) :
    (corruptReceiverDBody (I := I) ae G kPRG kAEAD maxSkip q).eval (.cons (t := hsTy') (encHS h) ρ) =
      pure ((h.skipped.filter h.isCompromised).filterMap (fun i => (h.keys[i - 1]?).map (i, ·))) := by
  dsimp only [corruptReceiverDBody, Comp.eval]
  simp only [Expr.v0, Expr.eval, Env.get, encHS]
  cases hcorr : h.senderCorruptedAt with
  | none =>
    have hnil : h.skipped.filter h.isCompromised = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by simp [HState.isCompromised, hcorr]
    simp [hnil]
  | some c =>
    dsimp only; simp only [Expr.v1, Expr.eval, Env.get, encKc, pure_bind]
    rw [iterM_step_eq (g := fun p : ℕ × List (ℕ × MK) =>
        pure (p.1 + 1,
          if c < p.1 + 1 then
            if encSkipped h.skipped (p.1 + 1) = true then
              match h.keys[p.1]? with | none => p.2 | some K => (p.1 + 1, K) :: p.2
            else p.2
          else p.2))
      (fun p => by simp only [Expr.v2, Expr.eval, Env.get, decide_eq_true_eq]; cases h.keys[p.1]? <;> rfl)]
    have hiter := corruptReceiverD_iterM (T := T) c (encSkipped h.skipped)
      (fun p => h.keys[p]?) ((maxSkip + 1) * q) 0
    simp only [Nat.zero_add] at hiter
    change iterM _ ((maxSkip + 1) * q) (0, buildDUp c (encSkipped h.skipped)
        (fun p => h.keys[p]?) 0) >>= _ = _
    rw [hiter]; simp only [pure_bind]
    rw [show h.isCompromised = fun i => decide (c < i) from funext fun _ => by
      simp [HState.isCompromised, hcorr],
      buildDUp_eq_filterMap c (fun p => h.keys[p]?) ((maxSkip + 1) * q) h.skipped hs hpos hle]

omit [SampleableType MK] [SampleableType CK] [MonadLiftT ProbComp (OracleComp T)] in
private theorem decIdxBody_eval {I : Iface HS T} (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, DecFn I Δ)) (ops : SpecOps)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (argE : Expr HO Γ (.prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy'))
    (hint : Option M) (i : ℕ) (a : AD) (e : C) (s : St)
    (harg : argE.eval ρ = ((hint, (i, (a, e))), encHS s.1)) :
    (multiDecIdx ae 0 mSlot ops hint i a e).run s =
      (·, s) <$> (callC argE (decIdxBody (I := I) ae G kPRG kAEAD mSlot specialDec)).eval ρ := by
  rcases s with ⟨h, sl⟩; rw [callC_eval, harg]
  cases hint with
  | some msg => simp [multiDecIdx, decIdxBody, Comp.eval, Expr.v0, Expr.eval, Env.get]
  | none =>
    have hi0 : decide (i = 0) = decide (i ≤ 0) := by by_cases h0 : i = 0 <;> simp [h0]
    have him : decide (i < mSlot + 1) = decide (i ≤ mSlot) := by
      by_cases hm : i ≤ mSlot <;> simp [hm, show i < mSlot + 1 ↔ i ≤ mSlot by omega]
    have hca : isCompAt h.senderCorruptedAt i = h.isCompromised i := rfl
    cases specialDec <;> cases ops <;> try exact False.elim hDec
    all_goals
      dsimp only [SpecialDecRel] at hDec
      simp only [multiDecIdx, multiKind, decIdxBody, Comp.eval, hsKeysT, Expr.v0, Expr.v1,
        Expr.eval, Env.get, isCompromisedE_eval, encHS, encKc, hi0, him, hca, Option.isSome_none,
        Option.isSome_some, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; simp_st
      by_cases h0 : i ≤ 0 <;> by_cases hc : h.isCompromised i <;> by_cases hm : i ≤ mSlot <;>
        simp only [h0, hc, hm, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      all_goals first
        | (simp; done)
        | (rw [hDec]; simp [Expr.eval, Env.get]; done)
        | (cases h.keys[i - 1]? <;> simp [Ops.sum, otccaOps])

omit [SampleableType MK] [SampleableType CK] in
private theorem encIdxBody_eval {I : Iface HS T} (mSlot : ℕ)
    (ideal : ℕ × AD → ProbComp C) (sampleIdeal : ∀ {Δ}, IdealFn I Δ)
    (hIdeal : SampleIdealRel ae G kPRG kAEAD sampleIdeal ideal)
    (specialEnc : Option (∀ {Δ}, EncFn I Δ)) (ops : SpecOps)
    (hEnc : SpecialEncRel ae G kPRG kAEAD specialEnc ops)
    (argE : Expr HO Γ (.prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy'))
    (i : ℕ) (a : AD) (msg : M) (s : St)
    (harg : argE.eval ρ = ((i, (a, msg)), encHS s.1)) :
    (multiEncIdxWith ideal ae 0 mSlot ops i a msg).run s =
      (·, s) <$> (callC argE (encIdxBody (I := I) ae G kPRG kAEAD mSlot sampleIdeal specialEnc)).eval ρ := by
  dsimp only [SampleIdealRel] at hIdeal; rcases s with ⟨h, sl⟩; rw [callC_eval, harg]
  have hi0 : decide (i = 0) = decide (i ≤ 0) := by by_cases h0 : i = 0 <;> simp [h0]
  have him : decide (i < mSlot + 1) = decide (i ≤ mSlot) := by
    by_cases hm : i ≤ mSlot <;> simp [hm, show i < mSlot + 1 ↔ i ≤ mSlot by omega]
  have hca : isCompAt h.senderCorruptedAt i = h.isCompromised i := rfl
  cases specialEnc <;> cases ops <;> try exact False.elim hEnc
  all_goals
    dsimp only [SpecialEncRel] at hEnc
    simp only [multiEncIdxWith, multiKind, sampleH, encIdxBody, Comp.eval, hsKeysT, Expr.v0,
      Expr.v1, Expr.eval, Env.get, isCompromisedE_eval, encHS, encKc, hi0, him, hca, Option.isSome_none,
      Option.isSome_some, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; simp_st
    by_cases h0 : i ≤ 0 <;> by_cases hc : h.isCompromised i <;> by_cases hm : i ≤ mSlot <;>
      simp only [h0, hc, hm, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | (rw [hIdeal]; simp [Expr.eval, Env.get]; done)
      | (rw [hEnc]; simp [Expr.eval, Env.get]; done)
      | (cases h.keys[i - 1]? with
         | none => dsimp only; rw [hIdeal]; simp [Expr.eval, Env.get]
         | some _ => simp [Ops.sum, otccaOps])

include hliftP in
private theorem receiveBody_eval (maxSkip mSlot : ℕ) (P : Params) (ht : P.t = some 0)
    (specialDec : Option (∀ {Δ}, DecFn HI Δ)) (ops : SpecOps)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (argE : Expr HO Γ (.prod (.prod (.opt (bt .msg)) (.prod (bt .ad) (.prod .nat (bt .ct)))) stTy'))
    (hint : Option M) (a : AD) (i : ℕ) (e : C) (s : St)
    (harg : argE.eval ρ = ((hint, (a, (i, e))), encSt s))
    (hrecv : s.1.receiverIdx ≤ s.1.keys.length) :
    (callC argE (receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot P.la specialDec)).eval ρ =
      Prod.map id encSt <$> (multiReceiveH ae G maxSkip P mSlot (DG G) ops hint a (i, e)).run s := by
  rcases s with ⟨h, sl⟩
  let ρ0 : Env (.prod (.prod (.opt (bt .msg)) (.prod (bt .ad) (.prod .nat (bt .ct)))) stTy' :: Γ) :=
    .cons ((hint, (a, (i, e))), encSt (h, sl)) ρ
  rw [callC_eval, harg]
  change (receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot P.la specialDec).eval ρ0 = _
  dsimp only [receiveBody, multiReceiveH, Comp.eval]
  have hsk0 : (skippedContainsE (.fst (.snd (Expr.v0 (O := HO))))
      (.fst (.snd (.snd (.fst .v0))))).eval ρ0 = h.skipped.contains i := by
    simp only [Expr.v0, Expr.eval, Env.get, encSt, encHS, encSkipped_eq_contains, ρ0]
  rw [hsk0]
  simp only [ht, Option.getD_some]; simp_st
  change (if h.skipped.contains i = true then _ else _) = _
  by_cases hcont : h.skipped.contains i = true
  · simp only [hcont, ↓reduceIte, StateT.run_bind]
    have hdec0 := decIdxBody_eval ρ0 mSlot specialDec ops hDec
      (.pair (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.snd (.fst .v0))))
        (.pair (.fst (.snd (.fst .v0))) (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0)))
      hint i a e (h, sl) rfl
    rw [hdec0, bind_map_left, map_bind]
    refine bind_congr fun optMsg => ?_
    cases optMsg with
    | none => simp [Expr.v0, Expr.v1, Expr.eval, Env.get, Prod.map, ρ0]
    | some msg =>
      simp only [skippedRemoveE, callE_eval, Expr.v0, Expr.v2, Expr.eval, Env.get, encSt, ρ0]
      rw [skippedRemoveBody_eval _ h i]; simp [StateT.run_mk, encSt, encHS, Prod.map]
  · simp only [Bool.eq_false_iff.mpr hcont, Bool.false_eq_true, ↓reduceIte, cond_true_left,
      isCompromisedE_eval, Expr.v0, Expr.eval, Env.get, encSt, encHS, ρ0]
    by_cases hwin : i ≤ h.receiverIdx ∨ maxSkip < i - h.receiverIdx - 1
    · have hwinB : (decide (i < h.receiverIdx + 1) || decide (maxSkip < i - h.receiverIdx - 1)) = true :=
        hwin.elim (fun h1 => by simp [show i < h.receiverIdx + 1 by omega]) (fun h2 => by simp [h2])
      change (if (decide (i < h.receiverIdx + 1) || decide (maxSkip < i - h.receiverIdx - 1)) = true then _ else _) = _
      simp only [hwin, hwinB, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]; rfl
    · have hwinB : (decide (i < h.receiverIdx + 1) || decide (maxSkip < i - h.receiverIdx - 1)) = false := by
        simp [show ¬(i < h.receiverIdx + 1) by omega, show ¬(maxSkip < i - h.receiverIdx - 1) by omega]
      change (if (decide (i < h.receiverIdx + 1) || decide (maxSkip < i - h.receiverIdx - 1)) = true then _ else _) = _
      simp only [hwin, hwinB, Bool.false_eq_true, ↓reduceIte, ← Bool.and_assoc]
      change (if ((!P.la && decide (h.lastSentIdx < i)) && !h.isCompromised i) = true then _ else _) = _
      by_cases hla : ((!P.la && decide (h.lastSentIdx < i)) && !h.isCompromised i) = true
      · simp only [hla, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]; rfl
      · simp only [hla, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        have hgen := genUpToC_eval (ae := ae) (G := G) (kPRG := kPRG) (kAEAD := kAEAD)
          hliftP ρ0 maxSkip P
          (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) (h, sl)
          (by simp only [Expr.v0, Expr.eval, Env.get, ρ0])
          (by simp only [Expr.v0, Expr.eval, Env.get, ρ0]
              change i - h.keys.length ≤ maxSkip + 1; simp only at hrecv; omega)
        dsimp only [Expr.v0, encSt, encHS, ρ0] at hgen
        rw [hgen, bind_map_left, map_bind]
        refine bind_congr fun ⟨_, h', sl'⟩ => ?_
        let ρ1 : Env (stTy' :: _ :: Γ) := .cons (encSt (h', sl')) ρ0
        have hdec := decIdxBody_eval ρ1 mSlot specialDec ops hDec
          (.pair (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.snd (.fst .v1))))
            (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1))))))) (.fst .v0))
          hint i a e (h', sl') rfl
        dsimp only [ρ1, ρ0] at hdec; rw [hdec, bind_map_left, map_bind]
        refine bind_congr fun optMsg => ?_
        cases optMsg with
        | none => simp [Expr.v1, Expr.eval, Env.get, encSt, encHS, Prod.map]
        | some msg =>
          dsimp only [Comp.eval]
          let ρ2 : Env (bt .msg :: .opt (bt .msg) :: stTy' :: _ :: Γ) :=
            .cons msg (.cons (some msg) ρ1)
          have hprep := prependNewSkippedBody_eval (ae := ae) (G := G) (kPRG := kPRG) (kAEAD := kAEAD)
            (I := HI) ρ2 maxSkip
            (hsRecvIdx (.fst (.snd .v3))) (.fst (.snd (.snd (.fst .v3))))
            (hsSkipped (.fst .v2)) h'.skipped (by simp [Expr.v2, Expr.eval, Env.get, encSt, encHS, ρ2, ρ1])
            (by simp only [Expr.v3, Expr.eval, Env.get, encSt, encHS, ρ2, ρ1, ρ0]
                change i - h.receiverIdx - 1 ≤ maxSkip; omega)
          simp only [callC_eval, hsRecvIdx, hsSkipped, Expr.v2, Expr.v3, Expr.eval, Env.get,
            encSt, encHS, ρ2, ρ1, ρ0] at hprep
          simp only [Expr.v2, Expr.v3, Expr.eval, Env.get]
          rw [hprep]
          simp [Expr.v1, Expr.v4, Expr.eval, Env.get, StateT.run_mk, encSt, encHS, Prod.map]

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem multiReceiveH_trans_eq (maxSkip mSlot : ℕ) (P : Params) (ops : SpecOps)
    (hint : Option M) (a : AD) (c : ℕ × C) (s : St) :
    ∀ z ∈ support ((multiReceiveH ae G maxSkip P mSlot (DG G) ops hint a c).run s),
      z.2.1.inTransit = s.1.inTransit ∧ z.2.1.challengesInTransit = s.1.challengesInTransit := by
  rcases c with ⟨i, e⟩; rcases s with ⟨h, sl⟩; intro z hz
  simp only [multiReceiveH, getH, onH, modifyH, StateT.run_bind, StateT.run_mk,
    StateT.run_get, StateT.run_modify, map_pure, pure_bind] at hz
  split_ifs at hz
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy2 := multiDecIdx_frame ae P mSlot ops _ _ _ _ _ y hy
    rcases y with ⟨_ | msg, s'⟩ <;> simp only at hy2 <;> subst hy2 <;>
      simp at hz <;> subst hz <;> exact ⟨rfl, rfl⟩
  · simp at hz; subst hz; exact ⟨rfl, rfl⟩
  · simp at hz; subst hz; exact ⟨rfl, rfl⟩
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨g, hg, y, hy, hz⟩ := hz
    obtain ⟨_, -, hg1⟩ := genUpTo_support G P (DG G) i (h, sl) g hg
    have hy2 := multiDecIdx_frame ae P mSlot ops _ _ _ _ _ y hy
    rcases y with ⟨_ | msg, s'⟩ <;> simp only at hy2 <;> subst hy2 <;>
      simp at hz <;> subst hz <;> simp [hg1]

include hliftP in
private theorem corruptReceiverResumeBody_eval (maxSkip q : ℕ) (P : Params) (s : St)
    (hbadF : ((s.1.ended || !s.1.challengesInTransit.isEmpty) ||
      s.1.inTransit.any (fun r => !s.1.isCompromised r.idx)) = false)
    (hsent : s.1.lastSentIdx ≤ q) (hrecv : s.1.receiverIdx ≤ (maxSkip + 1) * q)
    (hs : s.1.skipped.Pairwise (· > ·)) (hpos : ∀ i ∈ s.1.skipped, 1 ≤ i)
    (hle : ∀ i ∈ s.1.skipped, i ≤ (maxSkip + 1) * q) :
    Prod.map ((RCodec).rdec (Sum.inl (Sum.inl (Sum.inr ())))) id <$>
      (corruptReceiverResumeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.la).eval
        (.cons (encSt s) ρ) =
      Prod.map id encSt <$>
        (corruptReceiverH (m := OracleComp T) (AD := AD) (M := M) (C := C) (MK := MK) G P ()).run s := by
  rcases s with ⟨h, sl⟩; simp only at hbadF hsent hrecv hs hpos hle
  let ρ0 : Env (stTy' :: Γ) := .cons (encSt (h, sl)) ρ
  change Prod.map _ id <$> (corruptReceiverResumeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.la).eval ρ0 = _
  dsimp only [corruptReceiverResumeBody, corruptReceiverH, Comp.eval]; simp_st
  simp only [hbadF, Bool.false_eq_true, ↓reduceIte, ρ0]
  cases P.la
  · simp only [Expr.eval, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    rw [senderKeyBody_eval hliftP ρ q (h, sl) hsent, bind_map_left, map_bind, map_bind]
    refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
    have hz1 := senderKey_fst G (h, sl) z hz
    rcases z with ⟨wA, h', sl'⟩; simp only at hz1; subst h'; dsimp only [Prod.map, id_eq]
    have hfin : ∀ wB : CK,
        Prod.map ((RCodec).rdec (Sum.inl (Sum.inl (Sum.inr ())))) id <$>
          ((corruptReceiverDBody (I := HI) ae G kPRG kAEAD maxSkip q).eval
              (.cons (t := hsTy') (encHS h) (.cons (t := bt .ss) wB
                (.cons (t := .prod (bt .ss) stTy') (wA, encSt (h, sl')) ρ0))) >>=
            fun D => pure (Sum.inr (Sum.inr (Sum.inl (some ((wA, h.lastSentIdx),
              (wB, (h.receiverIdx, D)))))), (encHS { h with ended := true }, encSlot sl'))) =
        pure (some ({ chainKey := wA, lastIndex := h.lastSentIdx },
          { chainKey := wB, lastIndex := h.receiverIdx,
            skippedKeys := (h.skipped.filter h.isCompromised).filterMap (fun i => (h.keys[i - 1]?).map (i, ·)) }),
          encSt ({ h with ended := true }, sl')) := fun wB => by
      rw [corruptReceiverDBody_eval (I := HI) _ maxSkip q h hs hpos hle]
      simp [ratchetCodec, rssDec, rrsDec, encSt, Prod.map]
    rw [show ((Expr.v0 (O := HO)).eval
      (.cons (t := .prod (bt .ss) stTy') (wA, encSt (h, sl')) ρ0)).2.1.1.1.2.1 = h.senderCorruptedAt from rfl]
    cases hcorr : h.senderCorruptedAt with
    | none =>
      have h0 := hfin wA
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, encKc,
        StateT.run_mk, StateT.run_pure, pure_bind, hcorr, ρ0] at h0 ⊢
      exact h0
    | some c =>
      dsimp only
      rw [show ((Expr.v1 (O := HO)).eval
        (.cons (t := .nat) c (.cons (t := .prod (bt .ss) stTy') (wA, encSt (h, sl')) ρ0))).2.1.2.2.2.1 = h.corrKey from rfl]
      cases hck : h.corrKey with
      | none =>
        have h0 := hfin wA
        simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, encKc,
          StateT.run_mk, StateT.run_pure, pure_bind, hcorr, hck, ρ0] at h0 ⊢
        exact h0
      | some w =>
        dsimp only
        let ρ1 : Env (bt .ss :: .nat :: .prod (bt .ss) stTy' :: stTy' :: Γ) :=
          .cons w (.cons c (.cons (wA, encSt (h, sl')) ρ0))
        have hcf := chainFromC_eval (ae := ae) (G := G) (kPRG := kPRG) (kAEAD := kAEAD) (I := HI)
          ρ1 ((maxSkip + 1) * q) .v1 .v0 (.sub (hsRecvIdx (.fst (.snd .v2))) .v1)
          (by simp only [ρ1, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS]
              change h.receiverIdx - c ≤ (maxSkip + 1) * q; omega)
        dsimp only [ρ1, ρ0] at hcf; rw [hcf]
        have h0 := hfin (chainFrom G c w (h.receiverIdx - c))
        simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, encKc,
          StateT.run_mk, StateT.run_pure, pure_bind, hcorr, hck, ρ0] at h0 ⊢
        exact h0
  · simp [ratchetCodec, Expr.v0, Expr.eval, Env.get, encSt, encHS, encKc, Prod.map]

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] [SampleableType MK] in
private theorem corruptReceiverH_ended_of_good (P : Params) (s : St)
    (hbadF : ((s.1.ended || !s.1.challengesInTransit.isEmpty) ||
      s.1.inTransit.any (fun r => !s.1.isCompromised r.idx)) = false) :
    ∀ z ∈ support
      ((corruptReceiverH (m := OracleComp T) (AD := AD) (M := M) (C := C) (MK := MK) G P ()).run s),
      z.2.1.ended = true := by
  rcases s with ⟨h, sl⟩; simp only at hbadF; intro z hz
  simp only [corruptReceiverH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    map_pure, pure_bind, hbadF, Bool.false_eq_true, ↓reduceIte] at hz
  split_ifs at hz
  · simp [modifyH, onH] at hz; subst hz; rfl
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨_, _, hz⟩ := hz; simp [modifyH, onH] at hz; subst hz; rfl

end PrivSub

/-! ## Public handler evaluation theorems -/

section PubHandlers

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  {ι : Type} {T : OracleSpec.{0, 0} ι} [MonadLiftT ProbComp (OracleComp T)]
  {I₀ : Iface (fsSig CK MK AD Unit M C) T}
  (hliftP : ∀ {α : Type} (p : ProbComp α), I₀.liftP p = (liftM p : OracleComp T α))
  {Γ : List (Ty (fsSig CK MK AD Unit M C))} (ρ : Env Γ)

local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "HI" => I₀.withSamp (HSamp CK MK AD M C)
local notation "St" => HSt CK MK AD M C
local notation "SpecOps" => Option (SpecialOps AD M C (OracleComp T))
local notation "recTy'" => recTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "nAdTy" => Ty.prod Ty.nat (bt FSort.ad)
local notation "IdealFn" I:arg Δ:arg => Expr HO Δ nAdTy → Comp HO I Δ (bt FSort.ct)
local notation "EncFn" I:arg Δ:arg => Expr HO Δ (Ty.prod nAdTy (bt FSort.msg)) → Comp HO I Δ (bt FSort.ct)
local notation "DecFn" I:arg Δ:arg =>
  Expr HO Δ (Ty.prod nAdTy (bt FSort.ct)) → Comp HO I Δ (Ty.opt (bt FSort.msg))

local macro "simp_st" : tactic =>
  `(tactic| simp only [getH, onH, modifyH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    StateT.run_modify, map_pure, pure_bind])

include hliftP in
theorem corruptSenderBody_eval (q : ℕ) (P : Params) (s : St) (hsent : s.1.lastSentIdx ≤ q) :
    Prod.map (Option.map rssDec) id <$>
      (corruptSenderBody (I₀ := I₀) ae G kPRG kAEAD q P.la).eval (.cons (encSt s) ρ) =
      Prod.map id encSt <$>
        (corruptSenderH (m := OracleComp T) (AD := AD) (M := M) (C := C) G P ()).run s := by
  rcases s with ⟨h, sl⟩
  dsimp only [corruptSenderBody, corruptSenderH, Comp.eval]; simp_st
  rw [show (hsEnded (.fst (Expr.v0 (O := HO)))).eval (.cons (encSt (h, sl)) ρ) = h.ended from rfl]
  by_cases hend : h.ended = true
  · simp [hend, Expr.v0, Expr.eval, Env.get, Prod.map]
  · simp only [Bool.eq_false_iff.mpr hend, Bool.false_eq_true, ↓reduceIte, Expr.eval]
    cases P.la
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      rw [senderKeyBody_eval hliftP ρ q (h, sl) hsent, bind_map_left, map_bind]
      simp only [map_bind]
      refine bind_congr fun ⟨w, h', sl'⟩ => ?_
      simp only [Expr.v1, Expr.eval, Env.get, encSt, encHS, Prod.map, id_eq, map_pure]
      cases h.senderCorruptedAt <;> cases h.corrKey <;> rfl
    · simp [Expr.v0, Expr.eval, Env.get, encSt, encHS, encKc, Prod.map]

include hliftP in
theorem transmitBody_eval (maxSkip mSlot : ℕ) (P : Params) (ht : P.t = some 0)
    (ideal : ℕ × AD → ProbComp C) (sampleIdeal : ∀ {Δ}, IdealFn HI Δ)
    (hIdeal : SampleIdealRel ae G kPRG kAEAD sampleIdeal ideal)
    (specialEnc : Option (∀ {Δ}, EncFn HI Δ)) (ops : SpecOps)
    (hEnc : SpecialEncRel ae G kPRG kAEAD specialEnc ops)
    (a : AD) (m : M) (s : St) (hks : s.1.lastSentIdx ≤ s.1.keys.length) :
    (transmitBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot sampleIdeal specialEnc).eval
        (.cons ((a, m), encSt s) ρ) =
      Prod.map id encSt <$>
        (multiTransmitHWith ideal ae G P mSlot (DG G) ops (a, m)).run s := by
  rcases s with ⟨h, sl⟩; simp only at hks
  let ρ0 : Env (.prod (.prod (bt .ad) (bt .msg)) stTy' :: Γ) := .cons ((a, m), encSt (h, sl)) ρ
  change (transmitBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot sampleIdeal specialEnc).eval ρ0 = _
  dsimp only [transmitBody, multiTransmitHWith, Comp.eval]
  rw [show (hsEnded (.fst (.snd (Expr.v0 (O := HO))))).eval ρ0 = h.ended from rfl]
  simp only [ht, Option.getD_some]; simp_st
  by_cases hend : h.ended = true
  · simp [hend, Expr.v0, Expr.eval, Env.get, Prod.map, ρ0]
  · simp only [Bool.eq_false_iff.mpr hend, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    rw [genUpToC_eval hliftP ρ0 maxSkip P
      (.add (hsLastSent (.fst (.snd .v0))) (.nat 1)) (.snd .v0) (h, sl) rfl
      (by change (h.lastSentIdx + 1) - h.keys.length ≤ maxSkip + 1; omega),
      bind_map_left, map_bind]
    refine bind_congr fun ⟨_, h', sl'⟩ => ?_
    let ρ1 : Env (stTy' :: _ :: Γ) := .cons (encSt (h', sl')) ρ0
    have henc := encIdxBody_eval ρ1 mSlot ideal sampleIdeal hIdeal specialEnc ops hEnc
      (.pair (.pair (.add (hsLastSent (.fst (.snd .v1))) (.nat 1)) (.fst .v1)) (.fst .v0))
      (h.lastSentIdx + 1) a m (h', sl') rfl
    dsimp only [ρ1, ρ0] at henc; rw [henc, bind_map_left, map_bind]
    exact bind_congr fun _ => by simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, ρ0]; rfl

include hliftP in
theorem challengeBody_eval (maxSkip mSlot : ℕ) (P : Params) (ht : P.t = some 0)
    (ideal : ℕ × AD → ProbComp C) (sampleIdeal : ∀ {Δ}, IdealFn HI Δ)
    (hIdeal : SampleIdealRel ae G kPRG kAEAD sampleIdeal ideal)
    (specialEnc : Option (∀ {Δ}, EncFn HI Δ)) (ops : SpecOps)
    (hEnc : SpecialEncRel ae G kPRG kAEAD specialEnc ops)
    (a : AD) (m₀ m₁ : M) (s : St) (hks : s.1.lastSentIdx ≤ s.1.keys.length) :
    (challengeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot sampleIdeal specialEnc).eval
        (.cons ((a, (m₀, m₁)), encSt s) ρ) =
      Prod.map id encSt <$>
        (multiChallengeHWith ideal ae G P mSlot (DG G) ops (a, (m₀, m₁))).run s := by
  rcases s with ⟨h, sl⟩; simp only at hks
  let ρ0 : Env (.prod (.prod (bt .ad) (.prod (bt .msg) (bt .msg))) stTy' :: Γ) :=
    .cons ((a, (m₀, m₁)), encSt (h, sl)) ρ
  change (challengeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip P.j mSlot sampleIdeal specialEnc).eval ρ0 = _
  dsimp only [challengeBody, multiChallengeHWith, Comp.eval]
  have hcond : (orE (hsEnded (.fst (.snd (Expr.v0 (O := HO)))))
      (isSomeE (hsCorrAt (.fst (.snd .v0))))).eval ρ0 = (h.ended || h.senderCorruptedAt.isSome) := by
    simp only [Expr.v0, Expr.eval, Env.get, encSt, encHS, cond_true_left, ρ0]
    cases h.senderCorruptedAt <;> rfl
  rw [hcond]; simp only [ht, Option.getD_some]; simp_st
  by_cases hbad : (h.ended || h.senderCorruptedAt.isSome) = true
  · simp [hbad, Expr.v0, Expr.eval, Env.get, Prod.map, ρ0]
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    rw [genUpToC_eval hliftP ρ0 maxSkip P
      (.add (hsLastSent (.fst (.snd .v0))) (.nat 1)) (.snd .v0) (h, sl) rfl
      (by change (h.lastSentIdx + 1) - h.keys.length ≤ maxSkip + 1; omega),
      bind_map_left, map_bind]
    refine bind_congr fun ⟨_, h', sl'⟩ => ?_
    let ρ1 : Env (stTy' :: _ :: Γ) := .cons (encSt (h', sl')) ρ0
    have henc := encIdxBody_eval ρ1 mSlot ideal sampleIdeal hIdeal specialEnc ops hEnc
      (.pair (.pair (.add (hsLastSent (.fst (.snd .v1))) (.nat 1))
        (.pair (.fst (.fst .v1))
          (.ite (hsB (.fst (.snd .v1))) (.snd (.snd (.fst .v1))) (.fst (.snd (.fst .v1))))))
        (.fst .v0))
      (h.lastSentIdx + 1) a (if h.b then m₁ else m₀) (h', sl') rfl
    dsimp only [ρ1, ρ0] at henc; rw [henc, bind_map_left, map_bind]
    exact bind_congr fun _ => by simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, ρ0]; rfl

include hliftP in
theorem deliverBody_eval (maxSkip q mSlot : ℕ) (P : Params) (ht : P.t = some 0)
    (specialDec : Option (∀ {Δ}, DecFn HI Δ)) (ops : SpecOps)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (a : AD) (i : ℕ) (e : C) (s : St)
    (hrecv : s.1.receiverIdx ≤ s.1.keys.length) (htr : s.1.inTransit.length ≤ q)
    (hch : s.1.challengesInTransit.length ≤ q) :
    Prod.map (Option.map rrDecM) id <$>
      (deliverBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.j mSlot P.la specialDec).eval
        (.cons ((a, (i, e)), encSt s) ρ) =
      Prod.map id encSt <$>
        (multiDeliverH ae G maxSkip P mSlot (DG G) ops (a, (i, e))).run s := by
  rcases s with ⟨h, sl⟩; simp only at hrecv htr hch
  let ρ0 : Env (.prod (.prod (bt .ad) (.prod .nat (bt .ct))) stTy' :: Γ) :=
    .cons ((a, (i, e)), encSt (h, sl)) ρ
  change Prod.map (Option.map rrDecM) id <$>
    (deliverBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.j mSlot P.la specialDec).eval ρ0 = _
  dsimp only [deliverBody, multiDeliverH, Comp.eval]
  rw [show (hsEnded (.fst (.snd (Expr.v0 (O := HO))))).eval ρ0 = h.ended from rfl]; simp_st
  by_cases hend : h.ended = true
  · simp [hend, Expr.v0, Expr.eval, Env.get, Prod.map, ρ0]
  · simp only [Bool.eq_false_iff.mpr hend, Bool.false_eq_true, ↓reduceIte, findInTransitE,
      callE_eval, Expr.v0, Expr.eval, Env.get, encSt_fst, ρ0]
    rw [findInTransitBody_eval _ q h (a, (i, e)) htr]
    cases h.inTransit.find? (fun r => r.ad == a && r.ct == (i, e)) with
    | none => simp [Prod.map]
    | some r =>
      dsimp only [Option.map, StateT.run_bind]
      let ρ1 : Env (recTy' :: _ :: Γ) := .cons (encRec r) ρ0
      have hrec := receiveBody_eval hliftP ρ1 maxSkip mSlot P ht specialDec ops hDec
        (.pair (.pair (.some (recMsg .v0)) (.fst .v1)) (.snd .v1)) (some r.msg) a i e (h, sl) rfl hrecv
      simp only [callC_eval, recMsg, Expr.v0, Expr.eval, Env.get, ρ1, ρ0] at hrec
      rw [hrec, bind_map_left, map_bind, map_bind]
      refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
      obtain ⟨htr_z, hch_z⟩ := multiReceiveH_trans_eq maxSkip mSlot P ops (some r.msg) a (i, e) (h, sl) z hz
      rcases z with ⟨optRes, h', sl'⟩; simp only at htr_z hch_z
      have hwin_eq : decide (r.idx < h.receiverIdx + maxSkip + 2) =
          decide (r.idx ≤ h.receiverIdx + maxSkip + 1) := by
        by_cases hw : r.idx ≤ h.receiverIdx + maxSkip + 1 <;>
          simp [hw, show r.idx < h.receiverIdx + maxSkip + 2 ↔ r.idx ≤ h.receiverIdx + maxSkip + 1 by omega]
      cases optRes with
      | none =>
        simp [recIdx, Expr.v1, Expr.v2, Expr.eval, Env.get, encSt, encHS, encKc, encRec,
          HState.isCompromised, isCompAt, hwin_eq, rrDecM, Prod.map]
        rfl
      | some im =>
        rcases im with ⟨i', m'⟩
        have hch0 : h.challengesInTransit.take q = h.challengesInTransit := List.take_of_length_le hch
        have hch_eq : (h.challengesInTransit.any fun x => decide (x = r.idx)) =
            h.challengesInTransit.contains r.idx := by
          induction h.challengesInTransit with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.any_cons, List.contains_cons, beq_eq_decide, ih]
            by_cases hx : x = r.idx <;> simp [hx, Ne.symm]
        have hne_i : (!decide (i' = r.idx)) = (i' != r.idx) := by rw [bne, beq_eq_decide]
        have hrm := removeFromTransitBody_eval (O := HO)
          (.cons (t := .prod .nat (bt .msg)) (i', m')
            (.cons (t := .prod (.opt (.prod .nat (bt .msg))) stTy') (some (i', m'), encSt (h', sl')) ρ1)) q
          { h' with receiverIdx := max h'.receiverIdx i',
                    win := h'.win || (!h.isCompromised r.idx && decide (r.idx ≤ h.receiverIdx + maxSkip + 1)) &&
                      (i' != r.idx || m' != r.msg) } r.idx (by simpa [htr_z] using htr) (by simpa [hch_z] using hch)
        simp only [Expr.eval, removeFromTransitE, callE_eval, isCompromisedE_eval, challsContainsBody,
          eqME, Ops.sum, otccaOps, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
          hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, recIdx, recMsg,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, encSt, encHS, encKc, encRec,
          HState.isCompromised, isCompAt, hwin_eq, hne_i, hch0, hch_eq, bne, Prod.map, id_eq,
          map_pure, cond_true_left, ite_lt_succ_max, ρ1, ρ0] at hrm ⊢
        congr 1; exact Prod.ext rfl (Prod.ext hrm rfl)

include hliftP in
theorem injectBody_eval (maxSkip q mSlot : ℕ) (P : Params) (ht : P.t = some 0)
    (specialDec : Option (∀ {Δ}, DecFn HI Δ)) (ops : SpecOps)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (a : AD) (i : ℕ) (e : C) (s : St)
    (hrecv : s.1.receiverIdx ≤ s.1.keys.length) (htr : s.1.inTransit.length ≤ q)
    (hch : s.1.challengesInTransit.length ≤ q) :
    Prod.map (Option.map rrDecM) id <$>
      (injectBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.j mSlot P.la specialDec).eval
        (.cons ((a, (i, e)), encSt s) ρ) =
      Prod.map id encSt <$>
        (multiInjectH ae G maxSkip P mSlot (DG G) ops (a, (i, e))).run s := by
  rcases s with ⟨h, sl⟩; simp only at hrecv htr hch
  let ρ0 : Env (.prod (.prod (bt .ad) (.prod .nat (bt .ct))) stTy' :: Γ) :=
    .cons ((a, (i, e)), encSt (h, sl)) ρ
  change Prod.map (Option.map rrDecM) id <$>
    (injectBody (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.j mSlot P.la specialDec).eval ρ0 = _
  dsimp only [injectBody, multiInjectH, Comp.eval]
  have hcond : (orE (hsEnded (.fst (.snd (Expr.v0 (O := HO)))))
      (anyInTransitE ae G kPRG kAEAD q (.fst (.snd .v0)) (.fst .v0))).eval ρ0 =
      (h.ended || h.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) := by
    simp only [anyInTransitE, callE_eval, Expr.v0, Expr.eval, Env.get, encSt_fst, ρ0]
    rw [anyInTransitBody_eval _ q h (a, (i, e)) htr]; exact cond_true_left h.ended _
  rw [hcond]; simp_st
  by_cases hbad : (h.ended || h.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = true
  · simp [hbad, Expr.v0, Expr.eval, Env.get, Prod.map, ρ0]
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    have hrec := receiveBody_eval hliftP ρ0 maxSkip mSlot P ht specialDec ops hDec
      (.pair (.pair .none (.fst .v0)) (.snd .v0)) none a i e (h, sl) rfl hrecv
    rw [callC_eval] at hrec; rw [hrec, bind_map_left, map_bind, map_bind]
    refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
    obtain ⟨htr_z, hch_z⟩ := multiReceiveH_trans_eq maxSkip mSlot P ops none a (i, e) (h, sl) z hz
    rcases z with ⟨optRes, h', sl'⟩; simp only at htr_z hch_z
    cases optRes with
    | none => simp [Expr.v0, Expr.eval, Env.get, rrDecM, Prod.map]
    | some im =>
      rcases im with ⟨i', m'⟩
      have hrm := removeFromTransitBody_eval (O := HO)
        (.cons (t := .prod .nat (bt .msg)) (i', m')
          (.cons (t := .prod (.opt (.prod .nat (bt .msg))) stTy') (some (i', m'), encSt (h', sl')) ρ0)) q
        { h' with receiverIdx := max h'.receiverIdx i',
                  win := h'.win || !h.isCompromised i',
                  lf := h'.lf || (!h.isCompromised i' && decide (h.lastSentIdx < i')),
                  ended := h'.ended || (P.la && (!h.isCompromised i' && decide (h.lastSentIdx < i'))) }
        i' (by simpa [htr_z] using htr) (by simpa [hch_z] using hch)
      simp only [Expr.eval, removeFromTransitE, callE_eval, isCompromisedE_eval, mkHS, hsB,
        hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys,
        hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, Expr.v2, Env.get, encSt, encHS, encKc,
        HState.isCompromised, isCompAt, Prod.map, id_eq, map_pure, cond_true_left,
        ite_lt_succ_max, ρ0] at hrm ⊢
      congr 1; exact Prod.ext rfl (Prod.ext hrm rfl)

end PubHandlers

end Subroutines

/-! ## Two-stage simulation -/

private theorem bind_map_fst {ι : Type} {T : OracleSpec ι} {α β γ δ : Type}
    (oa : OracleComp T (α × β)) (g : α → γ) (f : γ → β → OracleComp T δ) :
    (oa >>= fun x => f (g x.1) x.2) = ((Prod.map g id <$> oa) >>= fun y => f y.1 y.2) := by
  rw [bind_map_left]; rfl

section TwoStagePub

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  {ι : Type} {T : OracleSpec.{0, 0} ι} [MonadLiftT ProbComp (OracleComp T)]

local notation "HS" => fsSig CK MK AD Unit M C
local notation "St" => HSt CK MK AD M C
local notation "SpecOps" => Option (SpecialOps AD M C (OracleComp T))

omit [SampleableType MK] [SampleableType CK] [MonadLiftT ProbComp (OracleComp T)] in
theorem hybFinishC_eval {I : Iface HS T} (la b' : Bool) (y : Unit) (s : St) :
    (hybFinishC (I := I) ae G kPRG kAEAD la).eval
      (.cons (encSt s) (.cons b' (.cons y .nil))) = pure (hOut la (b', s)) := by
  rcases s with ⟨h, sl⟩
  simp only [hybFinishC, hOut, Comp.eval, hsB, hsWin, hsLf, orE, beqBoolE,
    Expr.v0, Expr.v1, Expr.eval, Env.get, encSt, encHS]
  cases la <;> cases h.b <;> cases b' <;> cases h.win <;> cases h.lf <;> rfl

theorem multiImplWith_inl_run (maxSkip mSlot : ℕ) (P : Params)
    (ideal : ℕ × AD → ProbComp C) (ops : SpecOps) (u : ℕ) (s : St) :
    ((multiImplWith (m := OracleComp T) ideal ae G maxSkip P mSlot (DG G) ops) (Sum.inl u)).run s =
      (·, s) <$> (liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1))) :
        OracleComp T (Fin (u + 1))) := by
  simp [multiImplWith, QueryImpl.add_apply_inl, StateT.run_monadLift]

end TwoStagePub

section TwoStageSim

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  {ae : AEADScheme MK (ℕ × AD) M C} {G : ℕ → PRGScheme CK (CK × MK)} {kPRG kAEAD : ℕ}
  {ι : Type} {T : OracleSpec.{0, 0} ι} [MonadLiftT ProbComp (OracleComp T)]
  {I₀ : Iface (fsSig CK MK AD Unit M C) T}
  (hliftP : ∀ {α : Type} (p : ProbComp α), I₀.liftP p = (liftM p : OracleComp T α))

local notation "HS" => fsSig CK MK AD Unit M C
local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "HI" => I₀.withSamp (HSamp CK MK AD M C)
local notation "St" => HSt CK MK AD M C
local notation "SpecOps" => Option (SpecialOps AD M C (OracleComp T))
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "RSpec" => spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "RCodec" =>
  ratchetCodec (CK := CK) (MK := MK) (AD := AD) (Pub := Unit) (M := M) (C := C)
local notation "nAdTy" => Ty.prod Ty.nat (bt FSort.ad)
local notation "IdealFn" I:arg Δ:arg => Expr HO Δ nAdTy → Comp HO I Δ (bt FSort.ct)
local notation "EncFn" I:arg Δ:arg => Expr HO Δ (Ty.prod nAdTy (bt FSort.msg)) → Comp HO I Δ (bt FSort.ct)
local notation "DecFn" I:arg Δ:arg =>
  Expr HO Δ (Ty.prod nAdTy (bt FSort.ct)) → Comp HO I Δ (Ty.opt (bt FSort.msg))
local notation "MIW" ideal:arg maxSkip:arg P:arg mSlot:arg ops:arg =>
  multiImplWith (m := OracleComp T) ideal ae G maxSkip P mSlot (DG G) ops

private theorem multiImplWith_ended (maxSkip mSlot : ℕ) (P : Params)
    (ideal : ℕ × AD → ProbComp C) (ops : SpecOps) (t : (RSpec).Domain) (s : St)
    (hend : s.1.ended = true) :
    ((MIW ideal maxSkip P mSlot ops) (Sum.inr t)).run s =
      pure ((RCodec).rdec t (Sum.inl none), s) := by
  rcases s with ⟨h, sl⟩; have hend' : h.ended = true := hend
  rcases t with (((((⟨a, msg⟩ | ⟨a, m₀, m₁⟩) | ⟨⟩) | ⟨⟩) | ⟨a, i, e⟩) | ⟨a, i, e⟩)
  · change (multiTransmitHWith ideal ae G P mSlot (DG G) ops (a, msg)).run (h, sl) = pure (none, h, sl)
    simp [multiTransmitHWith, getH, onH, hend']
  · change (multiChallengeHWith ideal ae G P mSlot (DG G) ops (a, m₀, m₁)).run (h, sl) = pure (none, h, sl)
    simp [multiChallengeHWith, getH, onH, hend']
  · change (corruptSenderH G P ()).run (h, sl) = pure (none, h, sl)
    simp [corruptSenderH, getH, onH, hend']
  · change (corruptReceiverH G P ()).run (h, sl) = pure (none, h, sl)
    simp [corruptReceiverH, getH, onH, hend']
  · change (multiDeliverH ae G maxSkip P mSlot (DG G) ops (a, i, e)).run (h, sl) = pure (none, h, sl)
    simp [multiDeliverH, getH, onH, hend']
  · change (multiInjectH ae G maxSkip P mSlot (DG G) ops (a, i, e)).run (h, sl) = pure (none, h, sl)
    simp [multiInjectH, getH, onH, hend']

include hliftP in
private theorem runFuel_handlePost_eq_simulateQ (maxSkip mSlot : ℕ) (P : Params)
    (ideal : ℕ × AD → ProbComp C) (ops : SpecOps) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + RSpec) α) :
    ∀ {m fuel₂ : ℕ} {s : St},
      oa.IsQueryBoundP (fun x => x.isRight = true) m → m ≤ fuel₂ → s.1.ended = true →
      runFuel (C := ratchetCodec) (hybHandlePostC (I := HI) ae G kPRG kAEAD) dflt oa fuel₂ (encSt s) =
      Prod.map id encSt <$> (simulateQ (MIW ideal maxSkip P mSlot ops) oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _; simp [runFuel, Prod.map]
  | query_bind t mx ih =>
    intro m fuel₂ s hb hm hend
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases t with u | t
    · have hfwd : (HI).fwdU u =
          (liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1))) : OracleComp T (Fin (u + 1))) := by
        simpa [Iface.withSamp, Iface.liftP, simulateQ_query] using hliftP (query (spec := unifSpec) u)
      simp only [runFuel, construct_query_bind, hfwd, simulateQ_query_bind,
        OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, map_bind]
      change _ = (((MIW ideal maxSkip P mSlot ops) (Sum.inl u)).run s >>= _)
      rw [multiImplWith_inl_run ae G maxSkip mSlot P ideal ops u s, bind_map_left]
      exact bind_congr fun v => ih v (by simpa using hb.2 v) hm hend
    · have hm_pos : 0 < m := hb.1.resolve_left (by simp)
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [runFuel, construct_query_bind, hybHandlePostC, Comp.eval, Expr.v0, Expr.eval,
          simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, map_bind]
        change _ = (((MIW ideal maxSkip P mSlot ops) (Sum.inr t)).run s >>= _)
        rw [multiImplWith_ended maxSkip mSlot P ideal ops t s hend, pure_bind]
        exact ih _ (by simpa using hb.2 _) (by omega) hend

include hliftP in
private theorem run1_eval2_gen {rIn : Ty HS} (initC : Comp HO HI [rIn] (.prod .unit stTy'))
    (maxSkip q mSlot fuel₂ : ℕ) (P : Params) (ht : P.t = some 0)
    (ideal : ℕ × AD → ProbComp C) (sampleIdeal : ∀ {Δ}, IdealFn HI Δ)
    (hIdeal : SampleIdealRel ae G kPRG kAEAD sampleIdeal ideal)
    (specialEnc : Option (∀ {Δ}, EncFn HI Δ)) (specialDec : Option (∀ {Δ}, DecFn HI Δ))
    (ops : SpecOps) (hEnc : SpecialEncRel ae G kPRG kAEAD specialEnc ops)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (finC : Comp HO HI [stTy', .bool, .unit] .bool) (finFn : Bool × St → Bool)
    (hFin : ∀ b' s, finC.eval (.cons (encSt s) (.cons b' (.cons () .nil))) = pure (finFn (b', s)))
    (oa : OracleComp (unifSpec + RSpec) Bool) :
    let R : TwoStageCostedReduction HO HI RSpec ratchetCodec rIn .unit .bool .unit .unit .bool :=
      { σ := stTy', π := .unit, init := initC
        handlePre := hybHandlePreC ae G kPRG kAEAD maxSkip q P.j mSlot P.la
          sampleIdeal specialEnc specialDec
        chDone := hybChDoneC ae G kPRG kAEAD
        resume := hybResumeC ae G kPRG kAEAD maxSkip q P.la
        handlePost := hybHandlePostC ae G kPRG kAEAD
        finish := finC }
    ∀ {m n fuel₁ : ℕ} {s : St},
      oa.IsQueryBoundP (fun x => x.isRight = true) m → HInv maxSkip n s.1 →
      n + m ≤ q → m ≤ fuel₁ → m ≤ fuel₂ + 1 →
      (do let mid ← R.run1 false oa fuel₁ (encSt s); R.eval2 mid () fuel₂ false) =
      (do let z ← (simulateQ (MIW ideal maxSkip P mSlot ops) oa).run s; pure (finFn z)) := by
  intro R
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro _ _ _ s _ _ _ _ _
    simp only [TwoStageCostedReduction.run1, construct_pure, pure_bind,
      TwoStageCostedReduction.eval2, simulateQ_pure, StateT.run_pure]
    exact hFin b' s
  | query_bind t mx ih =>
    intro m n fuel₁ s hb hI hq hm1 hm2
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases t with u | t
    · have hfwd : (HI).fwdU u =
          (liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1))) : OracleComp T (Fin (u + 1))) := by
        simpa [Iface.withSamp, Iface.liftP, simulateQ_query] using hliftP (query (spec := unifSpec) u)
      simp only [TwoStageCostedReduction.run1, construct_query_bind, R, hfwd, bind_assoc,
        simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
      change _ = (((MIW ideal maxSkip P mSlot ops) (Sum.inl u)).run s >>= _)
      rw [multiImplWith_inl_run ae G maxSkip mSlot P ideal ops u s, bind_map_left]
      exact bind_congr fun v => ih v (by simpa using hb.2 v) hI hq hm1 hm2
    · have hm_pos : 0 < m := hb.1.resolve_left (by simp)
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        have hIq : HInv maxSkip q s.1 := hI.mono (by omega)
        have hpres := multiImplWith_inv ideal ae G P mSlot (DG G) ops (Sum.inr t) s hI
        simp only [Sum.isRight, ↓reduceIte] at hpres
        simp only [TwoStageCostedReduction.run1, construct_query_bind, bind_assoc,
          simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
        rw [show R.handlePre.eval (.cons (encSt s) (.cons (ratchetCodec.qenc t) .nil)) =
          (hybHandlePreC ae G kPRG kAEAD maxSkip q P.j mSlot P.la
            sampleIdeal specialEnc specialDec).eval
            (.cons (encSt s) (.cons (ratchetCodec.qenc t) .nil)) from rfl]
        have hcont : ∀ {α : Type} (c : OracleComp T (α × (stTy').denote))
            (g : α → (RSpec).Range t) (step : OracleComp T ((RSpec).Range t × St)),
            (∀ z ∈ support step, HInv maxSkip (n + 1) z.2.1) →
            Prod.map g id <$> c = Prod.map id encSt <$> step →
            (c >>= fun x => R.run1 false (mx (g x.1)) f₁ x.2 >>= fun mid => R.eval2 mid () fuel₂ false) =
            (step >>= fun z => (simulateQ (MIW ideal maxSkip P mSlot ops) (mx z.1)).run z.2 >>= fun w => pure (finFn w)) := by
          intro _ c g step hp heq
          rw [bind_map_fst c g (fun v s' => R.run1 false (mx v) f₁ s' >>= fun mid => R.eval2 mid () fuel₂ false),
            heq, bind_map_left]
          exact bind_congr_of_mem_support_rel _ _ _ fun z hz =>
            ih z.1 (by simpa using hb.2 z.1) (hp z hz) (by omega) (by omega) (by omega)
        rcases t with (((((⟨a, msg⟩ | ⟨a, m₀, m₁⟩) | ⟨⟩) | ⟨⟩) | ⟨a, i, e⟩) | ⟨a, i, e⟩)
        · simp only [hybHandlePreC, ratchetCodec, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get,
            bind_assoc, pure_bind]
          refine hcont _ id _ hpres ?_
          change _ = Prod.map id encSt <$> (multiTransmitHWith ideal ae G P mSlot (DG G) ops (a, msg)).run s
          simpa using transmitBody_eval ae G kPRG kAEAD hliftP _ maxSkip mSlot P ht ideal
            sampleIdeal hIdeal specialEnc ops hEnc a msg s hIq.keys_sent
        · simp only [hybHandlePreC, ratchetCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval,
            Env.get, bind_assoc, pure_bind]
          refine hcont _ id _ hpres ?_
          change _ = Prod.map id encSt <$> (multiChallengeHWith ideal ae G P mSlot (DG G) ops (a, m₀, m₁)).run s
          simpa using challengeBody_eval ae G kPRG kAEAD hliftP _ maxSkip mSlot P ht ideal
            sampleIdeal hIdeal specialEnc ops hEnc a m₀ m₁ s hIq.keys_sent
        · simp only [hybHandlePreC, ratchetCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v3, Expr.eval,
            Env.get, bind_assoc, pure_bind]
          exact hcont _ (Option.map rssDec) _ hpres
            (corruptSenderBody_eval ae G kPRG kAEAD hliftP _ q P s hIq.sent_le)
        · change _ = ((corruptReceiverH G P ()).run s >>= _)
          have hpre : (hybHandlePreC (I₀ := I₀) ae G kPRG kAEAD maxSkip q P.j mSlot P.la
                sampleIdeal specialEnc specialDec).eval
              (.cons (encSt s) (.cons ((RCodec).qenc (Sum.inl (Sum.inl (Sum.inr ())))) .nil)) =
              pure ((if ((s.1.ended || !s.1.challengesInTransit.isEmpty) ||
                  s.1.inTransit.any (fun r => !s.1.isCompromised r.idx)) = true then
                Sum.inl (Sum.inl none, encSt s) else Sum.inr ((), ((), encSt s))) :
                (((RCodec).R.prod R.σ).sum (Ty.unit.prod (R.π.prod R.σ))).denote) := by
            simp only [hybHandlePreC, ratchetCodec, Comp.eval, orE, hsEnded, hsChalls,
              anyUncompInTransitE, Expr.v0, Expr.v1, Expr.v4, Expr.eval, Env.get, encSt_fst]
            rw [anyUncompInTransit_eval _ q s.1 hIq.transit_len]
            by_cases hne : s.1.challengesInTransit = []
            · simp only [encHS, hne, List.length_nil, List.isEmpty_nil, cond_true_left,
                Bool.not_true, Bool.or_false, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              split_ifs <;> rfl
            · have hpos : 0 < s.1.challengesInTransit.length := List.length_pos_iff.mpr hne
              have hemp : s.1.challengesInTransit.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
              simp [encHS, hpos, hemp]
          rw [hpre, pure_bind]
          by_cases hbad : ((s.1.ended || !s.1.challengesInTransit.isEmpty) ||
              s.1.inTransit.any (fun r => !s.1.isCompromised r.idx)) = true
          · have hcr : (corruptReceiverH (m := OracleComp T) (AD := AD) (M := M) (C := C) (MK := MK)
                G P ()).run s = pure (none, s) := by
              rcases s with ⟨h, sl⟩
              have hbad' : (h.ended = true ∨ ¬h.challengesInTransit = []) ∨
                  ∃ x ∈ h.inTransit, h.isCompromised x.idx = false := by
                simpa [Bool.or_eq_true, List.isEmpty_iff] using hbad
              simp [corruptReceiverH, getH, onH, hbad']
            simp only [hbad, ↓reduceIte, pure_bind, hcr]
            exact ih none (by simpa using hb.2 none) (hI.mono (Nat.le_succ n)) (by omega) (by omega)
              (by omega)
          · have hbadF := Bool.eq_false_iff.mpr hbad
            have hres_eq : R.resume = hybResumeC ae G kPRG kAEAD maxSkip q P.la := rfl
            simp only [hbadF, Bool.false_eq_true, ↓reduceIte, pure_bind,
              TwoStageCostedReduction.eval2, hres_eq, hybResumeC]
            try rw [bind_assoc]
            let env2 : Env (S := HS) [.unit, .unit] := .cons (t := .unit) () (.cons (t := .unit) () .nil)
            let kPost := fun ans s' =>
              runFuel (C := ratchetCodec) (hybHandlePostC (I := HI) ae G kPRG kAEAD) false (mx ans) fuel₂ s' >>=
                fun bs => finC.eval (.cons bs.2 (.cons (t := .bool) bs.1 (.cons (t := .unit) () .nil)))
            refine (bind_map_fst _ ((RCodec).rdec (Sum.inl (Sum.inl (Sum.inr ())))) kPost).trans ?_
            have hres := corruptReceiverResumeBody_eval (ae := ae) (G := G) (kPRG := kPRG)
              (kAEAD := kAEAD) hliftP env2 maxSkip q P s hbadF
              hIq.sent_le hIq.recv_le hIq.skipped_sorted hIq.skipped_pos
              (fun i hi => (hIq.skipped_le i hi).trans hIq.recv_le)
            refine (congrArg (· >>= fun y => kPost y.1 y.2) hres).trans ?_
            rw [bind_map_left]; dsimp only [kPost]
            refine bind_congr_of_mem_support_rel _ _ _ fun z hz => ?_
            have hz_end := corruptReceiverH_ended_of_good P s hbadF z hz
            rcases z with ⟨ans, s'⟩; dsimp only [Prod.map, id_eq] at hz_end ⊢
            rw [runFuel_handlePost_eq_simulateQ hliftP maxSkip mSlot P ideal ops
              false (mx ans) (by simpa using hb.2 ans) (by omega) hz_end, bind_map_left]
            exact bind_congr fun ⟨b'', s''⟩ => hFin b'' s''
        · simp only [hybHandlePreC, ratchetCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v5, Expr.eval,
            Env.get, bind_assoc, pure_bind]
          exact hcont _ (Option.map rrDecM) _ hpres
            (deliverBody_eval ae G kPRG kAEAD hliftP _ maxSkip q mSlot P ht specialDec ops hDec
              a i e s hIq.keys_recv hIq.transit_len hIq.chal_len)
        · simp only [hybHandlePreC, ratchetCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v5, Expr.eval,
            Env.get, bind_assoc, pure_bind]
          exact hcont _ (Option.map rrDecM) _ hpres
            (injectBody_eval ae G kPRG kAEAD hliftP _ maxSkip q mSlot P ht specialDec ops hDec
              a i e s hIq.keys_recv hIq.transit_len hIq.chal_len)

end TwoStageSim

/-! ## Top-level evaluation agreement -/

section TopLevel

theorem bind_congr' {m : Type → Type} [Bind m] {α β : Type} (x : m α) {f g : α → m β}
    (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := congrArg (x >>= ·) (funext h)

theorem multiImplWith_zero_none {CK MK AD M C : Type} {m : Type → Type} [Monad m]
    [MonadLiftT ProbComp m] [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (P : Params)
    (D : ℕ → ProbComp (CK × MK)) (ht : P.t = some 0) :
    multiImplWith ideal ae G maxSkip P 0 D (none : Option (SpecialOps AD M C m)) =
      implWith ideal ae G maxSkip P D none := by
  have hdec : multiDecIdx ae (P.t.getD 0) 0 (none : Option (SpecialOps AD M C m)) =
      decIdx (CK := CK) ae P none := by
    funext _ _ _ _; apply StateT.ext; intro ⟨_, _⟩
    simp [multiDecIdx, decIdx, multiKind, kind, getH, onH, ht]; rfl
  have henc : multiEncIdxWith ideal ae (P.t.getD 0) 0 (none : Option (SpecialOps AD M C m)) =
      encIdxWith (CK := CK) ideal ae P none := by
    funext _ _ _; apply StateT.ext; intro ⟨_, _⟩
    simp [multiEncIdxWith, encIdxWith, multiKind, kind, getH, onH, ht]
  have hrecv : multiReceiveH ae G maxSkip P 0 D (none : Option (SpecialOps AD M C m)) =
      receiveH ae G maxSkip P D none := by
    funext _ _ ⟨_, _⟩; unfold multiReceiveH receiveH; rw [hdec]
    refine bind_congr' _ fun _ => ?_
    split
    · exact bind_congr' _ fun r => by cases r <;> rfl
    · split
      · rfl
      · split
        · rfl
        · exact bind_congr' _ fun _ => bind_congr' _ fun r => by cases r <;> rfl
  unfold multiImplWith implWith multiOraclesWith oraclesWith
  have htr : multiTransmitHWith ideal ae G P 0 D (none : Option (SpecialOps AD M C m)) =
      transmitHWith ideal ae G P D none := by
    funext _; unfold multiTransmitHWith transmitHWith; rw [henc]
  have hch : multiChallengeHWith ideal ae G P 0 D (none : Option (SpecialOps AD M C m)) =
      challengeHWith ideal ae G P D none := by
    funext _; unfold multiChallengeHWith challengeHWith; rw [henc]
  have hdl : multiDeliverH ae G maxSkip P 0 D (none : Option (SpecialOps AD M C m)) =
      deliverH ae G maxSkip P D none := by
    funext q; unfold multiDeliverH deliverH; rw [hrecv]
    refine bind_congr' _ fun st => ?_
    split
    · rfl
    · cases st.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
      | none => rfl
      | some _ => exact bind_congr' _ fun res => by cases res <;> rfl
  have hij : multiInjectH ae G maxSkip P 0 D (none : Option (SpecialOps AD M C m)) =
      injectH ae G maxSkip P D none := by
    funext _; unfold multiInjectH injectH; rw [hrecv]
    refine bind_congr' _ fun _ => ?_
    split
    · rfl
    · exact bind_congr' _ fun res => by cases res <;> rfl
  rw [htr, hch, hdl, hij]

theorem prgIface_liftP {S : Sig} {α : Type} (p : ProbComp α) :
    (prgIface S).liftP p = (liftM p : ProbComp α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih => simp only [Iface.liftP, simulateQ_query_bind, prgIface] at ih ⊢; exact bind_congr ih

theorem otccaIface_liftP {S : Sig} (adT msgT ctT : Ty S)
    (ideal : adT.denote → ProbComp ctT.denote) (kIdeal : ℕ) {α : Type} (p : ProbComp α) :
    (otccaIface adT msgT ctT ideal kIdeal).liftP p =
      (liftM p : OracleComp (unifSpec + AEADScheme.otccaSpec adT.denote msgT.denote ctT.denote) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih =>
    simp only [Iface.liftP, simulateQ_query_bind, otccaIface, monadLift_bind] at ih ⊢
    exact bind_congr ih

private theorem eval1_bind_eval2_ret_unit
    {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn .unit aOut .unit .unit out) (hch : R.chDone = .ret .unit)
    (A : Unit → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (fuel₁ fuel₂ : ℕ) (dflt : aOut.denote) :
    (do let (_, m) ← R.eval1 A x fuel₁ dflt; R.eval2 m () fuel₂ dflt) =
    (do let (a, s) ← R.init.eval (.cons x .nil); let m ← R.run1 dflt (A a) fuel₁ s; R.eval2 m () fuel₂ dflt) := by
  simp only [TwoStageCostedReduction.eval1, hch, Comp.eval, bind_assoc]
  exact bind_congr fun _ => bind_congr fun m => by cases m <;> simp

section GenericEval

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  (ideal : ℕ × AD → ProbComp C) (kIdeal : ℕ)

local notation "HS" => fsSig CK MK AD Unit M C
local notation "HO" => hybOps CK MK AD M C ae G kPRG kAEAD
local notation "PZI" => prgRedZeroIface CK MK AD M C ideal kIdeal
local notation "MRI" => multiRedIface CK MK AD M C ideal kIdeal
local notation "RSpec" => spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "OtSpec" => AEADScheme.otccaSpec (ℕ × AD) M C
local notation "stTy'" => stTy (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
local notation "St" => HSt CK MK AD M C

open CryptoVerification.LibsignalSession (evalTwoStage1)

private theorem hybRed_eval_core {ι : Type} {T : OracleSpec.{0, 0} ι}
    [MonadLiftT ProbComp (OracleComp T)] {I₀ : Iface HS T}
    (hliftP : ∀ {α : Type} (p : ProbComp α), I₀.liftP p = (liftM p : OracleComp T α))
    {rIn : Ty HS} (initC : Comp HO (I₀.withSamp (HSamp CK MK AD M C)) [rIn] (.prod .unit stTy'))
    (q maxSkip jPos mSlot : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr HO Δ (.prod .nat (bt .ad)) → Comp HO (I₀.withSamp (HSamp CK MK AD M C)) Δ (bt .ct))
    (hIdeal : SampleIdealRel ae G kPRG kAEAD sampleIdeal ideal)
    (specialEnc : Option (∀ {Δ}, Expr HO Δ (.prod (.prod .nat (bt .ad)) (bt .msg)) →
      Comp HO (I₀.withSamp (HSamp CK MK AD M C)) Δ (bt .ct)))
    (specialDec : Option (∀ {Δ}, Expr HO Δ (.prod (.prod .nat (bt .ad)) (bt .ct)) →
      Comp HO (I₀.withSamp (HSamp CK MK AD M C)) Δ (.opt (bt .msg))))
    (ops : Option (SpecialOps AD M C (OracleComp T)))
    (hEnc : SpecialEncRel ae G kPRG kAEAD specialEnc ops)
    (hDec : SpecialDecRel ae G kPRG kAEAD specialDec ops)
    (finC : Comp HO (I₀.withSamp (HSamp CK MK AD M C)) [stTy', .bool, .unit] .bool)
    (finFn : Bool × St → Bool)
    (hFin : ∀ b' s, finC.eval (.cons (encSt s) (.cons b' (.cons () .nil))) = pure (finFn (b', s)))
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q)
    (x : rIn.denote) (sl₀ : Slot CK MK)
    (hinit : initC.eval (.cons x .nil) =
      (do let b ← (liftM ($ᵗ Bool) : OracleComp T Bool); pure ((), encSt (hInit b sl₀)))) :
    let R : TwoStageCostedReduction HO (I₀.withSamp (HSamp CK MK AD M C)) RSpec ratchetCodec
        rIn .unit .bool .unit .unit .bool :=
      { σ := stTy', π := .unit, init := initC
        handlePre := hybHandlePreC ae G kPRG kAEAD maxSkip q jPos mSlot la sampleIdeal specialEnc specialDec
        chDone := hybChDoneC ae G kPRG kAEAD
        resume := hybResumeC ae G kPRG kAEAD maxSkip q la
        handlePost := hybHandlePostC ae G kPRG kAEAD
        finish := finC }
    evalTwoStage1 R q false (fun _ => A) x =
      (do let b ← (liftM ($ᵗ Bool) : OracleComp T Bool)
          let z ← (simulateQ (multiImplWith (m := OracleComp T)
            ideal ae G maxSkip (hp jPos 0 la) mSlot (DG G) ops) A).run (hInit b sl₀)
          pure (finFn z)) := by
  intro R; dsimp only [evalTwoStage1]
  rw [eval1_bind_eval2_ret_unit R rfl]
  change (do let (_, s) ← initC.eval (.cons x .nil); let m ← R.run1 false A q s; R.eval2 m () q false) = _
  rw [hinit]; simp only [bind_assoc, pure_bind]
  have hAr : A.IsQueryBoundP (fun t => t.isRight = true) q := by
    have heq : (fun t : ℕ ⊕ _ => t.isRight = true) = isGameQuery (G := RSpec) :=
      funext fun t => by cases t <;> simp [isGameQuery]
    simpa [heq] using hA
  exact bind_congr fun b =>
    run1_eval2_gen hliftP initC maxSkip q mSlot q (hp jPos 0 la) rfl ideal sampleIdeal hIdeal
      specialEnc specialDec ops hEnc hDec finC finFn hFin A
      (m := q) (n := 0) (fuel₁ := q) (s := hInit b sl₀) hAr (HInv.init b)
      (by omega) (by omega) (by omega)

/-- Generic evaluation soundness for `prgRedZeroProg` / `prgRedAuthProg`. -/
theorem prgRed_eval_gen (q maxSkip j : ℕ)
    (finC : Comp HO PZI [stTy', .bool, .unit] .bool) (finFn : Bool × St → Bool)
    (hFin : ∀ b' s, finC.eval (.cons (encSt s) (.cons b' (.cons () .nil))) = pure (finFn (b', s)))
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) (mt : CK × MK) :
    evalTwoStage1 { prgRedZeroProg ae G kPRG kAEAD ideal kIdeal q maxSkip j with finish := finC }
        q false (fun _ => A) mt =
      (do let b ← ($ᵗ Bool : ProbComp Bool)
          let z ← (simulateQ (implWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j))
            (DG G) none) A).run (hInit b (.mat (j / 2) mt))
          pure (finFn z)) := by
  rw [← multiImplWith_zero_none ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G) rfl]
  exact hybRed_eval_core ae G kPRG kAEAD ideal
    (I₀ := Iface.withSamp (prgIface HS)
      (idealSamplers (S := HS) (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.ct) ideal kIdeal))
    (fun p => by rw [liftP_withSamp, prgIface_liftP])
    (prgRedZeroProg ae G kPRG kAEAD ideal kIdeal q maxSkip j).init
    q maxSkip (j / 2) 0 (isLookaheadHop j)
    (fun {Δ} ia => Comp.sample (O := HO) (I := PZI) (Sum.inl (Sum.inr ())) ia)
    (fun {Δ} ρ' ia => by
      dsimp only [Comp.eval, Iface.withSamp, Samplers.sum, idealSamplers, Sum.elim]
      exact prgIface_liftP (S := HS) (ideal (ia.eval ρ')))
    none none none trivial trivial finC finFn hFin A hA mt (.mat (j / 2) mt) (by
      simp only [prgRedZeroProg, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get,
        liftP_withSamp, prgIface_liftP]
      dsimp only [Iface.withSamp, Samplers.sum, unifSamplers, Sum.elim]
      exact bind_congr fun b => by
        have hsk : (fun _ : ℕ => false) = encSkipped [] := funext fun _ => rfl
        simp [Env.get, encSt, encSlot, encHS, encKc, hInit, hsk])

/-- Generic evaluation soundness for `multiRedProg` / `multiRedAuthProg`. -/
theorem multiRed_eval_gen (q maxSkip N : ℕ) (la : Bool)
    (finC : Comp HO MRI [stTy', .bool, .unit] .bool) (finFn : Bool × St → Bool)
    (hFin : ∀ b' s, finC.eval (.cons (encSt s) (.cons b' (.cons () .nil))) = pure (finFn (b', s)))
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) :
    evalTwoStage1 { multiRedProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la with finish := finC }
        q false (fun _ => A) () =
      (do let b ← (liftM ($ᵗ Bool) : OracleComp (unifSpec + OtSpec) Bool)
          let z ← (simulateQ (multiImplWith (m := OracleComp (unifSpec + OtSpec))
            ideal ae G maxSkip (hp N 0 la) N (DG G) (some (otOpsWith ideal))) A).run (hInit b .unknown)
          pure (finFn z)) :=
  hybRed_eval_core ae G kPRG kAEAD ideal
    (I₀ := otccaIface (S := HS) (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.msg) (bt FSort.ct) ideal kIdeal)
    (fun p => otccaIface_liftP _ _ _ ideal kIdeal p)
    (multiRedProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la).init
    q maxSkip N N la
    (fun {Δ} ia => Comp.sample (O := HO) (I := MRI) (Sum.inl ()) ia)
    (fun {Δ} ρ' ia => by
      dsimp only [Comp.eval, Iface.withSamp, Samplers.sum, idealSamplers, Sum.elim]
      exact otccaIface_liftP (S := HS) (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.msg) (bt FSort.ct)
        ideal kIdeal (ideal (ia.eval ρ')))
    (some (otSpecialEncC ae G kPRG kAEAD ideal kIdeal))
    (some (otSpecialDecC ae G kPRG kAEAD ideal kIdeal))
    (some (otOpsWith ideal))
    (fun {Δ} ρ' iam => by
      dsimp only [otSpecialEncC, otOpsWith, callC, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get]
      change ((id <$> (query (spec := unifSpec + OtSpec) (Sum.inr (Sum.inl (iam.eval ρ'))) :
        OracleComp (unifSpec + OtSpec) (Option C))) >>= _) = _
      rw [id_map]
      exact bind_congr fun r => by cases r with | none => exact otccaIface_liftP _ _ _ ideal kIdeal _ | some _ => rfl)
    (fun {Δ} ρ' iae => id_map _) finC finFn hFin A hA () .unknown (by
      simp only [multiRedProg, Comp.eval, Expr.v0, Expr.eval, liftP_withSamp]
      dsimp only [Iface.withSamp, Samplers.sum, unifSamplers, Sum.elim]
      rw [otccaIface_liftP]
      exact bind_congr fun b => by
        have hsk : (fun _ : ℕ => false) = encSkipped [] := funext fun _ => rfl
        simp [Env.get, encSt, encSlot, encHS, encKc, hInit, hsk])

end GenericEval

end TopLevel

end Soundness

end CryptoGames.FSAEAD.Thm5.Costed
