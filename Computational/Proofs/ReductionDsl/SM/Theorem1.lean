/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.BlankedPrivRed -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.GameCosted -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.Notation

/-!
# Costed Theorem 1 SM Reductions

Defines `challSimProg` and `privRedBProg` as `ReductionDsl.CostedReduction` programs for the
ACD19 Theorem 1 SM simulators (`Thm1.challSim` and `ThmB.privRedB`), with evaluation agreement,
1:1 target-query bounds, and cost bounds.
-/

public section

namespace CryptoGames.SM

open ReductionDsl OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation

local macro_rules
  | `(rdsl_pat| .transmit $p:term)  => `(rdsl_pat| .inl (.inl (.inl (.inl $p))))
  | `(rdsl_pat| .challenge $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .deliver $p:term)   => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .inject $p:term)    => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .corrupt $p:term)   => `(rdsl_pat| .inr $p)

/-! ## `Mirror` state representation and bookkeeping -/

section MirrorBookkeeping

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}

local notation "S" => smSig Key St St₂ Msg Coins RCoins C
local notation "OO" => smOps init send receive eqMsg eqCt blank injOK stOK φ

/-- `Thm1.Mirror Msg C` (`GameState Unit Msg C`) as a `ReductionDsl` type in `smSig`:
identical to `gsTy` with `.unit` in place of `.base .st` for the two party-state slots. -/
@[expose, reducible] def mirrorTy : Ty S :=
  .prod (.prod .unit .unit) (.prod .bool (.prod .bool (.prod (.prod .nat .nat)
    (.prod (.prod .nat .nat) (.prod (.opt .nat) (.prod (.list recTy)
      (.prod (.list posTy) (.prod (.list posTy)
        (.prod (.prod (.tbl .nat) (.tbl .nat))
          (.prod (.list .nat) (.list (.prod .bool .nat))))))))))))

abbrev mirrorEnc (s : Thm1.Mirror Msg C) :
    (@mirrorTy Key St St₂ Msg Coins RCoins C).denote :=
  gsEnc (Key := Key) (St := Unit) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) s

abbrev mirrorDec (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) :
    Thm1.Mirror Msg C :=
  gsDec (Key := Key) (St := Unit) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) v

@[simp] theorem mirrorDec_mirrorEnc (s : Thm1.Mirror Msg C) :
    mirrorDec (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)
      (mirrorEnc s) = s :=
  gsDec_gsEnc (Key := Key) (St := Unit) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) s

@[simp] theorem mirrorEnc_mirrorDec
    (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) :
    mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)
      (mirrorDec v) = v :=
  gsEnc_gsDec (Key := Key) (St := Unit) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) v

section OpsFree
variable {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)}
  {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
local notation "Ex" => Expr O' Γ
local notation "Mir" => Thm1.Mirror Msg C

@[expose] def mSt (s : Ex mirrorTy) : Ex (.prod .unit .unit) := .fst s
@[expose] def mB (s : Ex mirrorTy) : Ex .bool := .fst (.snd s)
@[expose] def mWin (s : Ex mirrorTy) : Ex .bool := .fst (.snd (.snd s))
@[expose] def mEpoch (s : Ex mirrorTy) : Ex (.prod .nat .nat) := .fst (.snd (.snd (.snd s)))
@[expose] def mIdx (s : Ex mirrorTy) : Ex (.prod .nat .nat) := .fst (.snd (.snd (.snd (.snd s))))
@[expose] def mTL (s : Ex mirrorTy) : Ex (.opt .nat) := .fst (.snd (.snd (.snd (.snd (.snd s)))))
@[expose] def mTrans (s : Ex mirrorTy) : Ex (.list recTy) := .fst (.snd (.snd (.snd (.snd (.snd (.snd s))))))
@[expose] def mChall (s : Ex mirrorTy) : Ex (.list posTy) := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))
@[expose] def mComp (s : Ex mirrorTy) : Ex (.list posTy) := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))
@[expose] def mMaxAcc (s : Ex mirrorTy) : Ex (.prod (.tbl .nat) (.tbl .nat)) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))
@[expose] def mLeaks (s : Ex mirrorTy) : Ex (.list .nat) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))
@[expose] def mCorrs (s : Ex mirrorTy) : Ex (.list (.prod .bool .nat)) :=
  .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))

@[expose] def mMk (st : Ex (.prod .unit .unit)) (b win : Ex .bool) (epoch idx : Ex (.prod .nat .nat))
    (tL : Ex (.opt .nat)) (trans : Ex (.list recTy)) (chall comp : Ex (.list posTy))
    (maxAcc : Ex (.prod (.tbl .nat) (.tbl .nat))) (leaks : Ex (.list .nat))
    (corrs : Ex (.list (.prod .bool .nat))) : Ex mirrorTy :=
  .pair st (.pair b (.pair win (.pair epoch (.pair idx (.pair tL
    (.pair trans (.pair chall (.pair comp (.pair maxAcc (.pair leaks corrs))))))))))

@[expose] def mSafeChE (Δ : ℕ) (s : Ex mirrorTy) (p : Ex .bool) : Ex .bool :=
  .letE (.pair s p) (healedByE (mTL (.fst .v0)) Δ (pGet (mEpoch (.fst .v0)) (.snd .v0)))

@[expose] def mLeakE (s : Ex mirrorTy) (l : Ex .nat) : Ex mirrorTy :=
  .letE (.pair s l)
    (let s0 : Expr O' _ mirrorTy := .fst .v0
     let m : Expr O' _ .nat := maxOptE (mTL s0) (.snd .v0)
     mMk (mSt s0) (mB s0) (mWin s0) (mEpoch s0) (mIdx s0) (.some m)
       (mTrans s0) (mChall s0) (mComp s0) (mMaxAcc s0) (.cons m (mLeaks s0)) (mCorrs s0))

@[expose] def mEpMgmtE (Δ qep : ℕ) (s : Ex mirrorTy) (p bad : Ex .bool) : Ex (.opt mirrorTy) :=
  .letE (.pair s (.pair p bad))
    (let s0 : Expr O' _ mirrorTy := .fst .v0
     let p0 : Expr O' _ .bool := .fst (.snd .v0)
     let bad0 : Expr O' _ .bool := .snd (.snd .v0)
     let epP : Expr O' _ .nat := pGet (mEpoch s0) p0
     let epNext : Expr O' _ .nat := .add epP (.nat 1)
     .ite (sendsInE p0 epNext)
       (.ite (.lt (.nat qep) epNext) .none
         (.letE (.ite (.and bad0 (.not (mSafeChE Δ s0 p0))) (mLeakE s0 epNext) s0)
           (let s1 : Expr O' _ mirrorTy := .v0
            let p1 : Expr O' _ .bool := .fst (.snd .v1)
            let ep1 : Expr O' _ .nat := .add (pGet (mEpoch s1) p1) (.nat 1)
            .some (mMk (mSt s1) (mB s1) (mWin s1) (pSet (mEpoch s1) p1 ep1)
              (pSet (mIdx s1) p1 (.nat 0)) (mTL s1) (mTrans s1) (mChall s1)
              (mComp s1) (mMaxAcc s1) (mLeaks s1) (mCorrs s1)))))
       (.ite (.lt (.nat qep) epP) .none (.some s0)))

@[expose] def mRecordE (Δ : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (r : Ex recTy)
    (isChall : Ex .bool) : Ex mirrorTy :=
  .letE (.pair s (.pair p (.pair r isChall)))
    (let s0 : Expr O' _ mirrorTy := .fst .v0
     let p0 : Expr O' _ .bool := .fst (.snd .v0)
     let r0 : Expr O' _ recTy := .fst (.snd (.snd .v0))
     let ch0 : Expr O' _ .bool := .snd (.snd (.snd .v0))
     let pos : Expr O' _ posTy := recPos r0
     mMk (pSet (mSt s0) p0 .unit) (mB s0) (mWin s0) (mEpoch s0)
       (pSet (mIdx s0) p0 (posIdx pos)) (mTL s0) (.cons r0 (mTrans s0))
       (.ite ch0 (.cons pos (mChall s0)) (mChall s0))
       (.ite (mSafeChE Δ s0 p0) (mComp s0) (.cons pos (mComp s0)))
       (mMaxAcc s0) (mLeaks s0) (mCorrs s0))

@[expose] def mDeleteE (K : ℕ) (s : Ex mirrorTy) (pos : Ex posTy) : Ex mirrorTy :=
  .letE (.pair s pos)
    (let s0 : Expr O' _ mirrorTy := .fst .v0
     let trans' : Expr O' _ (.list recTy) :=
       .foldrB K (mTrans s0) .nil
         (.ite (.not (posEq (recPos .v0) (.snd .v2))) (.cons .v0 .v1) .v1)
     let chall' : Expr O' _ (.list posTy) :=
       .foldrB K (mChall s0) .nil (.ite (.not (posEq .v0 (.snd .v2))) (.cons .v0 .v1) .v1)
     let comp' : Expr O' _ (.list posTy) :=
       .foldrB K (mComp s0) .nil (.ite (.not (posEq .v0 (.snd .v2))) (.cons .v0 .v1) .v1)
     mMk (mSt s0) (mB s0) (mWin s0) (mEpoch s0) (mIdx s0) (mTL s0)
       trans' chall' comp' (mMaxAcc s0) (mLeaks s0) (mCorrs s0))

@[expose] def mAcceptE (K : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (pos : Ex posTy) : Ex mirrorTy :=
  .letE (.pair (mDeleteE K s pos) (.pair p pos))
    (let s1 : Expr O' _ mirrorTy := .fst .v0
     let p0 : Expr O' _ .bool := .fst (.snd .v0)
     let pos0 : Expr O' _ posTy := .snd (.snd .v0)
     let pEpoch : Expr O' _ .nat := posEpoch pos0
     let pIdx : Expr O' _ .nat := posIdx pos0
     mMk (pSet (mSt s1) p0 .unit) (mB s1) (mWin s1)
       (pSet (mEpoch s1) p0 (maxN (pGet (mEpoch s1) p0) pEpoch))
       (mIdx s1) (mTL s1) (mTrans s1) (mChall s1) (mComp s1)
       (maxAccSet (mMaxAcc s1) p0 pEpoch (maxN (maxAccGet (mMaxAcc s1) p0 pEpoch) pIdx))
       (mLeaks s1) (mCorrs s1))

@[expose] def mChallContainsE (K : ℕ) (s : Ex mirrorTy) (pos : Ex posTy) : Ex .bool :=
  .letE (.pair s pos) (.anyB K (mChall (.fst .v0)) (posEq .v0 (.snd .v1)))

@[expose] def mAfterCorrE (K : ℕ) (s : Ex mirrorTy) (p : Ex .bool) : Ex mirrorTy :=
  .letE (.pair s p)
    (let s0 : Expr O' _ mirrorTy := .fst .v0
     let p0 : Expr O' _ .bool := .snd .v0
     let comp' : Expr O' _ (.list posTy) :=
       .foldrB K (mTrans s0) (mComp s0)
         (.ite (boolEq (posSender (recPos .v0)) (otherE (.snd .v2)))
           (.cons (recPos .v0) .v1) .v1)
     let s1 : Expr O' _ mirrorTy :=
       mMk (mSt s0) (mB s0) (mWin s0) (mEpoch s0) (mIdx s0) (mTL s0)
         (mTrans s0) (mChall s0) comp' (mMaxAcc s0) (mLeaks s0) (mCorrs s0)
     let s2 : Expr O' _ mirrorTy := mLeakE s1 (maxN (.fst (mEpoch s0)) (.snd (mEpoch s0)))
     mMk (mSt s2) (mB s2) (mWin s2) (mEpoch s2) (mIdx s2) (mTL s2)
       (mTrans s2) (mChall s2) (mComp s2) (mMaxAcc s2) (mLeaks s2)
       (.cons (.pair p0 (pGet (mEpoch s0) p0)) (mCorrs s2)))

@[simp] theorem mSafeChE_eval (Δ : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (ρ : Env Γ) (st : Mir) (P : Party)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) :
    (mSafeChE Δ s p).eval ρ = st.safeCh Δ P := by
  simp only [mSafeChE, Expr.eval, hs, hp, healedByE_eval]
  cases P <;> simp [GameState.safeCh, mTL, mEpoch, pGet, Expr.eval, Expr.v0, mirrorEnc, gsEnc, partyEnc]

@[simp] theorem mLeakE_eval (s : Ex mirrorTy) (l : Ex .nat) (ρ : Env Γ) (st : Mir)
    (hs : s.eval ρ = mirrorEnc st) :
    (mLeakE s l).eval ρ = mirrorEnc (st.leak (l.eval ρ)) := by
  simp only [mLeakE, mMk, Expr.eval, hs, maxOptE_eval]
  simp [GameState.leak, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall,
    mComp, mMaxAcc, mLeaks, mCorrs, Expr.eval, Expr.v0, mirrorEnc, gsEnc]

@[simp] theorem mEpMgmtE_eval (Δ qep : ℕ) (s : Ex mirrorTy) (p bad : Ex .bool) (ρ : Env Γ)
    (st : Mir) (P : Party) (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) :
    (mEpMgmtE Δ qep s p bad).eval ρ = (st.epMgmt Δ qep P (bad.eval ρ)).map mirrorEnc := by
  unfold mEpMgmtE GameState.epMgmt
  rw [letE_eval, show (Expr.pair s (.pair p bad)).eval ρ =
    (mirrorEnc st, partyEnc P, bad.eval ρ) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := .prod mirrorTy (.prod .bool .bool)) (mirrorEnc st, partyEnc P, bad.eval ρ) ρ
  have hEp : (pGet (mEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd .v0))).eval ρ₁ = st.epoch P := by
    cases P <;> rfl
  rw [ite_eval, sendsInE_eval _ _ ρ₁ P rfl]; simp only [Expr.eval, hEp]
  by_cases h1 : P.sendsIn (st.epoch P + 1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : qep < st.epoch P + 1
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        mSafeChE_eval Δ (.fst (Expr.v0 (O := O'))) (.fst (.snd .v0)) ρ₁ st P rfl rfl]
      rw [mLeakE_eval (.fst .v0) _ ρ₁ st rfl]; simp only [Expr.eval, hEp]
      have hb0 : (Expr.v0 (O := O')).eval ρ₁ = (mirrorEnc st, partyEnc P, bad.eval ρ) := rfl
      simp only [hb0]
      set st₁ := if (bad.eval ρ && !(st.safeCh Δ P)) = true then st.leak (st.epoch P + 1) else st
      rw [show (if (bad.eval ρ && !(st.safeCh Δ P)) = true then mirrorEnc (st.leak (st.epoch P + 1))
          else mirrorEnc st) = (mirrorEnc st₁ : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote)
        from by dsimp only [st₁]; split_ifs <;> rfl]
      cases P <;> simp [ρ₁, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
        mMaxAcc, mLeaks, mCorrs, pGet, pSet, mirrorEnc, gsEnc, partyEnc, Function.update, Expr.eval, Expr.v0, Expr.v1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : qep < st.epoch P <;> simp [ρ₁, h2, Expr.eval, Expr.v0]

@[simp] theorem mRecordE_eval (Δ : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (r : Ex recTy)
    (isChall : Ex .bool) (ρ : Env Γ) (st : Mir) (P : Party) (rec_ : Record Msg C)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) (hr : r.eval ρ = recEnc rec_) :
    (mRecordE Δ s p r isChall).eval ρ = mirrorEnc (st.record Δ P () rec_ (isChall.eval ρ)) := by
  unfold mRecordE; rw [letE_eval, show (Expr.pair s (.pair p (.pair r isChall))).eval ρ =
    (mirrorEnc st, partyEnc P, recEnc rec_, isChall.eval ρ) by simp [Expr.eval, hs, hp, hr]]
  set ρ₁ := Env.cons (t := .prod mirrorTy (.prod .bool (.prod recTy .bool)))
    (mirrorEnc st, partyEnc P, recEnc rec_, isChall.eval ρ) ρ
  simp only [mMk, Expr.eval, mSafeChE_eval Δ (.fst (Expr.v0 (O := O'))) (.fst (.snd .v0)) ρ₁ st P rfl rfl]
  cases P <;> cases hch : isChall.eval ρ <;>
    by_cases hsafeA : st.safeCh Δ .A <;> by_cases hsafeB : st.safeCh Δ .B <;>
    simp [ρ₁, GameState.record, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
      mMaxAcc, mLeaks, mCorrs, recPos, posIdx, pSet, hch, hsafeA, hsafeB, mirrorEnc, gsEnc,
      recEnc, posEnc, partyEnc, Function.update, Expr.eval, Expr.v0]

private theorem mDeleteE_eval_trunc (K : ℕ) (s : Ex mirrorTy) (pos : Ex posTy) (ρ : Env Γ)
    (st : Mir) (p : Pos) (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hp : pos.eval ρ = posEnc p) :
    (mDeleteE K s pos).eval ρ = mirrorEnc ({ st with comp := st.comp.take K }.delete p) := by
  have ht1 : (st.trans.map recEnc).take K = st.trans.map recEnc := List.take_of_length_le (by simpa using hTrans)
  have ht2 : (st.chall.map posEnc).take K = st.chall.map posEnc := List.take_of_length_le (by simpa using hChall)
  have ht3 : (st.comp.map posEnc).take K = (st.comp.take K).map posEnc := by rw [List.map_take]
  simp only [mDeleteE, GameState.delete, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans,
    mChall, mComp, mMaxAcc, mLeaks, mCorrs, recPos, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, posEq_eval, hs, hp, mirrorEnc, gsEnc, ht1, ht2, ht3]
  rw [foldr_filter_map, foldr_filter_map, foldr_filter_map]; simp [recEnc, posDec_posEnc, bne]

theorem mAcceptE_eval_trunc (K : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (pos : Ex posTy) (ρ : Env Γ)
    (st : Mir) (P : Party) (pos₀ : Pos) (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) (hpos : pos.eval ρ = posEnc pos₀) :
    (mAcceptE K s p pos).eval ρ = mirrorEnc ({ st with comp := st.comp.take K }.accept P () pos₀) := by
  simp only [mAcceptE, mMk, Expr.eval, mDeleteE_eval_trunc K s pos ρ st pos₀ hTrans hChall hs hpos, hp, hpos]
  cases P <;>
  · simp [GameState.accept, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc,
      mLeaks, mCorrs, posEpoch, posIdx, pGet, pSet, maxAccGet, maxAccSet, maxN_eval,
      mirrorEnc, gsEnc, posEnc, partyEnc, Function.update, Expr.eval, Expr.v0]
    funext j; split_ifs with hj <;> simp [hj]

@[simp] theorem mChallContainsE_eval (K : ℕ) (s : Ex mirrorTy) (pos : Ex posTy) (ρ : Env Γ)
    (st : Mir) (pos₀ : Pos) (hChall : st.chall.length ≤ K) (hs : s.eval ρ = mirrorEnc st)
    (hpos : pos.eval ρ = posEnc pos₀) :
    (mChallContainsE K s pos).eval ρ = st.chall.contains pos₀ := by
  have ht : (st.chall.map posEnc).take K = st.chall.map posEnc := List.take_of_length_le (by simpa using hChall)
  simp only [mChallContainsE, mChall, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
    Env.get_cons_succ, posEq_eval, hs, hpos, mirrorEnc, gsEnc, ht, any_map_eq, posDec_posEnc]
  exact any_beq_eq_contains pos₀ st.chall

@[simp] theorem mAfterCorrE_eval (K : ℕ) (s : Ex mirrorTy) (p : Ex .bool) (ρ : Env Γ)
    (st : Mir) (P : Party) (hTrans : st.trans.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) :
    (mAfterCorrE K s p).eval ρ = mirrorEnc (st.afterCorr P) := by
  have htTrans : (st.trans.map recEnc).take K = st.trans.map recEnc := List.take_of_length_le (by simpa using hTrans)
  simp only [mAfterCorrE, mLeakE, maxOptE, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL,
    mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, recPos, posSender, otherE,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ,
    boolEq_eval, maxN_eval, hs, hp, mirrorEnc, gsEnc, htTrans]
  rw [foldr_filter_map_proj,
    show (st.trans.filter fun x => (recEnc x).1.1 == !partyEnc P) =
      (st.trans.filter fun r => r.pos.sender == P.other) by
        congr 1; funext r; simp [recEnc, posEnc, ← partyEnc_other, partyEnc_beq]]
  cases P <;>
  · simp only [GameState.afterCorr, GameState.leak, maxOpt, pGet, recEnc, posEnc, partyEnc,
      List.map_append, List.map_map, Function.comp_def, Expr.eval, Expr.v0, Env.get_cons_zero]
    cases st.tL <;> rfl

end OpsFree

@[expose] def mInTransitE {Γ} (K : ℕ) (s : Expr OO Γ mirrorTy) (qParty : Expr OO Γ .bool)
    (c : Expr OO Γ (.base .ct)) : Expr OO Γ (.opt recTy) :=
  .letE (.pair s (.pair qParty c))
    (.findB K (mTrans (.fst .v0))
      (.and (boolEq (posSender (recPos .v0)) (.fst (.snd .v1)))
        (Expr.op (O := OO) SMOp.eqCt (.pair (recCt .v0) (.snd (.snd .v1))))))

@[simp] theorem mInTransitE_eval [DecidableEq C] {Γ} (K : ℕ) (s : Expr OO Γ mirrorTy)
    (qParty : Expr OO Γ .bool) (c : Expr OO Γ (.base .ct)) (ρ : Env Γ)
    (st : Thm1.Mirror Msg C) (Q : Party)
    (heqCt : eqCt = (· == ·)) (hK : st.trans.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hq : qParty.eval ρ = partyEnc Q) :
    (mInTransitE K s qParty c).eval ρ = (st.inTransit Q (c.eval ρ)).map recEnc := by
  have htake : (st.trans.map recEnc).take K = st.trans.map recEnc :=
    List.take_of_length_le (by simpa using hK)
  simp only [mInTransitE, GameState.inTransit, mTrans, recPos, posSender, recCt,
    Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ,
    boolEq_eval, smOps, hs, hq, heqCt, mirrorEnc, gsEnc, htake]
  rw [find?_map_eq]; congr 2; funext ⟨⟨sender, ep, idx⟩, msg, ct⟩; cases sender <;> cases Q <;> rfl

end MirrorBookkeeping

/-! ## Costed simulator handlers and reduction programs -/

section SimProg

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : SMSort} {sampKey : ProbComp (Option Key)}
  {sampCoins : ProbComp (Option Coins)} {sampRCoins : ProbComp (Option RCoins)}

local notation "S" => smSig Key St St₂ Msg Coins RCoins C
local notation "OO" => smOps init send receive eqMsg eqCt blank injOK stOK φ
local notation "SIface" =>
  smIface Key St St₂ Msg Coins RCoins C stSort sampKey sampCoins sampRCoins
local notation "SCodec" => smCodec Key St St₂ Msg Coins RCoins C stSort
local notation "SQ" => smQ Key St St₂ Msg Coins RCoins C
local notation "SR" => smR Key St St₂ Msg Coins RCoins C stSort

@[expose] def simSendC (realEpoch : Option ℕ) {Γ}
    (p : Expr OO Γ .bool) (ep : Expr OO Γ .nat)
    (mb : Expr OO Γ (.base .msg)) (r : Expr OO Γ (.opt (.base .coins))) :
    Comp OO SIface Γ (.opt (.base .ct)) :=
  match realEpoch with
  | none =>
    rdsl do
      query (I := SIface) SMTag.tr (p, mb, r)
  | some i =>
    rdsl do
      if ep == nat i then
        query (I := SIface) SMTag.ch (p, Expr.op (O := OO) SMOp.blank mb, mb, r)
      else
        let mb' := if ep < nat i then Expr.op (O := OO) SMOp.blank mb else mb
        query (I := SIface) SMTag.tr (p, mb', r)

@[expose] def simTransmitC (Δ qep : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    Comp OO SIface Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, q@(p, m, rCoins)) ← return (s, arg)
    res ← query (I := SIface) SMTag.tr q
    match res with
    | none => return (none, s0)
    | some c =>
      match mEpMgmtE Δ qep s0 p (isSomeE rCoins) with
      | none => return (some c, s0)
      | some s₁ =>
        let pos := (p, pGet (mEpoch s₁) p, pGet (mIdx s₁) p + 1)
        let rec_ := (pos, m, c)
        return (some c, mRecordE Δ s₁ p rec_ false)

@[expose] def simChallC (Δ qep : ℕ) (realEpoch : Option ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins)))))) :
    Comp OO SIface Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, (p, m₀, m₁, rCoins)) ← return (s, arg)
    match mEpMgmtE Δ qep s0 p (isSomeE rCoins) with
    | none => return (none, s0)
    | some s₁ =>
      if !(mSafeChE Δ s₁ p) then
        return (none, s0)
      else
        let mb := if mB s0 then m₁ else m₀
        cOpt ← simSendC realEpoch p (pGet (mEpoch s₁) p) mb rCoins
        match cOpt with
        | none => return (none, s0)
        | some c =>
          let pos := (p, pGet (mEpoch s₁) p, pGet (mIdx s₁) p + 1)
          let rec_ := (pos, mb, c)
          return (some c, mRecordE Δ s₁ p rec_ true)

@[expose] def simDeliverC (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.base .ct))) :
    Comp OO SIface Γ (.prod (.opt (smRrTy Key St St₂ Msg Coins RCoins C)) mirrorTy) :=
  rdsl do
    (s0, q@(p, c)) ← return (s, arg)
    res ← query (I := SIface) SMTag.dl q
    match res with
    | none => return (none, s0)
    | some rr =>
      match rr with
      | .inl _ => return (some (.inl ()), s0)
      | .inr tim@(t', i', m) =>
        match mInTransitE K s0 (otherE p) c with
        | none => return (some (.inr tim), s0)
        | some r =>
          let rPos := recPos r
          let mOut := if mChallContainsE K s0 rPos then none else m
          return (some (.inr (t', i', mOut)), mAcceptE K s0 p rPos)

@[expose] def simInjectC (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.base .ct))) :
    Comp OO SIface Γ (.prod (.opt (smRrTy Key St St₂ Msg Coins RCoins C)) mirrorTy) :=
  rdsl do
    (s0, q@(p, _)) ← return (s, arg)
    res ← query (I := SIface) SMTag.ij q
    match res with
    | none => return (none, s0)
    | some rr =>
      match rr with
      | .inl _ => return (some (.inl ()), s0)
      | .inr tim@(t', i', _) =>
        let pos := (otherE p, t', i')
        return (some (.inr tim), mAcceptE K s0 p pos)

@[expose] def simCorrC (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (p : Expr OO Γ .bool) :
    Comp OO SIface Γ (.prod (.opt (.base stSort)) mirrorTy) :=
  rdsl do
    (s0, p0) ← return (s, p)
    res ← query (I := SIface) SMTag.cr p0
    if isSomeE res then
      return (res, mAfterCorrE K s0 p0)
    else
      return (res, s0)

@[expose] def simHandleC (K Δ qep : ℕ) (realEpoch : Option ℕ) :
    Comp OO SIface [mirrorTy, SQ] (.prod SR mirrorTy) :=
  rdsl [st, qry] do
    match qry with
    | .transmit qTr =>
      res ← simTransmitC Δ qep st qTr
      return (.inl (.inl (.inl (.inl res.1))), res.2)
    | .challenge qCh =>
      res ← simChallC Δ qep realEpoch st qCh
      return (.inl (.inl (.inl (.inr res.1))), res.2)
    | .deliver qDl =>
      res ← simDeliverC K st qDl
      return (.inl (.inl (.inr res.1)), res.2)
    | .inject qIj =>
      res ← simInjectC K st qIj
      return (.inl (.inr res.1), res.2)
    | .corrupt p =>
      res ← simCorrC K st p
      return (.inr res.1, res.2)

@[expose] def simInitC : Comp OO SIface [.unit] (.prod .unit mirrorTy) :=
  rdsl [_] do
    b ← sample (I := SIface) SMSamp.bit ()
    return ((),
      mMk ((), ()) b false
        (0, 0) (0, 0)
        none [] [] []
        (tconst 0, tconst 0)
        [] [])

/-- Costed `Thm1.challSim` simulator (`B1` / `B2` of ACD19 Lemmas 16 and 17). -/
@[expose, reducible] def challSimProg (K Δ qep : ℕ) :
    CostedReduction OO SIface
      (SM.spec (SMSort.den Key St St₂ Msg Coins RCoins C stSort) Msg Coins C)
      SCodec .unit .unit .bool .bool where
  σ := mirrorTy
  init := simInitC
  handle := simHandleC K Δ qep none
  finish := rdsl [_, b'] do return b'

/-- Costed `ThmB.privRedB` simulator (`B3,i` of ACD19 Lemma 18 with blanking map `SMOp.blank`). -/
@[expose, reducible] def privRedBProg (K Δ qep i : ℕ) :
    CostedReduction OO SIface
      (SM.spec (SMSort.den Key St St₂ Msg Coins RCoins C stSort) Msg Coins C)
      SCodec .unit .unit .bool .bool where
  σ := mirrorTy
  init := simInitC
  handle := simHandleC K Δ qep (some i)
  finish := rdsl [st, b'] do return boolEq (mB st) b'

/-! ## Step-level evaluation agreement -/

local notation "StD" => SMSort.den Key St St₂ Msg Coins RCoins C stSort
local notation "Mir" => Thm1.Mirror Msg C
local notation "txArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins))) : Ty S)
local notation "chArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins)))) : Ty S)
local notation "dlArg" => (Ty.prod Ty.bool (Ty.base SMSort.ct) : Ty S)
local notation "rrT" => smRrTy Key St St₂ Msg Coins RCoins C
local macro "withSM" f:ident args:term:max* : term =>
  `($f (Key := Key) (St := St) (St₂ := St₂) (RCoins := RCoins)
    (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
    (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
    (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) $args*)
local macro "supp_eq" h:ident : tactic =>
  `(tactic| (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    map_pure, Prod.map, support_pure, Set.mem_singleton_iff] at $h:ident; subst $h:ident))
local macro "unfold_simH" : tactic =>
  `(tactic| (unfold handlerImpl simHandleC smCodec
             simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
               Env.get_cons_zero, Env.get_cons_succ, bind_assoc, pure_bind]))

section QueryEval
variable {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
local notation "Ex" => Expr OO Γ

@[simp] theorem query_tr_eval (e : Ex txArg) (ρ : Env Γ) :
    (Comp.query (I := SIface) SMTag.tr e).eval ρ =
      transmitQuery (St := StD) (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2 := by
  simp [Comp.eval, smIface, transmitQuery]

@[simp] theorem query_ch_eval (e : Ex chArg) (ρ : Env Γ) :
    (Comp.query (I := SIface) SMTag.ch e).eval ρ =
      challQuery (St := StD) (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2.1 (e.eval ρ).2.2.2 := by
  simp [Comp.eval, smIface, challQuery]

@[simp] theorem query_dl_eval (e : Ex dlArg) (ρ : Env Γ) :
    (Comp.query (I := SIface) SMTag.dl e).eval ρ =
      Option.map smRrEnc <$> deliverQuery (St := StD) (Coins := Coins) (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, smIface, deliverQuery]

@[simp] theorem query_ij_eval (e : Ex dlArg) (ρ : Env Γ) :
    (Comp.query (I := SIface) SMTag.ij e).eval ρ =
      Option.map smRrEnc <$> injectQuery (St := StD) (Coins := Coins) (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, smIface, injectQuery]

@[simp] theorem query_cr_eval (e : Ex .bool) (ρ : Env Γ) :
    (Comp.query (I := SIface) SMTag.cr e).eval ρ =
      corrQuery (St := StD) (Msg := Msg) (Coins := Coins) (C := C) (partyDec (e.eval ρ)) := by
  simp [Comp.eval, smIface, corrQuery]

end QueryEval

@[simp] theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

theorem Comp.eval_caseSum_v0_inr {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ} {t₁ t₂ u : Ty S} (x : t₂.denote)
    (lB : Comp OO I (t₁ :: .sum t₁ t₂ :: Γ) u)
    (rB : Comp OO I (t₂ :: .sum t₁ t₂ :: Γ) u) (ρ : Env Γ) :
    (Comp.caseSum .v0 lB rB).eval (Env.cons (t := .sum t₁ t₂) (.inr x) ρ) =
      rB.eval (Env.cons (t := t₂) x (Env.cons (t := .sum t₁ t₂) (.inr x) ρ)) := rfl

section SimImplSimp
variable [DecidableEq C] (Δ qep : ℕ) (challMsg : ℕ → Option Msg) (challEpoch : Option (ℕ × Msg))

@[simp] theorem simImpl_inl (n : ℕ) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch (.inl n) =
      StateT.lift (query (spec := unifSpec + SM.spec StD Msg Coins C) (.inl n)) := rfl
@[simp] theorem simImpl_tr (q : Party × Msg × Option Coins) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inl (.inl q))))) = Thm1.simTransmit Δ qep q := rfl
@[simp] theorem simImpl_ch (q : Party × Msg × Msg × Option Coins) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inl (.inr q))))) = Thm1.simChall Δ qep challMsg challEpoch q := rfl
@[simp] theorem simImpl_dl (q : Party × C) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inr q)))) = Thm1.simDeliver q := rfl
@[simp] theorem simImpl_ij (q : Party × C) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inr q))) = Thm1.simInject q := rfl
@[simp] theorem simImpl_cr (P : Party) :
    Thm1.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inr P)) = Thm1.simCorr P := rfl

end SimImplSimp

section SimImplBSimp
variable [DecidableEq C] (Δ qep : ℕ) (challMsg : ℕ → Option (Msg → Msg))
  (challEpoch : Option (ℕ × (Msg → Msg)))

@[simp] theorem simImplB_inl (n : ℕ) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch (.inl n) =
      StateT.lift (query (spec := unifSpec + SM.spec StD Msg Coins C) (.inl n)) := rfl
@[simp] theorem simImplB_tr (q : Party × Msg × Option Coins) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inl (.inl q))))) = Thm1.simTransmit Δ qep q := rfl
@[simp] theorem simImplB_ch (q : Party × Msg × Msg × Option Coins) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inl (.inr q))))) = ThmB.simChall Δ qep challMsg challEpoch q := rfl
@[simp] theorem simImplB_dl (q : Party × C) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inl (.inr q)))) = Thm1.simDeliver q := rfl
@[simp] theorem simImplB_ij (q : Party × C) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inl (.inr q))) = Thm1.simInject q := rfl
@[simp] theorem simImplB_cr (P : Party) :
    ThmB.simImpl (St := StD) (Coins := Coins) (C := C) Δ qep challMsg challEpoch
      (.inr (.inr P)) = Thm1.simCorr P := rfl

end SimImplBSimp

section StepEval
variable {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
local notation "Ex" => Expr OO Γ

theorem simTransmit_eval_core {ι : Type} {T : OracleSpec ι} {I : Iface S T} (Δ qep : ℕ)
    (s : Ex mirrorTy) (arg : Ex txArg)
    (qComp : Comp OO I (.prod mirrorTy txArg :: Γ) (.opt (.base .ct)))
    (badE : Expr OO (.base .ct :: .opt (.base .ct) :: .prod mirrorTy txArg :: Γ) .bool)
    (qC : OracleComp T (Option C)) (bad : Bool)
    (ρ : Env Γ) (st : Mir) (P : Party) (m : Msg) (r : Option Coins)
    (hs : s.eval ρ = mirrorEnc st) (harg : arg.eval ρ = (partyEnc P, m, r))
    (hq : qComp.eval (Env.cons (t := .prod mirrorTy txArg) (mirrorEnc st, partyEnc P, m, r) ρ) = qC)
    (hbad : ∀ c : C, badE.eval (Env.cons (t := (.base .ct : Ty S)) c
      (Env.cons (t := (.opt (.base .ct) : Ty S)) (some c)
        (Env.cons (t := .prod mirrorTy txArg) (mirrorEnc st, partyEnc P, m, r) ρ))) = bad) :
    (Comp.bind (.ret (.pair s arg))
      (.bind qComp
        (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
          (.caseOpt (mEpMgmtE Δ qep (.fst .v2) (.fst (.snd .v2)) badE)
            (.ret (.pair (.some .v0) (.fst .v2)))
            (.ret (.pair (.some .v1)
              (mRecordE Δ .v0 (.fst (.snd .v3))
                (.pair (.pair (.fst (.snd .v3))
                  (.pair (pGet (mEpoch .v0) (.fst (.snd .v3)))
                    (.add (pGet (mIdx .v0) (.fst (.snd .v3))) (.nat 1))))
                  (.pair (.fst (.snd (.snd .v3))) .v1))
                (.bool false)))))))).eval ρ =
      Prod.map id mirrorEnc <$> ((do
        let s ← get
        let res ← StateT.lift qC
        match res, s.epMgmt Δ qep P bad with
        | some c, some s₁ =>
          set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false)
          return res
        | _, _ => return res : StateT Mir (OracleComp T) (Option C)).run st) := by
  rw [Comp.eval_bind_ret, show (Expr.pair s arg).eval ρ = (mirrorEnc st, partyEnc P, m, r) by simp [Expr.eval, hs, harg]]
  set ρ₁ := Env.cons (t := .prod mirrorTy txArg) (mirrorEnc st, partyEnc P, m, r) ρ
  simp only [Comp.eval_bind, hq, StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | c
  · simp [ρ₁, Comp.eval, Expr.eval, Expr.v0, Expr.v1, StateT.run_pure]
  · rw [Comp.eval_caseOpt_v0_some]
    set ρ₂ := Env.cons (t := (.base .ct : Ty S)) c (Env.cons (t := (.opt (.base .ct) : Ty S)) (some c) ρ₁)
    rw [Comp.eval_caseOpt, mEpMgmtE_eval Δ qep (.fst .v2) (.fst (.snd .v2)) badE ρ₂ st P rfl rfl, hbad c]
    rcases st.epMgmt Δ qep P bad with _ | s₁
    · simp [ρ₂, ρ₁, Comp.eval_ret, Expr.eval, Expr.v0, Expr.v2, StateT.run_pure]
    · simp only [Option.map_some, Comp.eval_ret, pair_eval, some_eval,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map]
      congr 2
      refine mRecordE_eval Δ (Expr.v0 (O := OO)) (.fst (.snd .v3)) _ (.bool false) (Env.cons (mirrorEnc s₁) ρ₂) s₁ P
        ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ rfl rfl ?_
      cases P <;> simp [ρ₂, ρ₁, mEpoch, mIdx, pGet, mirrorEnc, gsEnc, recEnc, posEnc, partyEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v3]

theorem simChall_eval_core {ι : Type} {T : OracleSpec ι} {I : Iface S T} (Δ qep : ℕ)
    (s : Ex mirrorTy) (arg : Ex chArg)
    (badE : Expr OO (.prod mirrorTy chArg :: Γ) .bool)
    (qComp : Comp OO I (mirrorTy :: .prod mirrorTy chArg :: Γ) (.opt (.base .ct)))
    (qFn : Mir → Msg → OracleComp T (Option C)) (bad : Bool)
    (ρ : Env Γ) (st : Mir) (P : Party) (m₀ m₁ : Msg) (r : Option Coins)
    (hs : s.eval ρ = mirrorEnc st) (harg : arg.eval ρ = (partyEnc P, m₀, m₁, r))
    (hbad : badE.eval (Env.cons (t := .prod mirrorTy chArg) (mirrorEnc st, partyEnc P, m₀, m₁, r) ρ) = bad)
    (hq : ∀ s₁ : Mir, qComp.eval (Env.cons (t := mirrorTy) (mirrorEnc s₁)
      (Env.cons (t := .prod mirrorTy chArg) (mirrorEnc st, partyEnc P, m₀, m₁, r) ρ)) =
      qFn s₁ (if st.b then m₁ else m₀)) :
    (Comp.bind (.ret (.pair s arg))
      (.caseOpt (mEpMgmtE Δ qep (.fst .v0) (.fst (.snd .v0)) badE)
        (.ret (.pair .none (.fst .v0)))
        (.ite (.not (mSafeChE Δ .v0 (.fst (.snd .v1))))
          (.ret (.pair .none (.fst .v1)))
          (.bind qComp
            (.caseOpt .v0 (.ret (.pair .none (.fst .v2)))
              (.ret (.pair (.some .v0)
                (mRecordE Δ .v2 (.fst (.snd .v3))
                  (.pair (.pair (.fst (.snd .v3))
                    (.pair (pGet (mEpoch .v2) (.fst (.snd .v3)))
                      (.add (pGet (mIdx .v2) (.fst (.snd .v3))) (.nat 1))))
                    (.pair (.ite (mB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))) .v0))
                  (.bool true))))))))).eval ρ =
      Prod.map id mirrorEnc <$> ((do
        let s ← get
        match s.epMgmt Δ qep P bad with
        | none => return none
        | some s₁ =>
          if !(s₁.safeCh Δ P) then return none
          let mb := if s.b then m₁ else m₀
          let res ← StateT.lift (qFn s₁ mb)
          match res with
          | none => return none
          | some c =>
            set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, c⟩ true)
            return some c : StateT Mir (OracleComp T) (Option C)).run st) := by
  rw [Comp.eval_bind_ret, show (Expr.pair s arg).eval ρ = (mirrorEnc st, partyEnc P, m₀, m₁, r) by simp [Expr.eval, hs, harg]]
  set ρ₁ := Env.cons (t := .prod mirrorTy chArg) (mirrorEnc st, partyEnc P, m₀, m₁, r) ρ
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [Comp.eval_caseOpt, mEpMgmtE_eval Δ qep (.fst .v0) (.fst (.snd .v0)) badE ρ₁ st P rfl rfl, hbad]
  rcases st.epMgmt Δ qep P bad with _ | s₁
  · simp [ρ₁, Comp.eval_ret, Expr.eval, Expr.v0, StateT.run_pure]
  · simp only [Option.map_some]; set ρ₂ := Env.cons (t := mirrorTy) (mirrorEnc s₁) ρ₁
    rw [Comp.eval_ite, show (Expr.not (mSafeChE Δ .v0 (.fst (.snd .v1)))).eval ρ₂ =
      !(s₁.safeCh Δ P) by simp only [Expr.eval, mSafeChE_eval (O' := OO) Δ .v0 (.fst (.snd .v1)) ρ₂ s₁ P rfl rfl]]
    by_cases hsc : !(s₁.safeCh Δ P)
    · simp [ρ₂, ρ₁, hsc, Comp.eval_ret, Expr.eval, Expr.v1, StateT.run_pure]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      rw [Comp.eval_bind, hq s₁]
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun res => ?_
      rcases res with _ | c
      · simp [ρ₂, ρ₁, Comp.eval, Expr.eval, Expr.v0, Expr.v2, StateT.run_pure]
      · rw [Comp.eval_caseOpt_v0_some]
        set ρ₃ := Env.cons (t := (.base .ct : Ty S)) c (Env.cons (t := (.opt (.base .ct) : Ty S)) (some c) ρ₂)
        simp only [Comp.eval_ret, pair_eval, some_eval,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map]
        congr 2
        refine mRecordE_eval Δ (Expr.v2 (O := OO)) (.fst (.snd .v3)) _ (.bool true) ρ₃ s₁ P
          ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, if st.b then m₁ else m₀, c⟩ rfl rfl ?_
        cases P <;> simp [ρ₃, ρ₂, ρ₁, mEpoch, mIdx, mB, pGet, mirrorEnc, gsEnc, recEnc, posEnc, partyEnc, Expr.eval, Expr.v0, Expr.v2, Expr.v3]

theorem simDeliver_eval_trunc_core [DecidableEq C] {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (K : ℕ) (s : Ex mirrorTy) (arg : Ex dlArg)
    (qComp : Comp OO I (.prod mirrorTy dlArg :: Γ) (.opt rrT))
    (qC : OracleComp T (Option (RecvResult Msg)))
    (ρ : Env Γ) (st : Mir) (P : Party) (c : C)
    (heqCt : eqCt = (· == ·)) (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (harg : arg.eval ρ = (partyEnc P, c))
    (hq : qComp.eval (Env.cons (t := .prod mirrorTy dlArg) (mirrorEnc st, partyEnc P, c) ρ) =
      Option.map smRrEnc <$> qC) :
    (Comp.bind (.ret (.pair s arg))
      (.bind qComp
        (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
          (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v3)))
            (.caseOpt (mInTransitE K (.fst .v3) (otherE (.fst (.snd .v3))) (.snd (.snd .v3)))
              (.ret (.pair (.some (.inr .v0)) (.fst .v3)))
              (.ret (.pair (.some (.inr (.pair (.fst .v1) (.pair (.fst (.snd .v1))
                (.ite (mChallContainsE K (.fst .v4) (recPos .v0)) .none (.snd (.snd .v1)))))))
                (mAcceptE K (.fst .v4) (.fst (.snd .v4)) (recPos .v0))))))))).eval ρ =
      (do
        let res ← qC
        match res, st.inTransit P.other c with
        | some (.accepted t' i' m), some r =>
          pure (some (.inr (t', i', if st.chall.contains r.pos then none else m)),
            mirrorEnc ({ st with comp := st.comp.take K }.accept P () r.pos))
        | _, _ => pure (res.map smRrEnc, mirrorEnc st)) := by
  rw [Comp.eval_bind_ret, show (Expr.pair s arg).eval ρ = (mirrorEnc st, partyEnc P, c) by simp [Expr.eval, hs, harg]]
  set ρ₁ := Env.cons (t := .prod mirrorTy dlArg) (mirrorEnc st, partyEnc P, c) ρ
  simp only [Comp.eval_bind, hq, bind_map_left]
  refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m⟩)
  · simp [ρ₁, Comp.eval, Expr.eval, Expr.v0, Expr.v1]
  · simp only [Option.map_some]; rw [Comp.eval_caseOpt_v0_some]; simp [ρ₁, smRrEnc, Comp.eval, Expr.eval, Expr.v0, Expr.v3]
  · simp only [Option.map_some, smRrEnc]; rw [Comp.eval_caseOpt_v0_some, Comp.eval_caseSum_v0_inr, Comp.eval_caseOpt]
    set ρ₂ := Env.cons (t := (.prod .nat (.prod .nat (.opt (.base .msg))) : Ty S)) (t', i', m)
      (Env.cons (t := rrT) (.inr (t', i', m)) (Env.cons (t := (.opt rrT : Ty S)) (some (.inr (t', i', m))) ρ₁))
    rw [mInTransitE_eval K (.fst .v3) (otherE (.fst (.snd .v3))) (.snd (.snd .v3)) ρ₂ st P.other heqCt hTrans rfl
      (by simp [ρ₂, ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v3])]
    simp only [ρ₂, ρ₁, Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    rcases st.inTransit P.other c with _ | r
    · simp [Comp.eval_ret, Expr.eval, Expr.v0]
    · simp only [Option.map_some, Comp.eval_ret]; set ρ₃ := Env.cons (t := recTy) (recEnc r) ρ₂
      simp only [Expr.eval, mChallContainsE_eval K (.fst (Expr.v4 (O := OO))) (recPos .v0) ρ₃ st r.pos hChall rfl rfl,
        mAcceptE_eval_trunc K (.fst (Expr.v4 (O := OO))) (.fst (.snd .v4)) (recPos .v0) ρ₃ st P r.pos hTrans hChall rfl rfl rfl]
      rfl

theorem simAcceptTail_eval_trunc_core {ι : Type} {T : OracleSpec ι} {I : Iface S T} {argT : Ty S}
    (K : ℕ) (s : Ex mirrorTy) (arg : Ex (.prod .bool argT))
    (qComp : Comp OO I (.prod mirrorTy (.prod .bool argT) :: Γ) (.opt rrT))
    (qC : OracleComp T (Option (RecvResult Msg)))
    (ρ : Env Γ) (st : Mir) (P : Party) (a : argT.denote)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (harg : arg.eval ρ = (partyEnc P, a))
    (hq : qComp.eval (Env.cons (t := .prod mirrorTy (.prod .bool argT)) (mirrorEnc st, partyEnc P, a) ρ) =
      Option.map smRrEnc <$> qC) :
    (Comp.bind (.ret (.pair s arg))
      (.bind qComp
        (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
          (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v3)))
            (.ret (.pair (.some (.inr .v0))
              (mAcceptE K (.fst .v3) (.fst (.snd .v3))
                (.pair (otherE (.fst (.snd .v3))) (.pair (.fst .v0) (.fst (.snd .v0))))))))))).eval ρ =
      (do
        let res ← qC
        match res with
        | some (.accepted t' i' m) =>
          pure (some (.inr (t', i', m)), mirrorEnc ({ st with comp := st.comp.take K }.accept P () ⟨P.other, t', i'⟩))
        | _ => pure (res.map smRrEnc, mirrorEnc st)) := by
  rw [Comp.eval_bind_ret, show (Expr.pair s arg).eval ρ = (mirrorEnc st, partyEnc P, a) by simp [Expr.eval, hs, harg]]
  set ρ₁ := Env.cons (t := .prod mirrorTy (.prod .bool argT)) (mirrorEnc st, partyEnc P, a) ρ
  simp only [Comp.eval_bind, hq, bind_map_left]
  refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m⟩)
  · simp [ρ₁, Comp.eval, Expr.eval, Expr.v0, Expr.v1]
  · simp only [Option.map_some]; rw [Comp.eval_caseOpt_v0_some]; simp [ρ₁, smRrEnc, Comp.eval, Expr.eval, Expr.v0, Expr.v3]
  · simp only [Option.map_some, smRrEnc]; rw [Comp.eval_caseOpt_v0_some, Comp.eval_caseSum_v0_inr, Comp.eval_ret]
    set ρ₂ := Env.cons (t := (.prod .nat (.prod .nat (.opt (.base .msg))) : Ty S)) (t', i', m)
      (Env.cons (t := rrT) (.inr (t', i', m)) (Env.cons (t := (.opt rrT : Ty S)) (some (.inr (t', i', m))) ρ₁))
    simp only [Expr.eval]
    rw [mAcceptE_eval_trunc K (.fst (Expr.v3 (O := OO))) (.fst (.snd .v3)) _ ρ₂ st P ⟨P.other, t', i'⟩ hTrans hChall rfl rfl
      (by change (!partyEnc P, t', i') = (partyEnc P.other, t', i'); simp [partyEnc_other])]; rfl

theorem simCorrBody_eval_core {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (K : ℕ) (qComp : Comp OO I (.prod mirrorTy .bool :: Γ) (.opt (.base stSort)))
    (qC : OracleComp T (Option StD)) (ρ : Env Γ) (st : Mir) (P : Party)
    (hTrans : st.trans.length ≤ K)
    (hq : qComp.eval (Env.cons (t := .prod mirrorTy .bool) (mirrorEnc st, partyEnc P) ρ) = qC) :
    (Comp.bind qComp
      (.ite (isSomeE .v0)
        (.ret (.pair .v0 (mAfterCorrE K (.fst .v1) (.snd .v1))))
        (.ret (.pair .v0 (.fst .v1))))).eval
        (Env.cons (t := .prod mirrorTy .bool) (mirrorEnc st, partyEnc P) ρ) =
      Prod.map id mirrorEnc <$> ((do
        let s ← get
        let res ← StateT.lift qC
        if res.isSome then set (s.afterCorr P)
        return res : StateT Mir (OracleComp T) (Option StD)).run st) := by
  set ρ₁ := Env.cons (t := .prod mirrorTy .bool) (mirrorEnc st, partyEnc P) ρ
  simp only [Comp.eval_bind, hq, StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | stP
  · simp [ρ₁, Comp.eval, isSomeE, Expr.eval, Expr.v0, Expr.v1, StateT.run_pure]
  · simp only [Comp.eval_ite, isSomeE_eval, Expr.eval, Expr.v0, Env.get_cons_zero, Option.isSome_some,
      ↓reduceIte, Comp.eval_ret, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map]
    congr 2
    exact mAfterCorrE_eval K (.fst (Expr.v1 (O := OO))) (.snd .v1)
      (Env.cons (t := (.opt (.base stSort) : Ty S)) (some stP) ρ₁) st P hTrans rfl rfl

theorem simCorr_eval_core {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (K : ℕ) (s : Ex mirrorTy) (p : Ex .bool)
    (qComp : Comp OO I (.prod mirrorTy .bool :: Γ) (.opt (.base stSort)))
    (qC : OracleComp T (Option StD)) (ρ : Env Γ) (st : Mir) (P : Party)
    (hTrans : st.trans.length ≤ K) (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P)
    (hq : qComp.eval (Env.cons (t := .prod mirrorTy .bool) (mirrorEnc st, partyEnc P) ρ) = qC) :
    (Comp.bind (.ret (.pair s p))
      (.bind qComp
        (.ite (isSomeE .v0)
          (.ret (.pair .v0 (mAfterCorrE K (.fst .v1) (.snd .v1))))
          (.ret (.pair .v0 (.fst .v1)))))).eval ρ =
      Prod.map id mirrorEnc <$> ((do
        let s ← get
        let res ← StateT.lift qC
        if res.isSome then set (s.afterCorr P)
        return res : StateT Mir (OracleComp T) (Option StD)).run st) := by
  rw [Comp.eval_bind_ret, show (Expr.pair s p).eval ρ = (mirrorEnc st, partyEnc P) by simp [Expr.eval, hs, hp]]
  exact simCorrBody_eval_core K qComp qC ρ st P hTrans hq

end StepEval

theorem handlerImpl_simHandleC_tr (K Δ qep : ℕ) (realEpoch : Option ℕ)
    (st : Mir) (P : Party) (m : Msg) (r : Option Coins) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch)
      (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (mirrorEnc st)) =
      Prod.map id mirrorEnc <$> ((Thm1.simTransmit (St := StD) Δ qep (P, m, r)).run st) := by
  unfold_simH; unfold simTransmitC Thm1.simTransmit
  rw [simTransmit_eval_core Δ qep .v4 (.var .zero) _ _ (transmitQuery (St := StD) P m r) r.isSome _ st P m r rfl rfl
    (by rw [query_tr_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])
    (fun _ => by simp [isSomeE_eval, Expr.eval, Expr.v2])]
  simp only [Prod.mk.eta, bind_pure]; rfl

theorem handlerImpl_simHandleC_ch_none (K Δ qep : ℕ) (st : Mir) (P : Party) (m₀ m₁ : Msg) (r : Option Coins) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep none)
      (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (mirrorEnc st)) =
      Prod.map id mirrorEnc <$> ((Thm1.simChall (St := StD) Δ qep (fun _ => none) none (P, m₀, m₁, r)).run st) := by
  unfold_simH; unfold simChallC Thm1.simChall
  rw [simChall_eval_core Δ qep .v4 (.var .zero) _ _ (fun s₁ mb => Thm1.simSend (fun _ => none) none P (s₁.epoch P) mb r)
    r.isSome _ st P m₀ m₁ r rfl rfl (by simp [isSomeE_eval, Expr.eval, Expr.v0])
    (fun s₁ => by simp [simSendC, Thm1.simSend, mB, mirrorEnc, gsEnc, partyDec_partyEnc, Expr.eval, Expr.v1]; rfl)]
  simp only [Prod.mk.eta, bind_pure]; rfl

theorem handlerImpl_simHandleC_ch_some (K Δ qep i : ℕ) (st : Mir) (P : Party) (m₀ m₁ : Msg) (r : Option Coins) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep (some i))
      (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (mirrorEnc st)) =
      Prod.map id mirrorEnc <$>
        ((ThmB.simChall (St := StD) Δ qep (fun t => if t < i then some blank else none) (some (i, blank))
          (P, m₀, m₁, r)).run st) := by
  unfold_simH; unfold simChallC ThmB.simChall
  rw [simChall_eval_core Δ qep .v4 (.var .zero) _ _
    (fun s₁ mb => ThmB.simSend (fun t => if t < i then some blank else none) (some (i, blank)) P (s₁.epoch P) mb r)
    r.isSome _ st P m₀ m₁ r rfl rfl (by simp [isSomeE_eval, Expr.eval, Expr.v0])
    (fun s₁ => by
      simp only [simSendC, ThmB.simSend, Comp.eval_ite, Expr.eval]
      have hep : ∀ {Γ'} (ρ' : Env Γ'), (pGet (mEpoch (Expr.v0 (O := OO))) (.fst (.snd .v1))).eval
          (Env.cons (t := mirrorTy) (mirrorEnc s₁)
            (Env.cons (t := .prod mirrorTy chArg) (mirrorEnc st, partyEnc P, m₀, m₁, r) ρ')) = s₁.epoch P :=
        fun _ => by cases P <;> rfl
      simp only [hep]
      by_cases hti : s₁.epoch P = i
      · simp [hti, query_ch_eval, Expr.eval, Expr.v1, mB, mirrorEnc, gsEnc, smOps, partyDec_partyEnc]; rfl
      · simp only [hti, decide_false, Bool.false_eq_true, ↓reduceIte, query_tr_eval, Expr.eval]
        simp only [hep]
        by_cases hlt : s₁.epoch P < i <;>
          simp [hlt, Expr.eval, Expr.v1, mB, mirrorEnc, gsEnc, smOps, partyDec_partyEnc])]
  simp only [Prod.mk.eta, bind_pure]; rfl

theorem handlerImpl_simHandleC_dl_trunc [DecidableEq C] (K Δ qep : ℕ) (realEpoch : Option ℕ)
    (heqCt : eqCt = (· == ·)) (st : Mir) (P : Party) (c : C)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch)
      (.inr (.inl (.inl (.inr (P, c)))))).run (mirrorEnc st)) =
      (do
        let res ← deliverQuery (St := StD) (Coins := Coins) P c
        match res, st.inTransit P.other c with
        | some (.accepted t' i' m'), some r =>
          pure (some (.accepted t' i' (if st.chall.contains r.pos then none else m')),
            mirrorEnc ({ st with comp := st.comp.take K }.accept P () r.pos))
        | _, _ => pure (res, mirrorEnc st)) := by
  unfold_simH; unfold simDeliverC
  rw [simDeliver_eval_trunc_core K .v3 (.var .zero) _ (deliverQuery (St := StD) (Coins := Coins) P c)
    _ st P c heqCt hTrans hChall rfl rfl (by rw [query_dl_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
  simp only [bind_assoc]; refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m'⟩) <;> rcases st.inTransit P.other c with _ | r <;> simp [smRrEnc, smRrDec]

theorem handlerImpl_simHandleC_ij_trunc (K Δ qep : ℕ) (realEpoch : Option ℕ)
    (st : Mir) (P : Party) (c : C) (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch)
      (.inr (.inl (.inr (P, c))))).run (mirrorEnc st)) =
      (do
        let res ← injectQuery (St := StD) (Coins := Coins) P c
        match res with
        | some (.accepted t' i' m') =>
          pure (some (.accepted t' i' m'), mirrorEnc ({ st with comp := st.comp.take K }.accept P () ⟨P.other, t', i'⟩))
        | _ => pure (res, mirrorEnc st)) := by
  unfold_simH; unfold simInjectC
  rw [simAcceptTail_eval_trunc_core (argT := .base .ct) K .v2 (.var .zero) _
    (injectQuery (St := StD) (Coins := Coins) P c) _ st P c hTrans hChall rfl rfl
    (by rw [query_ij_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
  simp only [bind_assoc]; refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m'⟩) <;> simp [smRrEnc, smRrDec]

theorem handlerImpl_simHandleC_cr (K Δ qep : ℕ) (realEpoch : Option ℕ)
    (st : Mir) (P : Party) (hTrans : st.trans.length ≤ K) :
    ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch)
      (.inr (.inr P))).run (mirrorEnc st)) =
      Prod.map id mirrorEnc <$> ((Thm1.simCorr (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P).run st) := by
  unfold_simH; unfold simCorrC Thm1.simCorr
  rw [simCorr_eval_core K (.var (.succ .zero)) (.var .zero) _
    (corrQuery (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P) _ st P hTrans rfl rfl
    (by rw [query_cr_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
  simp only [Prod.mk.eta, bind_pure]

/-! ## Full reduction evaluation agreement -/

@[expose] def mirrorClearComp (s : Thm1.Mirror Msg C) : Thm1.Mirror Msg C :=
  { s with comp := [] }

section MirrorClearComp
variable (s : Thm1.Mirror Msg C)

@[simp] theorem mirrorClearComp_idem : mirrorClearComp (mirrorClearComp s) = mirrorClearComp s := rfl
@[simp] theorem mirrorClearComp_b : (mirrorClearComp s).b = s.b := rfl
@[simp] theorem mirrorClearComp_trans : (mirrorClearComp s).trans = s.trans := rfl
@[simp] theorem mirrorClearComp_chall : (mirrorClearComp s).chall = s.chall := rfl
@[simp] theorem mirrorClearComp_epoch : (mirrorClearComp s).epoch = s.epoch := rfl
@[simp] theorem mirrorClearComp_idx : (mirrorClearComp s).idx = s.idx := rfl
@[simp] theorem mirrorClearComp_safeCh (Δ : ℕ) (P : Party) :
    (mirrorClearComp s).safeCh Δ P = s.safeCh Δ P := rfl
@[simp] theorem mirrorClearComp_inTransit [DecidableEq C] (Q : Party) (c : C) :
    (mirrorClearComp s).inTransit Q c = s.inTransit Q c := rfl
@[simp] theorem mirrorClearComp_record (Δ : ℕ) (P : Party) (rec_ : Record Msg C) (isChall : Bool) :
    mirrorClearComp ((mirrorClearComp s).record Δ P () rec_ isChall) =
      mirrorClearComp (s.record Δ P () rec_ isChall) := rfl
@[simp] theorem mirrorClearComp_accept (P : Party) (pos : Pos) :
    mirrorClearComp ((mirrorClearComp s).accept P () pos) =
      mirrorClearComp (s.accept P () pos) := rfl
@[simp] theorem mirrorClearComp_accept_take (K : ℕ) (P : Party) (pos : Pos) :
    mirrorClearComp ({ s with comp := s.comp.take K }.accept P () pos) =
      mirrorClearComp (s.accept P () pos) := rfl
@[simp] theorem mirrorClearComp_afterCorr (P : Party) :
    mirrorClearComp ((mirrorClearComp s).afterCorr P) = mirrorClearComp (s.afterCorr P) := rfl

theorem mirrorClearComp_epMgmt (Δ qep : ℕ) (P : Party) (bad : Bool) :
    (mirrorClearComp s).epMgmt Δ qep P bad = (s.epMgmt Δ qep P bad).map mirrorClearComp := by
  unfold GameState.epMgmt; simp only [mirrorClearComp_epoch, mirrorClearComp_safeCh]
  by_cases h1 : P.sendsIn (s.epoch P + 1)
  · by_cases h2 : qep < s.epoch P + 1
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, Option.map_some]
      by_cases h3 : (bad && !s.safeCh Δ P) = true <;> simp [h3, GameState.leak, mirrorClearComp]
  · by_cases h2 : qep < s.epoch P <;> simp [h1, h2, mirrorClearComp]

end MirrorClearComp

private theorem epMgmt_fields {St' : Type} (st s₁ : GameState St' Msg C) (Δ qep : ℕ) (P : Party)
    (bad : Bool) (h : st.epMgmt Δ qep P bad = some s₁) :
    s₁.trans = st.trans ∧ s₁.chall = st.chall ∧ s₁.b = st.b := by
  unfold GameState.epMgmt at h; split_ifs at h <;> (cases h; simp [GameState.leak])

@[expose] def clearCompImpl {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    (so : QueryImpl (unifSpec + G) (StateT (Thm1.Mirror Msg C) (OracleComp T))) :
    QueryImpl (unifSpec + G) (StateT (Thm1.Mirror Msg C) (OracleComp T))
  | .inl n => so (.inl n)
  | .inr t => StateT.mk fun s => Prod.map id mirrorClearComp <$> (so (.inr t)).run s

theorem simTransmit_clearComp_gen {ι : Type} {G : OracleSpec ι} (Δ qep : ℕ) (P : Party)
    (m : Msg) (bad : Bool) (qC : OracleComp G (Option C)) (st : Mir) :
    let body : StateT Mir (OracleComp G) (Option C) := do
      let s ← get; let res ← StateT.lift qC
      match res, s.epMgmt Δ qep P bad with
      | some c, some s₁ => set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false); return res
      | _, _ => return res
    Prod.map id mirrorClearComp <$> body.run st =
      Prod.map id mirrorClearComp <$> body.run (mirrorClearComp st) := by
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind, mirrorClearComp_epMgmt]
  refine bind_congr fun res => ?_
  rcases res with _ | c <;> rcases st.epMgmt Δ qep P bad with _ | s₁ <;>
    simp [StateT.run_pure, StateT.run_set, Prod.map]

theorem simChall_clearComp_gen {ι : Type} {G : OracleSpec ι} (Δ qep : ℕ)
    (sendFn : Party → ℕ → Msg → OracleComp G (Option C))
    (P : Party) (m₀ m₁ : Msg) (bad : Bool) (st : Mir) :
    let body : StateT Mir (OracleComp G) (Option C) := do
      let s ← get
      match s.epMgmt Δ qep P bad with
      | none => return none
      | some s₁ =>
        if !(s₁.safeCh Δ P) then return none
        let mb := if s.b then m₁ else m₀
        let res ← StateT.lift (sendFn P (s₁.epoch P) mb)
        match res with
        | none => return none
        | some c =>
          set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, c⟩ true)
          return some c
    Prod.map id mirrorClearComp <$> body.run st =
      Prod.map id mirrorClearComp <$> body.run (mirrorClearComp st) := by
  simp only [StateT.run_bind, StateT.run_get, pure_bind, mirrorClearComp_epMgmt]
  rcases st.epMgmt Δ qep P bad with _ | s₁
  · simp [StateT.run_pure, Prod.map]
  · simp only [Option.map_some, mirrorClearComp_safeCh, mirrorClearComp_b, mirrorClearComp_epoch, mirrorClearComp_idx]
    by_cases hsc : !(s₁.safeCh Δ P)
    · simp [hsc, StateT.run_pure, Prod.map]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun res => ?_
      rcases res with _ | c <;> (simp [StateT.run_pure, StateT.run_set, Prod.map]; try rfl)

theorem simDeliver_clearComp_gen [DecidableEq C] {ι : Type} {G : OracleSpec ι} (P : Party) (c : C)
    (qC : OracleComp G (Option (RecvResult Msg))) (st : Mir) :
    let body : StateT Mir (OracleComp G) (Option (RecvResult Msg)) := do
      let s ← get; let res ← StateT.lift qC
      match res, s.inTransit P.other c with
      | some (.accepted t' i' m), some r =>
        set (s.accept P () r.pos)
        return some (.accepted t' i' (if s.chall.contains r.pos then none else m))
      | _, _ => return res
    Prod.map id mirrorClearComp <$> body.run st =
      Prod.map id mirrorClearComp <$> body.run (mirrorClearComp st) := by
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind,
    mirrorClearComp_inTransit, mirrorClearComp_chall]
  refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m⟩) <;> rcases st.inTransit P.other c with _ | r <;>
    simp [StateT.run_pure, StateT.run_set, Prod.map]

theorem simAccept_clearComp_gen {ι : Type} {G : OracleSpec ι} (P : Party)
    (qC : OracleComp G (Option (RecvResult Msg))) (st : Mir) :
    let body : StateT Mir (OracleComp G) (Option (RecvResult Msg)) := do
      let s ← get; let res ← StateT.lift qC
      if let some (.accepted t' i' _) := res then set (s.accept P () ⟨P.other, t', i'⟩)
      return res
    Prod.map id mirrorClearComp <$> body.run st =
      Prod.map id mirrorClearComp <$> body.run (mirrorClearComp st) := by
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | (_ | ⟨t', i', m⟩) <;> simp [StateT.run_pure, StateT.run_set, Prod.map]

theorem simCorr_clearComp_gen {ι : Type} {G : OracleSpec ι} {α : Type} (P : Party)
    (qC : OracleComp G (Option α)) (st : Mir) :
    let body : StateT Mir (OracleComp G) (Option α) := do
      let s ← get; let res ← StateT.lift qC
      if res.isSome then set (s.afterCorr P)
      return res
    Prod.map id mirrorClearComp <$> body.run st =
      Prod.map id mirrorClearComp <$> body.run (mirrorClearComp st) := by
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | stP <;> simp [StateT.run_pure, StateT.run_set, Prod.map]

private theorem simImpl_clearComp [DecidableEq C] (Δ qep : ℕ)
    (t : (SM.spec StD Msg Coins C).Domain) (st : Mir) :
    Prod.map id mirrorClearComp <$>
      ((Thm1.simImpl (St := StD) Δ qep (fun _ => none) none (.inr t)).run st) =
    Prod.map id mirrorClearComp <$>
      ((Thm1.simImpl (St := StD) Δ qep (fun _ => none) none (.inr t)).run (mirrorClearComp st)) := by
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · exact simTransmit_clearComp_gen Δ qep P m r.isSome _ st
  · exact simChall_clearComp_gen Δ qep (fun P ep mb => Thm1.simSend (fun _ => none) none P ep mb r) P m₀ m₁ r.isSome st
  · exact simDeliver_clearComp_gen P c _ st
  · exact simAccept_clearComp_gen P _ st
  · exact simCorr_clearComp_gen P _ st

private theorem simImplB_clearComp [DecidableEq C] (Δ qep i : ℕ)
    (t : (SM.spec StD Msg Coins C).Domain) (st : Mir) :
    Prod.map id mirrorClearComp <$>
      ((ThmB.simImpl (St := StD) Δ qep
        (fun t => if t < i then some blank else none) (some (i, blank)) (.inr t)).run st) =
    Prod.map id mirrorClearComp <$>
      ((ThmB.simImpl (St := StD) Δ qep
        (fun t => if t < i then some blank else none) (some (i, blank)) (.inr t)).run
          (mirrorClearComp st)) := by
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · exact simImpl_clearComp Δ qep (.inl (.inl (.inl (.inl (P, m, r))))) st
  · exact simChall_clearComp_gen Δ qep
      (fun P ep mb => ThmB.simSend (fun t => if t < i then some blank else none) (some (i, blank)) P ep mb r)
      P m₀ m₁ r.isSome st
  · exact simImpl_clearComp Δ qep (.inl (.inl (.inr (P, c)))) st
  · exact simImpl_clearComp Δ qep (.inl (.inr (P, c))) st
  · exact simImpl_clearComp Δ qep (.inr P) st

/-- Query-budget invariant on `mirrorTy.denote` for `K`-bounded Theorem 1 simulation:
with `m` adversary game queries remaining, `trans` and `chall` have length at most `K - m`. -/
@[expose] def MirrorBoundInv (K m : ℕ) (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) : Prop :=
  (mirrorDec v).trans.length + m ≤ K ∧ (mirrorDec v).chall.length + m ≤ K

theorem MirrorBoundInv.mono {K m₁ m₂ : ℕ} {v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote}
    (hle : m₁ ≤ m₂) (h : MirrorBoundInv K m₂ v) : MirrorBoundInv K m₁ v :=
  ⟨by have := h.1; omega, by have := h.2; omega⟩

set_option autoImplicit true in
set_option relaxedAutoImplicit true in
theorem mirrorBoundInv_record {K m Δ : ℕ} {st s₁ : Thm1.Mirror Msg C} {P : Party}
    {bad isChall : Bool} (rec_ : Record Msg C)
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K)
    (hep : st.epMgmt Δ qep P bad = some s₁) :
    MirrorBoundInv (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) K m
      (mirrorEnc (s₁.record Δ P () rec_ isChall)) := by
  obtain ⟨htr, hch, -⟩ := epMgmt_fields st s₁ Δ qep P bad hep
  refine ⟨by simp [GameState.record, htr]; omega, ?_⟩
  simp only [mirrorDec_mirrorEnc, GameState.record]
  cases isChall <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, hch] <;> omega

theorem mirrorBoundInv_accept_take {K m : ℕ} {st : Thm1.Mirror Msg C} (P : Party) (pos : Pos)
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    MirrorBoundInv (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins) K m
      (mirrorEnc ({ st with comp := st.comp.take K }.accept P () pos)) :=
  ⟨by simp only [mirrorDec_mirrorEnc, GameState.accept, GameState.delete]
      have := List.length_filter_le (fun r : Record Msg C => r.pos != pos) st.trans; omega,
   by simp only [mirrorDec_mirrorEnc, GameState.accept, GameState.delete]
      have := List.length_filter_le (fun p : Pos => p != pos) st.chall; omega⟩

local notation "MBI" =>
  MirrorBoundInv (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)

theorem mirrorBoundInv_afterCorr {K m : ℕ} {st : Mir} (P : Party)
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    MBI K m (mirrorEnc (st.afterCorr P)) :=
  ⟨by simp [GameState.afterCorr, GameState.leak]; omega,
   by simp [GameState.afterCorr, GameState.leak]; omega⟩

theorem simTransmit_inv_gen {ι : Type} {G : OracleSpec ι} {K Δ qep m : ℕ} {st : Mir} {P : Party}
    {msg : Msg} {bad : Bool} {qC : OracleComp G (Option C)}
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    ∀ x ∈ support (Prod.map id
        (mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)) <$>
      ((do
        let s ← get
        let res ← StateT.lift qC
        match res, s.epMgmt Δ qep P bad with
        | some c, some s₁ =>
          set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, c⟩ false)
          return res
        | _, _ => return res : StateT Mir (OracleComp G) (Option C)).run st)),
      MBI K m x.2 := by
  have hInv0 : MBI K m (mirrorEnc st) :=
    (show MBI K (m + 1) (mirrorEnc st) by simpa [MirrorBoundInv] using hInv).mono (Nat.le_succ m)
  intro x hx
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind,
    map_bind, mem_support_bind_iff] at hx
  obtain ⟨_ | c, -, hx⟩ := hx
  · supp_eq hx; exact hInv0
  · rcases hep : st.epMgmt Δ qep P bad with _ | s₁ <;> (simp only [hep] at hx; supp_eq hx)
    · exact hInv0
    · exact mirrorBoundInv_record _ hInv hep

theorem simChall_inv_gen {ι : Type} {G : OracleSpec ι} {K Δ qep m : ℕ} {st : Mir} {P : Party}
    {m₀ m₁ : Msg} {bad : Bool} {sendC : ℕ → Msg → OracleComp G (Option C)}
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    ∀ x ∈ support (Prod.map id
        (mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)) <$>
      ((match st.epMgmt Δ qep P bad with
        | none => pure none
        | some s₁ =>
          if !(s₁.safeCh Δ P) then pure none
          else do
            let mb := if st.b then m₁ else m₀
            match ← StateT.lift (sendC (s₁.epoch P) mb) with
            | none => pure none
            | some c => do
              set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, c⟩ true)
              pure (some c) : StateT Mir (OracleComp G) (Option C)).run st)),
      MBI K m x.2 := by
  have hInv0 : MBI K m (mirrorEnc st) :=
    (show MBI K (m + 1) (mirrorEnc st) by simpa [MirrorBoundInv] using hInv).mono (Nat.le_succ m)
  intro x hx
  rcases hep : st.epMgmt Δ qep P bad with _ | s₁
  · simp only [hep] at hx; supp_eq hx; exact hInv0
  · simp only [hep] at hx
    by_cases hsc : !(s₁.safeCh Δ P)
    · simp only [hsc, ↓reduceIte] at hx; supp_eq hx; exact hInv0
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, map_bind, mem_support_bind_iff] at hx
      obtain ⟨_ | c, -, hx⟩ := hx <;> (supp_eq hx)
      · exact hInv0
      · exact mirrorBoundInv_record _ hInv hep

theorem simDeliver_step_clearComp [DecidableEq C] {ι : Type} {G : OracleSpec ι} {K m : ℕ} {st : Mir}
    (P : Party) (c : C) (qC : OracleComp G (Option (RecvResult Msg)))
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    let lhs := do
      let res ← qC
      match res, st.inTransit P.other c with
      | some (.accepted t' i' m'), some r =>
        pure (some (.accepted t' i' (if st.chall.contains r.pos then none else m')),
          mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)
            ({ st with comp := st.comp.take K }.accept P () r.pos))
      | _, _ => pure (res, mirrorEnc st)
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$> lhs) =
      (Prod.map id mirrorClearComp <$> ((do
        let s ← get
        let res ← StateT.lift qC
        match res, s.inTransit P.other c with
        | some (.accepted t' i' m'), some r =>
          set (s.accept P () r.pos)
          return some (.accepted t' i' (if s.chall.contains r.pos then none else m'))
        | _, _ => return res : StateT Mir (OracleComp G) (Option (RecvResult Msg))).run st)) ∧
    ∀ x ∈ support lhs, MBI K m x.2 := by
  have hInv0 : MBI K m (mirrorEnc st) :=
    (show MBI K (m + 1) (mirrorEnc st) by simpa [MirrorBoundInv] using hInv).mono (Nat.le_succ m)
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    refine bind_congr fun res => ?_
    rcases res with _ | (_ | ⟨t', i', m'⟩) <;> rcases st.inTransit P.other c with _ | r <;>
      simp [StateT.run_pure, StateT.run_set, Prod.map]
  · rw [mem_support_bind_iff] at hx; obtain ⟨_ | (_ | ⟨t', i', m'⟩), -, hx⟩ := hx
    · supp_eq hx; exact hInv0
    · supp_eq hx; exact hInv0
    · rcases htr : st.inTransit P.other c with _ | r <;> (simp only [htr] at hx; supp_eq hx)
      · exact hInv0
      · exact mirrorBoundInv_accept_take P r.pos hInv

theorem simAccept_step_clearComp {ι : Type} {G : OracleSpec ι} {K m : ℕ} {st : Mir} (P : Party)
    (qC : OracleComp G (Option (RecvResult Msg)))
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    let lhs := do
      let res ← qC
      match res with
      | some (.accepted t' i' m') =>
        pure (some (.accepted t' i' m'), mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins)
          (RCoins := RCoins) ({ st with comp := st.comp.take K }.accept P () ⟨P.other, t', i'⟩))
      | _ => pure (res, mirrorEnc st)
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$> lhs) =
      (Prod.map id mirrorClearComp <$> ((do
        let s ← get
        let res ← StateT.lift qC
        if let some (.accepted t' i' _) := res then
          set (s.accept P () ⟨P.other, t', i'⟩)
        return res : StateT Mir (OracleComp G) (Option (RecvResult Msg))).run st)) ∧
    ∀ x ∈ support lhs, MBI K m x.2 := by
  have hInv0 : MBI K m (mirrorEnc st) :=
    (show MBI K (m + 1) (mirrorEnc st) by simpa [MirrorBoundInv] using hInv).mono (Nat.le_succ m)
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    refine bind_congr fun res => ?_
    rcases res with _ | (_ | ⟨t', i', m'⟩) <;> simp [StateT.run_pure, StateT.run_set, Prod.map]
  · rw [mem_support_bind_iff] at hx; obtain ⟨_ | (_ | ⟨t', i', m'⟩), -, hx⟩ := hx <;> (supp_eq hx)
    · exact hInv0
    · exact hInv0
    · exact mirrorBoundInv_accept_take P ⟨P.other, t', i'⟩ hInv

theorem simCorr_inv_gen {ι : Type} {G : OracleSpec ι} {α : Type} {K m : ℕ} {st : Mir} (P : Party)
    (qC : OracleComp G (Option α))
    (hInv : st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K) :
    ∀ x ∈ support (Prod.map id
        (mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)) <$>
      ((do
        let s ← get
        let res ← StateT.lift qC
        if res.isSome then set (s.afterCorr P)
        return res : StateT Mir (OracleComp G) (Option α)).run st)),
      MBI K m x.2 := by
  have hInv0 : MBI K m (mirrorEnc st) :=
    (show MBI K (m + 1) (mirrorEnc st) by simpa [MirrorBoundInv] using hInv).mono (Nat.le_succ m)
  intro x hx
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind,
    map_bind, mem_support_bind_iff] at hx
  obtain ⟨_ | stP, -, hx⟩ := hx <;>
    (simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at hx; supp_eq hx)
  · exact hInv0
  · exact mirrorBoundInv_afterCorr P hInv

private theorem simHandleC_step_clearComp [DecidableEq C] (K Δ qep m : ℕ) (realEpoch : Option ℕ)
    (so : QueryImpl (unifSpec + SM.spec StD Msg Coins C) (StateT Mir (AdversaryComp StD Msg Coins C)))
    (hClear : ∀ t st,
      Prod.map id mirrorClearComp <$> (so (.inr t)).run st =
      Prod.map id mirrorClearComp <$> (so (.inr t)).run (mirrorClearComp st))
    (hTrSo : ∀ q, so (.inr (.inl (.inl (.inl (.inl q))))) = Thm1.simTransmit Δ qep q)
    (hDlSo : ∀ q, so (.inr (.inl (.inl (.inr q)))) = Thm1.simDeliver q)
    (hIjSo : ∀ q, so (.inr (.inl (.inr q))) = Thm1.simInject q)
    (hCrSo : ∀ P, so (.inr (.inr P)) = Thm1.simCorr P)
    (hChStep : ∀ st P m₀ m₁ r,
      (handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch)
        (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (mirrorEnc st) =
      Prod.map id mirrorEnc <$> (so (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run st)
    (hChInv : ∀ (st : Mir) P m₀ m₁ r,
      st.trans.length + (m + 1) ≤ K ∧ st.chall.length + (m + 1) ≤ K →
      ∀ x ∈ support (Prod.map id mirrorEnc <$>
        (so (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run st), MBI K m x.2)
    (heqCt : eqCt = (· == ·)) (t : (SM.spec StD Msg Coins C).Domain)
    (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) (hInv : MirrorBoundInv K (m + 1) v) :
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$>
      ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch) (.inr t)).run v)) =
      ((clearCompImpl so (.inr t)).run (mirrorClearComp (mirrorDec v))) ∧
    ∀ r ∈ support ((handlerImpl (C := SCodec) (withSM simHandleC K Δ qep realEpoch) (.inr t)).run v),
      MirrorBoundInv K m r.2 := by
  set st := mirrorDec v; have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
  have hTrans : st.trans.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.1
  have hChall : st.chall.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.2
  rw [hv, clearCompImpl, StateT.run_mk, ← hClear t st]
  rcases t with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · rw [handlerImpl_simHandleC_tr K Δ qep realEpoch st P msg r, hTrSo]
    refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    unfold Thm1.simTransmit at hx; exact simTransmit_inv_gen hInv x hx
  · rw [hChStep st P m₀ m₁ r]
    exact ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], hChInv st P m₀ m₁ r hInv⟩
  · rw [handlerImpl_simHandleC_dl_trunc K Δ qep realEpoch heqCt st P c hTrans hChall, hDlSo]
    unfold Thm1.simDeliver; exact simDeliver_step_clearComp P c _ hInv
  · rw [handlerImpl_simHandleC_ij_trunc K Δ qep realEpoch st P c hTrans hChall, hIjSo]
    unfold Thm1.simInject; exact simAccept_step_clearComp P _ hInv
  · rw [handlerImpl_simHandleC_cr K Δ qep realEpoch st P hTrans, hCrSo]
    refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    unfold Thm1.simCorr at hx; exact simCorr_inv_gen P _ hInv x hx

private theorem simImplB_step_b [DecidableEq C] (Δ qep i : ℕ)
    (q : (unifSpec + SM.spec StD Msg Coins C).Domain) (st : Mir) :
    ∀ r ∈ support ((ThmB.simImpl (St := StD) Δ qep
      (fun t => if t < i then some blank else none) (some (i, blank)) q).run st), r.2.b = st.b := by
  intro r hr
  rcases q with n | ((((⟨P, msg, rCoins⟩ | ⟨P, m₀, m₁, rCoins⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [simImplB_inl, stateT_lift_run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr; rfl
  · simp only [simImplB_tr, Thm1.simTransmit, StateT.run_bind, StateT.run_get, stateT_lift_run,
      bind_assoc, pure_bind, mem_support_bind_iff] at hr
    obtain ⟨_ | c, -, hr⟩ := hr
    · supp_eq hr; rfl
    · rcases hep : st.epMgmt Δ qep P rCoins.isSome with _ | s₁ <;> (simp only [hep] at hr; supp_eq hr)
      · rfl
      · exact (epMgmt_fields st s₁ Δ qep P rCoins.isSome hep).2.2
  · simp only [simImplB_ch, ThmB.simChall, StateT.run_bind, StateT.run_get, pure_bind] at hr
    rcases hep : st.epMgmt Δ qep P rCoins.isSome with _ | s₁
    · simp only [hep] at hr; supp_eq hr; rfl
    · simp only [hep] at hr
      by_cases hsc : !(s₁.safeCh Δ P)
      · simp only [hsc, ↓reduceIte] at hr; supp_eq hr; rfl
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
          bind_assoc, pure_bind, mem_support_bind_iff] at hr
        obtain ⟨_ | c, -, hr⟩ := hr <;> (supp_eq hr)
        · rfl
        · exact (epMgmt_fields st s₁ Δ qep P rCoins.isSome hep).2.2
  · simp only [simImplB_dl, Thm1.simDeliver, StateT.run_bind, StateT.run_get, stateT_lift_run,
      bind_assoc, pure_bind, mem_support_bind_iff] at hr
    obtain ⟨_ | (_ | ⟨t', i', m'⟩), -, hr⟩ := hr <;>
      rcases htr : st.inTransit P.other c with _ | rec_ <;> simp [htr, StateT.run_pure, StateT.run_set] at hr <;> subst hr <;> rfl
  · simp only [simImplB_ij, Thm1.simInject, StateT.run_bind, StateT.run_get, stateT_lift_run,
      bind_assoc, pure_bind, mem_support_bind_iff] at hr
    obtain ⟨_ | (_ | ⟨t', i', m'⟩), -, hr⟩ := hr <;> simp [StateT.run_pure, StateT.run_set] at hr <;> subst hr <;> rfl
  · simp only [simImplB_cr, Thm1.simCorr, StateT.run_bind, StateT.run_get, stateT_lift_run,
      bind_assoc, pure_bind, mem_support_bind_iff] at hr
    obtain ⟨_ | stP, -, hr⟩ := hr <;> simp [StateT.run_pure, StateT.run_set] at hr <;> subst hr <;> rfl

private theorem simulateQ_simImplB_b [DecidableEq C] (Δ qep i : ℕ) {α : Type}
    (oa : AdversaryComp StD Msg Coins C α) (st : Thm1.Mirror Msg C) :
    ∀ r ∈ support ((simulateQ (ThmB.simImpl (St := StD) Δ qep
      (fun t => if t < i then some blank else none) (some (i, blank))) oa).run st),
      r.2.b = st.b := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; rfl
  | query_bind q mx ih =>
    intro r hr
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨u, s'⟩, hst, hr⟩ := hr
    exact (ih u s' r hr).trans (simImplB_step_b Δ qep i q st (u, s') hst)

theorem simInitC_eval (ρ : Env [.unit]) :
    (withSM simInitC).eval ρ =
      (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : AdversaryComp StD Msg Coins C Bool)
        return ((), mirrorEnc ({ st := fun _ => (), b } : Thm1.Mirror Msg C))) := rfl

theorem isQueryBoundP_congr {ι : Type} {G : OracleSpec ι} {α : Type}
    (oa : OracleComp G α) {P₁ P₂ : ι → Prop} [d₁ : DecidablePred P₁] [d₂ : DecidablePred P₂]
    (h : P₁ = P₂) (q : ℕ) :
    oa.IsQueryBoundP P₁ q ↔ oa.IsQueryBoundP P₂ q := by
  subst h; rw [Subsingleton.elim d₁ d₂]

theorem makesAtMostQueries_iff_isGameQuery (oa : Adversary StD Msg Coins C) (q : ℕ) :
    MakesAtMostQueries oa q ↔ oa.IsQueryBoundP (isGameQuery (G := SM.spec StD Msg Coins C)) q :=
  isQueryBoundP_congr oa (by funext x; cases x <;> simp [isGameQuery]) q

theorem simProg_eval_core {κ : Type} {G : OracleSpec.{0, 0} κ}
    {I : Iface S (unifSpec + G)} {C_ : GameCodec S G} (K : ℕ)
    (initC : Comp OO I [.unit] (.prod .unit mirrorTy))
    (handleC : Comp OO I [mirrorTy, C_.Q] (.prod C_.R mirrorTy))
    (finishC : Comp OO I [mirrorTy, .bool] .bool)
    (finishS : Mir → Bool → OracleComp (unifSpec + G) Bool)
    (so : QueryImpl (unifSpec + G) (StateT Mir (OracleComp (unifSpec + G))))
    (hInit : ∀ ρ, initC.eval ρ =
      (do let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (unifSpec + G) Bool)
          return ((), mirrorEnc ({ st := fun _ => (), b } : Mir))))
    (hFwdU : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (hInl : ∀ n, so (.inl n) = StateT.lift (query (spec := unifSpec + G) (.inl n)))
    (hClear : ∀ t st,
      Prod.map id mirrorClearComp <$> (so (.inr t)).run st =
      Prod.map id mirrorClearComp <$> (so (.inr t)).run (mirrorClearComp st))
    (hStep : ∀ m t v, MirrorBoundInv K (m + 1) v →
      (Prod.map id (mirrorClearComp ∘ mirrorDec) <$>
        ((handlerImpl (C := C_) handleC (.inr t)).run v)) =
        ((clearCompImpl so (.inr t)).run (mirrorClearComp (mirrorDec v))) ∧
      ∀ r ∈ support ((handlerImpl (C := C_) handleC (.inr t)).run v),
        MirrorBoundInv K m r.2)
    (hFin : ∀ s b', MirrorBoundInv K 0 s →
      finishC.eval (Env.cons s (Env.cons b' Env.nil)) = finishS (mirrorClearComp (mirrorDec s)) b')
    (A : OracleComp (unifSpec + G) Bool) (q : ℕ)
    (hq' : A.IsQueryBoundP (isGameQuery (G := G)) q) (hqK : q ≤ K) :
    ({ σ := mirrorTy, init := initC, handle := handleC, finish := finishC } :
        CostedReduction OO I G C_ .unit .unit .bool .bool).eval
      (fun _ => A) () =
      (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (unifSpec + G) Bool)
        let (b', s₁) ← (simulateQ so A).run ({ st := fun _ => (), b } : Mir)
        finishS (mirrorClearComp s₁) b') := by
  let R : CostedReduction OO I G C_ .unit .unit .bool .bool :=
    { σ := mirrorTy, init := initC, handle := handleC, finish := finishC }
  have h1 := R.eval_eq_simulateQ_of_abs
    (mirrorClearComp ∘ mirrorDec) (MirrorBoundInv K)
    (fun _ => do
      let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (unifSpec + G) Bool)
      return ((), ({ st := fun _ => (), b } : Mir)))
    (clearCompImpl so) finishS q ()
    (by simp [R, hInit, map_eq_bind_pure_comp]; rfl)
    (by
      intro r hr
      change r ∈ support (initC.eval (Env.cons (t := .unit) () Env.nil)) at hr
      rw [hInit, mem_support_bind_iff] at hr
      obtain ⟨b, -, hr⟩ := hr
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨by simp [hqK], by simp [hqK]⟩)
    (fun n s => by dsimp [R, CostedReduction.impl, handlerImpl, clearCompImpl]; rw [hInl, hFwdU]; rfl)
    hStep hFin (fun _ hle hv => hv.mono hle) (fun _ => A) (fun _ => hq')
  change R.eval (fun _ => A) () = _
  rw [h1]
  have h2 : ∀ (b : Bool),
      (simulateQ (clearCompImpl so) A).run ({ st := fun _ => (), b } : Mir) =
        Prod.map id mirrorClearComp <$>
          (simulateQ so A).run ({ st := fun _ => (), b } : Mir) := fun b =>
    (simulateQ_run_abs_of_bound so (clearCompImpl so) mirrorClearComp (fun _ _ => True)
      (fun _ n s _ => ⟨by dsimp [clearCompImpl]; rw [hInl]; simp [Prod.map, map_eq_bind_pure_comp],
        fun _ _ => trivial⟩)
      (fun _ t s _ => ⟨hClear t s, fun _ _ => trivial⟩)
      hq' ({ st := fun _ => (), b } : Mir) trivial).symm
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  rw [h2 b, bind_map_left]; rfl

/-- When `A` makes at most `q ≤ K` game queries, `(challSimProg K Δ qep).eval (fun _ => A) ()` equals `Thm1.challSim Δ qep A`. -/
theorem challSimProg_eval [DecidableEq Msg] [DecidableEq C] (K Δ qep : ℕ)
    (heqCt : eqCt = (· == ·)) (A : Adversary StD Msg Coins C) (q : ℕ)
    (hq : MakesAtMostQueries A q) (hqK : q ≤ K) :
    (withSM challSimProg K Δ qep).eval (fun _ => A) () = Thm1.challSim Δ qep A := by
  let so := Thm1.simImpl (St := StD) (Msg := Msg) (Coins := Coins) (C := C) Δ qep (fun _ => none) none
  rw [simProg_eval_core (I := SIface) (C_ := SCodec) K (withSM simInitC) (withSM simHandleC K Δ qep none)
    _ (fun _ b' => pure b') so simInitC_eval (fun _ => rfl) (fun _ => rfl)
    (simImpl_clearComp Δ qep)
    (fun m t v hv =>
      simHandleC_step_clearComp K Δ qep m none so (simImpl_clearComp Δ qep)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (handlerImpl_simHandleC_ch_none K Δ qep)
        (fun st P m₀ m₁ r hInv x hx => by
          simp only [so, simImpl_ch, Thm1.simChall, StateT.run_bind, StateT.run_get, pure_bind] at hx
          exact simChall_inv_gen (sendC := fun ep mb => Thm1.simSend (fun _ => none) none P ep mb r) hInv x hx)
        heqCt t v hv)
    (fun _ _ _ => rfl) A q ((makesAtMostQueries_iff_isGameQuery A q).mp hq) hqK]
  unfold Thm1.challSim Thm1.simRun; simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => ?_; rw [StateT.run', map_eq_bind_pure_comp, bind_assoc]; rfl

/-- When `A` makes at most `q ≤ K` game queries, `(privRedBProg K Δ qep i).eval (fun _ => A) ()` equals `ThmB.privRedB Δ qep i blank A`. -/
theorem privRedBProg_eval [DecidableEq Msg] [DecidableEq C] (K Δ qep i : ℕ)
    (heqCt : eqCt = (· == ·)) (A : Adversary StD Msg Coins C) (q : ℕ)
    (hq : MakesAtMostQueries A q) (hqK : q ≤ K) :
    (withSM privRedBProg K Δ qep i).eval (fun _ => A) () = ThmB.privRedB Δ qep i blank A := by
  let so := ThmB.simImpl (St := StD) (Coins := Coins) (C := C)
    Δ qep (fun t => if t < i then some blank else none) (some (i, blank))
  rw [simProg_eval_core (I := SIface) (C_ := SCodec) K (withSM simInitC) (withSM simHandleC K Δ qep (some i))
    _ (fun s₁ b' => pure (s₁.b == b')) so simInitC_eval (fun _ => rfl) (fun _ => rfl)
    (simImplB_clearComp Δ qep i)
    (fun m t v hv =>
      simHandleC_step_clearComp K Δ qep m (some i) so (simImplB_clearComp Δ qep i)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (handlerImpl_simHandleC_ch_some K Δ qep i)
        (fun st P m₀ m₁ r hInv x hx => by
          simp only [so, simImplB_ch, ThmB.simChall, StateT.run_bind, StateT.run_get, pure_bind] at hx
          exact simChall_inv_gen
            (sendC := fun ep mb => ThmB.simSend (fun t => if t < i then some blank else none) (some (i, blank)) P ep mb r)
            hInv x hx)
        heqCt t v hv)
    (fun s b' _ => by
      simp [Comp.eval, boolEq_eval, mB, mirrorDec, gsDec,
        Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ])
    A q ((makesAtMostQueries_iff_isGameQuery A q).mp hq) hqK]
  unfold ThmB.privRedB ThmB.simRun; simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  rw [StateT.run', map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr_of_mem_support'
    ((simulateQ so A).run ({ st := fun _ => (), b } : Mir)) fun ⟨b', s₁⟩ hr => ?_
  have hb : s₁.b = b := simulateQ_simImplB_b (blank := blank) Δ qep i A
    ({ st := fun _ => (), b } : Mir) (b', s₁) hr
  simp [mirrorClearComp, hb]

/-! ## Query and cost bounds -/

@[simp] theorem simSendC_queries (realEpoch : Option ℕ) {Γ} (p : Expr OO Γ .bool)
    (ep : Expr OO Γ .nat) (mb : Expr OO Γ (.base .msg)) (r : Expr OO Γ (.opt (.base .coins))) :
    (withSM simSendC realEpoch p ep mb r).queries (fun _ => 1) (fun _ => 0) = 1 := by
  cases realEpoch <;> simp [simSendC, Comp.queries]

@[simp] theorem simHandleC_queries (K Δ qep : ℕ) (realEpoch : Option ℕ) :
    (withSM simHandleC K Δ qep realEpoch).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simHandleC, simTransmitC, simChallC, simDeliverC, simInjectC, simCorrC, Comp.queries]

@[simp] theorem simInitC_queries : (withSM simInitC).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [simInitC, Comp.queries]

@[simp] theorem challSimProg_totalQueries (K Δ qep q : ℕ) :
    (withSM challSimProg K Δ qep).totalQueries (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, challSimProg, Comp.queries]

@[simp] theorem privRedBProg_totalQueries (K Δ qep i q : ℕ) :
    (withSM privRedBProg K Δ qep i).totalQueries (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, privRedBProg, Comp.queries]

theorem simInitC_cost : (withSM simInitC).cost = 39 := by
  simp [simInitC, mMk, smIface, smSamplers, Comp.cost, Expr.cost, Expr.v0, bits]

end SimProg

end CryptoGames.SM

