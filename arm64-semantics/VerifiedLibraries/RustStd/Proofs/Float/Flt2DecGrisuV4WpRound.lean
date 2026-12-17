/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Pure
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common

/-!
# Grisu3 V4 WP Proofs: Exits & `round_and_weed` Loops
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4WpRound`)

Proves `wpBlockTerm` correctness for the exit blocks (`B51`, `B53`, `B54`),
integral `round_and_weed` (`B19..B29`, `B44..B47`), and fractional
`round_and_weed` (`B33..B43`, `B48..B50`, `B52`) of `grisu_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep ProofLib
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd.Pure.Float

public section

/-- Postcondition passed to `wpBlockTerm` for `grisu_l2`. -/
@[expose] def grisuWpPost (ab : AllocaId → BitVec 64)
    (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded)
    (bufLen : Nat) (sretInit : List (BitVec 8))
    (res : Option (List Nat × Int)) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes grisu_l2.allocas ab ∗
      (⌜rets = []⌝ ∗
       grisuDecodedOwn decPtr ddq d ∗
       grisuOptOutOwn sretPtr bufPtr bufLen sretInit res))

/-- Frame during `round_and_weed`: `rev` digits precede the current `last` digit at `bufPtr + rev.length`. -/
@[expose] def grisuWeedFrame (scratchFrame : SepProp)
    (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded)
    (bufLen : Nat) (sretInit : List (BitVec 8)) (rev : List Nat) (last : Nat) : SepProp :=
  ptsTo sretPtr .full sretInit ∗
  grisuDecodedOwn decPtr ddq d ∗
  ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
  ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
  scratchFrame

/-- Frame during digit-generation loops: `rev` digits have been written so far. -/
@[expose] def grisuLoopFrame (scratchFrame : SepProp)
    (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded)
    (bufLen : Nat) (sretInit : List (BitVec 8)) (rev : List Nat) : SepProp :=
  ptsTo sretPtr .full sretInit ∗
  grisuDecodedOwn decPtr ddq d ∗
  ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 rev.length) (bufLen - rev.length) ∗
  scratchFrame

end

private theorem bupd_sepConj2 {A B A' B' : SepProp}
    (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') : A ∗ B ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj A' B')

private theorem wpBlockTerm_eq_args {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {P : SepProp} {Q1 Q2 : List Val → SepProp} {bid : BlockId} {args args' : List Val}
    (hp : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab Q1 Q2 (fun out _ => onExit out) bid args')
    (h : args = args') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab Q1 Q2 (fun out _ => onExit out) bid args := by
  rwa [h]

private theorem wpTerm_condBr_true_direct {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = true)
    (h : P ⊢ jump tId (envGetList env tArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_true_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P _ hc rfl h

private theorem wpTerm_condBr_false_direct {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = false)
    (h : P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_false_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P _ hc rfl h

private theorem writeSlice_sret_none {sretInit : List (BitVec 8)} :
    AtomSep.Pure.writeSlice sretInit 0 (Arm64.leBytes64 0#64) =
      Arm64.leBytes64 0#64 ++ sretInit.drop 8 := by
  unfold AtomSep.Pure.writeSlice
  have h8 : (Arm64.leBytes64 0#64).length = 8 := rfl
  simp [h8]

private theorem writeSlice_sret_some_clean {sretInit : List (BitVec 8)}
    (bufPtr len64 : BitVec 64) (exp16 : BitVec 16) (h24 : sretInit.length = 24) :
    let s1 := AtomSep.Pure.writeSlice sretInit 0 (Arm64.leBytes64 bufPtr)
    let s2 := AtomSep.Pure.writeSlice s1 8 (Arm64.leBytes64 len64)
    let s3 := AtomSep.Pure.writeSlice s2 16 (Arm64.leBytes16 exp16)
    s1.length = 24 ∧ s2.length = 24 ∧
    s3 = Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64 ++
      Arm64.leBytes16 exp16 ++ sretInit.drop 18 := by
  have h8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => rfl
  have h1 : (AtomSep.Pure.writeSlice sretInit 0 (Arm64.leBytes64 bufPtr)).length = 24 := by
    unfold AtomSep.Pure.writeSlice; simp [h8, h24]
  have h2 : (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice sretInit 0 (Arm64.leBytes64 bufPtr))
      8 (Arm64.leBytes64 len64)).length = 24 := by
    unfold AtomSep.Pure.writeSlice; simp [h8, h24]
  refine ⟨h1, h2, ?_⟩
  unfold AtomSep.Pure.writeSlice
  have h2l : (Arm64.leBytes16 exp16).length = 2 := rfl
  simp only [h8, h2l, List.take_zero, List.nil_append, Nat.zero_add]
  have hs1 : (Arm64.leBytes64 bufPtr ++ sretInit.drop 8).take 8 = Arm64.leBytes64 bufPtr := by
    rw [List.take_append_of_le_length (by simp [h8]), List.take_of_length_le (by simp [h8])]
  have hd1 : (Arm64.leBytes64 bufPtr ++ sretInit.drop 8).drop (8 + 8) = sretInit.drop 16 := by
    rw [List.drop_append, h8 bufPtr, List.drop_of_length_le (by simp [h8]), List.nil_append, List.drop_drop]
  rw [hs1, hd1]
  have hs2 : ((Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64) ++ sretInit.drop 16).take 16 =
      Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64 := by
    have h16 : (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64).length = 16 := by simp [h8]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd2 : ((Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64) ++ sretInit.drop 16).drop (16 + 2) =
      sretInit.drop 18 := by
    have h16 : (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 len64).length = 16 := by simp [h8]
    rw [List.drop_append, h16, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
  rw [hs2, hd2]

private theorem bv64_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem ule_true_of_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≤ b) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true := by
  rw [bv64_ule_iff ha hb]; simp [h]

private theorem ule_false_of_gt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : ¬ a ≤ b) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false := by
  rw [bv64_ule_iff ha hb]; simp [h]

private theorem bv64_or_zero_left (x : BitVec 64) : (0#64 : BitVec 64) ||| x = x :=
  BitVec.zero_or

local macro "v4_to_term" : tactic =>
  `(tactic| (v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_))

section RoundProofs

variable (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
  (onExit : ProcessOutcome → Prop) (scratchFrame : SepProp)
  (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded)
  (bufLen : Nat) (sretInit : List (BitVec 8))

/-! ## 1. Exit Blocks (`B54`, `B51`, `B53`) -/

private theorem grisu_blk54_ok {res : Option (List Nat × Int)} {P : SepProp}
    (hP : P ⊢ grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 54 [] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 54 _ _ rfl _ ?_
  v4_to_term
  refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_
  exact hP

private theorem grisu_blk51_ok {rev : List Nat} {last : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64) :
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit none)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit none)
        (fun out _ => onExit out) 51 [.int .w64 sretPtr] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 51 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm)
    (wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr sretInit 0
      (by v4_eval_simp; simp) (by simp [MemW.bytes, hsret_len]) ?_)
  v4_norm_args; rw [encodeLE_w64_int64, writeSlice_sret_none]
  v4_to_term
  refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
  v4_norm_args
  refine grisu_blk54_ok envCtx cfg ab onExit sretPtr decPtr bufPtr ddq d bufLen sretInit ?_
  unfold grisuWpPost grisuOptOutOwn
  have hbuf := ptsTo_digits_uninit_reclaim (bufPtr := bufPtr) (bufLen := bufLen) (rev := rev) (last := last) hle (by omega)
  refine Entails.trans (by sep_perm :
      ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
        (grisuDecodedOwn decPtr ddq d ∗ ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
         scratchFrame) ⊢
      scratchFrame ∗
        ((ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1))) ∗
         (ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
          grisuDecodedOwn decPtr ddq d))) ?_
  refine Entails.trans (bupd_sepConj2 hScratch (bupd_sepConj2 hbuf (bupd_intro _))) (bupd_mono ?_)
  refine Entails.trans (by sep_perm :
      allocaRes grisu_l2.allocas ab ∗ (ptsToUninit bufPtr bufLen ∗
        (ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
         grisuDecodedOwn decPtr ddq d)) ⊢
      allocaRes grisu_l2.allocas ab ∗
        (grisuDecodedOwn decPtr ddq d ∗
         (ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
          ptsToUninit bufPtr bufLen))) ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl)

private theorem grisu_blk53_ok {rev : List Nat} {last : Nat} {exp : Int}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit (some ((last :: rev).reverse, exp)))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit (some ((last :: rev).reverse, exp)))
        (fun out _ => onExit out) 53
        [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 (rev.length + 1))] := by
  have hs := writeSlice_sret_some_clean bufPtr (BitVec.ofNat 64 (rev.length + 1)) (BitVec.ofInt 16 exp) hsret_len
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 53 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm)
    (wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr sretInit 0
      (by v4_eval_simp; simp) (by simp [MemW.bytes, hsret_len]) ?_)
  v4_norm_args; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr _ 8
    (by v4_eval_simp) (by dsimp only at hs; simp [MemW.bytes, hs.1]) ?_
  v4_norm_args; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_cons_store_slice_erased _ _ _ _ .w16 _ _ _ _ _ _ sretPtr _ 16
    (by v4_eval_simp) (by dsimp only at hs; simp [MemW.bytes, hs.2.1]) ?_
  v4_norm_args; rw [encodeLE_w16_int16, hexp64, hs.2.2]
  v4_to_term
  refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
  v4_norm_args
  refine grisu_blk54_ok envCtx cfg ab onExit sretPtr decPtr bufPtr ddq d bufLen sretInit ?_
  unfold grisuWpPost grisuOptOutOwn
  have hlen_ds : (last :: rev).reverse.length = rev.length + 1 := by simp
  simp only [hlen_ds]
  let sretPost := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 (rev.length + 1)) ++
    leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18
  refine Entails.trans (by sep_perm :
      ptsTo sretPtr .full sretPost ∗
        (grisuDecodedOwn decPtr ddq d ∗ ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)] ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
         scratchFrame) ⊢
      scratchFrame ∗
        ((ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last + 48)]) ∗
         (grisuDecodedOwn decPtr ddq d ∗ ptsTo sretPtr .full sretPost ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (ptsTo_digits_append (by omega)))) ?_
  refine Entails.trans (bupd_sepConj2 hScratch (bupd_intro _)) (bupd_mono ?_)
  refine Entails.trans (by sep_perm :
      allocaRes grisu_l2.allocas ab ∗ (ptsTo bufPtr .full (digitsToAscii (last :: rev).reverse) ∗
        (grisuDecodedOwn decPtr ddq d ∗ ptsTo sretPtr .full sretPost ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)))) ⊢
      allocaRes grisu_l2.allocas ab ∗
        (grisuDecodedOwn decPtr ddq d ∗
         (ptsTo sretPtr .full sretPost ∗
          ptsTo bufPtr .full (digitsToAscii (last :: rev).reverse) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1))))) ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left trivial
    (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hexp_lo, hexp_hi⟩ Entails.rfl)))

/-! ## 2. Integral `round_and_weed` (`B45..B47`, `B25..B29`, `B44`, `B21..B24`, `B20`, `B19`) -/

private theorem grisu_blk45_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (hthr_ge : 4 ≤ thr) (hthr_lt : thr < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none))
        (fun out _ => onExit out) 45
        [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 rev.length), .int .w64 (BitVec.ofNat 64 thr),
         .int .w64 (BitVec.ofNat 64 plus1w)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 45 _ _ rfl _ ?_
  v4_to_term
  by_cases h2 : plus1w < 2
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt (by decide)]; simp [h2]) ?_
    v4_norm_args
    simp only [show ¬ (2 ≤ plus1w ∧ plus1w + 4 ≤ thr) by omega, ↓reduceIte]
    exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt (by decide)]; simp [h2]) ?_
    v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 46 _ _ rfl _ ?_
    v4_to_term
    have hsub4 : BitVec.ofNat 64 thr - 0x4#64 = BitVec.ofNat 64 (thr - 4) :=
      bv64_sub_ofNat hthr_ge hthr_lt
    by_cases h4 : thr - 4 < plus1w
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hsub4, bv64_ult_iff (by omega) hpw_lt]; simp [h4]) ?_
      v4_norm_args
      simp only [show ¬ (2 ≤ plus1w ∧ plus1w + 4 ≤ thr) by omega, ↓reduceIte]
      exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hsub4, bv64_ult_iff (by omega) hpw_lt]; simp [h4]) ?_
      v4_norm_args
      rw [show (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none) =
            some ((last :: rev).reverse, exp) by split <;> (try rfl); omega]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 47 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      v4_norm_args; rw [bv64_add_ofNat (by omega)]
      exact grisu_blk53_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64

private theorem grisu_blk26_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr plus1vDown tenKappa_e : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (hthr_ge : 4 ≤ thr) (hthr_lt : thr < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr) (hdown_lt : plus1vDown < 2 ^ 64) (hpw_lt_down : plus1w < plus1vDown)
    (htk_lt : tenKappa_e < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let cond : BitVec 64 := if tenKappa_e ≤ thr - plus1w then 0#64 else 1#64
    let res :=
      if plus1w < plus1vDown ∧ thr - plus1w ≥ tenKappa_e ∧
          (plus1w + tenKappa_e < plus1vDown ∨
           plus1vDown - plus1w ≥ plus1w + tenKappa_e - plus1vDown) then none
      else if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 26
        [.int .w64 bufPtr, .int .w64 cond, .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 (plus1vDown - plus1w)), .int .w64 (BitVec.ofNat 64 tenKappa_e),
         .int .w64 (BitVec.ofNat 64 rev.length), .int .w64 (BitVec.ofNat 64 plus1vDown),
         .int .w64 (BitVec.ofNat 64 thr), .int .w64 (BitVec.ofNat 64 plus1w)] := by
  intro cond res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 26 _ _ rfl _ ?_
  v4_to_term
  by_cases htk : tenKappa_e ≤ thr - plus1w
  · have hcond : cond = 0#64 := by dsimp [cond]; simp [htk]
    refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hcond]; decide) ?_
    v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 27 _ _ rfl _ ?_
    v4_to_term
    have hsum_lt : plus1w + tenKappa_e < 2 ^ 64 := by omega
    have hadd : BitVec.ofNat 64 plus1w + BitVec.ofNat 64 tenKappa_e = BitVec.ofNat 64 (plus1w + tenKappa_e) :=
      bv64_add_ofNat hsum_lt
    by_cases hlt1 : plus1w + tenKappa_e < plus1vDown
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hadd, bv64_ult_iff hsum_lt hdown_lt]; simp [hlt1]) ?_
      v4_norm_args
      have hres : res = none := by dsimp [res]; simp [hpw_lt_down, htk, hlt1]
      rw [hres]
      exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hadd, bv64_ult_iff hsum_lt hdown_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd, bv64_sub_ofNat (by omega) hsum_lt]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 28 _ _ rfl _ ?_
      v4_to_term
      by_cases hdiff : plus1vDown - plus1w < plus1w + tenKappa_e - plus1vDown
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        have hres : res = (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none) := by
          dsimp [res]; split <;> (try rfl); omega
        rw [hres]
        exact grisu_blk45_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hexp64
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 29 _ _ rfl _ ?_
        v4_to_term
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
        v4_norm_args
        have hres : res = none := by
          dsimp [res]; split <;> (try rfl); omega
        rw [hres]
        exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64
  · have hcond : cond = 1#64 := by dsimp [cond]; simp [htk]
    refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [hcond]; decide) ?_
    v4_norm_args
    have hres : res = (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [htk]
    rw [hres]
    exact grisu_blk45_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hexp64

private theorem grisu_blk25_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr plus1vDown tenKappa_e : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (hthr_ge : 4 ≤ thr) (hthr_lt : thr < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr) (hdown_lt : plus1vDown < 2 ^ 64) (htk_lt : tenKappa_e < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let cond : BitVec 64 := if tenKappa_e ≤ thr - plus1w then 0#64 else 1#64
    let res :=
      if plus1w < plus1vDown ∧ thr - plus1w ≥ tenKappa_e ∧
          (plus1w + tenKappa_e < plus1vDown ∨
           plus1vDown - plus1w ≥ plus1w + tenKappa_e - plus1vDown) then none
      else if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 25
        [.int .w64 bufPtr, .int .w64 cond, .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 tenKappa_e), .int .w64 (BitVec.ofNat 64 rev.length),
         .int .w64 (BitVec.ofNat 64 plus1vDown), .int .w64 (BitVec.ofNat 64 thr),
         .int .w64 (BitVec.ofNat 64 plus1w)] := by
  intro cond res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 25 _ _ rfl _ ?_
  v4_to_term
  by_cases hge : plus1vDown ≤ plus1w
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [bv64_ule_iff hdown_lt hpw_lt]; simp [hge]) ?_
    v4_norm_args
    have hres : res = (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [show ¬ (plus1w < plus1vDown) by omega]
    rw [hres]
    exact grisu_blk45_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hexp64
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [bv64_ule_iff hdown_lt hpw_lt]; simp [hge]) ?_
    v4_norm_args; rw [bv64_sub_ofNat (by omega) hdown_lt]
    exact grisu_blk26_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hpw_le_thr
      hdown_lt (by omega) htk_lt hexp64

private theorem grisu_blk44_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr plus1vDown tenKappa_e : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (hthr_ge : 4 ≤ thr) (hthr_lt : thr < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr) (htk_le : tenKappa_e ≤ thr - plus1w)
    (hdown_lt : plus1vDown < 2 ^ 64) (htk_lt : tenKappa_e < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let res :=
      if plus1w < plus1vDown ∧ thr - plus1w ≥ tenKappa_e ∧
          (plus1w + tenKappa_e < plus1vDown ∨
           plus1vDown - plus1w ≥ plus1w + tenKappa_e - plus1vDown) then none
      else if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 44
        [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 tenKappa_e), .int .w64 (BitVec.ofNat 64 rev.length),
         .int .w64 (BitVec.ofNat 64 plus1vDown), .int .w64 (BitVec.ofNat 64 plus1w),
         .int .w64 (BitVec.ofNat 64 thr)] := by
  intro res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 44 _ _ rfl _ ?_
  v4_to_term
  by_cases hlt : plus1w < plus1vDown
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt hdown_lt]; simp [hlt]) ?_
    v4_norm_args; rw [bv64_or_zero_left, bv64_sub_ofNat (by omega) hdown_lt]
    have hcond : (if tenKappa_e ≤ thr - plus1w then (0#64 : BitVec 64) else 1#64) = 0#64 := by
      simp [htk_le]
    have h26 := grisu_blk26_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      (rev := rev) (last := last) (exp := exp)
      (plus1w := plus1w) (thr := thr) (plus1vDown := plus1vDown) (tenKappa_e := tenKappa_e)
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hpw_le_thr
      hdown_lt hlt htk_lt hexp64
    dsimp only at h26; rw [hcond] at h26; exact h26
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt hdown_lt]; simp [hlt]) ?_
    v4_norm_args; rw [bv64_or_zero_left]
    have hres : res = (if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [hlt]
    rw [hres]
    exact grisu_blk45_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hexp64

private theorem grisu_scc0_ok (last : Nat) :
    ∀ {rev : List Nat} {exp : Int}
      {plus1w thr plus1vUp plus1vDown tenKappa_e : Nat} {exp64 : BitVec 64},
      (scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab) →
      sretInit.length = 24 →
      rev.length + 1 ≤ bufLen → bufLen < 2 ^ 64 →
      -32768 ≤ exp → exp < 32768 →
      exp64.truncate 16 = BitVec.ofInt 16 exp →
      last ≤ 9 → 0 < tenKappa_e → 4 ≤ thr → thr < 2 ^ 64 →
      plus1vUp + 2 = plus1vDown → plus1vDown < 2 ^ 64 →
      plus1w < plus1vUp → tenKappa_e ≤ thr - plus1w →
      thr ≤ last * tenKappa_e + plus1w →
      let res :=
        let (last', pw') := grisuRoundLoop thr plus1vUp tenKappa_e last plus1w
        if pw' < plus1vDown ∧ thr - pw' ≥ tenKappa_e ∧
           (pw' + tenKappa_e < plus1vDown ∨ plus1vDown - pw' ≥ pw' + tenKappa_e - plus1vDown) then none
        else if 2 ≤ pw' ∧ pw' + 4 ≤ thr then some ((last' :: rev).reverse, exp) else none
      grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
          (fun out _ => onExit out) 21
          [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 exp64,
           .int .w64 (BitVec.ofNat 64 (plus1vUp - plus1w)), .int .w64 (BitVec.ofNat 64 tenKappa_e),
           .int .w64 (BitVec.ofNat 64 rev.length), .int .w64 (BitVec.ofNat 64 plus1vDown),
           .int .w64 (BitVec.ofNat 64 (plus1w + tenKappa_e) - BitVec.ofNat 64 plus1vUp),
           .int .w64 (BitVec.ofNat 64 (thr - plus1w - tenKappa_e)),
           .int .w64 (BitVec.ofNat 64 plus1vUp), .int .w64 (BitVec.ofNat 64 plus1w),
           .int .w64 (BitVec.ofNat 64 thr), .int .w64 (BitVec.ofNat 64 (last + 48))] := by
  induction last with
  | zero =>
    intro rev exp plus1w thr plus1vUp plus1vDown tenKappa_e exp64 _ _ _ _ _ _ _ _ htk_pos _ _ _ _ _ htk_le hbound
    simp only [Nat.zero_mul, Nat.zero_add] at hbound; omega
  | succ last' ih =>
    intro rev exp plus1w thr plus1vUp plus1vDown tenKappa_e exp64
      hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64
      hlast9 htk_pos hthr_ge hthr_lt hup_down hdown_lt hpw_lt_up htk_le hbound
    intro res
    have hpw_le_thr : plus1w ≤ thr := by omega
    have hsum_le_thr : plus1w + tenKappa_e ≤ thr := by omega
    have hsum_lt : plus1w + tenKappa_e < 2 ^ 64 := by omega
    have hup_lt : plus1vUp < 2 ^ 64 := by omega
    have hpw_lt : plus1w < 2 ^ 64 := by omega
    have htk_lt : tenKappa_e < 2 ^ 64 := by omega
    have hadd_sum : BitVec.ofNat 64 plus1w + BitVec.ofNat 64 tenKappa_e = BitVec.ofNat 64 (plus1w + tenKappa_e) :=
      bv64_add_ofNat hsum_lt
    have hBlk23 :
        (plus1w + tenKappa_e < plus1vUp ∨ plus1vUp - plus1w ≥ plus1w + tenKappa_e - plus1vUp) →
        grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev (last' + 1) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
            (fun out _ => onExit out) 23
            [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 exp64,
             .int .w64 (BitVec.ofNat 64 (plus1vUp - plus1w)), .int .w64 (BitVec.ofNat 64 tenKappa_e),
             .int .w64 (BitVec.ofNat 64 rev.length), .int .w64 (BitVec.ofNat 64 plus1vDown),
             .int .w64 (BitVec.ofNat 64 (plus1w + tenKappa_e) - BitVec.ofNat 64 plus1vUp),
             .int .w64 (BitVec.ofNat 64 (thr - plus1w - tenKappa_e)),
             .int .w64 (BitVec.ofNat 64 plus1vUp), .int .w64 (BitVec.ofNat 64 thr),
             .int .w64 (BitVec.ofNat 64 (plus1w + tenKappa_e)),
             .int .w64 (BitVec.ofNat 64 (last' + 1 + 48))] := by
      intro hcond_step
      have hloop_eq : grisuRoundLoop thr plus1vUp tenKappa_e (last' + 1) plus1w =
          grisuRoundLoop thr plus1vUp tenKappa_e last' (plus1w + tenKappa_e) := by
        rw [grisuRoundLoop]
        simp only [hpw_lt_up, show thr - plus1w ≥ tenKappa_e by omega, hcond_step, and_self, ↓reduceIte]
      have hdec := bv64_trunc32_sub1_zext64 (n := last' + 1 + 48) (by omega) (by omega)
      have hdec_nat : last' + 1 + 48 - 1 = last' + 48 := by omega
      rw [hdec_nat] at hdec
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 23 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm)
        (wpOps_cons_store_full_erased _ _ _ _ .w8 _ _ _ _ _ _
          (bufPtr + BitVec.ofNat 64 rev.length) [BitVec.ofNat 8 (last' + 1 + 48)]
          (by v4_eval_simp) rfl ?_)
      v4_norm_args; rw [encodeLE_w8_int8, hdec.2]; v4_skip_pure
      refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm :
          _ ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last' + 48)] ⊢
          grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last') ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hge_up : plus1vUp ≤ plus1w + tenKappa_e
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [bv64_ule_iff hup_lt hsum_lt]; simp [hge_up]) ?_
        have hstop : grisuRoundLoop thr plus1vUp tenKappa_e last' (plus1w + tenKappa_e) =
            (last', plus1w + tenKappa_e) := by
          cases last' with
          | zero => rfl
          | succ _ => unfold grisuRoundLoop; simp [show ¬ (plus1w + tenKappa_e < plus1vUp) by omega]
        have hres : res =
            (if plus1w + tenKappa_e < plus1vDown ∧ thr - (plus1w + tenKappa_e) ≥ tenKappa_e ∧
                (plus1w + tenKappa_e + tenKappa_e < plus1vDown ∨
                 plus1vDown - (plus1w + tenKappa_e) ≥ plus1w + tenKappa_e + tenKappa_e - plus1vDown) then none
             else if 2 ≤ plus1w + tenKappa_e ∧ plus1w + tenKappa_e + 4 ≤ thr
             then some ((last' :: rev).reverse, exp) else none) := by
          dsimp [res]; rw [hloop_eq, hstop]
        rw [hres]
        refine wpBlockTerm_eq_args
          (grisu_blk25_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
            hScratch hsret_len hle h64 hexp_lo hexp_hi hsum_lt hthr_ge hthr_lt hsum_le_thr
            hdown_lt htk_lt hexp64)
          (by v4_eval_simp
              by_cases hc : tenKappa_e ≤ thr - (plus1w + tenKappa_e)
              · have hu := ule_true_of_le (a := tenKappa_e) (b := thr - plus1w - tenKappa_e) htk_lt (by omega) (by omega)
                simp [Val.asBool, hu, hc, Val.ty, Val.asInt]
              · have hu := ule_false_of_gt (a := tenKappa_e) (b := thr - plus1w - tenKappa_e) htk_lt (by omega) (by omega)
                simp [Val.asBool, hu, hc, Val.ty, Val.asInt])
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [bv64_ule_iff hup_lt hsum_lt]; simp [hge_up]) ?_
        v4_norm_args; rw [hdec.1]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 24 _ _ rfl _ ?_
        v4_to_term
        by_cases htk2 : tenKappa_e ≤ thr - (plus1w + tenKappa_e)
        · have hsub1 : BitVec.ofNat 64 (thr - plus1w - tenKappa_e) - BitVec.ofNat 64 tenKappa_e =
              BitVec.ofNat 64 (thr - (plus1w + tenKappa_e) - tenKappa_e) := by
            rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
          have hsub2 : BitVec.ofNat 64 (plus1vUp - plus1w) - BitVec.ofNat 64 tenKappa_e =
              BitVec.ofNat 64 (plus1vUp - (plus1w + tenKappa_e)) := by
            rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
          have hadd_eq : BitVec.ofNat 64 (plus1w + tenKappa_e) - BitVec.ofNat 64 plus1vUp +
              BitVec.ofNat 64 tenKappa_e =
              BitVec.ofNat 64 (plus1w + tenKappa_e + tenKappa_e) - BitVec.ofNat 64 plus1vUp := by
            rw [← bv64_add_ofNat (a := plus1w + tenKappa_e) (b := tenKappa_e) (by omega)]
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
          refine wpTerm_condBr_true_direct
            (by v4_eval_simp; rw [bv64_ule_iff htk_lt (by omega)]; simp [show tenKappa_e ≤ thr - plus1w - tenKappa_e by omega]) ?_
          v4_norm_args; rw [bv64_or_zero_left, bv64_or_zero_left, hsub1, hsub2, hadd_eq]
          have hres : res =
              (let (last'', pw') := grisuRoundLoop thr plus1vUp tenKappa_e last' (plus1w + tenKappa_e)
               if pw' < plus1vDown ∧ thr - pw' ≥ tenKappa_e ∧
                  (pw' + tenKappa_e < plus1vDown ∨ plus1vDown - pw' ≥ pw' + tenKappa_e - plus1vDown) then none
               else if 2 ≤ pw' ∧ pw' + 4 ≤ thr then some ((last'' :: rev).reverse, exp) else none) := by
            dsimp [res]; rw [hloop_eq]
          rw [hres]
          exact ih hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64
            (by omega) htk_pos hthr_ge hthr_lt hup_down hdown_lt (by omega) htk2
            (by have : (last' + 1) * tenKappa_e = last' * tenKappa_e + tenKappa_e := by rw [Nat.add_mul, Nat.one_mul]
                omega)
        · refine wpTerm_condBr_false_direct
            (by v4_eval_simp; rw [bv64_ule_iff htk_lt (by omega)]; simp [show ¬ (tenKappa_e ≤ thr - plus1w - tenKappa_e) by omega]) ?_
          v4_norm_args
          have hstop : grisuRoundLoop thr plus1vUp tenKappa_e last' (plus1w + tenKappa_e) =
              (last', plus1w + tenKappa_e) := by
            cases last' with
            | zero => rfl
            | succ _ => unfold grisuRoundLoop; simp [show ¬ (thr - (plus1w + tenKappa_e) ≥ tenKappa_e) by omega]
          have hres : res =
              (if plus1w + tenKappa_e < plus1vDown ∧ thr - (plus1w + tenKappa_e) ≥ tenKappa_e ∧
                  (plus1w + tenKappa_e + tenKappa_e < plus1vDown ∨
                   plus1vDown - (plus1w + tenKappa_e) ≥ plus1w + tenKappa_e + tenKappa_e - plus1vDown) then none
               else if 2 ≤ plus1w + tenKappa_e ∧ plus1w + tenKappa_e + 4 ≤ thr
               then some ((last' :: rev).reverse, exp) else none) := by
            dsimp [res]; rw [hloop_eq, hstop]
          rw [hres]
          exact wpBlockTerm_eq_args
            (grisu_blk25_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
              hScratch hsret_len hle h64 hexp_lo hexp_hi hsum_lt hthr_ge hthr_lt hsum_le_thr
              hdown_lt htk_lt hexp64)
            (by have hu := ule_false_of_gt (a := tenKappa_e) (b := thr - plus1w - tenKappa_e) htk_lt (by omega) (by omega)
                simp [Val.asBool, hu, htk2, Val.ty, Val.asInt])
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
    v4_to_term
    by_cases hlt1 : plus1w + tenKappa_e < plus1vUp
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hadd_sum, bv64_ult_iff hsum_lt hup_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd_sum]
      exact hBlk23 (Or.inl hlt1)
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hadd_sum, bv64_ult_iff hsum_lt hup_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd_sum]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 22 _ _ rfl _ ?_
      v4_to_term
      have hsub_up : BitVec.ofNat 64 (plus1w + tenKappa_e) - BitVec.ofNat 64 plus1vUp =
          BitVec.ofNat 64 (plus1w + tenKappa_e - plus1vUp) :=
        bv64_sub_ofNat (by omega) hsum_lt
      by_cases hdiff : plus1vUp - plus1w < plus1w + tenKappa_e - plus1vUp
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [hsub_up, bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        have hstop : grisuRoundLoop thr plus1vUp tenKappa_e (last' + 1) plus1w =
            (last' + 1, plus1w) := by
          rw [grisuRoundLoop]
          simp only [show ¬ (plus1w + tenKappa_e < plus1vUp ∨ plus1vUp - plus1w ≥ plus1w + tenKappa_e - plus1vUp) by omega,
            and_false, ↓reduceIte]
        have hres : res =
            (if plus1w < plus1vDown ∧ thr - plus1w ≥ tenKappa_e ∧
                (plus1w + tenKappa_e < plus1vDown ∨
                 plus1vDown - plus1w ≥ plus1w + tenKappa_e - plus1vDown) then none
             else if 2 ≤ plus1w ∧ plus1w + 4 ≤ thr then some (((last' + 1) :: rev).reverse, exp) else none) := by
          dsimp [res]; rw [hstop]
        rw [hres]
        exact grisu_blk44_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt hthr_ge hthr_lt hpw_le_thr
          htk_le hdown_lt htk_lt hexp64
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [hsub_up, bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        exact hBlk23 (Or.inr (by omega))

public theorem grisu_blk19_ok {rev : List Nat} {q : Nat} {exp : Int}
    {tenKappa e plus1 vF plus1rem delta1 plus1frac rShl : Nat}
    {vFhi v33 vFlo plusFhi plusFlo v24 exp64 : BitVec 64}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp)
    (hq9 : q ≤ 9) (he_lo : 32 ≤ e) (he_hi : e ≤ 60)
    (htk_pos : 1 ≤ tenKappa) (htk_le : tenKappa ≤ 10 ^ 9)
    (htke_lt : tenKappa * 2 ^ e < 2 ^ 64)
    (hvF_lt : vF + 1 < plus1) (hplus1_lt : plus1 < 2 ^ 64)
    (hdelta_ge : 4 ≤ delta1) (hdelta_lt : delta1 < 2 ^ 64) (hrem_lt : plus1rem < delta1)
    (hdown_lt : plus1 - vF + 1 < 2 ^ 64)
    (hbound : delta1 ≤ q * (tenKappa * 2 ^ e) + plus1rem)
    (hrem_eq : plus1rem = rShl + plus1frac)
    (hplusF : plusFlo + plusFhi = BitVec.ofNat 64 (plus1 - 1))
    (hvF_bv : vFlo + vFhi = BitVec.ofNat 64 vF)
    (hdelta_bv : v33 - v24 + BitVec.ofNat 64 plus1 + 1#64 = BitVec.ofNat 64 delta1) :
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev q ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuRoundAndWeed rev q exp plus1rem delta1 (plus1 - vF) (tenKappa * 2 ^ e) 1))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuRoundAndWeed rev q exp plus1rem delta1 (plus1 - vF) (tenKappa * 2 ^ e) 1))
        (fun out _ => onExit out) 19
        [.int .w64 vFhi, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 e),
         .int .w64 v33, .int .w64 vFlo, .int .w64 (BitVec.ofNat 64 vF),
         .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1frac),
         .int .w64 (BitVec.ofNat 64 rev.length), .int .w64 (BitVec.ofNat 64 plus1),
         .int .w64 plusFhi, .int .w64 plusFlo, .int .w64 v24,
         .int .w64 (BitVec.ofNat 64 delta1), .int .w64 (BitVec.ofNat 64 plus1rem),
         .int .w64 (BitVec.ofNat 64 (q + 48)), .int .w64 (BitVec.ofNat 64 tenKappa),
         .int .w64 (BitVec.ofNat 64 rShl), .int .w64 (BitVec.ofNat 64 (delta1 - plus1rem))] := by
  have hv24 : ((BitVec.ofNat 64 tenKappa).truncate 32).zeroExtend 64 = BitVec.ofNat 64 tenKappa := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : tenKappa < 2 ^ 64), Nat.mod_eq_of_lt (by omega : tenKappa < 2 ^ 32)]
  have he_mod : (BitVec.ofNat 64 e).toNat % 64 = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hv3 : ((BitVec.ofNat 64 tenKappa).truncate 32).zeroExtend 64 <<< ((BitVec.ofNat 64 e).toNat % 64) =
      BitVec.ofNat 64 (tenKappa * 2 ^ e) := by
    rw [hv24, he_mod]; exact bv64_shl_ofNat (by omega) (by omega)
  have hv2 : BitVec.ofNat 64 plus1 - BitVec.ofNat 64 vF = BitVec.ofNat 64 (plus1 - vF) :=
    bv64_sub_ofNat (by omega) hplus1_lt
  have hv5 : BitVec.ofNat 64 (plus1 - vF) - 0x1#64 = BitVec.ofNat 64 (plus1 - vF - 1) :=
    bv64_sub_ofNat (by omega) (by omega)
  have hv7 : BitVec.ofNat 64 (plus1 - vF) + 0x1#64 = BitVec.ofNat 64 (plus1 - vF + 1) :=
    bv64_add_ofNat hdown_lt
  have htk_pos_e : 0 < tenKappa * 2 ^ e := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 19 _ _ rfl _ ?_
  v4_to_term
  unfold grisuRoundAndWeed; dsimp only
  simp only [show 2 * 1 = 2 from rfl, show 4 * 1 = 4 from rfl]
  by_cases hgo : plus1rem < plus1 - vF - 1 ∧ tenKappa * 2 ^ e ≤ delta1 - plus1rem
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [hv3, hv2, hv5, bv64_ult_iff (by omega) (by omega),
            bv64_ule_iff htke_lt (by omega)]; simp [hgo.1, hgo.2]) ?_
    v4_norm_args; rw [hv3, hv2, hv5, hv7]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 20 _ _ rfl _ ?_
    v4_to_term
    have hrem_bv : BitVec.ofNat 64 plus1frac + BitVec.ofNat 64 rShl = BitVec.ofNat 64 plus1rem := by
      rw [bv64_add_ofNat (by omega), show plus1frac + rShl = plus1rem by omega]
    have hv11 : plusFlo + plusFhi - BitVec.ofNat 64 vF - BitVec.ofNat 64 plus1frac - BitVec.ofNat 64 rShl =
        BitVec.ofNat 64 (plus1 - vF - 1 - plus1rem) := by
      rw [hplusF]
      have h1 : BitVec.ofNat 64 (plus1 - 1) - BitVec.ofNat 64 vF = BitVec.ofNat 64 (plus1 - vF - 1) := by
        rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
      have h2 : BitVec.ofNat 64 (plus1 - vF - 1) - BitVec.ofNat 64 plus1frac - BitVec.ofNat 64 rShl =
          BitVec.ofNat 64 (plus1 - vF - 1) - (BitVec.ofNat 64 plus1frac + BitVec.ofNat 64 rShl) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      rw [h1, h2, hrem_bv, bv64_sub_ofNat (by omega) (by omega)]
    have hv13 : BitVec.ofNat 64 plus1frac + BitVec.ofNat 64 (tenKappa * 2 ^ e) + (vFlo + vFhi) -
        plusFlo - plusFhi + BitVec.ofNat 64 rShl =
        BitVec.ofNat 64 (plus1rem + tenKappa * 2 ^ e) - BitVec.ofNat 64 (plus1 - vF - 1) := by
      have hsub : ∀ x : BitVec 64, x - plusFlo - plusFhi = x - (plusFlo + plusFhi) := fun x => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      rw [hsub, hplusF, hvF_bv]
      have hv_eq : BitVec.ofNat 64 (plus1 - vF - 1) = BitVec.ofNat 64 (plus1 - 1) - BitVec.ofNat 64 vF := by
        rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
      rw [hv_eq, ← bv64_add_ofNat (a := plus1rem) (b := tenKappa * 2 ^ e) (by omega), ← hrem_bv]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hv17 : plusFlo + plusFhi + v33 - v24 - (BitVec.ofNat 64 plus1frac + BitVec.ofNat 64 (tenKappa * 2 ^ e)) -
        BitVec.ofNat 64 rShl + 0x2#64 =
        BitVec.ofNat 64 (delta1 - plus1rem - tenKappa * 2 ^ e) := by
      have hd_eq : plusFlo + plusFhi + v33 - v24 + 0x2#64 = BitVec.ofNat 64 delta1 := by
        have h1 : plusFlo + plusFhi + 1#64 = BitVec.ofNat 64 plus1 := by
          rw [hplusF, bv64_add_ofNat (by omega)]; congr 1; omega
        rw [← hdelta_bv, ← h1]
        rw [show (0x2#64 : BitVec 64) = 1#64 + 1#64 from rfl]
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      have h2 : ∀ x f tk r : BitVec 64, x - (f + tk) - r + 0x2#64 = (x + 0x2#64) - (f + r) - tk := fun _ _ _ _ => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      rw [h2 (plusFlo + plusFhi + v33 - v24), hd_eq, hrem_bv, bv64_sub_ofNat (by omega) hdelta_lt,
          bv64_sub_ofNat (by omega) (by omega)]
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    v4_norm_args; rw [hv11, hv13, hv17, bv64_or_zero_left]
    exact grisu_scc0_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit q
      hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64 hq9 htk_pos_e hdelta_ge hdelta_lt
      (by omega) hdown_lt hgo.1 hgo.2 hbound
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hv3, hv2, hv5, bv64_ult_iff (by omega) (by omega),
            bv64_ule_iff htke_lt (by omega)]
          by_cases h1 : plus1rem < plus1 - vF - 1
          · have h2 : ¬ (tenKappa * 2 ^ e ≤ delta1 - plus1rem) := fun hx => hgo ⟨h1, hx⟩
            simp [h1, h2]
          · simp [h1]) ?_
    have hstop : grisuRoundLoop delta1 (plus1 - vF - 1) (tenKappa * 2 ^ e) q plus1rem = (q, plus1rem) := by
      cases q with
      | zero => rfl
      | succ _ =>
        rw [grisuRoundLoop]
        simp only [show ¬ (plus1rem < plus1 - vF - 1 ∧ delta1 - plus1rem ≥ tenKappa * 2 ^ e ∧
            (plus1rem + tenKappa * 2 ^ e < plus1 - vF - 1 ∨
             plus1 - vF - 1 - plus1rem ≥ plus1rem + tenKappa * 2 ^ e - (plus1 - vF - 1))) by omega,
          ↓reduceIte]
    rw [hstop]
    exact wpBlockTerm_eq_args
      (grisu_blk25_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        (plus1w := plus1rem) (thr := delta1) (plus1vDown := plus1 - vF + 1) (tenKappa_e := tenKappa * 2 ^ e)
        hScratch hsret_len hle h64 hexp_lo hexp_hi (by omega) hdelta_ge hdelta_lt (by omega)
        hdown_lt htke_lt hexp64)
      (by v4_eval_simp; rw [hv3, hv2, hv7]
          by_cases hc : tenKappa * 2 ^ e ≤ delta1 - plus1rem
          · have hu := ule_true_of_le (a := tenKappa * 2 ^ e) (b := delta1 - plus1rem) htke_lt (by omega) hc
            simp [Val.asBool, hu, hc, Val.ty, Val.asInt]
          · have hu := ule_false_of_gt (a := tenKappa * 2 ^ e) (b := delta1 - plus1rem) htke_lt (by omega) hc
            simp [Val.asBool, hu, hc, Val.ty, Val.asInt])

/-! ## 3. Fractional `round_and_weed` (`B49..B50`, `B52`, `B39..B43`, `B48`, `B35..B38`, `B34`, `B33`) -/

private theorem grisu_blk49_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr10 ulp : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (h40 : 40 * ulp ≤ thr10) (hthr_lt : thr10 < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let res :=
      if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
      then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 49
        [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr, .int .w64 sretPtr,
         .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1w), .int .w64 (BitVec.ofNat 64 ulp),
         .int .w64 (BitVec.ofNat 64 (5 * ulp)), .int .w64 (BitVec.ofNat 64 thr10)] := by
  intro res
  have hshl2 : BitVec.ofNat 64 (5 * ulp) <<< 2 = BitVec.ofNat 64 (20 * ulp) := by
    rw [bv64_shl_ofNat (by omega) (by decide)]; congr 1; omega
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 49 _ _ rfl _ ?_
  v4_to_term
  by_cases h20 : plus1w < 20 * ulp
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [hshl2, bv64_ult_iff hpw_lt (by omega)]; simp [h20]) ?_
    v4_norm_args
    have hres : res = none := by dsimp [res]; simp [show ¬ (2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10) by omega]
    rw [hres]
    exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hshl2, bv64_ult_iff hpw_lt (by omega)]; simp [h20]) ?_
    v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 50 _ _ rfl _ ?_
    v4_to_term
    have hsub40 : BitVec.ofNat 64 thr10 + BitVec.ofNat 64 ulp * 0xffffffffffffffd8#64 =
        BitVec.ofNat 64 (thr10 - 40 * ulp) := by
      have hm40 : (0xffffffffffffffd8#64 : BitVec 64) = -BitVec.ofNat 64 40 := by decide
      rw [hm40, BitVec.mul_neg, ← BitVec.sub_eq_add_neg,
        bv64_mul_ofNat (by omega) (by decide), show ulp * 40 = 40 * ulp by omega,
        bv64_sub_ofNat h40 hthr_lt]
    by_cases h4 : plus1w ≤ thr10 - 40 * ulp
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hsub40, bv64_ule_iff hpw_lt (by omega)]; simp [h4]) ?_
      v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 52 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      v4_norm_args; rw [bv64_add_ofNat (by omega)]
      have hres : res = some ((last :: rev).reverse, exp) := by
        dsimp [res]; simp [show 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10 by omega]
      rw [hres]
      exact grisu_blk53_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hsub40, bv64_ule_iff hpw_lt (by omega)]; simp [h4]) ?_
      v4_norm_args
      have hres : res = none := by
        dsimp [res]; simp [show ¬ (2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10) by omega]
      rw [hres]
      exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64

private theorem grisu_blk40_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr10 plus1vDown twoE ulp : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (h40 : 40 * ulp ≤ thr10) (hthr_lt : thr10 < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr10) (hdown_lt : plus1vDown < 2 ^ 64) (hpw_lt_down : plus1w < plus1vDown)
    (h2e_lt : twoE < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let cond : BitVec 64 := if twoE ≤ thr10 - plus1w then 0#64 else 1#64
    let res :=
      if plus1w < plus1vDown ∧ thr10 - plus1w ≥ twoE ∧
          (plus1w + twoE < plus1vDown ∨ plus1vDown - plus1w ≥ plus1w + twoE - plus1vDown) then none
      else if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
      then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 40
        [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr, .int .w64 cond,
         .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1w),
         .int .w64 (BitVec.ofNat 64 twoE), .int .w64 (BitVec.ofNat 64 plus1vDown),
         .int .w64 (BitVec.ofNat 64 (plus1vDown - plus1w)), .int .w64 (BitVec.ofNat 64 ulp),
         .int .w64 (BitVec.ofNat 64 (5 * ulp)), .int .w64 (BitVec.ofNat 64 thr10)] := by
  intro cond res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 40 _ _ rfl _ ?_
  v4_to_term
  by_cases htk : twoE ≤ thr10 - plus1w
  · have hcond : cond = 0#64 := by dsimp [cond]; simp [htk]
    refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hcond]; decide) ?_
    v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 41 _ _ rfl _ ?_
    v4_to_term
    have hsum_lt : plus1w + twoE < 2 ^ 64 := by omega
    have hadd : BitVec.ofNat 64 plus1w + BitVec.ofNat 64 twoE = BitVec.ofNat 64 (plus1w + twoE) :=
      bv64_add_ofNat hsum_lt
    by_cases hlt1 : plus1w + twoE < plus1vDown
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hadd, bv64_ult_iff hsum_lt hdown_lt]; simp [hlt1]) ?_
      v4_norm_args
      have hres : res = none := by dsimp [res]; simp [hpw_lt_down, htk, hlt1]
      rw [hres]
      exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hle h64
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hadd, bv64_ult_iff hsum_lt hdown_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd, bv64_sub_ofNat (by omega) hsum_lt]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 42 _ _ rfl _ ?_
      v4_to_term
      by_cases hdiff : plus1vDown - plus1w < plus1w + twoE - plus1vDown
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        have hres : res = (if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
            then some ((last :: rev).reverse, exp) else none) := by
          dsimp [res]; split <;> (try rfl); omega
        rw [hres]
        exact grisu_blk49_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hexp64
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 43 _ _ rfl _ ?_
        v4_to_term
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
        v4_norm_args
        have hres : res = none := by
          dsimp [res]; split <;> (try rfl); omega
        rw [hres]
        exact grisu_blk51_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64
  · have hcond : cond = 1#64 := by dsimp [cond]; simp [htk]
    refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [hcond]; decide) ?_
    v4_norm_args
    have hres : res = (if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
        then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [htk]
    rw [hres]
    exact grisu_blk49_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hexp64

private theorem grisu_blk39_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr10 plus1vDown twoE ulp : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (h40 : 40 * ulp ≤ thr10) (hthr_lt : thr10 < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr10) (hdown_lt : plus1vDown < 2 ^ 64) (h2e_lt : twoE < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let cond : BitVec 64 := if twoE ≤ thr10 - plus1w then 0#64 else 1#64
    let res :=
      if plus1w < plus1vDown ∧ thr10 - plus1w ≥ twoE ∧
          (plus1w + twoE < plus1vDown ∨ plus1vDown - plus1w ≥ plus1w + twoE - plus1vDown) then none
      else if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
      then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 39
        [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr, .int .w64 cond,
         .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1w),
         .int .w64 (BitVec.ofNat 64 twoE), .int .w64 (BitVec.ofNat 64 plus1vDown),
         .int .w64 (BitVec.ofNat 64 ulp), .int .w64 (BitVec.ofNat 64 (5 * ulp)),
         .int .w64 (BitVec.ofNat 64 thr10)] := by
  intro cond res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 39 _ _ rfl _ ?_
  v4_to_term
  by_cases hge : plus1vDown ≤ plus1w
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [bv64_ule_iff hdown_lt hpw_lt]; simp [hge]) ?_
    v4_norm_args
    have hres : res = (if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
        then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [show ¬ (plus1w < plus1vDown) by omega]
    rw [hres]
    exact grisu_blk49_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hexp64
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [bv64_ule_iff hdown_lt hpw_lt]; simp [hge]) ?_
    v4_norm_args; rw [bv64_sub_ofNat (by omega) hdown_lt]
    exact grisu_blk40_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hpw_le_thr
      hdown_lt (by omega) h2e_lt hexp64

private theorem grisu_blk48_ok {rev : List Nat} {last : Nat} {exp : Int}
    {plus1w thr10 plus1vDown twoE ulp : Nat}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hpw_lt : plus1w < 2 ^ 64) (h40 : 40 * ulp ≤ thr10) (hthr_lt : thr10 < 2 ^ 64)
    (hpw_le_thr : plus1w ≤ thr10) (htk_le : twoE ≤ thr10 - plus1w)
    (hdown_lt : plus1vDown < 2 ^ 64) (h2e_lt : twoE < 2 ^ 64)
    {exp64 : BitVec 64} (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp) :
    let res :=
      if plus1w < plus1vDown ∧ thr10 - plus1w ≥ twoE ∧
          (plus1w + twoE < plus1vDown ∨ plus1vDown - plus1w ≥ plus1w + twoE - plus1vDown) then none
      else if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
      then some ((last :: rev).reverse, exp) else none
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
        (fun out _ => onExit out) 48
        [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr,
         .int .w64 (BitVec.ofNat 64 plus1w), .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 twoE), .int .w64 (BitVec.ofNat 64 plus1vDown),
         .int .w64 (BitVec.ofNat 64 ulp), .int .w64 (BitVec.ofNat 64 (5 * ulp)),
         .int .w64 (BitVec.ofNat 64 thr10)] := by
  intro res
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 48 _ _ rfl _ ?_
  v4_to_term
  by_cases hlt : plus1w < plus1vDown
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt hdown_lt]; simp [hlt]) ?_
    v4_norm_args; rw [bv64_or_zero_left, bv64_sub_ofNat (by omega) hdown_lt]
    have hcond : (if twoE ≤ thr10 - plus1w then (0#64 : BitVec 64) else 1#64) = 0#64 := by
      simp [htk_le]
    have h40ok := grisu_blk40_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      (rev := rev) (last := last) (exp := exp)
      (plus1w := plus1w) (thr10 := thr10) (plus1vDown := plus1vDown) (twoE := twoE) (ulp := ulp)
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hpw_le_thr
      hdown_lt hlt h2e_lt hexp64
    dsimp only at h40ok; rw [hcond] at h40ok; exact h40ok
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [bv64_ult_iff hpw_lt hdown_lt]; simp [hlt]) ?_
    v4_norm_args; rw [bv64_or_zero_left]
    have hres : res = (if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
        then some ((last :: rev).reverse, exp) else none) := by
      dsimp [res]; simp [hlt]
    rw [hres]
    exact grisu_blk49_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hexp64

private theorem grisu_scc1_ok (last : Nat) :
    ∀ {rev : List Nat} {exp : Int}
      {plus1w thr10 plus1vUp plus1vDown twoE ulp : Nat} {exp64 : BitVec 64},
      (scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab) →
      sretInit.length = 24 →
      rev.length + 1 ≤ bufLen → bufLen < 2 ^ 64 →
      -32768 ≤ exp → exp < 32768 →
      exp64.truncate 16 = BitVec.ofInt 16 exp →
      last ≤ 9 → 0 < twoE → 40 * ulp ≤ thr10 → thr10 < 2 ^ 64 →
      plus1vUp + 20 * ulp = plus1vDown → plus1vDown < 2 ^ 64 →
      plus1w < plus1vUp → twoE ≤ thr10 - plus1w →
      thr10 ≤ last * twoE + plus1w →
      let res :=
        let (last', pw') := grisuRoundLoop thr10 plus1vUp twoE last plus1w
        if pw' < plus1vDown ∧ thr10 - pw' ≥ twoE ∧
           (pw' + twoE < plus1vDown ∨ plus1vDown - pw' ≥ pw' + twoE - plus1vDown) then none
        else if 2 * (ulp * 10) ≤ pw' ∧ pw' + 4 * (ulp * 10) ≤ thr10
        then some ((last' :: rev).reverse, exp) else none
      grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
          (fun out _ => onExit out) 35
          [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr,
           .int .w64 (BitVec.ofNat 64 twoE - BitVec.ofNat 64 plus1vUp),
           .int .w64 (BitVec.ofNat 64 (thr10 - plus1w - twoE)),
           .int .w64 (BitVec.ofNat 64 plus1w), .int .w64 sretPtr, .int .w64 exp64,
           .int .w64 (BitVec.ofNat 64 twoE), .int .w64 (BitVec.ofNat 64 plus1vDown),
           .int .w64 (BitVec.ofNat 64 plus1vUp), .int .w64 (BitVec.ofNat 64 ulp),
           .int .w64 (BitVec.ofNat 64 (5 * ulp)), .int .w64 (BitVec.ofNat 64 thr10),
           .int .w64 (BitVec.ofNat 64 (last + 48)),
           .int .w64 (BitVec.ofNat 64 (plus1vUp - plus1w))] := by
  induction last with
  | zero =>
    intro rev exp plus1w thr10 plus1vUp plus1vDown twoE ulp exp64 _ _ _ _ _ _ _ _ h2e_pos _ _ _ _ _ htk_le hbound
    simp only [Nat.zero_mul, Nat.zero_add] at hbound; omega
  | succ last' ih =>
    intro rev exp plus1w thr10 plus1vUp plus1vDown twoE ulp exp64
      hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64
      hlast9 h2e_pos h40 hthr_lt hup_down hdown_lt hpw_lt_up htk_le hbound
    intro res
    have hpw_le_thr : plus1w ≤ thr10 := by omega
    have hsum_le_thr : plus1w + twoE ≤ thr10 := by omega
    have hsum_lt : plus1w + twoE < 2 ^ 64 := by omega
    have hup_lt : plus1vUp < 2 ^ 64 := by omega
    have hpw_lt : plus1w < 2 ^ 64 := by omega
    have h2e_lt : twoE < 2 ^ 64 := by omega
    have hadd_sum : BitVec.ofNat 64 plus1w + BitVec.ofNat 64 twoE = BitVec.ofNat 64 (plus1w + twoE) :=
      bv64_add_ofNat hsum_lt
    have hBlk37 :
        (plus1w + twoE < plus1vUp ∨ plus1vUp - plus1w ≥ plus1w + twoE - plus1vUp) →
        grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev (last' + 1) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit res)
            (fun out _ => onExit out) 37
            [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 twoE - BitVec.ofNat 64 plus1vUp),
             .int .w64 (BitVec.ofNat 64 (thr10 - plus1w - twoE)),
             .int .w64 sretPtr, .int .w64 exp64,
             .int .w64 (BitVec.ofNat 64 (plus1w + twoE)),
             .int .w64 (BitVec.ofNat 64 twoE), .int .w64 (BitVec.ofNat 64 plus1vDown),
             .int .w64 (BitVec.ofNat 64 plus1vUp), .int .w64 (BitVec.ofNat 64 ulp),
             .int .w64 (BitVec.ofNat 64 (5 * ulp)), .int .w64 (BitVec.ofNat 64 thr10),
             .int .w64 (BitVec.ofNat 64 (last' + 1 + 48)),
             .int .w64 (BitVec.ofNat 64 (plus1vUp - plus1w))] := by
      intro hcond_step
      have hloop_eq : grisuRoundLoop thr10 plus1vUp twoE (last' + 1) plus1w =
          grisuRoundLoop thr10 plus1vUp twoE last' (plus1w + twoE) := by
        rw [grisuRoundLoop]
        simp only [hpw_lt_up, show thr10 - plus1w ≥ twoE by omega, hcond_step, and_self, ↓reduceIte]
      have hdec := bv64_trunc32_sub1_zext64 (n := last' + 1 + 48) (by omega) (by omega)
      have hdec_nat : last' + 1 + 48 - 1 = last' + 48 := by omega
      rw [hdec_nat] at hdec
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 37 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm)
        (wpOps_cons_store_full_erased _ _ _ _ .w8 _ _ _ _ _ _
          (bufPtr + BitVec.ofNat 64 rev.length) [BitVec.ofNat 8 (last' + 1 + 48)]
          (by v4_eval_simp) rfl ?_)
      v4_norm_args; rw [encodeLE_w8_int8, hdec.2]; v4_skip_pure
      refine wpOps_conseq (by unfold grisuWeedFrame; sep_perm :
          _ ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (last' + 48)] ⊢
          grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev last') ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hge_up : plus1vUp ≤ plus1w + twoE
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [bv64_ule_iff hup_lt hsum_lt]; simp [hge_up]) ?_
        have hstop : grisuRoundLoop thr10 plus1vUp twoE last' (plus1w + twoE) =
            (last', plus1w + twoE) := by
          cases last' with
          | zero => rfl
          | succ _ => unfold grisuRoundLoop; simp [show ¬ (plus1w + twoE < plus1vUp) by omega]
        have hres : res =
            (if plus1w + twoE < plus1vDown ∧ thr10 - (plus1w + twoE) ≥ twoE ∧
                (plus1w + twoE + twoE < plus1vDown ∨
                 plus1vDown - (plus1w + twoE) ≥ plus1w + twoE + twoE - plus1vDown) then none
             else if 2 * (ulp * 10) ≤ plus1w + twoE ∧ plus1w + twoE + 4 * (ulp * 10) ≤ thr10
             then some ((last' :: rev).reverse, exp) else none) := by
          dsimp [res]; rw [hloop_eq, hstop]
        rw [hres]
        refine wpBlockTerm_eq_args
          (grisu_blk39_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
            hScratch hsret_len hle h64 hexp_lo hexp_hi hsum_lt h40 hthr_lt hsum_le_thr
            hdown_lt h2e_lt hexp64)
          (by v4_eval_simp
              by_cases hc : twoE ≤ thr10 - (plus1w + twoE)
              · have hu := ule_true_of_le (a := twoE) (b := thr10 - plus1w - twoE) h2e_lt (by omega) (by omega)
                simp [Val.asBool, hu, hc, Val.ty, Val.asInt]
              · have hu := ule_false_of_gt (a := twoE) (b := thr10 - plus1w - twoE) h2e_lt (by omega) (by omega)
                simp [Val.asBool, hu, hc, Val.ty, Val.asInt])
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [bv64_ule_iff hup_lt hsum_lt]; simp [hge_up]) ?_
        v4_norm_args; rw [hdec.1]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 38 _ _ rfl _ ?_
        v4_to_term
        by_cases htk2 : twoE ≤ thr10 - (plus1w + twoE)
        · have hsub1 : BitVec.ofNat 64 (thr10 - plus1w - twoE) - BitVec.ofNat 64 twoE =
              BitVec.ofNat 64 (thr10 - (plus1w + twoE) - twoE) := by
            rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
          have hsub2 : BitVec.ofNat 64 (plus1vUp - plus1w) - BitVec.ofNat 64 twoE =
              BitVec.ofNat 64 (plus1vUp - (plus1w + twoE)) := by
            rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1; omega
          refine wpTerm_condBr_true_direct
            (by v4_eval_simp; rw [bv64_ule_iff h2e_lt (by omega)]; simp [show twoE ≤ thr10 - plus1w - twoE by omega]) ?_
          v4_norm_args; rw [bv64_or_zero_left, bv64_or_zero_left, hsub1, hsub2]
          have hres : res =
              (let (last'', pw') := grisuRoundLoop thr10 plus1vUp twoE last' (plus1w + twoE)
               if pw' < plus1vDown ∧ thr10 - pw' ≥ twoE ∧
                  (pw' + twoE < plus1vDown ∨ plus1vDown - pw' ≥ pw' + twoE - plus1vDown) then none
               else if 2 * (ulp * 10) ≤ pw' ∧ pw' + 4 * (ulp * 10) ≤ thr10
               then some ((last'' :: rev).reverse, exp) else none) := by
            dsimp [res]; rw [hloop_eq]
          rw [hres]
          exact ih hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64
            (by omega) h2e_pos h40 hthr_lt hup_down hdown_lt (by omega) htk2
            (by have : (last' + 1) * twoE = last' * twoE + twoE := by rw [Nat.add_mul, Nat.one_mul]
                omega)
        · refine wpTerm_condBr_false_direct
            (by v4_eval_simp; rw [bv64_ule_iff h2e_lt (by omega)]; simp [show ¬ (twoE ≤ thr10 - plus1w - twoE) by omega]) ?_
          v4_norm_args
          have hstop : grisuRoundLoop thr10 plus1vUp twoE last' (plus1w + twoE) =
              (last', plus1w + twoE) := by
            cases last' with
            | zero => rfl
            | succ _ => unfold grisuRoundLoop; simp [show ¬ (thr10 - (plus1w + twoE) ≥ twoE) by omega]
          have hres : res =
              (if plus1w + twoE < plus1vDown ∧ thr10 - (plus1w + twoE) ≥ twoE ∧
                  (plus1w + twoE + twoE < plus1vDown ∨
                   plus1vDown - (plus1w + twoE) ≥ plus1w + twoE + twoE - plus1vDown) then none
               else if 2 * (ulp * 10) ≤ plus1w + twoE ∧ plus1w + twoE + 4 * (ulp * 10) ≤ thr10
               then some ((last' :: rev).reverse, exp) else none) := by
            dsimp [res]; rw [hloop_eq, hstop]
          rw [hres]
          exact wpBlockTerm_eq_args
            (grisu_blk39_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
              hScratch hsret_len hle h64 hexp_lo hexp_hi hsum_lt h40 hthr_lt hsum_le_thr
              hdown_lt h2e_lt hexp64)
            (by have hu := ule_false_of_gt (a := twoE) (b := thr10 - plus1w - twoE) h2e_lt (by omega) (by omega)
                simp [Val.asBool, hu, htk2, Val.ty, Val.asInt])
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 35 _ _ rfl _ ?_
    v4_to_term
    by_cases hlt1 : plus1w + twoE < plus1vUp
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hadd_sum, bv64_ult_iff hsum_lt hup_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd_sum]
      exact hBlk37 (Or.inl hlt1)
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hadd_sum, bv64_ult_iff hsum_lt hup_lt]; simp [hlt1]) ?_
      v4_norm_args; rw [hadd_sum]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 36 _ _ rfl _ ?_
      v4_to_term
      have hv0 : BitVec.ofNat 64 twoE - BitVec.ofNat 64 plus1vUp + BitVec.ofNat 64 plus1w =
          BitVec.ofNat 64 (plus1w + twoE - plus1vUp) := by
        rw [← bv64_sub_ofNat (by omega) hsum_lt, ← bv64_add_ofNat hsum_lt]
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      by_cases hdiff : plus1vUp - plus1w < plus1w + twoE - plus1vUp
      · refine wpTerm_condBr_true_direct
          (by v4_eval_simp; rw [hv0, bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        have hstop : grisuRoundLoop thr10 plus1vUp twoE (last' + 1) plus1w =
            (last' + 1, plus1w) := by
          rw [grisuRoundLoop]
          simp only [show ¬ (plus1w + twoE < plus1vUp ∨ plus1vUp - plus1w ≥ plus1w + twoE - plus1vUp) by omega,
            and_false, ↓reduceIte]
        have hres : res =
            (if plus1w < plus1vDown ∧ thr10 - plus1w ≥ twoE ∧
                (plus1w + twoE < plus1vDown ∨ plus1vDown - plus1w ≥ plus1w + twoE - plus1vDown) then none
             else if 2 * (ulp * 10) ≤ plus1w ∧ plus1w + 4 * (ulp * 10) ≤ thr10
             then some (((last' + 1) :: rev).reverse, exp) else none) := by
          dsimp [res]; rw [hstop]
        rw [hres]
        exact grisu_blk48_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
          hScratch hsret_len hle h64 hexp_lo hexp_hi hpw_lt h40 hthr_lt hpw_le_thr
          htk_le hdown_lt h2e_lt hexp64
      · refine wpTerm_condBr_false_direct
          (by v4_eval_simp; rw [hv0, bv64_ult_iff (by omega) (by omega)]; simp [hdiff]) ?_
        v4_norm_args
        exact hBlk37 (Or.inr (by omega))

public theorem grisu_blk33_ok {rev : List Nat} {q : Nat} {exp : Int}
    {plus1 vF twoE ulp r thr : Nat} {exp64 : BitVec 64}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp)
    (hq9 : q ≤ 9) (h2e_pos : 0 < twoE) (h2e_lt : twoE < 2 ^ 64)
    (hvF_lt : vF + 1 < plus1) (hplus1_lt : plus1 < 2 ^ 64)
    (h4u : 4 * ulp ≤ thr) (hthr10_lt : thr * 10 < 2 ^ 64) (hr_lt : r < thr * 10)
    (hdown_lt : (plus1 - vF) * (ulp * 10) + ulp * 10 < 2 ^ 64)
    (hbound : thr * 10 ≤ q * twoE + r) :
    grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev q ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuRoundAndWeed rev q exp r (thr * 10) ((plus1 - vF) * (ulp * 10)) twoE (ulp * 10)))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuRoundAndWeed rev q exp r (thr * 10) ((plus1 - vF) * (ulp * 10)) twoE (ulp * 10)))
        (fun out _ => onExit out) 33
        [.int .w64 (BitVec.ofNat 64 rev.length), .int .w64 bufPtr,
         .int .w64 (BitVec.ofNat 64 thr), .int .w64 (BitVec.ofNat 64 (ulp * 10)),
         .int .w64 (BitVec.ofNat 64 vF), .int .w64 sretPtr, .int .w64 exp64,
         .int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 twoE),
         .int .w64 (BitVec.ofNat 64 plus1), .int .w64 (BitVec.ofNat 64 ulp),
         .int .w64 (BitVec.ofNat 64 (5 * ulp)), .int .w64 (BitVec.ofNat 64 (thr * 10)),
         .int .w64 (BitVec.ofNat 64 (q + 48)), .int .w64 (BitVec.ofNat 64 (thr * 10 - r))] := by
  have hulp10_le : ulp * 10 ≤ (plus1 - vF) * (ulp * 10) := by
    have : 1 * (ulp * 10) ≤ (plus1 - vF) * (ulp * 10) := Nat.mul_le_mul_right _ (by omega)
    simpa using this
  have hv0 : BitVec.ofNat 64 plus1 - BitVec.ofNat 64 vF = BitVec.ofNat 64 (plus1 - vF) :=
    bv64_sub_ofNat (by omega) hplus1_lt
  have hv2 : BitVec.ofNat 64 (ulp * 10) * BitVec.ofNat 64 (plus1 - vF) =
      BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10)) := by
    rw [bv64_mul_ofNat (by omega) (by omega), Nat.mul_comm]
  have hv7 : BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10)) - BitVec.ofNat 64 (ulp * 10) =
      BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10) - ulp * 10) :=
    bv64_sub_ofNat hulp10_le (by omega)
  have hv8 : BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10)) + BitVec.ofNat 64 (ulp * 10) =
      BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10) + ulp * 10) :=
    bv64_add_ofNat hdown_lt
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 33 _ _ rfl _ ?_
  v4_to_term
  unfold grisuRoundAndWeed; dsimp only
  by_cases hgo : r < (plus1 - vF) * (ulp * 10) - ulp * 10 ∧ twoE ≤ thr * 10 - r
  · have hv9 : BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10) - ulp * 10) - BitVec.ofNat 64 r =
        BitVec.ofNat 64 ((plus1 - vF) * (ulp * 10) - ulp * 10 - r) :=
      bv64_sub_ofNat (by omega) (by omega)
    refine wpTerm_condBr_true_direct
      (by v4_eval_simp; rw [hv0, hv2, hv7, bv64_ult_iff (by omega) (by omega),
            bv64_ule_iff h2e_lt (by omega)]; simp [hgo.1, hgo.2]) ?_
    v4_norm_args; rw [hv0, hv2, hv7, hv8, hv9]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 34 _ _ rfl _ ?_
    v4_to_term
    have hv5 : 0x0#64 - (BitVec.ofNat 64 twoE + BitVec.ofNat 64 r) + BitVec.ofNat 64 thr * 0xa#64 =
        BitVec.ofNat 64 (thr * 10 - r - twoE) := by
      rw [bv64_mul_ofNat (by omega) (by decide), bv64_add_ofNat (by omega),
          show (0x0#64 : BitVec 64) - BitVec.ofNat 64 (twoE + r) + BitVec.ofNat 64 (thr * 10) =
            BitVec.ofNat 64 (thr * 10) - BitVec.ofNat 64 (twoE + r) by
            simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl,
          bv64_sub_ofNat (by omega) hthr10_lt]
      congr 1; omega
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    v4_norm_args; rw [hv5, bv64_or_zero_left]
    exact grisu_scc1_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit q
      hScratch hsret_len hle h64 hexp_lo hexp_hi hexp64 hq9 h2e_pos (by omega) hthr10_lt
      (by omega) hdown_lt hgo.1 hgo.2 hbound
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hv0, hv2, hv7, bv64_ult_iff (by omega) (by omega),
            bv64_ule_iff h2e_lt (by omega)]
          by_cases h1 : r < (plus1 - vF) * (ulp * 10) - ulp * 10
          · have h2 : ¬ (twoE ≤ thr * 10 - r) := fun hx => hgo ⟨h1, hx⟩
            simp [h1, h2]
          · simp [h1]) ?_
    have hstop : grisuRoundLoop (thr * 10) ((plus1 - vF) * (ulp * 10) - ulp * 10) twoE q r = (q, r) := by
      cases q with
      | zero => rfl
      | succ _ =>
        rw [grisuRoundLoop]
        simp only [show ¬ (r < (plus1 - vF) * (ulp * 10) - ulp * 10 ∧ thr * 10 - r ≥ twoE ∧
            (r + twoE < (plus1 - vF) * (ulp * 10) - ulp * 10 ∨
             (plus1 - vF) * (ulp * 10) - ulp * 10 - r ≥ r + twoE - ((plus1 - vF) * (ulp * 10) - ulp * 10))) by omega,
          ↓reduceIte]
    rw [hstop]
    exact wpBlockTerm_eq_args
      (grisu_blk39_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        (plus1w := r) (thr10 := thr * 10) (plus1vDown := (plus1 - vF) * (ulp * 10) + ulp * 10) (twoE := twoE) (ulp := ulp)
        hScratch hsret_len hle h64 hexp_lo hexp_hi (by omega) (by omega) hthr10_lt (by omega)
        hdown_lt h2e_lt hexp64)
      (by v4_eval_simp; rw [hv0, hv2, hv8]
          by_cases hc : twoE ≤ thr * 10 - r
          · have hu := ule_true_of_le (a := twoE) (b := thr * 10 - r) h2e_lt (by omega) hc
            simp [Val.asBool, hu, hc, Val.ty, Val.asInt]
          · have hu := ule_false_of_gt (a := twoE) (b := thr * 10 - r) h2e_lt (by omega) hc
            simp [Val.asBool, hu, hc, Val.ty, Val.asInt])

end RoundProofs

end VerifiedLibraries.RustStd.FloatV4
