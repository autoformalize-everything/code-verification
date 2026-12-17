/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs

/-!
# Shared KEM-Arm Helpers & Fractional `AuthenticatorOwn` Splitters (`Cli.SpqrSendKemHelpers`)

Provides shared `Coins` drop-spec helpers, NEON `rev64` / 16-byte chunk conversions,
fractional `AuthenticatorOwn` split/rejoin lemmas, and pure `HeaderReceived` length helpers
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Qp Dfrac Entails AbiSpec AbiCallOk Reaches emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_halve ptsTo_agree ptsTo_uninit_of_full extract_pers bupd_frame_r
  sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Bytes Epoch Authenticator V1State States u64ToBeBytes spqrPolyApi spqrAuthApi spqrHkdfWith
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (
  coinsFillSym CoinsCodeCtx CoinsState coinsDraw coinsFillSpec coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn)

/-! ## 1. Context, `Coins`, & `Reaches` Helpers -/

theorem ctx_send_code {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

@[expose] def coinsFillDropSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (oldDst tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = oldDst.length ∧ dstPtr.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
    ptsTo dstPtr .full oldDst ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length oldDst.length
    ptsTo dstPtr .full (coinsDraw tape oldDst.length).1 ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames coinsFillDropSpec

theorem ctx_coins_fill_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (oldDst tape : List (BitVec 8)) (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillDropSpec pl dqTape dstPtr nextPtr oldDst tape) :=
  AbiCallOk.conseq (spec := coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [coinsFillSpec, coinsFillDropSpec]; sep_cancel)
    (coins_fill_sym_ok dqTape dstPtr nextPtr oldDst tape hpl.coins
      (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)))

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full p bs)) (bupd_frame_r _ R)) hk)

theorem reaches_materialize_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) : Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)

/-! ## 2. NEON Byte-Slicing, `rev64`, & Fractional `AuthenticatorOwn` -/

theorem leBytes64_rev64_eq_u64ToBeBytes (w : BitVec 64) :
    leBytes64 (rev64 w) = u64ToBeBytes w := by
  unfold leBytes64 u64ToBeBytes rev64
  have hs (k : Nat) (hk : k < 8) :
      (w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++
       w.extractLsb' 32 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8).extractLsb'
         (8 * k) 8 = w.extractLsb' (56 - 8 * k) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    interval_cases k <;> interval_cases i <;> rfl
  dsimp only [List.map, List.range, List.range.loop]
  rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega),
      hs 4 (by omega), hs 5 (by omega), hs 6 (by omega), hs 7 (by omega)]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsToU64_pair_eq_ptsTo16 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h; exact h.symm

@[expose] def VecU8HeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

@[expose] def VecU8HalfFrame (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let h := Dfrac.own Qp.full.div2
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr h (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) h bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) h (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr h bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

private theorem dfrac_half_ne_full : Dfrac.own Qp.full.div2 ≠ Dfrac.full := by
  intro h; injection h with hq; have hv := congrArg Qp.val hq
  dsimp [Qp.full, Qp.div2] at hv; norm_num at hv

private theorem ofNat64_inj_lt63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at h; exact h

private theorem leBytes64_inj {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  have hx := AtomSep.Pure.word64OfBytesLE_leBytes64 x
  rw [h] at hx; exact hx.symm.trans (AtomSep.Pure.word64OfBytesLE_leBytes64 y)

private theorem ptsToU64_halve (p v : BitVec 64) :
    ptsToU64 p .full v = (ptsToU64 p (.own Qp.full.div2) v ∗ ptsToU64 p (.own Qp.full.div2) v) :=
  ptsTo_halve p Qp.full _

private theorem pure_pull4 {φ : Prop} {A B C D Q : SepProp}
    (h : φ → (A ∗ B ∗ C ∗ D) ⊢ Q) : (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem pure_pull2 {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) : (A ∗ ⌜φ⌝ ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem vecU8_half_split (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecU8HeapOwn block cap bufPtr bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.full.div2) bs ∗
      VecU8HalfFrame block hdrPtr cap bufPtr bs := by
  unfold VecU8HeapOwn RustVecU8Own VecU8HalfFrame
  simp only [dfrac_half_ne_full, ↓reduceIte, sepConj_emp]
  apply pure_pull4; rintro ⟨hle, hlt, hne, hbnd⟩
  rw [ptsToU64_halve hdrPtr, ptsToU64_halve (hdrPtr + 8#64), ptsToU64_halve (hdrPtr + 16#64)]
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 0))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl))
  · simp only [hc0, ↓reduceIte]; rw [ptsTo_halve bufPtr Qp.full bs]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [hc0, ↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl))

private theorem vecU8_half_rejoin (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustVecU8Own block hdrPtr (.own Qp.full.div2) bs ∗
      VecU8HalfFrame block hdrPtr cap bufPtr bs) ⊢
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecU8HeapOwn block cap bufPtr bs := by
  unfold RustVecU8Own VecU8HalfFrame VecU8HeapOwn
  simp only [dfrac_half_ne_full, ↓reduceIte, sepConj_emp]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap'
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr'
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, _, hlt', _, _⟩
  apply pure_pull2; rintro ⟨_, hle, hlt, hne, hbnd⟩
  have hag_cap := extract_pers (ptsTo_agree (addr := hdrPtr)
    (dq1 := .own Qp.full.div2) (dq2 := .own Qp.full.div2)
    (bs1 := leBytes64 (BitVec.ofNat 64 cap')) (bs2 := leBytes64 (BitVec.ofNat 64 cap)) (by simp))
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hag_cap)) ?_
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap_bs
  have hcap_eq := (ofNat64_inj_lt63 hlt' hlt (leBytes64_inj hcap_bs)).symm; subst hcap_eq
  have hag_ptr := extract_pers (ptsTo_agree (addr := hdrPtr + 8#64)
    (dq1 := .own Qp.full.div2) (dq2 := .own Qp.full.div2)
    (bs1 := leBytes64 bufPtr') (bs2 := leBytes64 bufPtr) (by simp))
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hag_ptr)) ?_
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hptr_bs
  have hptr_eq := (leBytes64_inj hptr_bs).symm; subst hptr_eq
  rw [ptsToU64_halve hdrPtr, ptsToU64_halve (hdrPtr + 8#64), ptsToU64_halve (hdrPtr + 16#64)]
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hle, hlt, hne, hbnd⟩ Entails.rfl))))
  · simp only [hc0, ↓reduceIte]; rw [ptsTo_halve bufPtr Qp.full bs]
    exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hle, hlt, hne, hbnd⟩ Entails.rfl))))

@[expose] def AuthHdrChunks (cap0 : Nat) (ptr0 : BitVec 64) (len0 : Nat)
    (cap1 : Nat) (ptr1 : BitVec 64) (len1 : Nat) :
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0,
   leBytes64 (BitVec.ofNat 64 len0) ++ leBytes64 (BitVec.ofNat 64 cap1),
   leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 len1))

@[expose] def AuthHeapOwn (block : BitVec 64 → Nat → SepProp) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) : SepProp :=
  VecU8HeapOwn block cap0 ptr0 auth.rootKey ∗ VecU8HeapOwn block cap1 ptr1 auth.macKey

private theorem auth_chunks_eq_words (p : BitVec 64)
    (cap0 : Nat) (ptr0 : BitVec 64) (len0 : Nat) (cap1 : Nat) (ptr1 : BitVec 64) (len1 : Nat)
    (F : SepProp) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 len0 cap1 ptr1 len1
    (ptsTo p .full a0 ∗ ptsTo (p + 16#64) .full a1 ∗ ptsTo (p + 32#64) .full a2 ∗ F) =
      ((ptsToU64 p .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (p + 8#64) .full ptr0) ∗
       (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len0) ∗
        ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 cap1)) ∗
       (ptsToU64 (p + 24#64 + 8#64) .full ptr1 ∗
        ptsToU64 (p + 24#64 + 16#64) .full (BitVec.ofNat 64 len1)) ∗ F) := by
  dsimp only [AuthHdrChunks]
  rw [← ptsToU64_pair_eq_ptsTo16 p, ← ptsToU64_pair_eq_ptsTo16 (p + 16#64),
      ← ptsToU64_pair_eq_ptsTo16 (p + 32#64),
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show p + 32#64 + 8#64 = p + 24#64 + 16#64 by bv_omega,
      show p + 32#64 = p + 24#64 + 8#64 by bv_omega]

theorem authenticatorOwn_to_chunks (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator) :
    AuthenticatorOwn block ptr .full auth ⊢
      ∃ₛ (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64),
        let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ a0.length = 16 ∧ a1.length = 16 ∧ a2.length = 16⌝ ∗
        ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
        AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 := by
  unfold AuthenticatorOwn SpqrByteVecOwn RustVecU8Own AuthHeapOwn VecU8HeapOwn
  simp only [↓reduceIte]; apply pure_sepConj_elim_left; intro hbnd48
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptr0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle0, hlt0, hne0, hb0⟩
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro cap1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptr1
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle1, hlt1, hne1, hb1⟩
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ ptr0)
  refine Entails.trans ?_ (sepExists_intro _ cap1)
  refine Entails.trans ?_ (sepExists_intro _ ptr1)
  dsimp only [AuthHdrChunks]
  refine pure_sepConj_intro_left ⟨hbnd48, by simp, by simp, by simp⟩ ?_
  rw [auth_chunks_eq_words]
  exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono
      (pure_sepConj_intro_left ⟨hle0, hlt0, hne0, hb0⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hle1, hlt1, hne1, hb1⟩ Entails.rfl)))))

theorem authenticatorOwn_of_chunks (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (ptsTo dst .full a0 ∗ ptsTo (dst + 16#64) .full a1 ∗ ptsTo (dst + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ⊢ AuthenticatorOwn block dst .full auth := by
  dsimp only [AuthHdrChunks]
  rw [auth_chunks_eq_words]
  unfold AuthHeapOwn VecU8HeapOwn AuthenticatorOwn SpqrByteVecOwn RustVecU8Own
  simp only [↓reduceIte]
  have hpull : ∀ {φ0 φ1 : Prop} {A B C D0 D1 Q : SepProp},
      (φ0 → φ1 → (A ∗ B ∗ C ∗ D0 ∗ D1) ⊢ Q) → (A ∗ B ∗ C ∗ (⌜φ0⌝ ∗ D0) ∗ (⌜φ1⌝ ∗ D1)) ⊢ Q :=
    fun h => Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h0 => pure_sepConj_elim_left fun h1 => h h0 h1)
  apply hpull; rintro ⟨hle0, hlt0, hne0, hb0⟩ ⟨hle1, hlt1, hne1, hb1⟩
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap0))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ptr0))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ cap1))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ ptr1))
  exact Entails.trans (by sep_perm) (sepConj_mono
    (pure_sepConj_intro_left ⟨by omega, hle0, hlt0, hne0, hb0⟩ Entails.rfl)
    (pure_sepConj_intro_left ⟨by bv_omega, hle1, hlt1, hne1, hb1⟩ Entails.rfl))

theorem authenticatorOwn_half_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (hptr : ptr.toNat + 48 ≤ 2 ^ 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ⊢
      AuthenticatorOwn block ptr (.own Qp.full.div2) auth ∗
      (VecU8HalfFrame block ptr cap0 ptr0 auth.rootKey ∗
       VecU8HalfFrame block (ptr + 24#64) cap1 ptr1 auth.macKey) := by
  dsimp only [AuthHdrChunks]
  rw [auth_chunks_eq_words]
  unfold AuthHeapOwn AuthenticatorOwn SpqrByteVecOwn
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono (vecU8_half_split block ptr cap0 ptr0 auth.rootKey (by omega))
      (vecU8_half_split block (ptr + 24#64) cap1 ptr1 auth.macKey (by bv_omega)))) ?_
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hptr Entails.rfl))

theorem authenticatorOwn_half_rejoin (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (AuthenticatorOwn block ptr (.own Qp.full.div2) auth ∗
      (VecU8HalfFrame block ptr cap0 ptr0 auth.rootKey ∗
       VecU8HalfFrame block (ptr + 24#64) cap1 ptr1 auth.macKey)) ⊢
      ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 := by
  dsimp only [AuthHdrChunks]; unfold AuthHeapOwn AuthenticatorOwn SpqrByteVecOwn
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono (vecU8_half_rejoin block ptr cap0 ptr0 auth.rootKey)
      (vecU8_half_rejoin block (ptr + 24#64) cap1 ptr1 auth.macKey))) ?_
  rw [auth_chunks_eq_words]
  sep_perm

/-! ## 3. Pure `States`, `Coins`, `MAC`, & `HKDF` Length Helpers -/

theorem drop_min_eq_drop (tape : List (BitVec 8)) (k : Nat) :
    tape.drop (min tape.length k) = tape.drop k := by
  by_cases h : tape.length ≤ k
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (by omega)]

theorem macHdr_length_eq_32 {F : ShaCompress} {auth : Authenticator} {ep : Epoch}
    {hdr mac : Bytes} (h : auth.macHdr F ep hdr = .ok mac) : mac.length = 32 := by
  unfold Authenticator.macHdr at h; dsimp only at h
  split at h
  · injection h with heq; subst heq; simp
  · cases h

theorem spqrHkdfWith_length_32 (F : ShaCompress) (salt ikm info : Bytes) :
    (spqrHkdfWith F salt ikm info 32).length = 32 := by
  change (CryptoGames.HKDF.hkdfExpand F _ info 32).length = 32
  unfold CryptoGames.HKDF.hkdfExpand
  have hblk : (CryptoGames.HKDF.hkdfBlocks F
      (CryptoGames.HMAC.hmacWith F salt ikm) info ((32 + 31) / 32)).flatten.length = 32 := by
    simpa using CryptoVerification.LibsignalSpqrV1.length_flatten_hkdfBlocks F
      (CryptoGames.HMAC.hmacWith F salt ikm) info 1
  simp [List.length_take, hblk]

theorem headerReceived_hdr_length {F : ShaCompress} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s)) :
    s.uc.hdr.length = 64 := by
  unfold States.from_pb at hfpb
  cases his : v1Pb.innerState with
  | none => rw [his] at hfpb; cases hfpb
  | some inner =>
    rw [his] at hfpb
    rcases inner with _ | _ | _ | _ | _ | _ | pbHr | _ | _ | _ | _ <;>
      simp only [Functor.map, Except.map] at hfpb <;> try (split at hfpb <;> cases hfpb; done)
    split at hfpb
    · cases hfpb
    · rename_i s' hch; simp only [Except.ok.injEq, States.headerReceived.injEq] at hfpb; subst hfpb
      have huc_len : ∀ {u} {uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived (spqrAuthApi F)},
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb (spqrAuthApi F) u = .ok uc →
          uc.hdr.length = 64 := by
        intro u uc h
        unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb at h
        split at h
        · rename_i hlen; cases ha : u.auth <;> rw [ha] at h
          · cases h
          · injection h with hs'; subst hs'; exact beq_iff_eq.mp hlen
        · cases h
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb at hch
      simp only [Bind.bind, Except.bind] at hch
      cases hrek : pbHr.receivingEk <;> rw [hrek] at hch
      · cases huc_opt : pbHr.uc <;> rw [huc_opt] at hch
        · cases hch
        · simp only at hch; split at hch
          · cases hch
          · split at hch
            · cases hch
            · injection hch with hs'; subst hs'; exact huc_len (by assumption)
      · simp only at hch; split at hch
        · cases hch
        · cases huc_opt : pbHr.uc <;> rw [huc_opt] at hch
          · cases hch
          · simp only at hch; split at hch
            · cases hch
            · split at hch
              · cases hch
              · injection hch with hs'; subst hs'; exact huc_len (by assumption)

end LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
