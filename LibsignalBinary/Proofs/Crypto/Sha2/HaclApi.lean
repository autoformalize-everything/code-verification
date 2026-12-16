/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.V2Bridge
import GeneratedLean.VDec.HaclSha256UpdateLastDecomp
import GeneratedLean.VDec.HaclHash256Decomp

/-! # Verification of `sha256_update_last` & `hash_256` (`Crypto.Sha2.HaclApi`)
Completes the 6-function `libcrux_sha2::hacl` SHA-256 verification suite via ProofLib V2 (`LibsignalBinary`). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclApi

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToUninit Entails ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq
)
open CryptoGames.HMAC (ShaState sha256IV chunks64 sha256With)
open VerifiedLibraries.MuslRust (memcpyAtom memcpySpec memcpy_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  libcrux_sha2_cst16_offe0Atom libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  chunks64_take_succ_blocks sha256With_length haclPadTail haclUpdateLastState
  haclPadTail_length_lt56 haclPadTail_length_ge56 haclHash256Pure_eq_sha256With
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate (
  haclSha256UpdateSpec hacl_sha256_update_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  haclSha256UpdateLastSym haclHash256Sym HaclSha256Placement HaclSha256LoadedCtx
  setWidth32_64 simdRev32Word simdRev32_128 bytes32_chunks2 shaStateBytes_rev32_pair_eq
  leBytes64_rev64_eq_toBEBytes_8 lsr6_zext32_of_lt32 add64_lsr6_eq pos_div64_beq_zero_false
)
open LibsignalBinary.Proofs.Crypto.V2Helpers (ptsTo_take_drop_eq ptsToUninit_zero_eq_chunks)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.V2Bridge (cut_hyp liftFn_sound_liveVen)
open GeneratedLean.VDec.HaclSha256UpdateLastDecomp (
  haclSha256UpdateLastMachCFG haclSha256UpdateLastHints haclSha256UpdateLastIR
  haclSha256UpdateLast_decompiled
)
open GeneratedLean.VDec.HaclHash256Decomp (
  haclHash256MachCFG haclHash256Hints haclHash256IR haclHash256_decompiled
)

private def haclSha256UpdateCallSpec (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : CallSpec :=
  .fn4_void (stackNeed := 160)
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0 = blkA ∧ x1.toNat = bs.length ∧ 64 ≤ bs.length ∧ blkA.toNat + bs.length ≤ 2 ^ 64 ∧
        x2 = stA ∧ 8 ≤ x3.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo blkA dqBlk bs ∗ ptsTo stA .full (shaStateBytes st))
    (post := fun _ _ _ _ => ptsTo blkA dqBlk bs ∗ ptsTo stA .full (shaStateBytes (sha256CompressState st (bs.take 64))))

private theorem haclSha256Update_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId)
      (haclSha256UpdateCallSpec blkA dqBlk bs stA st) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun _ => by dsimp only [haclSha256UpdateCallSpec, CallSpec.fn4_void, haclSha256UpdateSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [haclSha256UpdateCallSpec, CallSpec.fn4_void, haclSha256UpdateSpec]; exact Entails.rfl)
    (hacl_sha256_update_atom_ok blkA dqBlk bs stA st hcode)

/-! ## 1. `libcrux_sha2::hacl::sha256_update_last` (`74` Instructions, VDec V2) -/

/-- `AbiSpec` for `libcrux_sha2::hacl::sha256_update_last(totlen, remLen, rem, st)` (`stackNeed := 352`). -/
@[expose] def haclSha256UpdateLastSpec (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 352
  pre := fun rb =>
    ⌜rb.x0.toNat = totlen ∧ remLen ≤ 64 ∧ rb.x1.truncate 32 = BitVec.ofNat 32 remLen ∧
      rb.x2 = remA ∧ rb.x3.toNat = slice.length ∧ remLen ≤ slice.length ∧
      remA.toNat + slice.length ≤ 2 ^ 64 ∧
      rb.x4 = stA ∧ 8 ≤ rb.x5.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo remA dqRem slice ∗ ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo remA dqRem slice ∗
    ptsTo stA .full (shaStateBytes
      (haclUpdateLastState sha256CompressState totlen (slice.take remLen) st))

#derive_abi_frames haclSha256UpdateLastSpec

private theorem toBEBytes_8_length (w : BitVec 64) : (CryptoGames.HMAC.toBEBytes 8 w).length = 8 := by
  simp [CryptoGames.HMAC.toBEBytes]

private theorem lsl3_rev64_bytes {x : BitVec 64} {totlen : Nat} (hx : x.toNat = totlen) :
    leBytes64 (rev64 (x <<< 3)) = CryptoGames.HMAC.toBEBytes 8 (BitVec.ofNat 64 (8 * totlen)) := by
  rw [show x <<< 3 = BitVec.ofNat 64 (8 * totlen) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx, Nat.shiftLeft_eq]; rw [Nat.mul_comm],
    leBytes64_rev64_eq_toBEBytes_8]

private theorem ptsTo_rep_split (p : BitVec 64) {n m : Nat} (h : n + m ≤ 2 ^ 64) :
    ptsTo p .full (List.replicate (n + m) 0#8) =
      (ptsTo p .full (List.replicate n 0#8) ∗ ptsTo (p + BitVec.ofNat 64 n) .full (List.replicate m 0#8)) := by
  rw [List.replicate_add, ptsTo_append (by simp; omega), List.length_replicate]

private theorem uninit128_split4 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗ ptsToUninit (p + 96#64) 32) :=
  ptsToUninit_zero_eq_chunks p 32 32 [32, 32] (by decide)

private theorem zero128_merge8 (p : BitVec 64) {remLen : Nat} (h : remLen ≤ 128) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 96#64) .full (leBytes128 0#128) ∗ ptsTo (p + 112#64) .full (leBytes128 0#128)) =
    (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
  rw [show leBytes128 0#128 = List.replicate 16 0#8 by decide]
  have h128 : ptsTo p .full (List.replicate 128 0#8) =
      (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
    conv_lhs => rw [show (128 : Nat) = remLen + (128 - remLen) by omega]
    rw [ptsTo_rep_split p (by omega)]
  rw [← h128, show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  iterate 7 (rw [ptsTo_rep_split _ (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem padTail_split (p : BitVec 64) {remLen : Nat} (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8) =
    (ptsTo (p + BitVec.ofNat 64 remLen) .full [0#8] ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsTo (p + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
     ptsTo (p + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) := by
  dsimp only; by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte]
  · rw [show 128 - remLen = 1 + ((55 - remLen) + (8 + 64)) by omega]
    iterate 3 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (55 - remLen) = 56 by omega,
      show (56 : Nat) + 8 = 64 by rfl, show List.replicate 8 0#8 = leBytes64 0#64 by decide,
      show List.replicate 1 0#8 = [0#8] from rfl]
  · rw [show 128 - remLen = 1 + ((119 - remLen) + 8) by omega]
    iterate 2 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (119 - remLen) = 120 by omega,
      show List.replicate 8 0#8 = leBytes64 0#64 by decide, show List.replicate 1 0#8 = [0#8] from rfl,
      List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

private theorem padTail_merge (p a0 : BitVec 64) {totlen remLen : Nat} {rem : List (BitVec 8)}
    (hx0 : a0.toNat = totlen) (hrem_len : rem.length = remLen) (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    (ptsTo p .full rem ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full [0x80#8] ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsTo (p + BitVec.ofNat 64 off) .full (leBytes64 (rev64 (a0 <<< 3)))) =
    ptsTo p .full (haclPadTail totlen rem) := by
  dsimp only [haclPadTail]; rw [hrem_len]
  by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte] <;>
  · rw [lsl3_rev64_bytes hx0, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hrem_len, toBEBytes_8_length]; omega), hrem_len,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_singleton,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_replicate]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    first | rw [show remLen + 1 + (55 - remLen) = 56 by omega]
          | rw [show remLen + 1 + (119 - remLen) = 120 by omega]

private def memcpyCallSpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 0)
    (pre := fun x0 x1 x2 =>
      ⌜dstBs.length = x2.toNat ∧ srcBs.length = x2.toNat ∧
        x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo x0 .full dstBs ∗ ptsTo x1 dq srcBs)
    (post := fun x0 x1 _ r0 => ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝)

private def haclSha256UpdateLastCallSpec (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : CallSpec :=
  .fn6_void (stackNeed := 352)
    (pre := fun x0 x1 x2 x3 x4 x5 =>
      ⌜x0.toNat = totlen ∧ remLen ≤ 64 ∧ x1.truncate 32 = BitVec.ofNat 32 remLen ∧
        x2 = remA ∧ x3.toNat = slice.length ∧ remLen ≤ slice.length ∧
        remA.toNat + slice.length ≤ 2 ^ 64 ∧
        x4 = stA ∧ 8 ≤ x5.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo remA dqRem slice ∗ ptsTo stA .full (shaStateBytes st))
    (post := fun _ _ _ _ _ _ =>
      ptsTo remA dqRem slice ∗
      ptsTo stA .full (shaStateBytes
        (haclUpdateLastState sha256CompressState totlen (slice.take remLen) st)))

private theorem updateLast_liveCallOffsets :
    haclSha256UpdateLastMachCFG.liveCallOffsets = [0x60, 0xa4, 0xc4] := by decide

private theorem updateLast_chkShape :
    VDec.V2.checkFnCallSpecShape haclSha256UpdateLastMachCFG haclSha256UpdateLastHints haclSha256UpdateLastIR
      (CallSig.c 6 0).argLocs (CallSig.c 6 0).retLocs = true := by
  dsimp only [CallSig.c]; decide

local macro "call_sha256_upd " onExit:ident "," hcode:ident "," hctx:ident "," blkA:term "," dq:term "," bs:term "," stA:term "," st:term
    " with " "[" hb:ident hs:ident "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    iDestruct (haclSha256Update_fnSpecAt (onExit := $onExit:ident) $blkA $dq $bs $stA $st $hcode) with [#$hctx:ident] as hc
    wp_call (haclSha256UpdateCallSpec $blkA $dq $bs $stA $st)
    dsimp only [haclSha256UpdateCallSpec, CallSpec.fn4_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hb:ident $hs:ident]
    · iSplit
      · ($p:tacticSeq)
      · iFrame
    iIntros [$hb:ident $hs:ident]))

local macro "reclaim_buf128_ret " ab:ident h0:ident h1:ident hmerge:ident hlens:ident : tactic =>
  `(tactic| (
    iCombine $h0 $h1 as hbuf128
    rw [$hmerge:term]
    iMod (ptsTo_uninit_of_full ($ab 0) _) with [hbuf128] as hab_u
    rw [List.length_append, ($hlens).1, ($hlens).2.1,
        show (64 + 64 : Nat) = 128 from rfl, ← uninit128_split4 ($ab 0)]
    wp_ret))

private theorem updateLast_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hcode_last : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl)
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_mc : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0x60 = none)
    (hven_u1 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xa4 = none)
    (hven_u2 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xc4 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id)
      (haclSha256UpdateLastCallSpec totlen remLen remA dqRem slice stA st) := by
  refine liftFn_sound_liveVen rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
    haclSha256UpdateLastMachCFG haclSha256UpdateLastHints haclSha256UpdateLastIR
    (haclSha256UpdateLastCallSpec totlen remLen remA dqRem slice stA st) 160
    hcode_last
    (fun off hoff => by
      rw [updateLast_liveCallOffsets] at hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl <;> assumption)
    haclSha256UpdateLast_decompiled ?_
    (hstack := by dsimp only [haclSha256UpdateLastCallSpec, CallSpec.fn6_void]; rfl)
    (hchkShape := updateLast_chkShape)
    (hargsBool := by dsimp only [haclSha256UpdateLastCallSpec, CallSpec.fn6_void, CallSig.c]; decide)
  dsimp only [haclSha256UpdateLastCallSpec]
  v2_start as [#hctx [[%hp [hrem hst]] hab0]]
  rcases hp with ⟨hx0_tot, hrem64, hx1_w, hx2, hx3_len, hrem_le, hbnd_rem, hx4, hx5_ge8, hbnd_st⟩
  subst hx2 hx4
  have hbnd_ab : (allocaBase 0).toNat + 128 ≤ 2 ^ 64 := le_trans (hab 0 128 rfl).2 (by unfold USER_VA_LIMIT; omega)
  have hzext_rem : (a1.truncate 32).zeroExtend 64 = BitVec.ofNat 64 remLen := by
    rw [hx1_w]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
  rw [uninit128_split4 (allocaBase 0)]
  iDestruct hab0 as [hu0 [hu32 [hu64 hu96]]]
  wp_steps
  wp_branch hb_hs129
  · exfalso; rw [AtomSep.conditionHolds_CS_subPState, hx1_w, decide_eq_true_eq, BitVec.le_def] at hb_hs129
    simp only [BitVec.toNat_ofNat] at hb_hs129; omega
  wp_steps; wp_branch hb_lo
  · exfalso; rw [AtomSep.conditionHolds_CC_subPState, hzext_rem, decide_eq_true_eq, BitVec.lt_def] at hb_lo
    simp only [BitVec.toNat_ofNat, hx3_len] at hb_lo; omega
  let rem := slice.take remLen
  have hrem_len : rem.length = remLen := List.length_take_of_le hrem_le
  rw [ptsTo_take_drop_eq a2 dqRem slice hrem_le (by omega)]
  iDestruct hrem as [hrem0 hrem_drop]
  iApply (cut_hyp (Entails.of_eq (zero128_merge8 (allocaBase 0) (remLen := remLen) (by omega))))
  iSplitR [hrem0 hrem_drop hst]
  · simp only [Nat.reduceAdd]; iFrame!
  iIntros [hbuf_rem hbuf_tail]
  have hmc_fn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (memcpyCallSpec dqRem (List.replicate remLen 0#8) rem) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
      (fun _ => by dsimp only [memcpyCallSpec, CallSpec.fn3, memcpySpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [memcpyCallSpec, CallSpec.fn3, memcpySpec]; exact Entails.rfl)
      (AbiCallOk.mono_ctx hmemcpy_code (memcpy_sym_ok dqRem (List.replicate remLen 0#8) rem hsym_memcpy))
  iDestruct (hmc_fn) with [#hctx] as #hmc
  wp_steps
  wp_call (memcpyCallSpec dqRem (List.replicate remLen 0#8) rem)
  dsimp only [memcpyCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hbuf_rem hrem0]
  · iSplit
    · rw [hzext_rem, List.length_replicate, hrem_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨rfl, rfl, by omega, by omega⟩
    · iFrame
  iIntros %x [hbuf_rem [hrem0 %hr0]]
  wp_steps; wp_branch hb_eq128
  · exfalso; rw [AtomSep.conditionHolds_EQ_subPState, hx1_w] at hb_eq128
    have htn := congrArg BitVec.toNat (beq_iff_eq.mp hb_eq128); simp only [BitVec.toNat_ofNat] at htn; omega
  wp_steps
  have htrunc_rem : (BitVec.ofNat 64 remLen).truncate 32 = BitVec.ofNat 32 remLen := by
    apply BitVec.eq_of_toNat_eq; simp
  have haddr_len : (allocaBase 0 +
      if ConditionHolds .CC (AtomSep.addPState ((BitVec.ofNat 64 remLen).truncate 32 - 56#32) 65#32) = true
      then (120#32 : BitVec 32).zeroExtend 64 else (56#32 : BitVec 32).zeroExtend 64) =
      allocaBase 0 + BitVec.ofNat 64 (if remLen < 56 then 56 else 120) := by
    have hcs : ConditionHolds .CS (AtomSep.addPState ((BitVec.ofNat 64 remLen).truncate 32 - 56#32) 65#32) =
        decide (remLen < 56) := by
      rw [AtomSep.conditionHolds_CS_addPState, htrunc_rem]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      by_cases h56 : remLen < 56 <;> simp [h56] <;> omega
    rw [show ConditionHolds .CC _ = !ConditionHolds .CS _ from rfl, hcs]
    by_cases h56 : remLen < 56 <;> simp [h56]
  rw [hzext_rem, padTail_split (allocaBase 0) hrem64]
  iDestruct hbuf_tail as [hb80 [hzeros [hlen64 htail64]]]
  wp_steps; rw [haddr_len]; wp_steps
  let pad := haclPadTail totlen rem
  let blk0 := pad.take 64
  let blk1 := if remLen < 56 then List.replicate 64 0#8 else pad.drop 64
  have hblk_lens : blk0.length = 64 ∧ blk1.length = 64 ∧
      (ptsTo (allocaBase 0) .full pad ∗
        ptsTo (allocaBase 0 + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) =
      (ptsTo (allocaBase 0) .full blk0 ∗ ptsTo (allocaBase 0 + 64#64) .full blk1) := by
    by_cases h56 : remLen < 56
    · have hp : pad.length = 64 := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
      simp only [blk0, blk1, h56, ↓reduceIte, List.take_of_length_le (le_of_eq hp),
        List.length_replicate, hp, and_self]
    · have hp : pad.length = 128 := haclPadTail_length_ge56 totlen (by rw [hrem_len]; omega) (by rw [hrem_len]; exact hrem64)
      simp only [blk0, blk1, h56, ↓reduceIte, List.length_take_of_le (by omega : 64 ≤ pad.length),
        List.length_drop, hp, List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.sepConj_emp, true_and]
      exact ptsTo_take_drop_eq (allocaBase 0) .full pad (by omega) (by omega)
  iApply (cut_hyp (Entails.of_eq (by
    rw [padTail_merge (allocaBase 0) a0 hx0_tot hrem_len hrem64, ← hblk_lens.2.2] :
      (ptsTo (allocaBase 0) .full rem ∗ ptsTo (allocaBase 0 + BitVec.ofNat 64 remLen) .full [0x80#8] ∗
       ptsTo (allocaBase 0 + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate ((if remLen < 56 then 56 else 120) - 1 - remLen) 0#8) ∗
       ptsTo (allocaBase 0 + BitVec.ofNat 64 (if remLen < 56 then 56 else 120)) .full (leBytes64 (rev64 (a0 <<< 3)))) ∗
       ptsTo (allocaBase 0 + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8) =
      (ptsTo (allocaBase 0) .full blk0 ∗ ptsTo (allocaBase 0 + 64#64) .full blk1))))
  iSplitR [hrem0 hrem_drop hst]
  · iFrame!
  iIntros [hblk0 hblk1]
  call_sha256_upd onExit, hcode_upd, hctx, (allocaBase 0), .full, blk0, a4, st with [hblk0 hst] by
    exact ⟨rfl, by rw [hblk_lens.1]; rfl, by omega, by omega, rfl, hx5_ge8, hbnd_st⟩
  have hmerge128 : (ptsTo (allocaBase 0) .full blk0 ∗ ptsTo (allocaBase 0 + 64#64) .full blk1) =
      ptsTo (allocaBase 0) .full (blk0 ++ blk1) := by
    have h := ptsTo_append (addr := allocaBase 0) (dq := .full) (bs1 := blk0) (bs2 := blk1)
      (by rw [hblk_lens.1, hblk_lens.2.1]; omega)
    rw [hblk_lens.1] at h; exact h.symm
  wp_steps; wp_branch hb_hs2
  · have h56 : remLen < 56 := by
      rw [AtomSep.conditionHolds_CS_addPState, htrunc_rem, decide_eq_true_eq] at hb_hs2
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hb_hs2; omega
    rw [show sha256CompressState st (blk0.take 64) = haclUpdateLastState sha256CompressState totlen rem st by
      have hp := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
      rw [List.take_of_length_le (le_of_eq hblk_lens.1)]; dsimp only [blk0, pad, haclUpdateLastState]
      rw [hrem_len, List.take_of_length_le (le_of_eq hp)]; simp only [h56, ↓reduceIte]]
    wp_steps; reclaim_buf128_ret allocaBase hblk0 hblk1 hmerge128 hblk_lens
  · have hge56 : 56 ≤ remLen := by
      rw [AtomSep.conditionHolds_CS_addPState, htrunc_rem, decide_eq_false_iff_not] at hb_hs2
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hb_hs2; omega
    wp_steps
    call_sha256_upd onExit, hcode_upd, hctx, (allocaBase 0 + 64#64), .full, blk1, a4, (sha256CompressState st (blk0.take 64))
      with [hblk1 hst] by
        have hbnd64 : (allocaBase 0 + 64#64).toNat + blk1.length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, hblk_lens.2.1,
              Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨rfl, by rw [hblk_lens.2.1]; rfl, by omega, hbnd64, rfl, hx5_ge8, hbnd_st⟩
    rw [show sha256CompressState (sha256CompressState st (blk0.take 64)) (blk1.take 64) =
        haclUpdateLastState sha256CompressState totlen rem st by
      rw [List.take_of_length_le (le_of_eq hblk_lens.1), List.take_of_length_le (le_of_eq hblk_lens.2.1)]
      dsimp only [blk0, blk1, pad, haclUpdateLastState]; rw [hrem_len]; simp only [show ¬(remLen < 56) by omega, ↓reduceIte]]
    wp_steps; wp_jump; wp_steps; reclaim_buf128_ret allocaBase hblk0 hblk1 hmerge128 hblk_lens

section UpdateLastOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
  (stA : BitVec 64) (st : ShaState)

theorem hacl_sha256_update_last_sym_ok
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) := by
  rw [hpl.sym_sha256_update_last]
  exact abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => by dsimp only [haclSha256UpdateLastSpec, haclSha256UpdateLastCallSpec, CallSpec.fn6_void]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (updateLast_fnSpecAt totlen remLen remA dqRem slice stA st
      (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
      (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
      hmemcpy_code hsym_memcpy hpl.ven_last_memcpy hpl.ven_last_update1 hpl.ven_last_update2)

theorem hacl_sha256_update_last_in_runtime_ctx
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) :=
  hacl_sha256_update_last_sym_ok totlen remLen remA dqRem slice stA st hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

end UpdateLastOk

/-! ## 2. `libcrux_sha2::hacl::hash_256` (`76` Instructions, VDec V2) -/

@[expose] def haclHash256UninitSpec (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧ rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧
      msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsToUninit dstA 32 ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo msgA dqMsg msg

@[expose] def haclHash256Spec (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ 32 ≤ dst.length ∧ dstA.toNat + dst.length ≤ 2 ^ 64 ∧
      rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsTo dstA .full dst ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg ++ dst.drop 32) ∗ ptsTo msgA dqMsg msg

#derive_abi_frames haclHash256Spec

private theorem sha2_cst16_iv_eq :
    leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0) = shaStateBytes sha256IV := by decide

private theorem and32_mask_c0 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n &&& 0xffffffc0#32).zeroExtend 64 = BitVec.ofNat 64 (64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0xffffffc0#32 = (w >>> 6) <<< 6 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    interval_cases i <;> simp
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega

private theorem and32_mask_3f {n : Nat} :
    BitVec.ofNat 32 n &&& 0x3f#32 = BitVec.ofNat 32 (n - 64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0x3f#32 = (w <<< 26) >>> 26 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]; interval_cases i <;> simp
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega

private theorem evalSimdTwoRegMiscVal_rev32_16b (v : BitVec 128) :
    VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 v 0#128 = simdRev32_128 v := by
  have hw (w : BitVec 32) :
      (Id.run do
        let mut acc : BitVec 32 := 0#32
        let m32 : BitVec 64 := (1#64 <<< (8 <<< 0)) - 1#64
        for i in [0 : 32 / (8 <<< 0)] do
          let elem := (w >>> (i * (8 <<< 0))) &&& (m32.truncate 32)
          acc := acc ||| (elem <<< ((32 / (8 <<< 0) - 1 - i) * (8 <<< 0)))
        return acc) = simdRev32Word w := by
    change (bind (forIn [0:4] 0#32 fun i __s =>
      pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))))
      (fun __s => (pure __s : Id (BitVec 32)))).run = _
    rw [show (forIn [0:4] : _ → _ → Id (BitVec 32)) = instForInOfForIn'.forIn [0:4] from rfl,
        Std.Legacy.Range.forIn_eq_forIn_range']
    change (bind (forIn [0, 1, 2, 3] 0#32 (fun i __s =>
      (pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))) : Id _))) pure).run = _
    simp only [List.forIn_cons, List.forIn_nil, Id.run, bind, pure, Nat.zero_mul, Nat.reduceMul, Nat.reduceSub]
    rfl
  unfold VDec.IR.evalSimdTwoRegMiscVal; dsimp only
  simp only [show (!true && 0#5 == 0#5 && 0#2 != 3#2) = false from rfl,
    show (0#2 : BitVec 2).toNat = 0 from rfl,
    show (true && 0#5 == 0#5 && decide (0 < 2)) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [hw, hw, hw, hw]; rfl

private abbrev haclHash256UninitCallSpec (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : CallSpec :=
  .fn5_void (stackNeed := 480)
    (pre := fun x0 x1 x2 x3 x4 =>
      ⌜x0 = dstA ∧ 32 ≤ x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧ x2 = msgA ∧ x3.toNat = msg.length ∧
        msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧ x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
      ptsToUninit dstA 32 ∗ ptsTo msgA dqMsg msg)
    (post := fun _ _ _ _ _ => ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo msgA dqMsg msg)

private abbrev hash256Cfg (pl : LinkPlacement) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl haclHash256MachCFG haclHash256Hints 352 .sysv

private theorem hash256_liveCallOffsets : haclHash256MachCFG.liveCallOffsets = [0x74, 0xac] := by decide

private theorem hash256_chkShape :
    VDec.V2.checkFnCallSpecShape haclHash256MachCFG haclHash256Hints haclHash256IR
      (CallSig.c 5 0).argLocs (CallSig.c 5 0).retLocs = true := by
  dsimp only [CallSig.c]; decide

private theorem hash256_v2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : VDec.IR.AllocaId → BitVec 64} {dqMsg : Dfrac} {v21 v23 v22 v19 v20 : BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hbnd_ab : (ab 0).toNat + 32 ≤ 2 ^ 64) (rem : Nat) :
    ∀ (curA curLen : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState),
      rem + 1 < 2 ^ 32 → 64 * (rem + 1) ≤ curBs.length → curBs.length + 64 < 2 ^ 64 →
      curA.toNat + curBs.length ≤ 2 ^ 64 → curLen.toNat = curBs.length →
      (ctx ∗ ptsTo curA dqMsg curBs ∗ ptsTo (ab 0) .full (shaStateBytes curSt) ∗
        (ptsTo curA dqMsg curBs ∗
         ptsTo (ab 0) .full (shaStateBytes ((chunks64 (curBs.take (64 * (rem + 1)))).foldl sha256CompressState curSt)) -∗
         VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR ab post 4
           [.i64 v21, .i64 v23, .i64 v22, .i64 v19, .i64 v20] tailPost)) ⊢
      VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR ab post 2
        [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64)), .i64 curA, .i64 curLen,
         .i64 (BitVec.ofNat 64 (rem + 1)), .i64 v21, .i64 v23, .i64 v22, .i64 v19, .i64 v20] tailPost := by
  have hstep : ∀ (rem : Nat) (curA curLen : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState),
      64 ≤ curBs.length → curBs.length + 64 < 2 ^ 64 → curA.toNat + curBs.length ≤ 2 ^ 64 → curLen.toNat = curBs.length →
      (ctx ∗ ptsTo curA dqMsg curBs ∗ ptsTo (ab 0) .full (shaStateBytes curSt) ∗
        (ptsTo curA dqMsg curBs ∗ ptsTo (ab 0) .full (shaStateBytes (sha256CompressState curSt (curBs.take 64))) -∗
          if (BitVec.ofNat 64 (rem + 1) - 1#64 != 0#64) = true then
            VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR ab post 2
              [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64) - 1#64), .i64 (curA + 64#64), .i64 (curLen - 64#64),
               .i64 (BitVec.ofNat 64 (rem + 1) - 1#64), .i64 v21, .i64 v23, .i64 v22, .i64 v19, .i64 v20] tailPost
          else
            VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR ab post 4
              [.i64 v21, .i64 v23, .i64 v22, .i64 v19, .i64 v20] tailPost)) ⊢
      VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR ab post 2
        [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64)), .i64 curA, .i64 curLen,
         .i64 (BitVec.ofNat 64 (rem + 1)), .i64 v21, .i64 v23, .i64 v22, .i64 v19, .i64 v20] tailPost := by
    intro rem curA curLen curBs curSt hbs_ge hbs_max hbnd_cur hlen
    iStart as [#hctx [hcur [hst hcont]]]
    wp_steps; wp_branch hcap
    · exfalso; rw [pos_div64_beq_zero_false hbs_ge hbs_max] at hcap; exact Bool.false_ne_true hcap
    wp_steps
    call_sha256_upd onExit, hcode_upd, hctx, curA, dqMsg, curBs, (ab 0), curSt with [hcur hst] by
      exact ⟨rfl, hlen, hbs_ge, hbnd_cur, rfl, by decide, hbnd_ab⟩
    wp_steps; wp_branch hloop
    · simp only [hloop, ↓reduceIte]; iApply hcont; iFrame
    · simp only [hloop, Bool.false_eq_true, ↓reduceIte]; iApply hcont; iFrame
  induction rem with
  | zero =>
    intro curA curLen curBs curSt _ hbs_ge hbs_max hbnd_cur hlen
    iStart as [#hctx [hcur [hst hcont]]]
    iApply (hstep 0 curA curLen curBs curSt (by omega) hbs_max hbnd_cur hlen)
    iFrame; iIntros [hcur hst]
    simp only [show (BitVec.ofNat 64 (0 + 1) - 1#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [chunks64_exact_one (curBs.take 64) (List.length_take_of_le (by omega)), List.foldl_cons, List.foldl_nil]
    iApply hcont; iFrame
  | succ rem' ih =>
    intro curA curLen curBs curSt hrem32 hbs_ge hbs_max hbnd_cur hlen
    iStart as [#hctx [hcur [hst hcont]]]
    iApply (hstep (rem' + 1) curA curLen curBs curSt (by omega) hbs_max hbnd_cur hlen)
    iFrame; iIntros [hcur hst]
    have hne : (BitVec.ofNat 64 (rem' + 1 + 1) - 1#64 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at htn; omega
    simp only [hne, ↓reduceIte]
    have hsplit := ptsTo_take_drop_eq curA dqMsg curBs (k := 64) (by omega) (by omega)
    rw [show BitVec.ofNat 64 (rem' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem' + 1) by bv_omega,
        show BitVec.ofNat 64 ((curBs.length + 64) / 64) - 1#64 =
          BitVec.ofNat 64 (((curBs.drop 64).length + 64) / 64) by
          rw [List.length_drop]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    rw [hsplit]; iDestruct hcur as [hblk0 hrest]
    iApply (ih (curA + 64#64) (curLen - 64#64) (curBs.drop 64) (sha256CompressState curSt (curBs.take 64))
      (by omega) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (by rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, List.length_drop, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [List.length_drop, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ curLen.toNat; omega), hlen]; rfl))
    iFrame; iIntros [hrest' hst']; dsimp only [hash256Cfg, VDec.V2.CallCfg.ofFn]
    iApply hcont; rw [chunks64_take_succ_blocks curBs (rem' + 1) hbs_ge, List.foldl_cons]; iFrame!

private theorem roData_sha2_cst16 {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.ObjDataAtom) (hload : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded atom pl)
    (hrel : atom.relocs = [] := by rfl) (hsz : atom.bytes.length = atom.size := by decide)
    (heq : leBytes128 (word128OfBytesLE atom.bytes 0) = atom.bytes := by decide) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 (word128OfBytesLE atom.bytes 0)) := by
  rw [heq]; exact Entails.trans hload (roDataAtomLoaded_noRelocs hrel hsz)

section Hash256Ok
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem hacl_hash_256_uninit_sym_ok (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256UninitSpec dstA msgA dqMsg msg) := by
  rw [hpl.sym_hash_256]
  have hcode_h : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_last : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hro_e0 := roData_sha2_cst16 libcrux_sha2_cst16_offe0Atom
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
  have hro_f0 := roData_sha2_cst16 libcrux_sha2_cst16_offf0Atom
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
  have hfn : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id)
      (haclHash256UninitCallSpec dstA msgA dqMsg msg) := by
    refine liftFn_sound_liveVen rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
      haclHash256MachCFG haclHash256Hints haclHash256IR
      (haclHash256UninitCallSpec dstA msgA dqMsg msg) 352 hcode_h
      (fun off hoff => by
        rw [hash256_liveCallOffsets] at hoff
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl
        · exact hpl.ven_hash256_update
        · exact hpl.ven_hash256_last)
      haclHash256_decompiled ?_ (hstack := rfl) (hchkShape := hash256_chkShape)
      (hargsBool := by dsimp only [haclHash256UninitCallSpec, CallSpec.fn5_void, CallSig.c]; decide)
    v2_start as [#hctx [[%hp [hdst hmsg]] hab0]]
    rcases hp with ⟨hx0_dst, hx1_ge32, hbnd_dst, hx2_msg, hx3_len, hmsg32, hbnd_msg, hx4_w⟩
    subst hx0_dst hx2_msg
    have hmsg_max : msg.length + 64 < 2 ^ 64 := by omega
    have hbnd_ab : (allocaBase 0).toNat + 32 ≤ 2 ^ 64 := le_trans (hab 0 32 rfl).2 (by decide)
    iDestruct (hro_e0) with [#hctx] as #he0
    iDestruct (hro_f0) with [#hctx] as #hf0
    wp_steps
    rw [show haclHash256MachCFG.symSigs[2]? = some (.atom libcrux_sha2_cst16_offe0Atom.id 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]; wp_steps
    rw [show haclHash256MachCFG.symSigs[3]? = some (.atom libcrux_sha2_cst16_offf0Atom.id 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]; wp_steps
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hst_iv :
        (ptsTo (allocaBase 0) .full (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0)) ∗
         ptsTo (allocaBase 0 + 16#64) .full (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0))) =
        ptsTo (allocaBase 0) .full (shaStateBytes sha256IV) := by
      rw [← sha2_cst16_iv_eq, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
    iApply (cut_hyp (Entails.of_eq hst_iv)); iSplitR [hdst hmsg]; · iFrame!
    iIntros hst
    let nbytes := 64 * (msg.length / 64)
    let st_mid := (chunks64 (msg.take nbytes)).foldl sha256CompressState sha256IV
    have hjoin :
        (ctx ∗ ptsToUninit a0 32 ∗ ptsTo a2 dqMsg msg ∗ ptsTo (allocaBase 0) .full (shaStateBytes st_mid)) ⊢
        VDec.V2.wpBlock onExit (hash256Cfg pl) haclHash256IR allocaBase
          (fun _ => (ptsTo a0 .full (sha256With sha256CompressState msg) ∗ ptsTo a2 dqMsg msg) ∗
            ptsToUninit (allocaBase 0) 32 ∗ emp)
          4 [.i64 ((a4.truncate 32).zeroExtend 64), .i64 a3, .i64 a2, .i64 a1, .i64 a0]
          (fun _ => ptsTo a0 .full (sha256With sha256CompressState msg) ∗ ptsTo a2 dqMsg msg) := by
      iStart as [#hctx' [hdst' [hmsg' hst']]]
      wp_steps
      have hnb_eq : (((a4.truncate 32).zeroExtend 64).truncate 32 &&& 0xffffffc0#32).zeroExtend 64 =
          BitVec.ofNat 64 nbytes := by
        simp only [BitVec.truncate, BitVec.zeroExtend, setWidth32_64]
        change (a4.truncate 32 &&& 0xffffffc0#32).zeroExtend 64 = _; rw [hx4_w]; exact and32_mask_c0 hmsg32
      have hnbytes_le : nbytes ≤ msg.length := Nat.mul_div_le msg.length 64
      wp_branch hb_lo
      · exfalso; rw [AtomSep.conditionHolds_CC_subPState, hnb_eq, decide_eq_true_eq, BitVec.lt_def] at hb_lo
        simp only [BitVec.toNat_ofNat, hx3_len] at hb_lo; omega
      let remLen := msg.length - nbytes
      have hrem64 : remLen ≤ 64 := by
        have := Nat.lt_div_mul_add (a := msg.length) (b := 64) (by decide); omega
      rw [ptsTo_take_drop_eq a2 dqMsg msg hnbytes_le (by omega)]
      iDestruct hmsg' as [hmsg_hi hmsg_lo]
      have hx0_arg : (a4.truncate 32).zeroExtend 64 = BitVec.ofNat 64 msg.length := by
        rw [hx4_w]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
      have hnb_tn : (BitVec.ofNat 64 nbytes).toNat = nbytes := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlast_fn : ctx ⊢ FnSpecAt onExit (pl.symAddr haclSha256UpdateLastSym)
          (haclSha256UpdateLastCallSpec msg.length remLen (a2 + BitVec.ofNat 64 nbytes) dqMsg
            (msg.drop nbytes) (allocaBase 0) st_mid) := by
        rw [hpl.sym_sha256_update_last]
        exact updateLast_fnSpecAt msg.length remLen (a2 + BitVec.ofNat 64 nbytes) dqMsg
          (msg.drop nbytes) (allocaBase 0) st_mid hcode_last hcode_upd hmemcpy_code hsym_memcpy
          hpl.ven_last_memcpy hpl.ven_last_update1 hpl.ven_last_update2
      iDestruct (hlast_fn) with [#hctx'] as #hlast
      dsimp only [haclSha256UpdateLastSym]
      wp_steps; rw [hnb_eq]
      wp_call (haclSha256UpdateLastCallSpec msg.length remLen (a2 + BitVec.ofNat 64 nbytes) dqMsg
        (msg.drop nbytes) (allocaBase 0) st_mid)
      dsimp only [haclSha256UpdateLastCallSpec, CallSpec.fn6_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hmsg_lo hst']
      · iSplit
        · refine ⟨by
              simp only [BitVec.truncate, BitVec.zeroExtend, setWidth32_64]
              change ((a4.truncate 32).zeroExtend 64).toNat = msg.length
              rw [hx0_arg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
            hrem64, by
              simp only [BitVec.truncate, BitVec.zeroExtend, setWidth32_64]
              change (a4.truncate 32 &&& 0x3f#32) = BitVec.ofNat 32 remLen; rw [hx4_w]; exact and32_mask_3f,
            rfl, by rw [List.length_drop, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnb_tn]; omega), hx3_len, hnb_tn],
            by rw [List.length_drop], ?_, rfl, by decide, hbnd_ab⟩
          have hm := Nat.mod_le (a2.toNat + nbytes) (2 ^ 64); rw [BitVec.toNat_add, hnb_tn, List.length_drop]; omega
        · iFrame
      iIntros [hmsg_lo hst']
      rw [List.take_of_length_le (by rw [List.length_drop] : (msg.drop nbytes).length ≤ remLen)]
      let st_last := haclUpdateLastState sha256CompressState msg.length (msg.drop nbytes) st_mid
      wp_steps; wp_branch hb_ls
      · exfalso; rw [AtomSep.conditionHolds_LS_subPState, decide_eq_true_eq, BitVec.le_def] at hb_ls
        simp only [BitVec.toNat_ofNat] at hb_ls; omega
      have hst_chunks : ptsTo (allocaBase 0) .full (shaStateBytes st_last) =
          (ptsTo (allocaBase 0) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 0)) ∗
           ptsTo (allocaBase 0 + 16#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 16))) := by
        conv_lhs => rw [bytes32_chunks2 (shaStateBytes st_last) (length_shaStateBytes st_last)]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
      rw [hst_chunks]; iDestruct hst' as [hst0 hst1]
      wp_steps
      rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
      have hdst_eq :
          (ptsTo a0 .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
              (word128OfBytesLE (shaStateBytes st_last) 0) 0#128)) ∗
           ptsTo (a0 + 16#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
              (word128OfBytesLE (shaStateBytes st_last) 16) 0#128))) =
          ptsTo a0 .full (sha256With sha256CompressState msg) := by
        rw [evalSimdTwoRegMiscVal_rev32_16b, evalSimdTwoRegMiscVal_rev32_16b,
            ← haclHash256Pure_eq_sha256With sha256CompressState msg, ← shaStateBytes_rev32_pair_eq st_last,
            ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
      iApply (cut_hyp (Entails.of_eq hdst_eq)); iSplitR [hmsg_hi hmsg_lo hst0 hst1]; · iFrame!
      iIntros hdst_out
      iCombine hst0 hst1 as hst_all; rw [← hst_chunks]
      iMod (ptsTo_uninit_of_full (allocaBase 0) (shaStateBytes st_last)) with [hst_all] as hab_u
      rw [length_shaStateBytes st_last]; wp_ret
    wp_branch hb_cbz
    · have hdiv0 : msg.length / 64 = 0 := by
        have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w; rw [beq_iff_eq.mp hb_cbz] at hz
        have htn := congrArg BitVec.toNat hz; simp only [BitVec.setWidth_zero, BitVec.toNat_ofNat] at htn; omega
      rw [show sha256IV = st_mid by
        dsimp only [st_mid, nbytes]; rw [hdiv0, Nat.mul_zero, List.take_zero,
          chunks64_of_length_lt (by decide), List.foldl_nil]]
      iApply (hjoin); iFrame!
    · have hge64 : 64 ≤ msg.length := by
        by_contra hlt; have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w; rw [Nat.div_eq_of_lt (by omega)] at hz
        exact (beq_eq_false_iff_ne.mp hb_cbz) ((setWidth32_64 _).symm.trans (congrArg (BitVec.setWidth 32) hz))
      wp_steps; wp_jump
      rw [add64_lsr6_eq hx3_len hmsg_max, lsr6_zext32_of_lt32 hmsg32 hx4_w,
          show msg.length / 64 = (msg.length / 64 - 1) + 1 by omega]
      iApply (hash256_v2_loop (dqMsg := dqMsg) hcode_upd hbnd_ab (msg.length / 64 - 1) a2 a3 msg sha256IV
        (by omega) (by have := Nat.mul_div_le msg.length 64; omega) hmsg_max hbnd_msg hx3_len)
      iFrame; iIntros [hmsg' hst']
      rw [show (chunks64 (msg.take (64 * (msg.length / 64 - 1 + 1)))).foldl sha256CompressState sha256IV = st_mid by
        dsimp only [st_mid, nbytes]; rw [show msg.length / 64 - 1 + 1 = msg.length / 64 by omega]]
      iApply (hjoin); iFrame!
  exact abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => by dsimp only [haclHash256UninitSpec, haclHash256UninitCallSpec, CallSpec.fn5_void]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl) hfn

theorem hacl_hash_256_sym_ok (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclHash256Spec]
  refine (fun {A B C R : SepProp} {P : Prop} {pc post} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) =>
      Reaches.mono_pre (P := A ∗ B ∗ C ∗ ⌜P⌝ ∗ R) (by sep_perm) (Reaches.pure_left hk))
    fun ⟨hx0, hx1_ge32, hdst32, hbnd_dst, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩ => ?_
  sep_rw [ptsTo_take_drop_eq dstA .full dst hdst32 (by omega), ptsTo_uninit_of_full dstA (dst.take 32)]
  rw [List.length_take_of_le hdst32]
  have hok := Reaches.frame (ptsTo (dstA + 32#64) .full (dst.drop 32))
    ((hacl_hash_256_uninit_sym_ok (onExit := onExit) dstA msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy)
      rb0 480 hsp (Nat.le_refl 480))
  dsimp only [haclHash256UninitSpec] at hok
  have hp : rb0.x0 = dstA ∧ 32 ≤ rb0.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧
      rb0.x2 = msgA ∧ rb0.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧
      msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb0.x4.truncate 32 = BitVec.ofNat 32 msg.length :=
    ⟨hx0, hx1_ge32, by omega, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok)
  rw [ptsTo_append (by rw [sha256With_length, List.length_drop]; omega),
      sha256With_length, sepConj_assoc, sepExists_sepConj_left]
  exact sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans (by sep_perm) (sepExists_intro _ rb'))

theorem hacl_hash_256_atom_ok (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id)
      ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  rw [← hpl.sym_hash_256]
  exact hacl_hash_256_sym_ok dstA dst msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy

theorem hacl_hash_256_in_runtime_ctx (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) :=
  hacl_hash_256_sym_ok dstA dst msgA dqMsg msg hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

end Hash256Ok

end LibsignalBinary.Proofs.Crypto.Sha2.HaclApi
