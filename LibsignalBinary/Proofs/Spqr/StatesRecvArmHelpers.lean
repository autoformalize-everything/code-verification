/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Budgets, Relocatability, & Combinators (`StatesRecvArmHelpers`)

Shared heap/stack budgets (`statesRecvStackNeed`, `statesRecvPhysNeed`, `statesRecvSlotsNeed`),
`Relocatable` instances, epoch-comparison lemmas, `DropVecSlot`, spatial focus combinators, and
`StatesRecvResultOwn` packing helpers for `statesRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.Pure (
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE leBytes128_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  EpochSecret States MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (KeysUnsampled HeaderSent)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (HeaderReceived)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsToU64 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedHeaderReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (OptEpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)

/-! ## 1. Heap/Stack Budgets & Additional `Relocatable` Instances -/

/-- Maximum callee stack requirement across all calls reachable from `statesRecvAtom`. -/
@[expose] def statesRecvMaxCalleeSN {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) : Nat :=
  Nat.max 16 <| Nat.max deps.deallocSN <| Nat.max deps.addChunkSN <|
  Nat.max deps.decodedMsgSN <| Nat.max deps.dropPoly16SN <| Nat.max deps.dropSortedSet16SN <|
  Nat.max deps.dropCt2SampledSN <| Nat.max deps.dropEkRecvCt1SampledSN <|
  Nat.max deps.dropHeaderSentSN <| Nat.max deps.dropCt1RecvSN <|
  Nat.max deps.dropEkSentCt1RecvSN <| Nat.max contracts.ct2NextSN <|
  Nat.max contracts.ct1RecvEkSN <| Nat.max contracts.sendCt2SN <|
  Nat.max contracts.sendCt2EncSN <| Nat.max contracts.ekRecvAckSN <|
  Nat.max contracts.ct1AckSN <| Nat.max contracts.noHdrSN <|
  Nat.max contracts.keysSampledSN <| Nat.max contracts.hdrSentSN <|
  Nat.max contracts.ct1RecvSN contracts.ekSentCt1SN

/-- Total stack requirement of `States::recv` (`0x10a0 = 4256` B frame + max callee stack). -/
@[expose] def statesRecvStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) : Nat :=
  0x10a0 + statesRecvMaxCalleeSN deps contracts

/-- Per-variant physical heap requirement of `States::recv`. -/
@[expose] def statesRecvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .keysUnsampled _ => 0
  | .keysSampled s => contracts.keysSampledPN s
  | .headerSent s => contracts.hdrSentPN s
  | .ct1Received _ => contracts.ct1RecvPN
  | .ekSentCt1Received s => contracts.ekSentCt1PN s
  | .noHeaderReceived s => contracts.noHdrPN s
  | .headerReceived _ => 0
  | .ct1Sampled s =>
    deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded +
      contracts.sendCt2PN s.uc.ct1.length + contracts.sendCt2EncPN
  | .ekReceivedCt1Sampled s => contracts.ekRecvAckPN s.uc.ct1.length
  | .ct1Acknowledged s => contracts.ct1AckPN s
  | .ct2Sampled _ => 0

/-- Per-variant VMA-slot requirement of `States::recv`. -/
@[expose] def statesRecvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .keysUnsampled _ => 0
  | .keysSampled s => contracts.keysSampledSlN s
  | .headerSent s => contracts.hdrSentSlN s
  | .ct1Received _ => contracts.ct1RecvSlN
  | .ekSentCt1Received s => contracts.ekSentCt1SlN s
  | .noHeaderReceived s => contracts.noHdrSlN s
  | .headerReceived _ => 0
  | .ct1Sampled s =>
    deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded +
      contracts.sendCt2SlN + contracts.sendCt2EncSlN
  | .ekReceivedCt1Sampled _ => contracts.ekRecvAckSlN
  | .ct1Acknowledged s => contracts.ct1AckSlN s
  | .ct2Sampled _ => 0

theorem relocatable_unchunkedKeysUnsampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : KeysUnsampled (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedKeysUnsampledOwn block p .full u) := by
  unfold UnchunkedKeysUnsampledOwn
  exact Relocatable.bound_left (Relocatable.seq
    (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))

theorem relocatable_unchunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : HeaderSent (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedHeaderSentOwn block p .full u) := by
  unfold UnchunkedHeaderSentOwn; refine Relocatable.bound_left ?_
  have h := Relocatable.seq (Relocatable.seq (Relocatable.seq
    (relocatable_authenticatorOwn block u.auth) (relocatable_spqrByteVecOwn block u.ek))
    (relocatable_spqrByteVecOwn block u.dk)) (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · change (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.ek) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.dk) ∗
      ptsToU64 (p + 0x60#64) .full u.epoch) ⊢ _; sep_perm
  · change _ ⊢ (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.ek) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.dk) ∗
      ptsToU64 (p + 0x60#64) .full u.epoch); sep_perm

theorem relocatable_unchunkedHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : HeaderReceived (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedHeaderReceivedOwn block p .full u) := by
  unfold UnchunkedHeaderReceivedOwn; refine Relocatable.bound_left ?_
  have h := Relocatable.seq (Relocatable.seq
    (relocatable_authenticatorOwn block u.auth) (relocatable_spqrByteVecOwn block u.hdr))
    (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · change ((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      ptsToU64 (p + 0x48#64) .full u.epoch) ⊢ _; sep_perm
  · change _ ⊢ ((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      ptsToU64 (p + 0x48#64) .full u.epoch); sep_perm

theorem relocatable_epochSecretOwn (block : BitVec 64 → Nat → SepProp) (es : EpochSecret) :
    Relocatable 0x20 (fun p => EpochSecretOwn block p .full es) := by
  unfold EpochSecretOwn
  exact Relocatable.bound_left (Relocatable.seq
    (relocatable_spqrByteVecOwn block es.secret) (relocatable_ptsToU64 es.epoch))

/-! ## 2. Stack Arithmetic, Byte-Slice, & Spatial Focus Combinators -/

theorem sp_sub_toNat {sp : BitVec 64} {frame : Nat}
    (hframe : frame ≤ sp.toNat) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
  have hmod : (BitVec.ofNat 64 frame).toNat = frame := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmod]; exact hframe), hmod]

theorem sp_sub_add_bnd_al8 {sp : BitVec 64} {frame off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : off + sz ≤ frame) (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (h64 : frame < 2 ^ 64) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt; have hsub := sp_sub_toNat hframe h64
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem memcpy_pure (bs : List (BitVec 8)) (dst src szBv : BitVec 64) (sz : Nat)
    (hsz : szBv.toNat = sz) (hlen : bs.length = sz)
    (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64) :
    bs.length = szBv.toNat ∧ dst.toNat + szBv.toNat ≤ 2 ^ 64 ∧ src.toNat + szBv.toNat ≤ 2 ^ 64 := by
  rw [hsz]; exact ⟨hlen, hdst, hsrc⟩

theorem leBytes64_length (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
theorem leBytes128_length (v : BitVec 128) : (leBytes128 v).length = 16 := rfl

theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (l := bs.drop 16) (by simp [h]), List.take_append_drop]

@[simp] theorem leBytes128_append64_simp (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := leBytes128_append hi lo

theorem bs_split {bs : List (BitVec 8)} {n1 n2 : Nat} (h : bs.length = n1 + n2) :
    ∃ b1 b2 : List (BitVec 8), b1.length = n1 ∧ b2.length = n2 ∧ bs = b1 ++ b2 :=
  ⟨bs.take n1, bs.drop n1, by simp; omega, by simp; omega, (List.take_append_drop n1 bs).symm⟩

theorem words64_split_8 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (rest : List (BitVec 8)), rest.length = n ∧ bs = leBytes64 w ++ rest := by
  refine ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega, ?_⟩
  rw [leBytes64_word64_exact (by simp; omega), List.take_append_drop]

theorem bs_words1 {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ w0 : BitVec 64, bs = leBytes64 w0 :=
  ⟨word64OfBytesLE bs 0, (leBytes64_word64_exact h).symm⟩

theorem bs_words4 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) := by
  rcases words64_split_8 (n := 24) h with ⟨w0, r1, hr1, rfl⟩
  rcases words64_split_8 (n := 16) hr1 with ⟨w1, r2, hr2, rfl⟩
  rcases words64_split_8 (n := 8) hr2 with ⟨w2, r3, hr3, rfl⟩
  rcases bs_words1 hr3 with ⟨w3, rfl⟩
  exact ⟨w0, w1, w2, w3, rfl⟩

theorem ptsTo_merge_zero (base : BitVec 64) (o2 : Nat) (b1 b2 : List (BitVec 8))
    (ho : b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo base .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo base .full (b1 ++ b2) := by
  subst ho; rw [ptsTo_append h64]

theorem ptsTo_merge_off (base : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  subst ho; rw [ptsTo_append h64, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Exposed `(cap, ptr)` words + conditional heap block for inline `cbz cap; bl __rust_dealloc`. -/
@[expose] def DropVecSlot (block : BitVec 64 → Nat → SepProp) (cap ptr : BitVec 64) : SepProp :=
  if cap = 0#64 then emp
  else ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap.toNat ∗ block ptr cap.toNat

theorem spqrByteVecOwn_to_dropVecSlot (block : BitVec 64 → Nat → SepProp)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block addr .full bs ⊢
      |==> ∃ₛ (cap dPtr : BitVec 64),
        ptsToU64 addr .full cap ∗ ptsToU64 (addr + 8#64) .full dPtr ∗
        ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block cap dPtr := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro dPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hcap63, hnz, hd64⟩
  have hcap_val : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let Q : SepProp := ∃ₛ (capBv pBv : BitVec 64),
    ptsToU64 addr .full capBv ∗ ptsToU64 (addr + 8#64) .full pBv ∗
    ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block capBv pBv
  have h3 : ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length) ⊢
      |==> ptsToUninit (addr + 16#64) 8 := ptsTo_uninit_of_full _ _
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    refine Entails.trans (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ h3)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepExists_intro
      (fun capBv => ∃ₛ pBv, ptsToU64 addr .full capBv ∗ ptsToU64 (addr + 8#64) .full pBv ∗
        ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block capBv pBv) 0#64)
    refine Entails.trans ?_ (sepExists_intro
      (fun pBv => ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full pBv ∗
        ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block 0#64 pBv) dPtr)
    unfold DropVecSlot; simp only [↓reduceIte]; sep_perm
  · simp only [hc0, ↓reduceIte]
    have h1 : ptsTo dPtr .full bs ⊢ |==> ptsToUninit dPtr bs.length := ptsTo_uninit_of_full _ _
    have h12 : (ptsTo dPtr .full bs ∗ ptsToUninit (dPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
        |==> ptsToUninit dPtr cap := by
      refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_)))
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hlen]
    have h123 : ((ptsTo dPtr .full bs ∗ ptsToUninit (dPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
        ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        |==> (ptsToUninit dPtr cap ∗ ptsToUninit (addr + 16#64) 8) := by
      let lenSlot := ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length)
      have ha : ((ptsTo dPtr .full bs ∗ ptsToUninit (dPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
          lenSlot) ⊢ |==> (ptsToUninit dPtr cap ∗ lenSlot) :=
        Entails.trans (sepConj_mono_left lenSlot h12) (bupd_frame_r (ptsToUninit dPtr cap) lenSlot)
      have hb : (ptsToUninit dPtr cap ∗ lenSlot) ⊢
          |==> (ptsToUninit dPtr cap ∗ ptsToUninit (addr + 16#64) 8) :=
        Entails.trans (sepConj_mono_right (ptsToUninit dPtr cap) h3)
          (bupd_frame_l (ptsToUninit dPtr cap) (ptsToUninit (addr + 16#64) 8))
      exact Entails.trans ha (Entails.trans (bupd_mono hb) (Entails.of_eq (bupd_trans _)))
    have hcnz : BitVec.ofNat 64 cap ≠ 0#64 := fun e => hc0 (by simpa [hcap_val] using congrArg BitVec.toNat e)
    refine Entails.trans (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ h123)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepExists_intro
      (fun capBv => ∃ₛ pBv, ptsToU64 addr .full capBv ∗ ptsToU64 (addr + 8#64) .full pBv ∗
        ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block capBv pBv) (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro
      (fun pBv => ptsToU64 addr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (addr + 8#64) .full pBv ∗
        ptsToUninit (addr + 16#64) 8 ∗ DropVecSlot block (BitVec.ofNat 64 cap) pBv) dPtr)
    unfold DropVecSlot; simp only [hcnz, ↓reduceIte, hcap_val]
    exact Entails.trans (pure_sepConj_intro_left hnz Entails.rfl) (by sep_perm)

theorem reaches_open_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall : SepProp} {F : α → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (F x ∗ rest) post)
    (hperm : Pall ⊢ (∃ₛ x : α, F x) ∗ rest := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_; rw [sepExists_sepConj_left]; exact Reaches.exists_left hk

theorem reaches_pure_focus {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc rest post)
    (hperm : Pall ⊢ ⌜φ⌝ ∗ rest := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

theorem reaches_reloc_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {Pall rest : SepProp} {post : BitVec 64 → SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo ptr .full bs ∗ H ∗ rest) post)
    (hperm : Pall ⊢ P ptr ∗ rest := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono (hrel ptr hbnd) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst
  refine Reaches.mono_pre
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ rest) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ rest)) ?_
  exact Reaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

theorem reaches_mat_uninit_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ rest) post)
    (hperm : Pall ⊢ ptsToUninit addr len ∗ rest := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_split_uninit_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (addr : BitVec 64) {n : Nat} (n1 n2 : Nat)
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc
      (ptsToUninit addr n1 ∗ ptsToUninit (addr + BitVec.ofNat 64 n1) n2 ∗ rest) post)
    (hperm : Pall ⊢ ptsToUninit addr n ∗ rest := by sep_frame; exact Entails.rfl)
    (hn : n = n1 + n2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_; rw [hn, ptsToUninit_add h64, sepConj_assoc]; exact hk

theorem reaches_bupd_focus {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hab : A ⊢ |==> B) (hk : Reaches onExit pc (B ∗ R) post)
    (hperm : P ⊢ A ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R hab) (bupd_frame_r B R))) hk

theorem bupd_uninit_u64 (addr w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 := ptsTo_uninit_of_full addr (leBytes64 w)

/-! ## 3. Result Envelope Packing Helpers (`OptEpochSecret`, `States`) -/

theorem pack_optEpochSecret_none (block : BitVec 64 → Nat → SepProp)
    (ptr w20 : BitVec 64) (b1d0 : List (BitVec 8))
    (hbnd : ptr.toNat + 0x20 ≤ 2 ^ 64) (hb1d0 : b1d0.length = 16) :
    ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ⊢
      OptEpochSecretOwn block ptr .full none := by
  unfold OptEpochSecretOwn
  rw [← ptsTo_merge_zero ptr 8 (leBytes64 vecNoneNicheWord) (leBytes64 w20 ++ b1d0) rfl (by simp [hb1d0])]
  refine Entails.trans ?_ (sepExists_intro
    (fun pad => ⌜ptr.toNat + 0x20 ≤ 2 ^ 64 ∧ pad.length = 24⌝ ∗
      ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full pad)
    (leBytes64 w20 ++ b1d0))
  exact pure_sepConj_intro_left ⟨hbnd, by simp [hb1d0]⟩ Entails.rfl

theorem pack_tagged_statesOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr tag : BitVec 64) (sz : Nat)
    (st : States spqrPolyApi (spqrAuthApi F))
    (fullBs payloadBs : List (BitVec 8)) (H : SepProp)
    (hfull : fullBs.length = 928) (hsz : 8 + sz ≤ 928) (hpay : payloadBs.length = sz)
    (hpref : fullBs.take (8 + sz) = leBytes64 tag ++ payloadBs)
    (hbuild : (ptsToU64 outPtr .full tag ∗
      (ptsTo (outPtr + 8#64) .full payloadBs ∗ H) ∗
      ptsTo (outPtr + BitVec.ofNat 64 (8 + sz)) .full (fullBs.drop (8 + sz))) ⊢
      StatesOwn block outPtr .full st) :
    (ptsTo outPtr .full fullBs ∗ H) ⊢ StatesOwn block outPtr .full st := by
  have hsplit : fullBs = (leBytes64 tag ++ payloadBs) ++ fullBs.drop (8 + sz) := by
    rw [← hpref, List.take_append_drop]
  have hdlen : (fullBs.drop (8 + sz)).length = 928 - (8 + sz) := by simp [hfull]
  rw [hsplit, ← ptsTo_merge_zero outPtr (8 + sz) (leBytes64 tag ++ payloadBs) _
      (by simp [hpay]) (by simp [hpay, hdlen]; omega),
    ← ptsTo_merge_zero outPtr 8 (leBytes64 tag) payloadBs rfl (by simp [hpay]; omega)]
  exact Entails.trans (by sep_perm) hbuild

end LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
