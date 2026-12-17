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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.ABI.V2
import ProofLib.IPM
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import GeneratedLean.VDec.SpqrStatesIntoPbDecomp
meta import Lean
meta import ProofLib.Sep.Tactics

/-!
# SPQR `States::into_pb` ProofLib V2 Verification & Top-Level `AbiCallOk` Contracts (`StatesIntoPb`)

Verifies `spqr::v1::chunked::states::serialize::States::into_pb` (`615` ARM64 instructions,
acyclic `sret` `x8`/`x0`) via ProofLib V2 (`VDec.V2.wpBlock`, `FnSpecAt`, `CallSpec`, and native
`iMaterialize` on `ptsToUninit (ab 0) 160` for Rust enum uninit stack padding) over
`GeneratedLean.VDec.SpqrStatesIntoPbDecomp.spqrStatesIntoPbIR`, lifted to `AtomSep.AbiCallOk`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepImp_intro sepImp_mp
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  pers_eq_self pers_dup_box
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.Pure (leBytes128_append leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States ProtoPolynomialEncoder ProtoPolynomialDecoder
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrStatesIntoPbSym extMemcpySym
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  StatesOwn statesIntoPbSpec polyEncoderIntoPbCallSpec polyDecoderIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32
  relocatable_vecHdr24 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbAtom statesIntoPbJtAtom polyEncoderIntoPbAtom polyDecoderIntoPbAtom
  SpqrStatesIntoPbPlacement optAllocPhysCost optAllocSlotsCost
  statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
  statesIntoPbCt1Bounded StatesIntoPbDeps
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen_align8
  memcpyUninitV2Spec rdlAllocV2Spec freeBlockBudgetV2Spec rustNoAllocShimV2Spec
  pure_intro_left add_bound_le
  v2_wpOps_bupd_conseq v2_wpBlock_bupd_conseq v2_wpBlock_enter v2_wpOps_pure_eq
  v2_wpOps_load64_u64 v2_wpOps_loadPair64_u64 v2_wpOps_loadQ_u64 v2_wpOps_loadPairQ_u64
  v2_wpOps_load16_u32_slice
  v2_wpOps_store64_bupd v2_wpOps_storePair64_bupd v2_wpOps_storeQ_bupd v2_wpOps_storePairQ_bupd
  v2_wpOps_nil_jump v2_wpOps_nil_condBr v2_wpOps_nil_ret v2_wpOps_nil_switch
)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)
open GeneratedLean.VDec.SpqrStatesIntoPbDecomp (
  spqrStatesIntoPbMachCFG spqrStatesIntoPbHints spqrStatesIntoPbIR
  spqrStatesIntoPb_decompiled
)
open VDec.IR (
  Op Val BlockId IRFn AllocaId AllocaBaseOk allocasUninit envGet envGetList
)
open VDec.Lift (FrameLayout)
open VDec.V2 (
  CallCfg wpOps wpBlock wpSwitch wpOps_call_0 wpOps_call_1 wpSwitch_cons
  abiValOfVal abiValsOfVals
)

/-! ## 1. Arithmetic, Proto `Relocatable`, `leBytes64List`, & PB Packing Helpers -/

private theorem sepEx {α : Type*} {P : SepProp} {Φ : α → SepProp} (a : α) (h : P ⊢ Φ a) :
    P ⊢ ∃ₛ x, Φ x :=
  Entails.trans h (sepExists_intro Φ a)

private theorem pers_dup_self (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ ctx ∗ ctx := by
  have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
  exact Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _))
    (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))

private theorem add_align8_le {p : BitVec 64} {k total : Nat}
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + total ≤ 2 ^ 64)
    (hk8 : k % 8 = 0 := by decide) (hlt : k < total := by omega) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hp := p.isLt
  have hk64 : k < 2 ^ 64 := by omega
  have hsum : p.toNat + k < 2 ^ 64 := by omega
  have hmod : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_add, hmod, Nat.mod_eq_of_lt hsum]
  omega

private theorem relocatable_sepExists_bound_pure {α : Type} {n : Nat}
    {φ : α → Prop} {Body : α → BitVec 64 → SepProp}
    (hbody : ∀ x, φ x → Relocatable n (Body x)) :
    Relocatable n (fun p => ∃ₛ x, ⌜p.toNat + n ≤ 2 ^ 64 ∧ φ x⌝ ∗ Body x p) := by
  have hcore : Relocatable n (fun p => ∃ₛ x, ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ ⌜φ x⌝ ∗ Body x p) :=
    Relocatable.sepExists fun x =>
      Relocatable.bound_left (Relocatable.pure_left (φ x) fun h => hbody x h)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply sepExists_elim; intro x
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hφ
    exact sepEx x (pure_intro_left ⟨hbnd, hφ⟩)
  · apply sepExists_elim; intro x
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hφ⟩
    exact sepEx x (Entails.trans (pure_intro_left hφ) (pure_intro_left hbnd))

private theorem relocatable_spqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
         block bufPtr (cap * 24)
       else emp)
  let φ : Prop :=
    vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64
  have hcore := Relocatable.bound_left (Relocatable.pure_left φ fun _ =>
    Relocatable.frame_const R (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 vecs.length)))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hp'
    apply pure_sepConj_elim_left; intro hrest
    refine Entails.trans ?_ (pure_intro_left ⟨hp', hrest⟩)
    dsimp only [R]; sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    exact Entails.trans (by sep_perm) (Entails.trans (pure_intro_left hrest) (pure_intro_left hp'))

private theorem relocatable_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialEncoder) :
    Relocatable 0x38 (fun p => ProtoPolyEncoderOwn block p .full pb) := by
  unfold ProtoPolyEncoderOwn
  refine relocatable_sepExists_bound_pure fun pad hpad => ?_
  have h56 := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
        (relocatable_spqrNestedByteVecOwn block pb.polys))
      (relocatable_ptsToU32 pb.idx))
    (relocatable_ptsTo pad hpad)
  exact Relocatable.congr (fun p _ => ⟨by
    change (((_ ∗ _) ∗ _) ∗ _) ⊢ _; sep_perm, by
    change _ ⊢ (((_ ∗ _) ∗ _) ∗ _); sep_perm⟩) h56

private theorem relocatable_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialDecoder) :
    Relocatable 0x28 (fun p => ProtoPolyDecoderOwn block p .full pb) := by
  unfold ProtoPolyDecoderOwn
  refine relocatable_sepExists_bound_pure fun pad hpad => ?_
  have h40 := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
          (relocatable_ptsToU32 pb.ptsNeeded))
        (relocatable_ptsToU32 pb.polys))
      (relocatable_ptsToU8 (if pb.isComplete then 1#8 else 0#8)))
    (relocatable_ptsTo pad hpad)
  exact Relocatable.congr (fun p _ => ⟨by
    change ((((_ ∗ _) ∗ _) ∗ _) ∗ _) ⊢ _; sep_perm, by
    change _ ⊢ ((((_ ∗ _) ∗ _) ∗ _) ∗ _); sep_perm⟩) h40

private theorem leBytes128_eq_extractLsb' (v : BitVec 128) :
    leBytes128 v = leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64) := by
  have hv : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_append]
    by_cases h : i < 64
    · rw [dite_eq_left h, BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
    · rw [dite_eq_right h, BitVec.getElem_extractLsb', show 64 + (i - 64) = i by omega,
          BitVec.getLsbD_eq_getElem hi]
  conv => lhs; rw [hv]
  exact leBytes128_append _ _

private def leBytes64List (ws : List (BitVec 64)) : List (BitVec 8) :=
  ws.flatMap leBytes64

private theorem leBytes64List_length (ws : List (BitVec 64)) :
    (leBytes64List ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [leBytes64List] at ih ⊢; omega

private theorem leBytes64List_append (xs ys : List (BitVec 64)) :
    leBytes64List (xs ++ ys) = leBytes64List xs ++ leBytes64List ys :=
  List.flatMap_append

private theorem ptsTo_leBytes64List_cons (a : BitVec 64) (w : BitVec 64) (ws : List (BitVec 64))
    (h64 : 8 + ws.length * 8 ≤ 2 ^ 64) :
    ptsTo a .full (leBytes64List (w :: ws)) =
      (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full (leBytes64List ws)) := by
  change ptsTo a .full (leBytes64 w ++ leBytes64List ws) = _
  rw [ptsTo_append (by simp [leBytes64List_length]; exact h64)]
  rfl

private theorem ptsTo_leBytes64List_singleton (a : BitVec 64) (w : BitVec 64) :
    ptsTo a .full (leBytes64List [w]) = ptsToU64 a .full w := by
  change ptsTo a .full (leBytes64 w ++ []) = _
  rw [List.append_nil]; rfl

private theorem words64_split_8 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (rest : List (BitVec 8)),
      rest.length = n ∧ bs = leBytes64 w ++ rest := by
  refine ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega, ?_⟩
  have htake : (bs.take 8).length = 8 := by simp; omega
  have hw : leBytes64 (word64OfBytesLE (bs.take 8) 0) = bs.take 8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hw, List.take_append_drop]

private theorem bs_to_u64s : ∀ (n : Nat) {bs : List (BitVec 8)}, bs.length = n * 8 →
    ∃ ws : List (BitVec 64), ws.length = n ∧ bs = leBytes64List ws
  | 0, bs, h => ⟨[], rfl, by simp [leBytes64List, List.eq_nil_of_length_eq_zero h]⟩
  | n + 1, bs, h => by
    have h' : bs.length = 8 + n * 8 := by omega
    rcases words64_split_8 h' with ⟨w, rest, hrest, rfl⟩
    rcases bs_to_u64s n hrest with ⟨ws, hlen, rfl⟩
    exact ⟨w :: ws, by simp [hlen], rfl⟩

private theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64List [w0, w1, w2] := by
  rcases bs_to_u64s 3 h with ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, hbs⟩

private theorem bs_words5 {bs : List (BitVec 8)} (h : bs.length = 40) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4] := by
  rcases bs_to_u64s 5 h with ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, hbs⟩

private theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4, w5] := by
  rcases bs_to_u64s 6 h with
    ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, w5, hbs⟩

private theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4, w5, w6] := by
  rcases bs_to_u64s 7 h with
    ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | _⟩⟩⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, w5, w6, hbs⟩

private def u64sOff (a : BitVec 64) (off : Nat) : List (BitVec 64) → SepProp
  | [] => emp
  | [w] => ptsToU64 (a + BitVec.ofNat 64 off) .full w
  | w :: ws => ptsToU64 (a + BitVec.ofNat 64 off) .full w ∗ u64sOff a (off + 8) ws

private theorem ptsTo_split_u64_3 (a w0 w1 w2 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_leBytes64List_cons _ _ _ (by simp),
      ptsTo_leBytes64List_singleton]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_5 (a w0 w1 w2 w3 w4 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_leBytes64List_cons _ _ _ (by simp),
      ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_6 (a w0 w1 w2 w3 w4 w5 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4, w5]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_7 (a w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4, w5, w6]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5 ∗
       ptsToU64 (a + 48#64) .full w6) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private abbrev Init19 := Fin 19 → BitVec 64

private def init152 (a : BitVec 64) (u : Init19) : SepProp :=
  u64sOff a 8
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9,
     u 10, u 11, u 12, u 13, u 14, u 15, u 16, u 17, u 18]

private theorem ptsTo_split_init160 (a : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 160) :
    ptsTo a .full bs ⊢ ∃ₛ u0 : BitVec 64, ∃ₛ u : Init19, ptsToU64 a .full u0 ∗ init152 a u := by
  rcases bs_to_u64s 20 h with ⟨ws, hlen, rfl⟩
  rcases ws with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | ⟨u16,
    _ | ⟨u17, _ | ⟨u18, _ | ⟨u19, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  let u : Init19 :=
    ![u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]
  refine sepEx u0 (sepEx u (Entails.of_eq ?_))
  change ptsTo a .full (leBytes64List
    ([u0, u1, u2, u3, u4, u5, u6] ++ [u7, u8, u9, u10, u11, u12, u13] ++
      [u14, u15, u16, u17, u18, u19])) = _
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]),
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]),
      ptsTo_split_u64_7, ptsTo_split_u64_7, ptsTo_split_u64_6]
  simp only [init152, u64sOff, u, leBytes64List_length, List.length_append, List.length_cons,
    List.length_nil, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  sep_perm

private theorem ptsTo_merge_u64_28 (a : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64) :
    u64sOff a 0
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27] =
    ptsTo a .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) := by
  change _ = ptsTo a .full (leBytes64List
    ([w0, w1, w2, w3, w4, w5, w6] ++ ([w7, w8, w9, w10, w11, w12, w13] ++
      ([w14, w15, w16, w17, w18, w19, w20] ++ [w21, w22, w23, w24, w25, w26, w27]))))
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      ptsTo_split_u64_7]
  simp only [u64sOff, leBytes64List_length, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.add_zero]
  sep_perm

private theorem optProtoAuthenticatorOwn_some_intoPb {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) :
    OptProtoAuthenticatorOwn block ptr dq (some ((spqrAuthApi F).into_pb auth)) =
      AuthenticatorOwn block ptr dq auth := rfl

private theorem optPolyEncoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (enc : PolyEncoder) :
    OptPolyEncoderPBOwn block ptr dq (some (spqrPolyApi.encoder_into_pb enc)) =
      ProtoPolyEncoderOwn block ptr dq enc.intoPb := rfl

private theorem optPolyDecoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (dec : PolyDecoder) :
    OptPolyDecoderPBOwn block ptr dq (some (spqrPolyApi.decoder_into_pb dec)) =
      ProtoPolyDecoderOwn block ptr dq dec.intoPb := rfl

private theorem pack_u64 {a w : BitVec 64} {ws : List (BitVec 64)} {P R G : SepProp}
    (hperm : P ⊢ ptsTo a .full (leBytes64List (w :: ws)) ∗ R := by sep_frame; exact Entails.rfl)
    (h64 : 8 + ws.length * 8 ≤ 2 ^ 64 := by simp)
    (hnext : (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full (leBytes64List ws) ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [ptsTo_leBytes64List_cons a w ws h64, sepConj_assoc]
  exact hnext

private theorem pack_rec {a : BitVec 64} {xs ws : List (BitVec 64)} {bs : List (BitVec 8)}
    {P H R G : SepProp} {Q : BitVec 64 → SepProp} {sz : Nat}
    (hbs : bs = leBytes64List xs)
    (hrec : ∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst)
    (hperm : P ⊢ ptsTo a .full (leBytes64List (xs ++ ws)) ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hsz : xs.length * 8 = sz := by simp)
    (h64 : xs.length * 8 + ws.length * 8 ≤ 2 ^ 64 := by simp)
    (hbnd : a.toNat + sz ≤ 2 ^ 64)
    (hnext : (Q a ∗ ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws) ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]; exact h64),
      leBytes64List_length, hsz, ← hbs]
  refine Entails.trans (by sep_perm :
      (ptsTo a .full bs ∗ ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws)) ∗ H ∗ R ⊢
      (ptsTo a .full bs ∗ H) ∗ (ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws) ∗ R)) ?_
  exact Entails.trans (sepConj_mono_left _ (hrec a hbnd)) hnext

private theorem pack_rec_last {a : BitVec 64} {xs : List (BitVec 64)} {bs : List (BitVec 8)}
    {P H R G : SepProp} {Q : BitVec 64 → SepProp} {sz : Nat}
    (hbs : bs = leBytes64List xs)
    (hrec : ∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst)
    (hperm : P ⊢ ptsTo a .full (leBytes64List xs) ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hbnd : a.toNat + sz ≤ 2 ^ 64)
    (hnext : (Q a ∗ R) ⊢ G) : P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [← hbs]
  refine Entails.trans (by sep_perm : (ptsTo a .full bs ∗ H ∗ R) ⊢ (ptsTo a .full bs ∗ H) ∗ R) ?_
  exact Entails.trans (sepConj_mono_left _ (hrec a hbnd)) hnext

private theorem pack_pb_tagged_inner_l {P T A B E : SepProp} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ E)) (h0 : φ0) (h1 : φ1) (h2 : φ2) :
    P ⊢ ⌜φ0⌝ ∗ T ∗ ((⌜φ1⌝ ∗ (⌜φ2⌝ ∗ A) ∗ B) ∗ E) := by
  refine Entails.trans ?_ (pure_intro_left h0)
  exact Entails.trans h
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left h2)) (pure_intro_left h1))))

private theorem pack_pb_tagged_l {P T A B : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) (h2 : φ2) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ (⌜φ2⌝ ∗ A) ∗ B) ∗ ptsTo a .full t) :=
  sepEx tail (pack_pb_tagged_inner_l h h0 h1 h2)

private theorem pack_pb_tagged_r {P T A B : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) (h2 : φ2) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ A ∗ (⌜φ2⌝ ∗ B)) ∗ ptsTo a .full t) := by
  refine sepEx tail (Entails.trans ?_ (pure_intro_left h0))
  exact Entails.trans h
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (pure_intro_left h2)) (pure_intro_left h1))))

private theorem pack_pb_tagged_1 {P T A : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 : Prop}
    (h : P ⊢ T ∗ (A ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ A) ∗ ptsTo a .full t) := by
  refine sepEx tail (Entails.trans ?_ (pure_intro_left h0))
  exact Entails.trans h (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro_left h1)))

/-! ## 2. ProofLib V2 Word-Cell `wpOps` Rules, Uninit Carving, & Mixed-Width Stepper -/

private theorem v2_conseq {P P' G : SepProp} (h : P ⊢ P') (hnext : P' ⊢ G) : P ⊢ G :=
  Entails.trans h hnext

private theorem v2_exists_left {α : Type*} {P : α → SepProp} {G : SepProp}
    (h : ∀ x, P x ⊢ G) : (∃ₛ x, P x) ⊢ G :=
  sepExists_elim h

private theorem v2_pure_left {φ : Prop} {P G : SepProp}
    (h : φ → P ⊢ G) : (⌜φ⌝ ∗ P) ⊢ G :=
  pure_sepConj_elim_left h

private theorem v2_drop_pure {φ : Prop} {P R G : SepProp}
    (h : P ⊢ ⌜φ⌝ ∗ R) (hn : R ⊢ G) : P ⊢ G :=
  Entails.trans h (pure_sepConj_elim_left fun _ => hn)

private theorem bupd_carve_u64 {P R : SepProp} {a target v : BitVec 64}
    (ha : a = target) (hent : P ⊢ ptsToU64 a .full v ∗ R) :
    P ⊢ |==> (ptsToUninit target 8 ∗ R) := by
  subst ha
  exact Entails.trans hent
    (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full a (leBytes64 v))) (bupd_frame_r _ R))

private theorem bupd_carve_uninit_exact {P R : SepProp} {a target : BitVec 64} {n : Nat}
    (ha : a = target) (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target n ∗ R) := by
  subst ha; exact Entails.trans hent (bupd_intro _)

private theorem bupd_carve_uninit_left {P R : SepProp} {a target aHi : BitVec 64} {n w nHi : Nat}
    (ha : a = target) (hn : w + nHi = n) (h64 : w + nHi ≤ 2 ^ 64)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit aHi nHi ∗ R)) := by
  subst ha; subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hHi, sepConj_assoc]
  exact Entails.rfl

private theorem bupd_carve_uninit_right {P R : SepProp} {a target : BitVec 64} {n nLo w : Nat}
    (hn : nLo + w = n) (h64 : nLo + w ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hMid]
  sep_perm

private theorem bupd_carve_uninit_mid {P R : SepProp} {a target aHi : BitVec 64} {n nLo w nHi : Nat}
    (hn : nLo + (w + nHi) = n) (h64a : nLo + (w + nHi) ≤ 2 ^ 64) (h64b : w + nHi ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ ptsToUninit aHi nHi ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64a, hMid, ptsToUninit_add h64b, hHi]
  sep_perm

private theorem bupd_carve_join {P R1 R2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 n : Nat}
    (hn : n1 + n2 = n) (h64 : n1 + n2 ≤ 2 ^ 64)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (h1 : P ⊢ |==> (ptsToUninit a1 n1 ∗ R1))
    (h2 : R1 ⊢ |==> (ptsToUninit a2 n2 ∗ R2)) :
    P ⊢ |==> (ptsToUninit a1 n ∗ R2) := by
  subst hn
  have hstep : (ptsToUninit a1 n1 ∗ R1) ⊢ |==> (ptsToUninit a1 (n1 + n2) ∗ R2) := by
    refine Entails.trans (sepConj_mono_right _ h2) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [ptsToUninit_add h64, ha2, sepConj_assoc]
    exact Entails.rfl
  exact Entails.trans h1 (Entails.trans (bupd_mono hstep) (Entails.of_eq (bupd_trans _)))

private theorem ptsTo_to_uninit_of_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  rw [← hlen]; exact ptsTo_uninit_of_full a bs

private theorem v2_bupd_ptsTo_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {ctx P R : SepProp}
    {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsToUninit a n ∗ R) ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost) :
    P ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost :=
  v2_wpBlock_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem v2_wpOps_bupd_ptsTo_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P R : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsToUninit a n ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab ops env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab ops env K :=
  v2_wpOps_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem v2_reloc_focus {G : SepProp}
    {sz : Nat} {Q : BitVec 64 → SepProp} {ptr : BitVec 64} {P R : SepProp}
    (hrel : Relocatable sz Q)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hperm : P ⊢ Q ptr ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst) →
      (ptsTo ptr .full bs ∗ H ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans (Entails.trans hperm (sepConj_mono_left R (hrel ptr hbnd))) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst
  refine Entails.trans
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ R))
    (pure_sepConj_elim_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec)

private theorem v2_wpOps_reloc_reconstruct {G : SepProp} {Q : SepProp} {a : BitVec 64}
    {bs : List (BitVec 8)} {H P R : SepProp}
    (hrec : (ptsTo a .full bs ∗ H) ⊢ Q)
    (hperm : P ⊢ ptsTo a .full bs ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (Q ∗ R) ⊢ G) :
    P ⊢ G :=
  Entails.trans (Entails.trans hperm (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono_left R hrec))) hnext

/-! ### Compact V2 Mixed-Width (`ptsToU64` + `ptsToUninit` + Q/Pair) Stepper -/

section V2Stepper
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def valTy : Expr := mkConst ``VDec.IR.Val
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def fullC : Expr := mkConst ``AtomSep.Dfrac.full

private meta def mkBv64OfNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkPtsToU64 (a dq v : Expr) : Expr := mkApp3 (mkConst ``AtomSep.ptsToU64) a dq v
private meta def mkPtsToUninit (a : Expr) (n : Nat) : Expr :=
  mkApp2 (mkConst ``AtomSep.ptsToUninit) a (mkNatLit n)
private meta def mkValCons (v env : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else none

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def getEnvElem? (env : Expr) (idx : Nat) : Option Expr :=
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (env.getArg! 1) else getEnvElem? (env.getArg! 2) (idx - 1)
  else none

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    return (← getNatLit? (e.getArg! 1)) :: (← getNatList? (e.getArg! 2))
  else none

private meta def mkValListExpr (vals : List Expr) : Expr :=
  vals.foldr mkValCons (mkApp (mkConst ``List.nil [Level.zero]) valTy)

private meta def mkBv64Canon (root : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then pure root else mkAppM ``HAdd.hAdd #[root, mkBv64OfNat off]

private meta def mkLePow64Proof (n : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])

private meta def getBv64Lit? (e : Expr) : Option UInt64 :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then (getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else none
  else none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut, isC,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, isC, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 || !isC then return (root, k0, isC, hVal)
  return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def proveBv64Eq (lhs rhs : Expr) : MetaM Expr := do
  if lhs == rhs then return mkEqRefl bv64Ty lhs
  if ← withReducible (isDefEq lhs rhs) then return mkEqRefl bv64Ty lhs
  let (rL, oL, _, hL) ← canonBv64 lhs
  let (rR, oR, _, hR) ← canonBv64 rhs
  if oL == oR then
    if ← withReducible (isDefEq rL rR) then
      return mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
        lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL)
  throwError "v2_w64: cannot prove `{lhs} = {rhs}`"

private meta def proveAddOff (base target : Expr) (k : Nat) : MetaM Expr := do
  proveBv64Eq (← mkAppM ``HAdd.hAdd #[base, mkBv64OfNat k]) target

private meta def pullAtomFront (P a : Expr) : MetaM (Expr × Expr) := do
  let pullRes ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
  let R := pullRes.frameExpr
  return (R, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a R) pullRes.eqProof)

private meta def mkPureSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.evalPureOp, ``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags] do
    thms ← thms.addDeclToUnfold decl
  for lem in #[``VDec.V2.bv_ofInt_zero, ``BitVec.add_zero, ``BitVec.sub_zero,
      ``BitVec.zero_or, ``BitVec.or_zero] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw := match getNatLit? valIdxExpr with
    | some idx => (getEnvElem? env idx).getD (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
    | none => mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr
  return (← Meta.dsimp (mkApp (mkConst projName) raw) (← mkPureSimpCtx)).1

private meta def canonizeAddrExpr (e : Expr) : MetaM (Expr × Nat × Expr × Expr) := do
  let (root, off, _, _) ← canonBv64 e
  let canonE ← mkBv64Canon root off.toNat
  return (root, off.toNat, canonE, ← proveBv64Eq e canonE)

private meta def matchEntailsWand? (tgt : Expr) : Option (Expr × Expr × Expr) :=
  let tgt := tgt.cleanupAnnotations
  if tgt.isAppOfArity ``AtomSep.Entails 2 then
    let rhs := (tgt.getArg! 1).cleanupAnnotations
    if rhs.isAppOfArity ``AtomSep.sepImp 2 then some (tgt.getArg! 0, rhs.getArg! 0, rhs.getArg! 1)
    else none
  else none

private meta def matchWpOps? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``VDec.V2.wpOps 6 then
    some (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``VDec.V2.wpOpsG 8 then
    some (e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5, e.getArg! 6, e.getArg! 7)
  else none

private meta def matchWpBlock? (e : Expr) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``VDec.V2.wpBlock 8 then
    some (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3,
      e.getArg! 4, e.getArg! 5, e.getArg! 6, e.getArg! 7)
  else if e.isAppOfArity ``VDec.V2.wpBlockG 10 then
    some (e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5,
      e.getArg! 6, e.getArg! 7, e.getArg! 8, e.getArg! 9)
  else none

private meta def mkWpOpsGoal (P ctx onExit cfg ab ops env K : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.Entails) P
    (mkApp2 (mkConst ``AtomSep.sepImp) ctx
      (mkApp6 (mkConst ``VDec.V2.wpOps) onExit cfg ab ops env K))

private meta def mkWpBlockGoal (P ctx onExit cfg fn ab post bid args tailPost : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.Entails) P
    (mkApp2 (mkConst ``AtomSep.sepImp) ctx
      (mkApp8 (mkConst ``VDec.V2.wpBlock) onExit cfg fn ab post bid args tailPost))

private meta def stepPureOps : TacticM Bool := do
  let mut stepped := false
  let simpCtx ← mkPureSimpCtx
  repeat do
    let mvarId ← getMainGoal
    let some (P, ctx, rhs) := matchEntailsWand? (← instantiateMVars (← mvarId.getType)) | break
    let some (onExit, cfg, ab, opsE, env, K) := matchWpOps? rhs | break
    let opsRaw := opsE.cleanupAnnotations
    let (mvarId, ops) ←
      if opsRaw.isAppOfArity ``List.cons 3 || opsRaw.isAppOfArity ``List.nil 1 then
        pure (mvarId, opsRaw)
      else
        let w := (← whnf opsRaw).cleanupAnnotations
        let mvarId' ← mvarId.replaceTargetDefEq (mkWpOpsGoal P ctx onExit cfg ab w env K)
        setGoals [mvarId']; pure (mvarId', w)
    if !ops.isAppOfArity ``List.cons 3 then break
    let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
    if !op.isAppOfArity ``VDec.IR.Op.pure 2 then break
    let pureOp := op.getArg! 0; let args := op.getArg! 1
    let symAddr := mkApp (mkConst ``VDec.V2.CallCfg.symAddr) cfg
    let rawArgList := match getNatList? args >>= (·.mapM (getEnvElem? env)) with
      | some vals => mkValListExpr vals
      | none => mkApp2 (mkConst ``VDec.IR.envGetList) env args
    let rawVal := mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddr ab pureOp rawArgList
    let (res, _) ← Meta.simp rawVal simpCtx #[]
    let mut newVal := res.expr
    let mut hv := res.proof?.getD (mkEqRefl valTy newVal)
    if newVal.isAppOfArity ``VDec.IR.Val.i64 1 then
      let inner := newVal.appArg!
      if inner.isAppOfArity ``HAdd.hAdd 6 then
        let (root, off, _, _) ← canonBv64 inner
        let canonInner ← mkBv64Canon root off.toNat
        if canonInner != inner then
          if let some heq ← (try some <$> proveBv64Eq inner canonInner catch _ => pure none) then
            let newVal' := mkApp (mkConst ``VDec.IR.Val.i64) canonInner
            hv := mkEqTrans valTy rawVal newVal newVal' hv (← mkCongrArg (mkConst ``VDec.IR.Val.i64) heq)
            newVal := newVal'
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal P ctx onExit cfg ab rest (mkValCons newVal env) K)
    mvarId.assign (mkAppN (mkConst ``v2_wpOps_pure_eq)
      #[onExit, cfg, ab, pureOp, args, rest, env, K, ctx, P, newVal, hv, nextMVar])
    setGoals [nextMVar.mvarId!]; stepped := true
  return stepped

private meta def splitV128 (val128 : Expr) : MetaM (Expr × Expr × Expr) := do
  let v := val128.cleanupAnnotations
  if v.isAppOfArity ``HAppend.hAppend 6 then
    let hi := v.getArg! 4; let lo := v.getArg! 5
    return (lo, hi, mkApp2 (mkConst ``AtomSep.Pure.leBytes128_append) hi lo)
  let loE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 0) (mkNatLit 64)) v
  let hiE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 64) (mkNatLit 64)) v
  return (loE, hiE, mkApp (mkConst ``leBytes128_eq_extractLsb') v)

private meta def findU64Cell (atoms : Array Expr) (root : Expr) (off : Nat) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToU64 3 then
      let cAddr := a.getArg! 0
      let (cRoot, cOff, _, _) ← canonBv64 cAddr
      if cOff.toNat == off then
        if ← withReducible (isDefEq cRoot root) then
          return some (a, cAddr, a.getArg! 1, a.getArg! 2)
  return none

private meta partial def carveUninitCore (P root : Expr) (off w : Nat) : MetaM (Expr × Expr) := do
  let targetAddr ← mkBv64Canon root off
  let atoms := collectSepAtoms P
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      let slabAddr := a.getArg! 0
      let some slabLen := getNatLit? (a.getArg! 1) | continue
      let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
      let sOff := sOffBv.toNat
      if sOff ≤ off && off + w ≤ sOff + slabLen then
        if ← withReducible (isDefEq sRoot root) then
          let (R0, hent) ← pullAtomFront P a
          let nLo := off - sOff; let nHi := (sOff + slabLen) - (off + w)
          if nLo == 0 && nHi == 0 then
            return (R0, mkAppN (mkConst ``bupd_carve_uninit_exact)
              #[P, R0, slabAddr, targetAddr, mkNatLit w, ← proveBv64Eq slabAddr targetAddr, hent])
          else if nLo == 0 then
            let aHi ← mkBv64Canon root (off + w)
            let hn ← mkDecideProof (← mkEq (mkNatLit (w + nHi)) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit aHi nHi) R0,
              mkAppN (mkConst ``bupd_carve_uninit_left)
                #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit w, mkNatLit nHi,
                  ← proveBv64Eq slabAddr targetAddr, hn, ← mkLePow64Proof (w + nHi),
                  ← proveAddOff targetAddr aHi w, hent])
          else if nHi == 0 then
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + w)) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit slabAddr nLo) R0,
              mkAppN (mkConst ``bupd_carve_uninit_right)
                #[P, R0, slabAddr, targetAddr, mkNatLit slabLen, mkNatLit nLo, mkNatLit w,
                  hn, ← mkLePow64Proof (nLo + w), ← proveAddOff slabAddr targetAddr nLo, hent])
          else
            let aHi ← mkBv64Canon root (off + w)
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + (w + nHi))) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit slabAddr nLo) (mkSepConj (mkPtsToUninit aHi nHi) R0),
              mkAppN (mkConst ``bupd_carve_uninit_mid)
                #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit nLo, mkNatLit w,
                  mkNatLit nHi, hn, ← mkLePow64Proof (nLo + (w + nHi)), ← mkLePow64Proof (w + nHi),
                  ← proveAddOff slabAddr targetAddr nLo, ← proveAddOff targetAddr aHi w, hent])
  if w == 8 then
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToU64 3 then
        let cAddr := a.getArg! 0
        if ← withReducible (isDefEq (a.getArg! 1) fullC) then
          let (cRoot, cOffBv, _, _) ← canonBv64 cAddr
          if cOffBv.toNat == off then
            if ← withReducible (isDefEq cRoot root) then
              let (R0, hent) ← pullAtomFront P a
              return (R0, mkAppN (mkConst ``bupd_carve_u64)
                #[P, R0, cAddr, targetAddr, a.getArg! 2, ← proveBv64Eq cAddr targetAddr, hent])
  if w > 8 then
    let mut stepW := 8
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
        let some slabLen := getNatLit? (a.getArg! 1) | continue
        let (sRoot, sOffBv, _, _) ← canonBv64 (a.getArg! 0)
        let sOff := sOffBv.toNat
        if sOff ≤ off && off < sOff + slabLen then
          if ← withReducible (isDefEq sRoot root) then
            let avail := (sOff + slabLen) - off
            if avail < w && avail > stepW then stepW := avail
    let (R1, h1) ← carveUninitCore P root off stepW
    let (R2, h2) ← carveUninitCore R1 root (off + stepW) (w - stepW)
    let a2 ← mkBv64Canon root (off + stepW)
    let hn ← mkDecideProof (← mkEq (mkNatLit (stepW + (w - stepW))) (mkNatLit w))
    return (R2, mkAppN (mkConst ``bupd_carve_join)
      #[P, R1, R2, targetAddr, a2, mkNatLit stepW, mkNatLit (w - stepW), mkNatLit w,
        hn, ← mkLePow64Proof (stepW + (w - stepW)), ← proveAddOff targetAddr a2 stepW, h1, h2])
  throwError "v2_w64: cannot carve `ptsToUninit ({root} + {off}) {w}` from `{P}`"

private meta def stepW64Core : TacticM Unit := do
  if ← stepPureOps then return
  let mvarId ← getMainGoal
  let some (P, ctx, rhs) := matchEntailsWand? (← instantiateMVars (← mvarId.getType))
    | throwError "v2_w64_step: goal is not `P ⊢ ctx -∗ wpOps ...`"
  let some (onExit, cfg, ab, opsE, env, K) := matchWpOps? rhs
    | throwError "v2_w64_step: goal is not `wpOps`"
  let ops := opsE.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then throwError "v2_w64_step: empty ops"
  let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let commit (newEnv newP : Expr) (mkPrf : Expr → Expr) : TacticM Unit := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal newP ctx onExit cfg ab rest newEnv K)
    mvarId.assign (mkPrf nextMVar); setGoals [nextMVar.mvarId!]; let _ ← stepPureOps
  let loadAt (addrIdx : Expr) := do
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    return (targetAddr, root, off)
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations
    if w.isConstOf ``Arm64.MemWidth.X64 && (op.getArg! 1).cleanupAnnotations.isConstOf ``Bool.false &&
       (op.getArg! 2).cleanupAnnotations.isConstOf ``Bool.true then
      let addrIdx := op.getArg! 3
      let (targetAddr, root, off) ← loadAt addrIdx
      let some (atom, cAddr, dq, v) ← findU64Cell atoms root off
        | throwError "v2_w64_step: no `ptsToU64` at `{targetAddr}`"
      let (frameR, hent) ← pullAtomFront P atom
      let hAddr ← proveBv64Eq targetAddr cAddr
      commit (mkValCons (mkApp (mkConst ``VDec.IR.Val.i64) v) env) (mkSepConj atom frameR) fun nextMVar =>
        mkAppN (mkConst ``v2_wpOps_load64_u64)
          #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, cAddr, dq, v, hAddr, hent, nextMVar]
      return
    throwError "v2_w64_step: unsupported load `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 || op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
    let isQ := op.isAppOfArity ``VDec.IR.Op.loadQ 1; let addrIdx := op.getArg! 0
    let (targetAddr, root, off) ← loadAt addrIdx
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off
      | throwError "v2_w64_step: no u64 (1/2) at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8)
      | throwError "v2_w64_step: no u64 (2/2)"
    let h1 ← proveBv64Eq targetAddr c1; let h2 ← proveAddOff c1 c2 8
    let pair := mkSepConj a1 a2
    let pullRes ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
    let frameR := pullRes.frameExpr; let rhsP := mkSepConj a1 (mkSepConj a2 frameR)
    let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) rhsP pullRes.eqProof
      (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 a2 frameR)
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhsP eqFull
    let (newEnv, cname) ← if isQ then
      pure (mkValCons (mkApp (mkConst ``VDec.IR.Val.v128) (← mkAppM ``HAppend.hAppend #[v2, v1])) env,
        ``v2_wpOps_loadQ_u64)
    else
      pure (mkValCons (mkApp (mkConst ``VDec.IR.Val.i64) v2)
        (mkValCons (mkApp (mkConst ``VDec.IR.Val.i64) v1) env), ``v2_wpOps_loadPair64_u64)
    commit newEnv rhsP fun nextMVar =>
      mkAppN (mkConst cname) #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR,
        c1, c2, dq1, v1, v2, h1, h2, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
    let addrIdx := op.getArg! 0; let (targetAddr, root, off) ← loadAt addrIdx
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off | throwError "v2_w64_step: no u64 (1/4)"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8) | throwError "v2_w64_step: no u64 (2/4)"
    let some (a3, c3, _, v3) ← findU64Cell atoms root (off + 16) | throwError "v2_w64_step: no u64 (3/4)"
    let some (a4, c4, _, v4) ← findU64Cell atoms root (off + 24) | throwError "v2_w64_step: no u64 (4/4)"
    let h1 ← proveBv64Eq targetAddr c1; let h2 ← proveAddOff c1 c2 8
    let h3 ← proveAddOff c1 c3 16; let h4 ← proveAddOff c1 c4 24
    let quad := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 a4))
    let pullRes ← AtomSep.pullAtomsToFront P quad (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let rhsP := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 (mkSepConj a4 frameR)))
    let assoc1 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 (mkSepConj a2 (mkSepConj a3 a4)) frameR
    let assoc2 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a2 (mkSepConj a3 a4) frameR
    let assoc3 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a3 a4 frameR
    let eq2 ← Lean.Meta.mkEqTrans assoc2 (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) a2) assoc3)
    let eqFull ← Lean.Meta.mkEqTrans pullRes.eqProof
      (← Lean.Meta.mkEqTrans assoc1 (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) a1) eq2))
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhsP eqFull
    let q1 ← mkAppM ``HAppend.hAppend #[v2, v1]; let q2 ← mkAppM ``HAppend.hAppend #[v4, v3]
    let newEnv := mkValCons (mkApp (mkConst ``VDec.IR.Val.v128) q2)
      (mkValCons (mkApp (mkConst ``VDec.IR.Val.v128) q1) env)
    commit newEnv rhsP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_loadPairQ_u64)
        #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, c1, c2, c3, c4,
          dq1, v1, v2, v3, v4, h1, h2, h3, h4, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.store 3 then
    if (op.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 then
      let addrIdx := op.getArg! 1; let valIdx := op.getArg! 2
      let newV ← extractEnvVal env valIdx ``VDec.IR.Val.as64
      let (root, off, canonAddr, haddr) ← canonizeAddrExpr (← extractEnvVal env addrIdx ``VDec.IR.Val.as64)
      let (frameR, hcarve) ← carveUninitCore P root off 8
      commit env (mkSepConj (mkPtsToU64 canonAddr fullC newV) frameR) fun nextMVar =>
        mkAppN (mkConst ``v2_wpOps_store64_bupd)
          #[onExit, cfg, ab, addrIdx, valIdx, rest, env, K, ctx, P, frameR, canonAddr, newV,
            haddr, mkEqRefl bv64Ty newV, hcarve, nextMVar]
      return
    throwError "v2_w64_step: unsupported store `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.storePair64 3 || op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
    let isQ := op.isAppOfArity ``VDec.IR.Op.storeQ 2; let addrIdx := op.getArg! 0
    let (root, off, c1, haddr) ← canonizeAddrExpr (← extractEnvVal env addrIdx ``VDec.IR.Val.as64)
    let c2 ← mkBv64Canon root (off + 8); let ha2 ← proveAddOff c1 c2 8
    let (frameR, hcarve) ← carveUninitCore P root off 16
    if isQ then
      let valIdx := op.getArg! 1
      let (lo, hi, hv) ← splitV128 (← extractEnvVal env valIdx ``VDec.IR.Val.as128)
      commit env (mkSepConj (mkPtsToU64 c1 fullC lo) (mkSepConj (mkPtsToU64 c2 fullC hi) frameR))
        fun nextMVar => mkAppN (mkConst ``v2_wpOps_storeQ_bupd)
          #[onExit, cfg, ab, addrIdx, valIdx, rest, env, K, ctx, P, frameR, c1, c2, lo, hi,
            haddr, ha2, hv, hcarve, nextMVar]
    else
      let v1Idx := op.getArg! 1; let v2Idx := op.getArg! 2
      let new1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as64
      let new2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as64
      commit env (mkSepConj (mkPtsToU64 c1 fullC new1) (mkSepConj (mkPtsToU64 c2 fullC new2) frameR))
        fun nextMVar => mkAppN (mkConst ``v2_wpOps_storePair64_bupd)
          #[onExit, cfg, ab, addrIdx, v1Idx, v2Idx, rest, env, K, ctx, P, frameR, c1, c2, new1, new2,
            haddr, ha2, mkEqRefl bv64Ty new1, mkEqRefl bv64Ty new2, hcarve, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
    let addrIdx := op.getArg! 0; let v1Idx := op.getArg! 1; let v2Idx := op.getArg! 2
    let (lo1, hi1, hv1) ← splitV128 (← extractEnvVal env v1Idx ``VDec.IR.Val.as128)
    let (lo2, hi2, hv2) ← splitV128 (← extractEnvVal env v2Idx ``VDec.IR.Val.as128)
    let (root, off, c1, haddr) ← canonizeAddrExpr (← extractEnvVal env addrIdx ``VDec.IR.Val.as64)
    let c2 ← mkBv64Canon root (off + 8); let c3 ← mkBv64Canon root (off + 16)
    let c4 ← mkBv64Canon root (off + 24)
    let ha2 ← proveAddOff c1 c2 8; let ha3 ← proveAddOff c1 c3 16; let ha4 ← proveAddOff c1 c4 24
    let (frameR, hcarve) ← carveUninitCore P root off 32
    let newP := mkSepConj (mkPtsToU64 c1 fullC lo1) (mkSepConj (mkPtsToU64 c2 fullC hi1)
      (mkSepConj (mkPtsToU64 c3 fullC lo2) (mkSepConj (mkPtsToU64 c4 fullC hi2) frameR)))
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_storePairQ_bupd)
        #[onExit, cfg, ab, addrIdx, v1Idx, v2Idx, rest, env, K, ctx, P, frameR,
          c1, c2, c3, c4, lo1, hi1, lo2, hi2, haddr, ha2, ha3, ha4, hv1, hv2, hcarve, nextMVar]
    return
  throwError "v2_w64_step: stopping at `{op}`"

private meta def carveUninitTac (r o l : TSyntax `term) : TacticM Unit := withMainContext do
  let rootE ← elabTerm r (some bv64Ty)
  let some off := getNatLit? (← whnf (← elabTerm o (some (mkConst ``Nat))))
    | throwError "v2_carve_uninit: offset must be Nat literal"
  let some len := getNatLit? (← whnf (← elabTerm l (some (mkConst ``Nat))))
    | throwError "v2_carve_uninit: length must be Nat literal"
  let mvarId ← getMainGoal
  let some (P, ctx, rhs) := matchEntailsWand? (← instantiateMVars (← mvarId.getType))
    | throwError "v2_carve_uninit: expected `P ⊢ ctx -∗ wp*`"
  let (R, hcarve) ← carveUninitCore P rootE off len
  let newP := mkSepConj (mkPtsToUninit (← mkBv64Canon rootE off) len) R
  if let some (onExit, cfg, ab, ops, env, K) := matchWpOps? rhs then
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal newP ctx onExit cfg ab ops env K)
    mvarId.assign (mkAppN (mkConst ``v2_wpOps_bupd_conseq)
      #[onExit, cfg, ab, ops, env, K, ctx, P, newP, hcarve, nextMVar])
    setGoals [nextMVar.mvarId!]
  else if let some (onExit, cfg, fn, ab, post, bid, args, tailPost) := matchWpBlock? rhs then
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpBlockGoal newP ctx onExit cfg fn ab post bid args tailPost)
    mvarId.assign (mkAppN (mkConst ``v2_wpBlock_bupd_conseq)
      #[onExit, cfg, fn, ab, post, tailPost, bid, args, ctx, P, newP, hcarve, nextMVar])
    setGoals [nextMVar.mvarId!]
  else throwError "v2_carve_uninit: goal RHS must be `wpOps` or `wpBlock`"

private meta partial def reverseExprList? (e : Expr) (acc : List Expr := []) : Option (List Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then reverseExprList? (e.getArg! 2) (e.getArg! 1 :: acc)
  else none

private meta def enterTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let some (P, ctx, rhs) := matchEntailsWand? (← instantiateMVars (← mvarId.getType))
    | throwError "v2_enter: expected `P ⊢ ctx -∗ wpBlock ...`"
  let some (onExit, cfg, fn, ab, post, bid, args, tailPost) := matchWpBlock? rhs
    | throwError "v2_enter: expected `wpBlock`"
  let fnVal ← whnf fn; let allocasE := fnVal.getArg! 4; let blocksE := fnVal.getArg! 5
  let reduced ← whnf (← mkAppM ``GetElem?.getElem? #[blocksE, bid])
  let blk ← whnf (if reduced.isAppOfArity ``Option.some 2 then reduced.getArg! 1 else panic! "v2_enter")
  let revArgs := match reverseExprList? args with
    | some xs => mkValListExpr xs
    | none => mkApp2 (mkConst ``List.reverse [Level.zero]) valTy args
  let kBody ← withLocalDeclD `env' (mkApp (mkConst ``List [Level.zero]) valTy) fun env' => do
    let onJump ← withLocalDeclD `nb (mkConst ``Nat) fun nb =>
      withLocalDeclD `na (mkApp (mkConst ``List [Level.zero]) valTy) fun na =>
        mkLambdaFVars #[nb, na] (mkApp8 (mkConst ``VDec.V2.wpBlock) onExit cfg fn ab post nb na tailPost)
    mkLambdaFVars #[env']
      (mkAppN (mkConst ``VDec.V2.wpTerm) #[onExit, cfg, onJump, post, blk.getArg! 2, env', allocasE, ab, tailPost])
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal P ctx onExit cfg ab (blk.getArg! 1) revArgs kBody)
  mvarId.assign (mkAppN (mkConst ``v2_wpBlock_enter)
    #[onExit, cfg, fn, ab, post, tailPost, bid, args, blk, ctx, P,
      mkEqRefl (← inferType (← mkAppM ``Option.some #[blk])) (← mkAppM ``Option.some #[blk]), nextMVar])
  setGoals [nextMVar.mvarId!]
  let _ ← stepPureOps
  let t2 ← instantiateMVars (← (← getMainGoal).getType)
  if let some (_, _, r2) := matchEntailsWand? t2 then
    if let some (_, _, _, ops2, _, _) := matchWpOps? r2 then
      if ops2.cleanupAnnotations.isAppOfArity ``List.nil 1 then
        evalTactic (← `(tactic| try (
          (first | apply v2_wpOps_nil_jump | apply v2_wpOps_nil_condBr | apply v2_wpOps_nil_ret)
          try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
            VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
            List.reverse, List.reverseAux, List.append])))

private meta def dropPuresTac : TacticM Unit := withMainContext do
  repeat do
    let mvarId ← getMainGoal
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    if !tgt.isAppOfArity ``AtomSep.Entails 2 then break
    let P := tgt.getArg! 0; let G := tgt.getArg! 1
    let some a := (collectSepAtoms P).find? (fun e => e.cleanupAnnotations.isAppOfArity ``AtomSep.pure 1)
      | break
    let φ := a.cleanupAnnotations.getArg! 0
    let (R, hent) ← pullAtomFront P a
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) R G)
    mvarId.assign (mkAppN (mkConst ``v2_drop_pure) #[φ, P, R, G, hent, nextMVar])
    setGoals [nextMVar.mvarId!]

end V2Stepper

local elab "v2_w64_step" : tactic => Lean.Elab.Tactic.withMainContext stepW64Core
local elab "v2_carve_uninit" r:term:max o:term:max l:term:max : tactic => carveUninitTac r o l
local elab "v2_enter" : tactic => enterTac
local elab "v2_drop_pures" : tactic => dropPuresTac

local macro "v2_w64_ops" : tactic =>
  `(tactic| (
    try dsimp only [List.reverse, List.reverseAux, List.append]
    repeat v2_w64_step))

local macro "v2_w64_steps" : tactic =>
  `(tactic| (
    v2_w64_ops
    try (
      (first | apply v2_wpOps_nil_jump | apply v2_wpOps_nil_condBr | apply v2_wpOps_nil_ret)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

/-! ## 3. V2 Call Configuration, Callee `CallSpec`s, & `FnSpecAt` Call Combinators -/

private abbrev statesIntoPbMcs
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  Nat.max 16 (Nat.max (Nat.max encStackNeed decStackNeed)
    (Nat.max allocStackNeed deallocStackNeed))

private abbrev statesIntoPbCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrStatesIntoPbMachCFG spqrStatesIntoPbHints mcs

private def statesIntoPbV2TailPost {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      V1StatePBOwn block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      heap physAfter slotsAfter

private abbrev statesIntoPbV2Post {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    statesIntoPbV2TailPost heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed rv ∗
    allocasUninit ab [1424] 0

private theorem envGetList_length (env : List Val) : ∀ is, (envGetList env is).length = is.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (envGetList_length env t)

private def polyIntoPbV2Spec (heap : Nat → Nat → SepProp) (outSz : Nat)
    (inOwn outOwn : SepProp) (outPtr srcPtr : BitVec 64)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = srcPtr ∧ outPtr.toNat + outSz ≤ 2 ^ 64 ∧ srcPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr outSz ∗ inOwn ∗ heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        outOwn ∗ ptsToUninit srcPtr 0x190 ∗ heap physAfter slotsAfter)

private theorem v2_call_prep {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx] {sym : VDec.IR.SymId}
    {P R : SepProp} {avals : List AtomSep.ABI.V2.AbiVal} (spec : CallSpec)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) spec)
    (hpre : P ⊢ spec.pre avals ∗ R) :
    (P ∗ ctx) ⊢ FnSpecAt onExit (cfg.symAddr sym) spec ∗ spec.pre avals ∗ (R ∗ ctx) :=
  Entails.trans (sepConj_mono hpre (pers_dup_self ctx))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) (by sep_perm))

private theorem v2_call_0_core {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    {sym : VDec.IR.SymId} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp} (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 0 = true)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) spec)
    (hpre : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : (spec.post (abiValsOfVals (envGetList env argIdxs)) [] ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.call sym argIdxs 0 0 :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (v2_call_prep spec hfn hpre) (Entails.trans ?_ (wpOps_call_0 spec hchk))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

private theorem v2_call_1_core {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    {sym : VDec.IR.SymId} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp} (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 0 = true)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) spec)
    (hpre : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : ∀ r0 : BitVec 64,
      (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest (.i64 r0 :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.call sym argIdxs 1 0 :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (v2_call_prep spec hfn hpre) (Entails.trans ?_ (wpOps_call_1 spec hchk))
  refine sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepForall_intro fun r0 => sepImp_intro ?_))
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left ctx (hnext r0)) (sepImp_mp _ _))

private theorem fnSpecAt_refl {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 : AtomSep.AbiSpec} {s2 : CallSpec}
    (h : AbiCallOk onExit addr ctx s1 s2.sig.flavor)
    (hle : s1.stackNeed ≤ s2.toAbiSpec.stackNeed := by exact Nat.le_refl _)
    (hpre : ∀ rb, s2.toAbiSpec.pre rb ⊢ s1.pre rb := by intro _; exact Entails.rfl)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.toAbiSpec.post rb rb' := by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit addr s2 :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq hle hpre hpost h)

private def dummyStatesCfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs spqrStatesIntoPbMachCFG.symSigs
  maxCalleeStack := 0
  maxTailStack := 1520
  sretSyms := spqrStatesIntoPbMachCFG.sretSyms
  flavor := .sysv
  retCount := 0
  symSimdSig := VDec.Lift.symSimdSigOf spqrStatesIntoPbMachCFG.symSimdSigs
  vretCount := 0

private theorem statesIntoPb_checkCall {pl : LinkPlacement} {mcs sym nArgs retCount stackNeed : Nat}
    (h : stackNeed ≤ mcs)
    (h0 : dummyStatesCfg.checkCall (some sym) nArgs retCount (.c nArgs retCount 0) false 0 0 = true := by decide) :
    (statesIntoPbCfg pl mcs).checkCall (some sym) nArgs retCount (.c nArgs retCount stackNeed) false
      ((statesIntoPbCfg pl mcs).symSimdSig sym).1 0 = true := by
  have hsimd : ((statesIntoPbCfg pl mcs).symSimdSig sym).1 = 0 := by
    simp [statesIntoPbCfg, CallCfg.ofFn, spqrStatesIntoPbMachCFG, VDec.Lift.symSimdSigOf]
  rw [hsimd]
  dsimp only [dummyStatesCfg, statesIntoPbCfg, CallCfg.ofFn, CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨h0.2.1.1, h⟩, h0.2.2⟩

private abbrev depsCfg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : StatesIntoPbDeps onExit pl ctx m) : CallCfg :=
  statesIntoPbCfg pl
    (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)

section CallCombs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : StatesIntoPbDeps onExit pl ctx m)
  {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
  {env : List Val} {K : List Val → SepProp} {P R : SepProp}

private theorem v2_call_shim
    (hnext : P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 2 [] 0 0 :: rest) env K := by
  refine v2_call_0_core rustNoAllocShimV2Spec (R := P) (statesIntoPb_checkCall (Nat.zero_le _))
    (fnSpecAt_refl deps.shim_ok) ?_ ?_
  · simp [rustNoAllocShimV2Spec, CallSpec.fn0_void, emp_sepConj]; exact Entails.rfl
  · simp [rustNoAllocShimV2Spec, CallSpec.fn0_void, emp_sepConj]; exact hnext

private theorem v2_call_alloc {req pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 (BitVec.ofNat 64 req), .i64 1#64])
    (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost req ≤ pa) (hsa : mallocSlotsCost req ≤ sa)
    (hperm : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      (ptsToUninit ptr req ∗ m.Block ptr req ∗
       m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest (.i64 ptr :: env) K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 0 argIdxs 1 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 2 := by rw [← envGetList_length env argIdxs, hargs]; rfl
  have hreq64 : req < 2 ^ 64 := by unfold MAX_MALLOC_REQ at hmax; omega
  have hreq_bv : (BitVec.ofNat 64 req).toNat = req := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64]
  refine v2_call_1_core (rdlAllocV2Spec m.Heap m.Block pa sa deps.allocStackNeed) (R := R)
    (by rw [hlen_args]; exact statesIntoPb_checkCall
          (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
    (fnSpecAt_refl (deps.alloc_ok pa sa)) ?_ ?_
  · rw [hargs]
    simp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, abiValOfVal, CallSpec.a64,
      CallSpec.listGetD, List.map, hreq_bv, show (1#64).toNat = 1 from rfl]
    exact Entails.trans hperm
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨h1, hmax, by omega, by omega, hpa, hsa⟩ Entails.rfl))
  · intro ptr; rw [hargs]
    simp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, abiValOfVal, CallSpec.a64,
      CallSpec.listGetD, List.map, hreq_bv]
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨hnn, hal, hva, hbnd⟩ =>
      Entails.trans (by sep_perm) (hnext ptr hnn hal hva hbnd)

private theorem v2_call_dealloc {ptr capWord : BitVec 64} {req pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 ptr, .i64 capWord, .i64 1#64])
    (hnn : ptr ≠ 0#64)
    (hperm : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (m.Heap (pa + freePhysRefund req) sa ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 1 argIdxs 0 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 3 := by rw [← envGetList_length env argIdxs, hargs]; rfl
  refine v2_call_0_core (freeBlockBudgetV2Spec m.Heap m.Block ptr req pa sa deps.deallocStackNeed) (R := R)
    (by rw [hlen_args]; exact statesIntoPb_checkCall
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
    (fnSpecAt_refl (deps.dealloc_ok ptr req pa sa)) ?_ hnext
  rw [hargs]
  simp only [freeBlockBudgetV2Spec, CallSpec.fn3_void, abiValsOfVals, abiValOfVal,
    CallSpec.a64, CallSpec.listGetD, List.map]
  exact Entails.trans hperm (Entails.trans (by sep_perm)
    (sepConj_mono_left R (pure_sepConj_intro_left ⟨trivial, hnn⟩ Entails.rfl)))

private theorem v2_call_memcpy {dstPtr srcPtr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hargs : envGetList env argIdxs = [.i64 dstPtr, .i64 srcPtr, .i64 (BitVec.ofNat 64 len)])
    (hlen : bs.length = len) (hlen64 : len < 2 ^ 64 := by omega)
    (hdst : dstPtr.toNat + len ≤ 2 ^ 64) (hsrc : srcPtr.toNat + len ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest (.i64 dstPtr :: env) K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 3 argIdxs 1 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 3 := by rw [← envGetList_length env argIdxs, hargs]; rfl
  have hlen_bv : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  refine v2_call_1_core (memcpyUninitV2Spec .full bs) (R := R)
    (by rw [hlen_args]; exact statesIntoPb_checkCall (Nat.zero_le _))
    (fnSpecAt_refl (deps.memcpy_ok bs)) ?_ ?_
  · rw [hargs]
    simp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map, hlen_bv]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl)))
  · intro rv; rw [hargs]
    simp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    refine Entails.trans (by sep_perm :
        (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ ⌜rv = dstPtr⌝) ∗ R ⊢
        ⌜rv = dstPtr⌝ ∗ (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R))
      (pure_sepConj_elim_left fun hrv => by subst hrv; exact hnext)

private theorem v2_call_poly_into_pb {sym : VDec.IR.SymId} {inOwn outOwn : SepProp}
    {outPtr srcPtr : BitVec 64} {outSz pa sa pNeed sNeed stkNeed : Nat}
    (hargs : envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (hchk0 : dummyStatesCfg.checkCall (some sym) 2 0 (.c 2 0 0) false 0 0 = true := by decide)
    (hstk : stkNeed ≤ statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
    (hfn : ctx ⊢ FnSpecAt onExit ((depsCfg deps).symAddr sym)
      (polyIntoPbV2Spec m.Heap outSz inOwn outOwn outPtr srcPtr pa sa pNeed sNeed stkNeed))
    (ho : outPtr.toNat + outSz ≤ 2 ^ 64) (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpa : pNeed ≤ pa) (hsa' : sNeed ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr outSz ∗ inOwn ∗ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (pa' sa' : Nat), pa - pNeed ≤ pa' → sa - sNeed ≤ sa' →
      (outOwn ∗ ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call sym argIdxs 0 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 2 := by rw [← envGetList_length env argIdxs, hargs]; rfl
  refine v2_call_0_core
    (polyIntoPbV2Spec m.Heap outSz inOwn outOwn outPtr srcPtr pa sa pNeed sNeed stkNeed) (R := R)
    (by rw [hlen_args]; exact statesIntoPb_checkCall hstk hchk0) hfn ?_ ?_
  · rw [hargs]
    simp only [polyIntoPbV2Spec, CallSpec.fn2_void, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨trivial, trivial, ho, hs, hpa, hsa'⟩ Entails.rfl)))
  · simp only [polyIntoPbV2Spec, CallSpec.fn2_void]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp', hs'⟩
    exact Entails.trans (by sep_perm) (hnext pa' sa' hp' hs')

private theorem v2_call_enc_into_pb {outPtr srcPtr : BitVec 64} {enc : PolyEncoder} {pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.encPhys enc ≤ pa) (hsa' : deps.encSlots enc ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (pa' sa' : Nat),
      pa - deps.encPhys enc ≤ pa' → sa - deps.encSlots enc ≤ sa' →
      (ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 4 argIdxs 0 0 :: rest) env K :=
  v2_call_poly_into_pb deps hargs (by decide)
    (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (by change ctx ⊢ FnSpecAt onExit (pl.atomAddr polyEncoderIntoPbAtom.id + 0#64) _
        rw [BitVec.add_zero]
        exact fnSpecAt_refl (deps.enc_into_pb_ok outPtr srcPtr enc pa sa ho hoa hs hsa))
    ho hs hpa hsa' hperm hnext

private theorem v2_call_dec_into_pb {outPtr srcPtr : BitVec 64} {dec : PolyDecoder} {pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.decPhys dec ≤ pa) (hsa' : deps.decSlots dec ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (pa' sa' : Nat),
      pa - deps.decPhys dec ≤ pa' → sa - deps.decSlots dec ≤ sa' →
      (ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      ctx -∗ wpOps onExit (depsCfg deps) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (depsCfg deps) ab (.call 5 argIdxs 0 0 :: rest) env K :=
  v2_call_poly_into_pb deps hargs (by decide)
    (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (by change ctx ⊢ FnSpecAt onExit (pl.atomAddr polyDecoderIntoPbAtom.id + 0#64) _
        rw [BitVec.add_zero]
        exact fnSpecAt_refl (deps.dec_into_pb_ok outPtr srcPtr dec pa sa ho hoa hs hsa))
    ho hs hpa hsa' hperm hnext

end CallCombs

private theorem bv64_msb_false_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_eq_decide_div_mod_eq]; omega

private theorem bv64_eq_zero_iff_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp [BitVec.toNat_eq]; omega

private abbrev Ct1Rec (block : BitVec 64 → Nat → SepProp) (ct1 : List (BitVec 8))
    (newPtr : BitVec 64) (Hnew : SepProp) : Prop :=
  ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
    (ptsTo dst .full
      (leBytes64List [BitVec.ofNat 64 ct1.length, newPtr, BitVec.ofNat 64 ct1.length]) ∗ Hnew) ⊢
    SpqrByteVecOwn block dst .full ct1

private theorem spqrByteVecOwn_of_cloned {block : BitVec 64 → Nat → SepProp}
    {ct1 : List (BitVec 8)} {newPtr : BitVec 64} {Hnew : SepProp}
    (hlen63 : ct1.length < 2 ^ 63) (hptr_ne : newPtr ≠ 0#64)
    (hptr_bnd : newPtr.toNat + ct1.length ≤ 2 ^ 64)
    (hbuf : Hnew ⊢ (if ct1.length = 0 then emp
      else ptsTo newPtr .full ct1 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 ct1.length) 0 ∗
        block newPtr ct1.length)) :
    Ct1Rec block ct1 newPtr Hnew := by
  intro dst hdst
  rw [ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  refine sepEx ct1.length (sepEx newPtr ?_)
  refine pure_sepConj_intro_left ⟨hdst, Nat.le_refl _, hlen63, hptr_ne, hptr_bnd⟩ ?_
  rw [Nat.sub_self]; simp only [↓reduceIte]
  exact Entails.trans (sepConj_mono_right _ hbuf) (by sep_perm)

/-! ## 4. Shared Epilogue `B18`, `B17`, `B13`, and 11 Variant Arms -/

section IrProofs

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {deps : StatesIntoPbDeps onExit pl ctx m}
  {ab : AllocaId → BitVec 64}

local macro "IrOk" selfPtr:term:max sretPtr:term:max pa:term:max sa:term:max
    st:term:max bid:term:max args:term:max P:term:max : term =>
  `($P ⊢ ctx -∗ VDec.V2.wpBlock onExit (depsCfg deps) spqrStatesIntoPbIR ab
    (statesIntoPbV2Post m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st) ab)
    $bid $args
    (statesIntoPbV2TailPost m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st)))

private abbrev ArmPre (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (physAvail slotsAvail : Nat) (u : Init19) (body : SepProp) : SepProp :=
  ptsToUninit sretPtr 0xe0 ∗ body ∗
  ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
  ptsToUninit (ab 0 + 0xa0#64) 1264 ∗ m.Heap physAvail slotsAvail

private abbrev Ct1Cont (selfPtr sretPtr : BitVec 64) (physAvail slotsAvail pNeed sNeed : Nat)
    (st : States spqrPolyApi (spqrAuthApi F)) (ct1 : List (BitVec 8))
    (bid : BlockId) (argsFn : BitVec 64 → List Val) (preFn : Nat → Nat → SepProp → SepProp) : Prop :=
  ∀ (newPtr : BitVec 64) (pa sa : Nat),
    pNeed ≤ pa → sNeed ≤ sa →
    physAvail - optAllocPhysCost ct1.length ≤ pa →
    slotsAvail - optAllocSlotsCost ct1.length ≤ sa →
    ∀ (Hct1New : SepProp), Ct1Rec m.Block ct1 newPtr Hct1New →
    IrOk selfPtr sretPtr physAvail slotsAvail st bid (argsFn newPtr) (preFn pa sa Hct1New)

private abbrev Ct1BufBody (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (cap : Nat) (ct1 : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else
    ptsTo bufPtr .full ct1 ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
    block bufPtr cap

private theorem hab_al_bnd {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [1424] ab) :
    (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 1424 ≤ 2 ^ 64 :=
  let ⟨_, hal, hva⟩ := hab 0 1424 rfl
  ⟨hal, le_trans hva (by decide)⟩

local macro "v2_go" e:term : tactic =>
  `(tactic| refine v2_conseq (by simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]; sep_perm) ($e))

omit [SepPersistent ctx] in
private theorem epilogue_b18_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 18 [.i64 sretPtr, .i64 w0, .i64 w7]
      (ptsToUninit sretPtr 0xe0 ∗
       u64sOff (ab 0) 0 [w24, w25, w26, w27, w8, w9, w10, w11, w12, w13, w14, w15,
         w16, w17, w18, w19, w20, w21, w22, w23] ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       u64sOff (ab 0) 0x4c0 [w1, w2, w3, w4, w5, w6] ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]
  v2_enter
  v2_w64_ops
  v2_carve_uninit (ab 0) 0 1424
  apply v2_wpOps_nil_ret
  dsimp only [VDec.IR.envGetList, VDec.IR.envGet, statesIntoPbV2Post, statesIntoPbV2TailPost, VDec.IR.allocasUninit]
  have hmerge := ptsTo_merge_u64_28 sretPtr
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
  let tailF := Hfields ∗ ptsToUninit (ab 0) 1424 ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter
  refine Entails.trans (Q := u64sOff sretPtr 0
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27] ∗ tailF)
    (by simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero, tailF]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left tailF (Entails.of_eq hmerge)) ?_
  dsimp only [tailF]
  rw [← sepConj_assoc (ptsTo sretPtr _ _)]
  refine Entails.trans (sepConj_mono_left _ hpb) ?_
  refine Entails.trans (Q := (V1StatePBOwn m.Block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter) ∗ (ptsToUninit (ab 0) 1424 ∗ emp))
    (by rw [sepConj_emp]; sep_perm) ?_
  exact sepConj_mono_left _
    (sepEx physAfter (sepEx slotsAfter (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))

omit [SepPersistent ctx] in
private theorem join_b17_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 u8 u9 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 17 [.v128 (w9 ++ w8), .i64 sretPtr, .i64 w0, .i64 w7]
      (ptsToUninit sretPtr 0xe0 ∗
       u64sOff (ab 0) 0 [w24, w25, w26, w27, u8, u9, w10, w11, w12, w13, w14, w15,
         w16, w17, w18, w19, w20, w21, w22, w23] ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       u64sOff (ab 0) 0x4c0 [w1, w2, w3, w4, w5, w6] ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]
  v2_enter; v2_w64_steps
  v2_go epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physAfter slotsAfter
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 Hfields hpa hsa hpb

omit [SepPersistent ctx] in
private theorem join_b13_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
     e0 e1 e2 e3 e4 e5 e6 u0 : BitVec 64) (u : Init19)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, v0, v1, v2, v3, v4, v5, a0, a1, a2, a3, a4, a5, ep,
       e0, e1, e2, e3, e4, e5, e6, u 16, u 17, u 18, u0, u 0, u 1, u 2]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 13 [.v128 (v5 ++ v4), .v128 (a1 ++ a0), .i64 ep, .i64 sretPtr, .i64 w0]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full u0 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x68 ∗
       u64sOff (ab 0) 0x108 [e0, e1, e2, e3, e4, e5, e6] ∗
       ptsToUninit (ab 0 + 0x140#64) 0x2d0 ∗
       u64sOff (ab 0) 0x410 [v0, v1, v2, v3] ∗
       ptsToUninit (ab 0 + 0x430#64) 0x20 ∗
       u64sOff (ab 0) 0x450 [a2, a3, a4, a5] ∗
       ptsToUninit (ab 0 + 0x470#64) 0x120 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [init152, u64sOff, Nat.reduceAdd]
  v2_enter; v2_w64_steps
  v2_carve_uninit (ab 0) 0xa0 0x420; v2_carve_uninit (ab 0) 0x4f0 0xa0
  v2_go epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physAfter slotsAfter
    w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
    e0 e1 e2 e3 e4 e5 e6 (u 16) (u 17) (u 18) u0 (u 0) (u 1) (u 2) Hfields hpa hsa hpb

/-! ### Local Arm-Compression Tactics -/

set_option hygiene false in
local macro "focus_u64_auth" bnd:term "," k:term "," auth:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    a0:ident "," a1:ident "," a2:ident "," a3:ident "," a4:ident "," a5:ident : tactic =>
  `(tactic| (
    refine v2_reloc_focus (relocatable_authenticatorOwn m.Block $auth)
      (add_bound_le $bnd (k := $k) (m := 48)) (by sep_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words6 $hlen with ⟨$a0, $a1, $a2, $a3, $a4, $a5, $heq⟩))

set_option hygiene false in
local macro "focus_u64_vec" bnd:term "," k:term "," vec:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    w0:ident "," w1:ident "," w2:ident : tactic =>
  `(tactic| (
    refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block $vec)
      (add_bound_le $bnd (k := $k) (m := 24)) (by sep_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words3 $hlen with ⟨$w0, $w1, $w2, $heq⟩))

set_option hygiene false in
local macro "focus_u64_encPb" bnd:term "," k:term "," encPb:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    e0:ident "," e1:ident "," e2:ident "," e3:ident "," e4:ident "," e5:ident "," e6:ident : tactic =>
  `(tactic| (
    refine v2_reloc_focus (relocatable_protoPolyEncoderOwn m.Block $encPb)
      (add_bound_le $bnd (k := $k) (m := 0x38)) (by sep_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words7 $hlen with ⟨$e0, $e1, $e2, $e3, $e4, $e5, $e6, $heq⟩
    rw [$heq:term, ptsTo_split_u64_7]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "focus_u64_decPb" bnd:term "," k:term "," decPb:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    d0:ident "," d1:ident "," d2:ident "," d3:ident "," d4:ident : tactic =>
  `(tactic| (
    refine v2_reloc_focus (relocatable_protoPolyDecoderOwn m.Block $decPb)
      (add_bound_le $bnd (k := $k) (m := 0x28)) (by sep_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words5 $hlen with ⟨$d0, $d1, $d2, $d3, $d4, $heq⟩
    rw [$heq:term, ptsTo_split_u64_5]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_rec_at" heq:term "," hbnd:term "," hrec:term : tactic =>
  `(tactic| (
    refine pack_rec $heq $hrec (by sep_frame; exact Entails.rfl) (by simp) (by simp) $hbnd ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_ct1_at" ct1:term "," newPtr:term "," hbnd:term "," hrec:term : tactic =>
  `(tactic| (
    refine pack_rec (xs := [BitVec.ofNat 64 ($ct1).length, $newPtr, BitVec.ofNat 64 ($ct1).length])
      rfl $hrec (by sep_frame; exact Entails.rfl) (by simp) (by simp) $hbnd ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_u64_step" : tactic =>
  `(tactic| (
    refine pack_u64 (by sep_frame; exact Entails.rfl) (by simp) ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_pb_unfold" d1:ident "," d2:ident "," d3:ident "," d4:ident "," d5:ident : tactic =>
  `(tactic| (
    dsimp only [States.into_pb, V1StatePBOwn]
    unfold $d1 $d2 $d3 $d4 $d5
    dsimp only
    erw [optProtoAuthenticatorOwn_some_intoPb (F := F)]
    try erw [optPolyEncoderPBOwn_some_intoPb]
    try erw [optPolyDecoderPBOwn_some_intoPb]))

set_option hygiene false in
local macro "pack_pb_close_tagged_l" hbnd:term : tactic =>
  `(tactic| (
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    exact pack_pb_tagged_l (by sep_cancel) ⟨$hbnd, by simp [leBytes64List_length]⟩
      (add_bound_le $hbnd) (add_bound_le $hbnd)))

set_option hygiene false in
local macro "pack_pb_close_tagged_r" hbnd:term : tactic =>
  `(tactic| (
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    exact pack_pb_tagged_r (by sep_cancel) ⟨$hbnd, by simp [leBytes64List_length]⟩
      (add_bound_le $hbnd) (add_bound_le $hbnd)))

set_option hygiene false in
local macro "step_memcpy_move_dec" preBs:term "," preLen:term "," totalLen:term ","
    epDstOff:term "," decSrcOff:term "," decDstOff:term ","
    hmerge:ident "," hlenTac:tacticSeq : tactic =>
  `(tactic| (
    v2_enter
    v2_carve_uninit (ab 0) 160 $totalLen
    refine v2_call_memcpy deps (bs := $preBs ++ leBytes64 s.uc.epoch ++ decBs) (len := $totalLen)
      (by rfl) (by $hlenTac) (by omega)
      (add_bound_le hab_bnd (k := 160) (m := $totalLen))
      (add_bound_le hself_bnd (k := 8) (m := $totalLen))
      (by rw [← $hmerge:term]; sep_frame; exact Entails.rfl) ?_
    have hsplit_dst :
        ptsTo (ab 0 + 160#64) .full ($preBs ++ leBytes64 s.uc.epoch ++ decBs) =
        (ptsTo (ab 0 + 160#64) .full $preBs ∗
         ptsToU64 (ab 0 + $epDstOff) .full s.uc.epoch ∗ ptsTo (ab 0 + $decDstOff) .full decBs) := by
      rw [List.append_assoc ($preBs),
          ptsTo_append (bs1 := $preBs) (by $hlenTac),
          ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
      simp only [List.length_append, AtomSep.Pure.leBytes64_length,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      try simp only [hauth_len]
      try simp only [hhdr_len]
      try simp only [hdk_len]
      try simp only [hct1_len]
      try simp only [henc_len]
      rfl
    rw [hsplit_dst, ← $hmerge:term]
    refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := $preBs) (n := $preLen)
      (by $hlenTac) (by sep_frame; exact Entails.rfl) ?_
    refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + $decSrcOff) hdec_len
      (by sep_frame; exact Entails.rfl) ?_
    refine v2_wpOps_reloc_reconstruct
      (hdec_rec (ab 0 + $decDstOff) (add_bound_le hab_bnd (k := $decDstOff) (m := 0x190)))
      (by sep_frame; exact Entails.rfl) ?_))

set_option hygiene false in
local macro "carve_epilogue_std" : tactic =>
  `(tactic| (
    v2_carve_uninit selfPtr 0 0x3a0
    v2_carve_uninit (ab 0) 0xa0 0x420
    v2_carve_uninit (ab 0) 0x4f0 0xa0))

set_option hygiene false in
local macro "carve_tail_epilogue" : tactic =>
  `(tactic| (
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    carve_epilogue_std))

set_option hygiene false in
local macro "call_enc_pb" outOff:term "," encExpr:term "," paIn:term "," saIn:term ","
    srcBndTac:tacticSeq "," srcAlTac:tacticSeq "," hpaTac:tacticSeq "," hsaTac:tacticSeq ","
    paOut:ident "," saOut:ident "," hpaOut:ident "," hsaOut:ident : tactic =>
  `(tactic| (
    v2_carve_uninit (ab 0) $outOff 0x38
    refine v2_call_enc_into_pb deps (enc := $encExpr) (pa := $paIn) (sa := $saIn) (by rfl)
      (add_bound_le hab_bnd (k := $outOff) (m := 0x38)) (add_align8_le hab_al hab_bnd (k := $outOff))
      (by $srcBndTac) (by $srcAlTac) (by $hpaTac) (by $hsaTac) (by sep_perm)
      fun $paOut $saOut $hpaOut $hsaOut => ?_))

set_option hygiene false in
local macro "call_dec_pb" outOff:term "," decExpr:term "," paIn:term "," saIn:term ","
    srcBndTac:tacticSeq "," srcAlTac:tacticSeq "," hpaTac:tacticSeq "," hsaTac:tacticSeq ","
    paOut:ident "," saOut:ident "," hpaOut:ident "," hsaOut:ident : tactic =>
  `(tactic| (
    v2_carve_uninit (ab 0) $outOff 0x28
    refine v2_call_dec_into_pb deps (dec := $decExpr) (pa := $paIn) (sa := $saIn) (by rfl)
      (add_bound_le hab_bnd (k := $outOff) (m := 0x28)) (add_align8_le hab_al hab_bnd (k := $outOff))
      (by $srcBndTac) (by $srcAlTac) (by $hpaTac) (by $hsaTac) (by sep_perm)
      fun $paOut $saOut $hpaOut $hsaOut => ?_))

set_option hygiene false in
local macro "open_ct1_vec" off:term "," ct1:term : tactic =>
  `(tactic| (
    unfold SpqrByteVecOwn
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
      sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
    apply v2_exists_left; intro cap
    apply v2_exists_left; intro bufPtr
    refine v2_conseq (P' := ⌜(selfPtr + $off).toNat + 24 ≤ 2 ^ 64 ∧
        ($ct1).length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)))

/-! ### Simple Arms (`keysUnsampled`, `keysSampled`, `ct1Received`, `ct2Sampled`) -/

section Arms

variable (selfPtr sretPtr : BitVec 64) (physAvail slotsAvail : Nat)
  (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
  (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
  (u : Init19)

include hself_bnd hsret_bnd

omit [SepPersistent ctx] in
private theorem arm_keysUnsampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (tail : List (BitVec 8)) (htail : tail.length = 864) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysUnsampled s) 1 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 2#64 ∗ UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         ptsTo (selfPtr + 0x40#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedKeysUnsampledOwn
  v2_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, init152, u64sOff]
  v2_enter; v2_w64_steps; carve_tail_epilogue
  v2_go epilogue_b18_ok selfPtr sretPtr (.keysUnsampled s) physAvail slotsAvail physAvail slotsAvail
    0x8000000000000000#64 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14)
    (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    Hauth (by simp [statesIntoPbPhysNeed]) (by simp [statesIntoPbSlotsNeed]) ?_
  pack_u64_step
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
    ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact pack_pb_tagged_1 (by sep_cancel) ⟨hsret_bnd, by simp [leBytes64List_length]⟩
    (add_bound_le hsret_bnd)

set_option hygiene false in
local macro "step_enc_2vec_join13" stVal:term "," encExpr:term "," v1Expr:term "," v2Expr:term ","
    outTag:term "," vInto:ident "," ucInto:ident "," chPb:ident "," optPb:ident "," ucPb:ident : tactic =>
  `(tactic| (
    have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
    focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
    focus_u64_vec hself_bnd, 0x1c8, $v1Expr, v1Bs, Hv1, hv1_len, hv1_rec, hv1_eq, v0, v1, v2
    focus_u64_vec hself_bnd, 0x1e0, $v2Expr, v2Bs, Hv2, hv2_len, hv2_rec, hv2_eq, w0, w1, w2
    rw [hauth_eq, ptsTo_split_u64_6, hv1_eq, ptsTo_split_u64_3, hv2_eq, ptsTo_split_u64_3]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v2_enter; v2_w64_steps
    call_enc_pb 264, $encExpr, physAvail, slotsAvail,
      (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 8)),
      (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
      pa', sa', hpa', hsa'
    focus_u64_encPb hab_bnd, 264, ($encExpr).intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    v2_w64_steps
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    v2_carve_uninit selfPtr 0 0x3a0; v2_carve_uninit (ab 0) 0xa0 0x68
    v2_carve_uninit (ab 0) 0x140 0x2d0; v2_carve_uninit (ab 0) 0x430 0x20
    v2_carve_uninit (ab 0) 0x470 0x120
    v2_go join_b13_ok selfPtr sretPtr $stVal physAvail slotsAvail pa' sa'
      $outTag v0 v1 v2 w0 w1 w2 a0 a1 a2 a3 a4 a5 s.uc.epoch
      e0 e1 e2 e3 e4 e5 e6 0#64 u (Hv1 ∗ Hv2 ∗ Hauth ∗ HencPb) hpa' hsa' ?_
    pack_u64_step
    pack_rec_at hv1_eq, (add_bound_le hsret_bnd), hv1_rec
    pack_rec_at hv2_eq, (add_bound_le hsret_bnd), hv2_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    pack_pb_unfold $vInto, $ucInto, $chPb, $optPb, $ucPb
    pack_pb_close_tagged_l hsret_bnd))

section AllocArms

variable (hab : AllocaBaseOk [1424] ab)
include hab

private theorem arm_keysSampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.keysSampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.keysSampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysSampled s) 12 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 3#64 ∗ PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (selfPtr + 0x198#64) .full s.uc ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedHeaderSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  step_enc_2vec_join13 (.keysSampled s), s.sending_hdr, s.uc.ek, s.uc.dk, 0x8000000000000001#64,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
    ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn

private theorem arm_ct1Received_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Received s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Received s) 8 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 5#64 ∗ ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  step_enc_2vec_join13 (.ct1Received s), s.sending_ek, s.uc.dk, s.uc.ct1, 0x8000000000000003#64,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    ChunkedCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn

private theorem arm_ct2Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct2Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct2Sampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct2Sampled s) 16 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 12#64 ∗ ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x1d0#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, init152, u64sOff]
  v2_enter; v2_w64_steps
  call_enc_pb 160, s.sending_ct2, physAvail, slotsAvail,
    (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
    (exact add_align8_le hself_al hself_bnd (k := 8)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_encPb hab_bnd, 160, s.sending_ct2.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
    e0, e1, e2, e3, e4, e5, e6
  v2_w64_steps; carve_tail_epilogue
  v2_go join_b17_ok selfPtr sretPtr (.ct2Sampled s) physAvail slotsAvail pa' sa'
    0x800000000000000a#64 e0 e1 e2 e3 e4 e5 e6 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2) (u 3) (u 4)
    (HencPb ∗ Hauth) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb,
    ChunkedCt2SampledPBOwn, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn
  pack_pb_close_tagged_r hsret_bnd

/-! ### Memcpy + Decoder Arms (`noHeaderReceived`, `headerReceived`, `ekSentCt1Received`, `headerSent`) -/

private theorem arm_noHeaderReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.noHeaderReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.noHeaderReceived s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.noHeaderReceived s) 14 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 7#64 ∗ UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr ∗
         ptsTo (selfPtr + 0x1d0#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold UnchunkedNoHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_hdr)
    (add_bound_le hself_bnd (k := 0x40) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsToU64 (selfPtr + 0x38#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x40#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec authBs, 48, 0x1c8, 0xd0#64, 0x40#64, 216, hmerge_src, (simp [hauth_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  call_dec_pb 1040, s.receiving_hdr, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 216) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 216)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1040, s.receiving_hdr.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v2_w64_steps; carve_tail_epilogue
  v2_go join_b17_ok selfPtr sretPtr (.noHeaderReceived s) physAvail slotsAvail pa' sa'
    0x8000000000000005#64 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2) (u 3) (u 4)
    (HdecPb ∗ Hauth) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    ChunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn
  pack_pb_close_tagged_r hsret_bnd

private theorem arm_headerReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerReceived s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 440) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerReceived s) 15 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 8#64 ∗ UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
         ptsTo (selfPtr + 0x1e8#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold UnchunkedHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x58) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsToU64 (selfPtr + 0x50#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x58#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (by simp [hhdr_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hhdr_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (authBs ++ hdrBs), 72, 0x1e0, 0xe8#64, 0x58#64, 240, hmerge_src,
    (simp [hauth_len, hhdr_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  call_dec_pb 1120, s.receiving_ek, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 240) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 240)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1120, s.receiving_ek.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v2_w64_steps; carve_tail_epilogue
  v2_go epilogue_b18_ok selfPtr sretPtr (.headerReceived s) physAvail slotsAvail pa' sa'
    0x8000000000000006#64 h0 h1 h2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hhdr ∗ Hauth ∗ HdecPb) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hhdr_eq, (add_bound_le hsret_bnd), hhdr_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
    ChunkedHeaderReceivedPBOwn, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn
  pack_pb_close_tagged_l hsret_bnd

private theorem arm_ekSentCt1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekSentCt1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekSentCt1Received s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekSentCt1Received s) 2 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 6#64 ∗ ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.dk, dkBs, Hdk, hdk_len, hdk_rec, hdk_eq, dk0, dk1, dk2
  focus_u64_vec hself_bnd, 0x50, s.uc.ct1, ct1Bs, Hct1, hct1_len, hct1_rec, hct1_eq, c0, c1, c2
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct2)
    (add_bound_le hself_bnd (k := 0x70) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full dkBs ∗
       ptsTo (selfPtr + 0x50#64) .full ct1Bs ∗ ptsToU64 (selfPtr + 0x68#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x70#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hct1_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hdk_len, hct1_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (authBs ++ dkBs ++ ct1Bs), 96, 0x1f8, 0x100#64, 0x70#64, 264, hmerge_src,
    (simp [hauth_len, hdk_len, hct1_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  call_dec_pb 1144, s.receiving_ct2, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 264) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 264)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1144, s.receiving_ct2.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v2_w64_steps; carve_tail_epilogue
  v2_go epilogue_b18_ok selfPtr sretPtr (.ekSentCt1Received s) physAvail slotsAvail pa' sa'
    0x8000000000000004#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hdk ∗ Hct1 ∗ Hauth ∗ HdecPb) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hdk_eq, (add_bound_le hsret_bnd), hdk_rec
  pack_rec_at hct1_eq, (add_bound_le hsret_bnd), hct1_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    ChunkedEkSentCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn
  pack_pb_close_tagged_l hsret_bnd

private theorem arm_headerSent_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerSent s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerSent s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 40) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerSent s) 7 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 4#64 ∗ ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x378#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  refine v2_reloc_focus (relocatable_polyEncoderOwn m.Block s.sending_ek)
    (add_bound_le hself_bnd (k := 8) (m := 0x190)) (by sep_perm) fun encBs Henc henc_len henc_rec => ?_
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c8, s.uc.dk, dkBs, Hdk, hdk_len, hdk_rec, hdk_eq, dk0, dk1, dk2
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct1)
    (add_bound_le hself_bnd (k := 0x1e8) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full encBs ∗ ptsTo (selfPtr + 0x198#64) .full authBs ∗
       ptsTo (selfPtr + 0x1c8#64) .full dkBs ∗ ptsToU64 (selfPtr + 0x1e0#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x1e8#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [henc_len, hauth_len, hdk_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (encBs ++ authBs ++ dkBs), 472, 0x370, 0x278#64, 0x1e8#64, 640, hmerge_src,
    (simp [henc_len, hauth_len, hdk_len, hdec_len])
  refine v2_wpOps_reloc_reconstruct (henc_rec (selfPtr + 8#64) (add_bound_le hself_bnd (k := 8) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  call_enc_pb 1120, s.sending_ek, physAvail, slotsAvail,
    (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
    (exact add_align8_le hself_al hself_bnd (k := 8)),
    (simp only [statesIntoPbPhysNeed] at hpa; omega),
    (simp only [statesIntoPbSlotsNeed] at hsa; omega),
    pa1, sa1, hpa1, hsa1
  v2_w64_steps
  call_dec_pb 1176, s.receiving_ct1, pa1, sa1,
    (exact add_bound_le hab_bnd (k := 640) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 640)),
    (simp only [statesIntoPbPhysNeed] at hpa; omega),
    (simp only [statesIntoPbSlotsNeed] at hsa; omega),
    pa2, sa2, hpa2, hsa2
  focus_u64_encPb hab_bnd, 1120, s.sending_ek.intoPb, encPbBs, HencPb, hencPb_len, hencPb_rec, hencPb_eq,
    e0, e1, e2, e3, e4, e5, e6
  focus_u64_decPb hab_bnd, 1176, s.receiving_ct1.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v2_w64_steps; carve_tail_epilogue
  v2_go epilogue_b18_ok selfPtr sretPtr (.headerSent s) physAvail slotsAvail pa2 sa2
    0x8000000000000002#64 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4 (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hdk ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
  pack_u64_step
  pack_rec_at hdk_eq, (add_bound_le hsret_bnd), hdk_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hencPb_eq, (add_bound_le hsret_bnd), hencPb_rec
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
    ChunkedHeaderSentPBOwn, OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn
  pack_pb_close_tagged_l hsret_bnd

/-! ### `ct1`-Cloning Arms (`ct1Sampled`, `ekReceivedCt1Sampled`, `ct1Acknowledged`) -/

set_option hygiene false in
local macro "step_ct1_dealloc_join" ct1:term "," htailFn:ident "," carveTac:tactic : tactic =>
  `(tactic| (
    simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero]
    v2_enter; v2_w64_steps
    constructor
    · intro hcz
      have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
      refine v2_conseq Entails.rfl ?_
      (simp only [hcap0, ↓reduceIte, emp_sepConj])
      $carveTac
      v2_go $htailFn newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    · intro hcnz
      have hcap0 : cap ≠ 0 := fun h => by
        rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz
        exact absurd hcnz (by decide)
      simp only [hcap0, ↓reduceIte]
      v2_enter
      refine v2_wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := $ct1) (n := ($ct1).length) rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hbuf_merge :
          (ptsToUninit bufPtr ($ct1).length ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 ($ct1).length) (cap - ($ct1).length)) =
          ptsToUninit bufPtr cap := by
        rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
      refine v2_call_dealloc deps (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
        (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
      v2_w64_steps
      $carveTac
      v2_go $htailFn newPtr (pa1 + freePhysRefund cap) sa1
        (by omega) hsa1 (by omega) hsa1_lb Hct1New hct1_rec))

set_option hygiene false in
local macro "step_ct1_clone_branches" ct1:term "," hjoinFn:ident "," postCarve:tactic : tactic =>
  `(tactic| (
    v2_enter
    constructor
    · intro hlz
      have hlen0 : ($ct1).length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
      v2_enter
      $postCarve
      have hct1_rec : Ct1Rec m.Block ($ct1) 1#64 emp :=
        spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
          (by simp [hlen0]; exact Entails.rfl)
      exact v2_conseq (by simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero, emp_sepConj]; sep_perm)
        ($hjoinFn 1#64 physAvail slotsAvail
          (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
          (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
          (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
          (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
          emp hct1_rec)
    · intro hlnz
      have hlen0 : ($ct1).length ≠ 0 := fun h => by
        rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz
        exact absurd hlnz (by decide)
      have hcap_ne : cap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]
      v2_enter
      refine v2_call_shim deps ?_
      v2_w64_steps
      refine v2_call_alloc deps (req := ($ct1).length) (pa := physAvail) (sa := slotsAvail)
        (by rfl) (by omega) hct1
        (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
        (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
        (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
      v2_w64_steps
      refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
      v2_enter
      refine v2_call_memcpy deps (bs := $ct1) (len := ($ct1).length) (by rfl) rfl (by omega)
        hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
      v2_w64_steps
      $postCarve
      have hct1_rec : Ct1Rec m.Block ($ct1) newPtr (ptsTo newPtr .full $ct1 ∗ m.Block newPtr ($ct1).length) :=
        spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
          (by simp [hlen0, ptsToUninit_zero]; sep_perm)
      exact v2_conseq (by simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero]; simp [hcap_ne]; sep_perm)
        ($hjoinFn newPtr (physAvail - mallocPhysCost ($ct1).length)
          (slotsAvail - mallocSlotsCost ($ct1).length)
          (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
          (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
          (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
          (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
          (ptsTo newPtr .full $ct1 ∗ m.Block newPtr ($ct1).length) hct1_rec)))

private theorem arm_ct1Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s) ≤ slotsAvail) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 9 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
         UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 0x190, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c0, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  focus_u64_vec hself_bnd, 0x1d8, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  open_ct1_vec 0x1f0#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek)
      (deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek)
      (.ct1Sampled s) s.uc.ct1 35
      (fun newPtr => [.i64 selfPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr, .i64 newPtr])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 0x80 ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
        u64sOff (ab 0) 0x410 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
        u64sOff (ab 0) 0x4f0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v2_enter
    call_enc_pb 288, s.sending_ct1, pa2, sa2, (omega), (exact hself_al), (omega), (omega),
      pa3, sa3, hpa3, hsa3
    v2_w64_steps
    call_dec_pb 344, s.receiving_ek, pa3, sa3,
      (exact add_bound_le hself_bnd (k := 0x210) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 0x210)), (omega), (omega),
      pa4, sa4, hpa4, hsa4
    focus_u64_encPb hab_bnd, 288, s.sending_ct1.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    focus_u64_decPb hab_bnd, 344, s.receiving_ek.intoPb, decPbBs, HdecPb, hdec_len, hdec_rec, hdec_eq,
      d0, d1, d2, d3, d4
    v2_w64_steps; carve_epilogue_std
    v2_go epilogue_b18_ok selfPtr sretPtr (.ct1Sampled s) physAvail slotsAvail pa4 sa4
      h0 h1 h2 es0 es1 es2 (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4
      (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HencPb ∗ HdecPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_rec_at hhdr_eq, (by omega), hhdr_rec
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    refine pack_rec_last hdec_eq hdec_rec (by sep_frame; exact Entails.rfl) (add_bound_le hsret_bnd) ?_
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
      ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn
    refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (by omega))) (pure_intro_left hsret_bnd))
    sep_cancel
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek)
      (deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek)
      (.ct1Sampled s) s.uc.ct1 33
      (fun newPtr => [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 s.uc.ct1.length),
        .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr, .i64 newPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 0x30 ∗ u64sOff selfPtr 0x1c0 [h0, h1, h2, es0, es1, es2] ∗
        ptsToUninit (selfPtr + 0x1f0#64) 0x20 ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
        u64sOff (ab 0) 0xa0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v2_carve_uninit selfPtr 0x190 0x80; v2_carve_uninit (ab 0) 0xa0 0x370;
       v2_carve_uninit (ab 0) 0x440 0xb0; v2_carve_uninit (ab 0) 0x520 0x70)
  v2_enter; v2_w64_steps
  have hmsb := bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  step_ct1_clone_branches s.uc.ct1, hjoin_ok,
    (v2_carve_uninit selfPtr 0x190 0x30; v2_carve_uninit selfPtr 0x1f0 0x20;
     v2_carve_uninit (ab 0) 0xd0 0x4c0)

private theorem arm_ekReceivedCt1Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 19 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 10#64 ∗ ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x218#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c8, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  focus_u64_vec hself_bnd, 0x1e0, s.uc.ek, ekBs, Hek, hek_len, hek_rec, hek_eq, ek0, ek1, ek2
  rw [hauth_eq, ptsTo_split_u64_6, hes_eq, ptsTo_split_u64_3, hek_eq, ptsTo_split_u64_3]
  open_ct1_vec 0x1f8#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1) (deps.encSlots s.sending_ct1)
      (.ekReceivedCt1Sampled s) s.uc.ct1 39
      (fun newPtr => [.i64 selfPtr, .i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 8 ∗
        PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗ ptsToUninit (selfPtr + 0x198#64) 0x208 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
        u64sOff (ab 0) 0x410 [es0, es1, es2, ek0, ek1, ek2] ∗ ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
        u64sOff (ab 0) 0x4f0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
        Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v2_enter
    call_enc_pb 288, s.sending_ct1, pa2, sa2,
      (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 8)), (exact hpa2), (exact hsa2),
      pa3, sa3, hpa3, hsa3
    focus_u64_encPb hab_bnd, 288, s.sending_ct1.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    v2_w64_steps; carve_epilogue_std
    v2_go epilogue_b18_ok selfPtr sretPtr (.ekReceivedCt1Sampled s) physAvail slotsAvail pa3 sa3
      0x8000000000000008#64 es0 es1 es2 ek0 ek1 ek2
      (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 0#64 (u 0) (u 1) (u 2)
      (Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ HencPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_u64_step
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_rec_at hek_eq, (add_bound_le hsret_bnd), hek_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
      ChunkedEkReceivedCt1SampledPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn
    pack_pb_close_tagged_l hsret_bnd
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1) (deps.encSlots s.sending_ct1)
      (.ekReceivedCt1Sampled s) s.uc.ct1 37
      (fun newPtr => [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
        .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 8 ∗
        PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗ ptsToUninit (selfPtr + 0x198#64) 0x30 ∗
        u64sOff selfPtr 0x1c8 [es0, es1, es2, ek0, ek1, ek2] ∗ ptsToUninit (selfPtr + 0x1f8#64) 0x1a8 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
        u64sOff (ab 0) 0xa0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v2_carve_uninit selfPtr 0x198 0x208; v2_carve_uninit (ab 0) 0xa0 0x370;
       v2_carve_uninit (ab 0) 0x440 0xb0; v2_carve_uninit (ab 0) 0x520 0x70)
  v2_enter; v2_w64_steps
  have hmsb := bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  step_ct1_clone_branches s.uc.ct1, hjoin_ok,
    (refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_;
     v2_carve_uninit selfPtr 0 8; v2_carve_uninit selfPtr 0x198 0x30;
     v2_carve_uninit selfPtr 0x1f8 0x1a8; v2_carve_uninit (ab 0) 0xd0 0x4c0)

private theorem arm_ct1Acknowledged_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Acknowledged s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Acknowledged s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 3 [.i64 selfPtr, .i64 sretPtr]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 11#64 ∗ UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek ∗
         ptsTo (selfPtr + 0x218#64) .full tail)) := by
  have ⟨hab_al, hab_bnd⟩ := hab_al_bnd hab
  dsimp only [ArmPre]; unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  focus_u64_vec hself_bnd, 0x50, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x88) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  open_ct1_vec 0x68#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.decPhys s.receiving_ek) (deps.decSlots s.receiving_ek)
      (.ct1Acknowledged s) s.uc.ct1 31
      (fun newPtr => [.i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
        PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗ ptsToUninit (ab 0 + 688#64) 0x240 ∗
        u64sOff (ab 0) 0x4f0 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (ab 0 + 0x520#64) 0x30 ∗
        u64sOff (ab 0) 0x550 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x580#64) 0x10 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v2_enter
    call_dec_pb 1168, s.receiving_ek, pa2, sa2,
      (exact add_bound_le hab_bnd (k := 288) (m := 0x190)),
      (exact add_align8_le hab_al hab_bnd (k := 288)), (exact hpa2), (exact hsa2),
      pa3, sa3, hpa3, hsa3
    focus_u64_decPb hab_bnd, 1168, s.receiving_ek.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
      d0, d1, d2, d3, d4
    v2_w64_steps
    v2_carve_uninit (ab 0) 0xa0 0x420; v2_carve_uninit (ab 0) 0x4f0 0xa0
    v2_go epilogue_b18_ok selfPtr sretPtr (.ct1Acknowledged s) physAvail slotsAvail pa3 sa3
      0x8000000000000009#64 h0 h1 h2 es0 es1 es2
      (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch d0 d1 d2 d3 d4 (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
      (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HdecPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_u64_step
    pack_rec_at hhdr_eq, (add_bound_le hsret_bnd), hhdr_rec
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
      ChunkedCt1AcknowledgedPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn
    pack_pb_close_tagged_l hsret_bnd
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.decPhys s.receiving_ek) (deps.decSlots s.receiving_ek)
      (.ct1Acknowledged s) s.uc.ct1 29
      (fun newPtr => [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
        .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 0x38 ∗
        u64sOff selfPtr 0x38 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (selfPtr + 0x68#64) 0x338 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
        PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗ ptsToUninit (ab 0 + 688#64) 0x160 ∗
        u64sOff (ab 0) 0x410 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x440#64) 0x150 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v2_carve_uninit selfPtr 0 0x3a0; v2_carve_uninit (ab 0) 688 0x240;
       v2_carve_uninit (ab 0) 0x520 0x30; v2_carve_uninit (ab 0) 0x580 0x10)
  let ct1HdrBs := leBytes64List [BitVec.ofNat 64 cap, bufPtr, BitVec.ofNat 64 s.uc.ct1.length]
  have hct1Hdr_len : ct1HdrBs.length = 24 := by simp [ct1HdrBs, leBytes64List_length]
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsTo (selfPtr + 0x50#64) .full esBs ∗
       ptsToU64 (selfPtr + 0x68#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (selfPtr + 0x70#64) .full bufPtr ∗
       ptsToU64 (selfPtr + 0x78#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (selfPtr + 0x80#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x88#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (bs1 := authBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := hdrBs) (by simp [hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := esBs) (by simp [hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [hauth_len, hhdr_len, hes_len, hct1Hdr_len, AtomSep.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  v2_enter
  v2_carve_uninit (ab 0) 160 0x210
  refine v2_call_memcpy deps (bs := authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs)
    (len := 0x210) (by rfl) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x210)) (add_bound_le hself_bnd (k := 8) (m := 0x210))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs) ∗
       ptsToU64 (ab 0 + 0x100#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 0x108#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 0x110#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (ab 0 + 0x118#64) .full s.uc.epoch ∗
       ptsTo (ab 0 + 288#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ hdrBs ++ esBs), List.append_assoc (authBs ++ hdrBs ++ esBs),
        List.append_assoc ct1HdrBs,
        ptsTo_append (bs1 := authBs ++ hdrBs ++ esBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [List.length_append, hauth_len, hhdr_len, hes_len, hct1Hdr_len,
      AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  rw [hsplit_dst, ← hmerge_src]
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs ++ esBs) (n := 96)
    (by simp [hauth_len, hhdr_len, hes_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x88#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 288#64) (add_bound_le hab_bnd (k := 288) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  have hmsb := bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun h => by rw [hmsb] at h; exact absurd h (by decide), fun _ => ?_⟩
  step_ct1_clone_branches s.uc.ct1, hjoin_ok,
    (refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_;
     v2_carve_uninit selfPtr 0 0x38; v2_carve_uninit selfPtr 0x68 0x338;
     v2_carve_uninit (ab 0) 0xa0 0x80; v2_carve_uninit (ab 0) 688 0x160;
     v2_carve_uninit (ab 0) 0x440 0x150)

end AllocArms

end Arms

/-! ## 5. Main `B0` Switch, Native `iMaterialize` Entry, & Top-Level `AbiCallOk` Contracts -/

private theorem statesIntoPbCfg_symAddr6 {pl : LinkPlacement} {mcs : Nat} :
    (statesIntoPbCfg pl mcs).symAddr 6 = pl.atomAddr statesIntoPbJtAtom.id := by
  change pl.atomAddr statesIntoPbJtAtom.id + 0#64 = _
  exact BitVec.add_zero _

private theorem wpSwitch_hit {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {ctx P : SepProp}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    {tgt : BlockId} {argIdxs : List Nat}
    (hmem : cases.find? (fun c => v == c.1) = some (v, tgt, argIdxs))
    (h : P ⊢ ctx -∗ onJump tgt (envGetList env argIdxs)) :
    P ⊢ ctx -∗ wpSwitch onJump env v cases := by
  apply sepImp_intro
  have h' : (P ∗ ctx) ⊢ onJump tgt (envGetList env argIdxs) :=
    Entails.trans (sepConj_mono_left ctx h) (sepImp_mp _ _)
  induction cases with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases c with ⟨k, t, a⟩
    by_cases hvk : v = k
    · subst hvk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      exact wpSwitch_cons (fun _ => h') (fun hne => absurd rfl hne)
    · have hbeq : (v == k) = false := beq_false_of_ne hvk
      simp only [List.find?_cons, hbeq] at hmem
      exact wpSwitch_cons (fun heq => absurd heq hvk) (fun _ => ih hmem)

private abbrev b0Idx (tagWord : BitVec 64) : BitVec 64 :=
  if ConditionHolds .HI (AtomSep.subPState tagWord 1#64) then tagWord - 2#64 else 7#64

omit [SepPersistent ctx] in
private theorem b0_dispatch (post tailPost : List Val → SepProp)
    (sretArg selfArg tagWord u0 : BitVec 64) (idx : Nat) (jtVal : BitVec 16)
    (targetBid : BlockId) (targetArgIdxs : List Nat) (targetArgs : List Val)
    {P Rest : SepProp}
    (hidx_bnd : 2 * idx + 2 ≤ statesIntoPbJtAtom.bytes.length)
    (hjt_eq : word16OfBytesLE statesIntoPbJtAtom.bytes (2 * idx) = jtVal)
    (hidx_addr : pl.atomAddr statesIntoPbJtAtom.id + (b0Idx tagWord <<< (1 % 64)) =
      pl.atomAddr statesIntoPbJtAtom.id + BitVec.ofNat 64 (2 * idx))
    (hperm : P ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
      ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full u0 ∗ Rest)
    (hsw : [(0x0000#64, 1, [13, 16]), (0x00c7#64, 12, [13, 16]),
         (0x005d#64, 7, [13, 16]), (0x0098#64, 8, [13, 16]),
         (0x000a#64, 2, [13, 16]), (0x00fc#64, 14, [13, 16]),
         (0x011d#64, 15, [13, 16]), (0x00b6#64, 9, [13, 16]),
         (0x0182#64, 19, [13, 16]), (0x0041#64, 3, [13, 16]),
         (0x014d#64, 16, [13, 16])].find?
        (fun c => BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal) == c.1) =
      some (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal), targetBid, targetArgIdxs))
    (hargs : envGetList
        [Val.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal)),
         Val.i32 (BitVec.zeroExtend 32 jtVal),
         Val.i64 (pl.atomAddr statesIntoPbJtAtom.id + (b0Idx tagWord <<< (1 % 64))),
         Val.i64 (b0Idx tagWord <<< (1 % 64)), Val.i64 (pl.atomAddr statesIntoPbJtAtom.id),
         Val.i64 (b0Idx tagWord), Val.i64 7#64, Val.i32 7#32,
         Val.flags (AtomSep.subPState tagWord 1#64),
         Val.i64 (tagWord - 1#64), Val.i64 1#64, Val.i64 (tagWord - 2#64), Val.i64 2#64,
         Val.i64 selfArg, Val.i64 0#64, Val.i64 tagWord, Val.i64 sretArg, Val.i64 0#64,
         Val.i64 0#64, Val.i64 (ab 0), Val.i64 selfArg, Val.i64 sretArg]
        targetArgIdxs = targetArgs)
    (hk : (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest) ⊢
      ctx -∗ wpBlock onExit (depsCfg deps) spqrStatesIntoPbIR ab post targetBid targetArgs tailPost) :
    P ⊢ ctx -∗ wpBlock onExit (depsCfg deps) spqrStatesIntoPbIR ab post 0 [.i64 sretArg, .i64 selfArg] tailPost := by
  refine v2_conseq hperm ?_
  v2_enter
  v2_w64_ops
  refine v2_wpOps_load16_u32_slice (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes idx
    (by sep_perm) (by dsimp only [envGet, Val.as64]; rw [statesIntoPbCfg_symAddr6]; exact hidx_addr) hidx_bnd ?_
  refine v2_conseq (Entails.trans (by sep_perm : _ ⊢
        ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
        (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest))
      (sepConj_elim_right _ _)) ?_
  v2_w64_ops
  apply v2_wpOps_nil_switch
  dsimp only [envGet, Val.as64]
  rw [statesIntoPbCfg_symAddr6, hjt_eq]
  refine wpSwitch_hit hsw ?_
  have h7 : BitVec.zeroExtend 64 7#32 = 7#64 := rfl
  rw [h7, hargs]
  exact hk

end IrProofs

private theorem states_into_pb_live_veneers {pl : LinkPlacement}
    (hpl : SpqrStatesIntoPbPlacement pl) :
    ∀ off ∈ spqrStatesIntoPbMachCFG.liveCallOffsets,
      pl.veneerAt statesIntoPbAtom.id off = none := by
  have hoffs : ∀ off ∈ spqrStatesIntoPbMachCFG.liveCallOffsets,
      off ∈ [0x09c, 0x0f8, 0x174, 0x1ac, 0x1bc, 0x1d0, 0x1f0, 0x24c, 0x258, 0x328,
        0x37c, 0x3e4, 0x464, 0x494, 0x4e8, 0x53c, 0x5c4, 0x6ac, 0x6b4, 0x6c4, 0x6d8,
        0x6e4, 0x6f4, 0x708, 0x758, 0x76c, 0x830, 0x840, 0x84c, 0x910, 0x920] := by
    decide
  intro off hoff
  have ho := hoffs off hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hpl.ven_09c, hpl.ven_0f8, hpl.ven_174, hpl.ven_1ac, hpl.ven_1bc, hpl.ven_1d0,
      hpl.ven_1f0, hpl.ven_24c, hpl.ven_258, hpl.ven_328, hpl.ven_37c, hpl.ven_3e4, hpl.ven_464,
      hpl.ven_494, hpl.ven_4e8, hpl.ven_53c, hpl.ven_5c4, hpl.ven_6ac, hpl.ven_6b4, hpl.ven_6c4,
      hpl.ven_6d8, hpl.ven_6e4, hpl.ven_6f4, hpl.ven_708, hpl.ven_758, hpl.ven_76c, hpl.ven_830,
      hpl.ven_840, hpl.ven_84c, hpl.ven_910, hpl.ven_920]

set_option hygiene false in
local macro "dispatch_std_arm" tlen:term "," tag:term "," idx:term "," jt:term "," bid:term ","
    armCall:term : tactic =>
  `(tactic| (
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = $tlen⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg $tag u0 $idx $jt $bid [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by dsimp only [ArmPre]; sep_perm) $armCall))

private theorem states_into_pb_v2_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl)
    (ab : AllocaId → BitVec 64) (sretArg selfArg : BitVec 64)
    (hab : AllocaBaseOk [1424] ab) :
    (ctx ∗
      (⌜selfArg = selfPtr ∧ sretArg = sretPtr ∧
        selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAvail ∧
        statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAvail⌝ ∗
       ptsToUninit sretPtr 0xe0 ∗ StatesOwn m.Block selfPtr .full st ∗ m.Heap physAvail slotsAvail) ∗
      allocasUninit ab [1424] 0) ⊢
    wpBlock onExit (depsCfg deps) spqrStatesIntoPbIR ab
      (statesIntoPbV2Post m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) ab)
      spqrStatesIntoPbIR.entry [.i64 sretArg, .i64 selfArg]
      (statesIntoPbV2TailPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)) := by
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes := by
    refine Entails.trans hjt ?_
    unfold RODataAtomLoaded
    refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
    rw [AtomSep.ObjLink.dataAtomRealizesSlice_noRelocs_eq hreal rfl (by decide)]
    exact Entails.rfl
  have hsplit1424 : allocasUninit ab [1424] 0 =
      (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) (1424 - 160)) := by
    dsimp only [allocasUninit]
    rw [sepConj_emp, ← ptsToUninit_add (by decide : 160 + (1424 - 160) ≤ 2 ^ 64)]
  rw [hsplit1424]
  iStart as [#hctx [[%hpre [hsret [hstates hheap]]] [hmat hrest_alloca]]]
  rcases hpre with ⟨rfl, rfl, hself_bnd, hself_al, hsret_bnd, hsret_al, hpa, hsa⟩
  iMaterialize hmat as ⟨%init160, %hinit160, hinit⟩
  iStop
  rw [pers_eq_self ctx]
  have hctx_jt : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes :=
    Entails.trans (pers_dup_self ctx) (sepConj_mono_right ctx hjt_pts)
  refine Entails.trans (sepConj_mono_left _ hctx_jt) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0) .full init160 ∗
        (ptsToUninit sretArg 0xe0 ∗ StatesOwn m.Block selfArg .full st ∗
         m.Heap physAvail slotsAvail ∗
         ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
         ptsToUninit (ab 0 + 160#64) (1424 - 160))) ∗ ctx) ?_
  refine Entails.trans (sepConj_mono_left ctx ?_) (sepImp_mp _ _)
  dsimp only [spqrStatesIntoPbIR]
  refine v2_conseq (sepConj_mono_left _ (ptsTo_split_init160 (ab 0) hinit160)) ?_
  rw [sepExists_sepConj_left]; apply v2_exists_left; intro u0
  rw [sepExists_sepConj_left]; apply v2_exists_left; intro u
  cases st with
  | keysUnsampled s =>
    dispatch_std_arm 864, 2#64, 0, 0x0000#16, 1,
      (arm_keysUnsampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u s tail htail)
  | keysSampled s =>
    dispatch_std_arm 416, 3#64, 1, 0x00c7#16, 12,
      (arm_keysSampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hpa hsa tail htail)
  | headerSent s =>
    dispatch_std_arm 40, 4#64, 2, 0x005d#16, 7,
      (arm_headerSent_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hpa hsa tail htail)
  | ct1Received s =>
    dispatch_std_arm 416, 5#64, 3, 0x0098#16, 8,
      (arm_ct1Received_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hpa hsa tail htail)
  | ekSentCt1Received s =>
    dispatch_std_arm 416, 6#64, 4, 0x000a#16, 2,
      (arm_ekSentCt1Received_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab s hpa hsa tail htail)
  | noHeaderReceived s =>
    dispatch_std_arm 464, 7#64, 5, 0x00fc#16, 14,
      (arm_noHeaderReceived_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab s hpa hsa tail htail)
  | headerReceived s =>
    dispatch_std_arm 440, 8#64, 6, 0x011d#16, 15,
      (arm_headerReceived_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab s hpa hsa tail htail)
  | ct1Sampled s =>
    dsimp only [StatesOwn]; v2_drop_pures
    unfold PolyEncoderTag64Own
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro pad1
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨henc_bnd, hpad1⟩ => ?_)
    have hct1_arm : ∀ (tag : BitVec 64) (sliceOwn : SepProp),
        ((ptsToU64 selfArg .full tag ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
          ptsTo (selfArg + 0x18c#64) .full pad1 ∗ sliceOwn) ⊢
          PolyEncoderTag64Own m.Block selfArg .full s.sending_ct1) →
        (tag = 0#64 ∨ tag = 1#64) →
        (ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
         ptsToU64 selfArg .full tag ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
         ptsTo (selfArg + 0x18c#64) .full pad1 ∗ sliceOwn ∗
         ptsToU64 (ab 0) .full u0 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 160#64) (1424 - 160) ∗
         ptsToUninit sretArg 0xe0 ∗ UnchunkedCt1SentOwn m.Block (selfArg + 0x190#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfArg + 0x210#64) .full s.receiving_ek ∗
         m.Heap physAvail slotsAvail) ⊢
        ctx -∗ wpBlock onExit (depsCfg deps) spqrStatesIntoPbIR ab
          (statesIntoPbV2Post m.Heap m.Block selfArg sretArg (.ct1Sampled s) physAvail slotsAvail
            (statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s))
            (statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s)) ab)
          0 [.i64 sretArg, .i64 selfArg]
          (statesIntoPbV2TailPost m.Heap m.Block selfArg sretArg (.ct1Sampled s) physAvail slotsAvail
            (statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s))
            (statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s))) := by
      intro tag sliceOwn htag64 htag
      refine b0_dispatch _ _ sretArg selfArg tag u0 7 0x00b6#16 9 [13, 16] [.i64 selfArg, .i64 sretArg]
        (by decide) (by decide) (by rcases htag with rfl | rfl <;> rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
      have henc := Entails.trans htag64 (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
      refine v2_conseq (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ henc)) ?_
      exact v2_conseq (by dsimp only [ArmPre]; sep_perm)
        (arm_ct1Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hct1 hpa hsa)
    cases hs : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine v2_conseq (P' := ⌜pts.length = 16⌝ ∗ _) (by sep_perm) (v2_pure_left fun hlen => ?_)
      v2_drop_pures
      exact v2_conseq (by sep_perm) (hct1_arm 0#64
        (LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts)
        (by unfold PolyEncoderTag64Own; rw [hs]
            exact sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ (Entails.trans (by sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))))
        (Or.inl rfl))
    | polys polys =>
      dsimp only
      refine v2_conseq (P' := ⌜polys.length = 16⌝ ∗ _) (by sep_perm) (v2_pure_left fun hlen => ?_)
      v2_drop_pures
      exact v2_conseq (by sep_perm) (hct1_arm 1#64
        (LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys)
        (by unfold PolyEncoderTag64Own; rw [hs]
            exact sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ (Entails.trans (by sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))))
        (Or.inr rfl))
  | ekReceivedCt1Sampled s =>
    dispatch_std_arm 392, 10#64, 8, 0x0182#16, 19,
      (arm_ekReceivedCt1Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hct1 hpa hsa tail htail)
  | ct1Acknowledged s =>
    dispatch_std_arm 392, 11#64, 9, 0x0041#16, 3,
      (arm_ct1Acknowledged_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab s hct1 hpa hsa tail htail)
  | ct2Sampled s =>
    dispatch_std_arm 464, 12#64, 10, 0x014d#16, 16,
      (arm_ct2Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd u hab hself_al s hpa hsa tail htail)

private def statesIntoPbV2Spec {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.sret1 (stackNeed := stackNeed)
    (pre := fun x8 x0 =>
      (statesIntoPbSpec heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed).pre
        { x8 := x8, x0 := x0 })
    (post := fun x8 x0 =>
      (statesIntoPbSpec heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed).post
        { x8 := x8, x0 := x0 } {})

public section

/-- Exact-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_exact_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hstk : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)
        stackNeed) := by
  let mcs := statesIntoPbMcs deps.encStackNeed deps.decStackNeed
    deps.allocStackNeed deps.deallocStackNeed
  let v2Spec := statesIntoPbV2Spec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
    (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
    (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs)
  have hnonnull : ({ spqrStatesIntoPbHints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true := by
    simp only [spqrStatesIntoPbHints, FrameLayout.allAllocasNonNull, Bool.or_eq_true, decide_eq_true_eq]
    have h16 : 16 ≤ mcs := Nat.le_max_left _ _
    exact Or.inl (by omega)
  have hbase : AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs)) := by
    refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (liftFn_abiCallOk_liveVen_align8 statesIntoPbAtom spqrStatesIntoPbMachCFG
        spqrStatesIntoPbHints spqrStatesIntoPbIR v2Spec mcs hcode (states_into_pb_live_veneers hpl)
        spqrStatesIntoPb_decompiled (halign := by decide) hnonnull ?_
        (hstack := rfl)
        (hchkShape := by dsimp only [v2Spec, statesIntoPbV2Spec, CallSpec.sret1, CallSig.sret]; decide))
    intro ab args hab hm
    dsimp only [v2Spec, statesIntoPbV2Spec, CallSpec.sret1, CallSig.sret] at hm ⊢
    rw [show AtomSep.ABI.V2.RegLoc.gprs 1 = [.x 0] from rfl] at hm
    obtain ⟨sretArg, selfArg, rfl⟩ : ∃ sretArg selfArg, args = [.i64 sretArg, .i64 selfArg] := by
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · exact False.elim hm
      · exact False.elim hm.2
      · rcases v0 with _ | sretArg | _ | _ <;> try exact False.elim hm.1
        rcases v1 with _ | selfArg | _ | _ <;> try exact False.elim hm.2.1
        exact ⟨sretArg, selfArg, rfl⟩
      · exact False.elim hm.2.2
    exact states_into_pb_v2_ok m deps selfPtr sretPtr st physAvail slotsAvail hct1 hjt ab sretArg selfArg hab
  refine AbiCallOk.conseq
    (spec := statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs))
    ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbase
  dsimp only [statesIntoPbSpec, mcs, statesIntoPbMcs]
  simpa [statesIntoPbStackNeed] using hstk

/-- Monotone-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hphys_le : statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physNeed)
    (hslots_le : statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsNeed)
    (hstk_le : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq (Nat.le_refl stackNeed) ?_ ?_
    (states_into_pb_atom_ok_exact_of_deps m deps hpl selfPtr sretPtr st
      physAvail slotsAvail stackNeed hct1 hstk_le hcode hjt)
  · intro rb
    dsimp only [statesIntoPbSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h8, hsb, hsa, hrb, hra, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h8, hsb, hsa, hrb, hra, le_trans hphys_le hp, le_trans hslots_le hs⟩
      Entails.rfl
  · intro _ _
    dsimp only [statesIntoPbSpec]
    refine sepExists_elim fun pa => sepExists_elim fun sa =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
        sepEx pa (sepEx sa (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))

section TopPublicApi

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (hpl : SpqrStatesIntoPbPlacement pl)
  (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
  (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
  (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat)
  (selfPtr sretPtr : BitVec 64)
  (st : States spqrPolyApi (spqrAuthApi F))
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hct1 : statesIntoPbCt1Bounded st)
  (hphys_le : statesIntoPbPhysNeed encPhys decPhys st ≤ physNeed)
  (hslots_le : statesIntoPbSlotsNeed encSlots decSlots st ≤ slotsNeed)
  (hstk_le : statesIntoPbStackNeed encStackNeed decStackNeed
    allocStackNeed deallocStackNeed ≤ stackNeed)
  (hcode : ctx ⊢ CodeAtomLoaded
    rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
  (hjt : ctx ⊢ RODataAtomLoaded
    spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
  (hmemcpy : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
  (hshim :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
  (halloc : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
  (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocStackNeed))
  (henc : ∀ (outPtr srcPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
    outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
      ctx
      (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc
        pa sa (encPhys enc) (encSlots enc) encStackNeed))
  (hdec : ∀ (outPtr srcPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat),
    outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
      ctx
      (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec
        pa sa (decPhys dec) (decSlots dec) decStackNeed))

include hpl encPhys encSlots decPhys decSlots encStackNeed decStackNeed allocStackNeed deallocStackNeed
  hct1 hphys_le hslots_le hstk_le hcode hjt hmemcpy hshim halloc hdealloc henc hdec

/-- Atom-level `AbiCallOk` contract for `States::into_pb`
(`rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom`). -/
theorem states_into_pb_atom_ok :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom.id)
      ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_into_pb_atom_ok_of_deps m
    { encPhys, encSlots, decPhys, decSlots,
      encStackNeed, decStackNeed, allocStackNeed, deallocStackNeed,
      memcpy_ok := hmemcpy, shim_ok := hshim, alloc_ok := halloc, dealloc_ok := hdealloc,
      enc_into_pb_ok := henc, dec_into_pb_ok := hdec }
    hpl selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le hcode hjt

/-- Symbol-level `AbiCallOk` contract for EXPORT `spqrStatesIntoPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb"]
theorem states_into_pb_sym_ok :
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_into_pb]
  exact states_into_pb_atom_ok m hpl
    encPhys encSlots decPhys decSlots
    encStackNeed decStackNeed allocStackNeed deallocStackNeed
    selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le
    hcode hjt hmemcpy hshim halloc hdealloc henc hdec

end TopPublicApi

end

end LibsignalBinary.Proofs.Spqr.StatesIntoPb
