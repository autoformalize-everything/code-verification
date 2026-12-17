/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec Chain & Post-Arm Tail (`B50..B75`, `B89..B98`, `B103`) (`Cli.SpqrSendVDecChainTail`)

Proves the post-`States::send` chain, serialization, state-encoding, and error-cleanup path
(`B50..B75`, `B89..B98`, `B103`) of `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR` for both
the normal (`b50_chain_ok`) and counter-overflow panic (`b50_chain_panic`) paths.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail

attribute [local irreducible] LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Error Chain ChainPB ChainEpoch EpochSecret VersionNegotiationPB
  PqRatchetState Send States Message spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChainEpochSliceOwn VecDequeChainEpochOwn
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  MessageOwn SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn
  SpqrByteVecCapOwn spqrByteVecCapOwn_to_byteVecOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  optAllocPhysCost optAllocSlotsCost
  chainIntoPbSpec messageSerializeCallSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (message_serialize_cons_one)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (
  Relocatable relocatable_ptsTo relocatable_ptsToU64 relocatable_ptsToU32
  relocatable_spqrByteVecOwn relocatable_optChainParamsPBOwn relocatable_chainOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_v1StatePBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  freeBlockNoRefundSpec dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees b102_ret_ok b99_check_chain_ok
  ptsTo_split2 ptsTo_join2 q16_roundtrip w64_roundtrip
  spqrByteVecOwn_unfold pack_spqrByteVecOwn
  ptsTo_full_to_uninit_len ptsToU64_to_uninit ptsToU32_to_uninit
  byteVec_buf_to_uninit uninit_pair optNiche_to_uninit vecHdr_to_uninit optChainParams_to_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop (
  b97_dealloc_to_b99 b186_store_send_and_drop_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1 (b76_encode_state_ok b80_encode_state_ok)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Byte-Slice, Uninit, & Word0-Relocation Helpers -/

theorem ptsToU64_eq_ptsTo (a w : BitVec 64) :
    ptsToU64 a .full w = ptsTo a .full (leBytes64 w) := rfl

private theorem ir_cond_elim {ir : VDec.IR.IRFn} {env : VDec.IR.CalleeEnv}
    {ab : AllocaId → BitVec 64} {retQ : List Val → SepProp}
    {b : Bool} {b1 b2 : VDec.IR.BlockId} {args : List Val} {P : SepProp}
    (h : ∀ bid, (bid = b1 ∧ b = true) ∨ (bid = b2 ∧ b = false) → IRReaches ir env ab retQ bid args P) :
    (b = true → IRReaches ir env ab retQ b1 args P) ∧ (b = false → IRReaches ir env ab retQ b2 args P) :=
  ⟨fun ht => h b1 (Or.inl ⟨rfl, ht⟩), fun hf => h b2 (Or.inr ⟨rfl, hf⟩)⟩

private theorem ptsTo_u64_pair_eq_leBytes128 (p p8 : BitVec 64) (q : BitVec 128)
    (hp8 : p8 = p + 8#64) (hp : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full (q.extractLsb' 0 64) ∗ ptsToU64 p8 .full (q.extractLsb' 64 64)) =
      ptsTo p .full (leBytes128 q) := by
  subst hp8
  have hcat : leBytes128 q = leBytes64 (q.extractLsb' 0 64) ++ leBytes64 (q.extractLsb' 64 64) := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append]
  rw [hcat]; exact ptsTo_join2 p (p + 8#64) _ _ 8 8 rfl (by simp [leBytes64]) (by simp [leBytes64]) hp

@[expose] def errPayloadProp (err : Error) (errBs : List (BitVec 8)) : SepProp :=
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜errBs.extract 8 16 = leBytes64 sPtr ∧
        errBs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrorOwn_eq (ptr : BitVec 64) (dq : Dfrac) (err : Error) :
    SpqrErrorOwn ptr dq err =
      (∃ₛ errBs : List (BitVec 8),
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch errBs err⌝ ∗
        ptsTo ptr dq errBs ∗ errPayloadProp err errBs) := by
  unfold SpqrErrorOwn errPayloadProp; cases err <;> rfl

private theorem pack_sendErr (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (err : Error) (errBs tail40 : List (BitVec 8))
    (herrBs : SpqrErrorBytesMatch errBs err) (htail40 : tail40.length = 40) :
    (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
     ptsTo (sretPtr + 8#64) .full errBs ∗ errPayloadProp err errBs ∗
     ptsTo (sretPtr + 32#64) .full tail40) ⊢
    SendResultOwn block sretPtr .full (.error (.err err)) := by
  unfold SendResultOwn; dsimp only; rw [spqrErrorOwn_eq]
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  refine pure_sepConj_intro_left ⟨hsret, htail40⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (ptsTo (sretPtr + 8#64) .full errBs ∗ errPayloadProp err errBs) ∗
    ptsTo (sretPtr + 0x20#64) .full tail40) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ errBs)
  exact pure_sepConj_intro_left ⟨by bv_omega, herrBs⟩ Entails.rfl

private theorem pure_pull_3 (A B R : SepProp) (φ : Prop) :
    (A ∗ B ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ A ∗ B ∗ R := by sep_perm

private theorem w32_roundtrip {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

private theorem leBytes64_of_u32_pair (lo hi : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
      leBytes32 lo ++ leBytes32 hi := by
  have hb : ∀ (k : Nat), k < 8 →
      BitVec.extractLsb' (8 * k) 8 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
      (if k < 4 then BitVec.extractLsb' (8 * k) 8 lo else BitVec.extractLsb' (8 * (k - 4)) 8 hi) := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi_lt, decide_true, Bool.true_and]
    split
    · have : 8 * k + i < 32 := by omega
      have : 8 * k + i < 64 := by omega
      simp_all
    · have h1 : ¬(8 * k + i < 32) := by omega
      have h2 : 32 ≤ 8 * k + i := by omega
      have h3 : 8 * k + i - 32 = 8 * (k - 4) + i := by omega
      have h4 : 8 * (k - 4) + i < 32 := by omega
      have h5 : 8 * k + i < 64 := by omega
      have h6 : 8 * (k - 4) + i < 64 := by omega
      simp [h1, h2, h3, h4, h5, h6, hi_lt]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨by simpa using hb 0 (by omega), by simpa using hb 1 (by omega),
    by simpa using hb 2 (by omega), by simpa using hb 3 (by omega),
    by simpa using hb 4 (by omega), by simpa using hb 5 (by omega),
    by simpa using hb 6 (by omega), by simpa using hb 7 (by omega)⟩

private theorem ptsTo_split_3x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 48) (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full (bs.drop 32)) := by
  have h1 := ptsTo_split2 p bs 16 32 (by omega) hbd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 16 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop]

private theorem ptsTo_split_4x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 72) (hbd : p.toNat + 72 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full (bs.drop 64)) := by
  have h1 := ptsTo_split2 p bs 16 56 (by omega) hbd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 40 (by simp [hlen]) (by bv_omega)
  have h3 := ptsTo_split2 (p + 32#64) (bs.drop 32) 16 24 (by simp [hlen]) (by bv_omega)
  have h4 := ptsTo_split2 (p + 48#64) (bs.drop 48) 16 8 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop,
      h3, show p + 32#64 + 16#64 = p + 48#64 by bv_omega, List.drop_drop,
      h4, show p + 48#64 + 16#64 = p + 64#64 by bv_omega, List.drop_drop]

private theorem ptsTo_split_5x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 88) (hbd : p.toNat + 88 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full (bs.drop 80)) := by
  have h1 := ptsTo_split2 p bs 16 72 (by omega) hbd
  have h2 := ptsTo_split_4x16_8 (p + 16#64) (bs.drop 16) (by simp [hlen]) (by bv_omega)
  rw [h1, h2,
      show p + 16#64 + 16#64 = p + 32#64 by bv_omega,
      show p + 16#64 + 32#64 = p + 48#64 by bv_omega,
      show p + 16#64 + 48#64 = p + 64#64 by bv_omega,
      show p + 16#64 + 64#64 = p + 80#64 by bv_omega]
  simp only [List.drop_drop]

private theorem ptsTo_split_7x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 112) (hbd : p.toNat + 112 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 := ptsTo_split2 p bs 48 64 (by omega) hbd
  have h2 := ptsTo_split_3x16 p (bs.take 48) (by simp [hlen]) (by omega)
  have h3 := ptsTo_split2 (p + 48#64) (bs.drop 48) 16 48 (by simp [hlen]) (by bv_omega)
  have h4 := ptsTo_split_3x16 (p + 64#64) (bs.drop 64) (by simp [hlen]) (by bv_omega)
  rw [h1, h2, h3, show p + 48#64 + 16#64 = p + 64#64 by bv_omega, List.drop_drop, h4,
      show p + 64#64 + 16#64 = p + 80#64 by bv_omega,
      show p + 64#64 + 32#64 = p + 96#64 by bv_omega]
  simp only [List.take_take, List.drop_take, List.drop_drop, Nat.min_eq_left (by omega : 16 ≤ 48),
    show 48 - 16 = 32 from rfl, Nat.min_eq_left (by omega : 16 ≤ 32), show 48 - 32 = 16 from rfl,
    sepConj_assoc]

private theorem ptsTo_split_14x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 224) (hbd : p.toNat + 224 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      ((ptsTo p .full ((bs.take 112).take 16) ∗
        ptsTo (p + 16#64) .full (((bs.take 112).drop 16).take 16) ∗
        ptsTo (p + 32#64) .full (((bs.take 112).drop 32).take 16) ∗
        ptsTo (p + 48#64) .full (((bs.take 112).drop 48).take 16) ∗
        ptsTo (p + 64#64) .full (((bs.take 112).drop 64).take 16) ∗
        ptsTo (p + 80#64) .full (((bs.take 112).drop 80).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.take 112).drop 96)) ∗
       (ptsTo (p + 112#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 128#64) .full (((bs.drop 112).drop 16).take 16) ∗
        ptsTo (p + 144#64) .full (((bs.drop 112).drop 32).take 16) ∗
        ptsTo (p + 160#64) .full (((bs.drop 112).drop 48).take 16) ∗
        ptsTo (p + 176#64) .full (((bs.drop 112).drop 64).take 16) ∗
        ptsTo (p + 192#64) .full (((bs.drop 112).drop 80).take 16) ∗
        ptsTo (p + 208#64) .full ((bs.drop 112).drop 96))) := by
  have h1 := ptsTo_split2 p bs 112 112 (by omega) hbd
  have h2 := ptsTo_split_7x16 p (bs.take 112) (by simp [hlen]) (by omega)
  have h3 := ptsTo_split_7x16 (p + 112#64) (bs.drop 112) (by simp [hlen]) (by bv_omega)
  rw [h1, h2, h3,
      show p + 112#64 + 16#64 = p + 128#64 by bv_omega,
      show p + 112#64 + 32#64 = p + 144#64 by bv_omega,
      show p + 112#64 + 48#64 = p + 160#64 by bv_omega,
      show p + 112#64 + 64#64 = p + 176#64 by bv_omega,
      show p + 112#64 + 80#64 = p + 192#64 by bv_omega,
      show p + 112#64 + 96#64 = p + 208#64 by bv_omega]

private theorem mul112_bv64 (cap : Nat) (hcap : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) := by
  have _ := hcap
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega

private theorem madd112_bv64 (bufPtr : BitVec 64) (head : Nat) (hhead : head * 112 < 2 ^ 63) :
    bufPtr + BitVec.ofNat 64 head * BitVec.zeroExtend 64 0x70#32 =
      bufPtr + BitVec.ofNat 64 (head * 112) := by
  have _ := hhead; congr 1
  rw [show BitVec.zeroExtend 64 0x70#32 = 112#64 by decide]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem sub_bv64_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem add_bv64_ofNat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  have _ := hab; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem reloc_tail_with_w0 {sz : Nat} {P_tail : BitVec 64 → SepProp}
    (hrel : Relocatable sz P_tail) (ptr : BitVec 64) (w0 : BitVec 64) (H0 : SepProp)
    (hbd : (ptr + 8#64).toNat + sz ≤ 2 ^ 64) :
    (ptsToU64 ptr .full w0 ∗ H0 ∗ P_tail (ptr + 8#64)) ⊢
      ∃ₛ (tail : List (BitVec 8)) (H : SepProp),
        ⌜tail.length = sz ∧
          ∀ dst : BitVec 64, (dst + 8#64).toNat + sz ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail ∗ H) ⊢
              ptsToU64 dst .full w0 ∗ H0 ∗ P_tail (dst + 8#64)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full tail ∗ H := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (hrel (ptr + 8#64) hbd))) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro tail
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro H1
  refine Entails.trans (pure_pull_3 _ _ _ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨htail, hrec⟩
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full tail ∗ (H0 ∗ H1)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine Entails.trans ?_ (sepExists_intro _ (H0 ∗ H1))
  refine pure_sepConj_intro_left ⟨htail, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 dst .full w0 ∗ H0 ∗ (ptsTo (dst + 8#64) .full tail ∗ H1)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hrec (dst + 8#64) hdst))

private theorem optVn_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optVn : Option VersionNegotiationPB) (hbd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full optVn ⊢
      ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)) (H : SepProp),
        ⌜tail40.length = 40 ∧
          (optVn = none → w0 = vecNoneNicheWord) ∧
          (∀ vn, optVn = some vn → ∃ c : Nat, c < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 c) ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0 ++ tail40) ∗ H) ⊢ OptVersionNegotiationPBOwn block dst .full optVn)⌝ ∗
        ptsTo ptr .full (leBytes64 w0 ++ tail40) ∗ H := by
  cases optVn with
  | none =>
    unfold OptVersionNegotiationPBOwn
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨_, htail⟩
    have hj := ptsTo_join2 ptr (ptr + 8#64) (leBytes64 vecNoneNicheWord) tail 8 40 rfl rfl htail hbd
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨htail, (fun _ => rfl), (fun _ h => by cases h), fun dst hdst => ?_⟩
      (by change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢ _; rw [hj]; sep_perm)
    have hsp := ptsTo_split2 dst (leBytes64 vecNoneNicheWord ++ tail) 8 40 (by simp [leBytes64, htail]) hdst
    rw [List.take_left' (by decide : (leBytes64 vecNoneNicheWord).length = 8),
        List.drop_left' (by decide : (leBytes64 vecNoneNicheWord).length = 8)] at hsp
    refine Entails.trans (by rw [hsp]; sep_perm : _ ⊢ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hdst, htail⟩ Entails.rfl
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    apply sepExists_elim; intro padV; apply pure_sepConj_elim_left; intro ⟨_, hpadV⟩
    rw [spqrByteVecOwn_unfold, sepExists_sepConj_left]; apply sepExists_elim; intro capA
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptrA
    let Tail (p : BitVec 64) : SepProp :=
      ptsToU64 p .full ptrA ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      SpqrSendDefs.OptChainParamsPBOwn (p + 16#64) .full vn.chainParams ∗
      ptsToU32 (p + 28#64) .full vn.direction ∗ ptsToU32 (p + 32#64) .full vn.minVersion ∗
      ptsTo (p + 36#64) .full padV
    have hrel40 : Relocatable 40 Tail := by
      have h5 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (Relocatable.seq (relocatable_ptsToU64 ptrA) (relocatable_ptsToU64 (BitVec.ofNat 64 vn.authKey.length)))
        (relocatable_optChainParamsPBOwn vn.chainParams))
        (relocatable_ptsToU32 vn.direction)) (relocatable_ptsToU32 vn.minVersion)) (relocatable_ptsTo padV hpadV)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h5 <;> (dsimp only [Tail]; sep_perm)
    set Hbuf := if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
      ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ block ptrA capA
    rw [show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega, show ptr + 0x24#64 = ptr + 8#64 + 28#64 by bv_omega,
        show ptr + 0x28#64 = ptr + 8#64 + 32#64 by bv_omega, show ptr + 0x2c#64 = ptr + 8#64 + 36#64 by bv_omega,
        show ptr + 16#64 = ptr + 8#64 + 8#64 by bv_omega]
    refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ capA ∧ capA < 2 ^ 63 ∧ ptrA ≠ 0#64 ∧ ptrA.toNat + capA ≤ 2 ^ 64⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 capA) ∗ Hbuf ∗ Tail (ptr + 8#64))) ?_
    apply pure_sepConj_elim_left; intro hcA
    refine Entails.trans (reloc_tail_with_w0 hrel40 ptr (BitVec.ofNat 64 capA) Hbuf (by bv_omega)) ?_
    apply sepExists_elim; intro tail40; apply sepExists_elim; intro H40
    apply pure_sepConj_elim_left; rintro ⟨htail40, hrec40⟩
    have hj := ptsTo_join2 ptr (ptr + 8#64) (leBytes64 (BitVec.ofNat 64 capA)) tail40 8 40 rfl rfl htail40 hbd
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capA))
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    refine Entails.trans ?_ (sepExists_intro _ H40)
    refine pure_sepConj_intro_left ⟨htail40, (fun h => by cases h), (fun _ _ => ⟨capA, hcA.2.2.1, rfl⟩),
      fun dst hdst => ?_⟩ (by change (ptsTo ptr .full (leBytes64 _) ∗ ptsTo (ptr + 8#64) .full tail40 ∗ H40) ⊢ _; rw [← sepConj_assoc, hj]; exact Entails.rfl)
    have hsp := ptsTo_split2 dst (leBytes64 (BitVec.ofNat 64 capA) ++ tail40) 8 40 (by simp [leBytes64, htail40]) hdst
    rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp
    refine Entails.trans (by rw [hsp]; sep_perm : _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 capA) ∗ ptsTo (dst + 8#64) .full tail40 ∗ H40) ?_
    refine Entails.trans (hrec40 dst (by bv_omega)) ?_
    dsimp only [Tail]; refine Entails.trans ?_ (sepExists_intro _ padV)
    refine pure_sepConj_intro_left ⟨hdst, hpadV⟩ ?_
    have hA := pack_spqrByteVecOwn block dst ptrA capA vn.authKey ⟨by omega, hcA.2⟩
    sep_rw [hA]; simp only [BitVec.add_assoc]; sep_perm

theorem chainPB_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) (hbd : ptr.toNat + 0x50 ≤ 2 ^ 64) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ (cap : Nat) (tail72 : List (BitVec 8)) (H : SepProp),
        ⌜cap * 112 < 2 ^ 63 ∧ tail72.length = 72 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full tail72 ∗ H) ⊢
              ChainPBOwn block dst .full pb)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full tail72 ∗ H := by
  unfold ChainPBOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hch
  let Tail (p : BitVec 64) : SepProp :=
    ptsToU64 p .full bufPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    SpqrByteVecOwn block (p + 16#64) .full pb.nextRoot ∗
    ptsToU64 (p + 40#64) .full pb.currentEpoch ∗ ptsToU64 (p + 48#64) .full pb.sendEpoch ∗
    SpqrSendDefs.OptChainParamsPBOwn (p + 56#64) .full pb.params ∗ ptsToU32 (p + 68#64) .full pb.direction
  have hrel72 : Relocatable 72 Tail := by
    have h6 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (relocatable_ptsToU64 bufPtr) (relocatable_ptsToU64 (BitVec.ofNat 64 pb.links.length)))
      (relocatable_spqrByteVecOwn block pb.nextRoot)) (relocatable_ptsToU64 pb.currentEpoch))
      (relocatable_ptsToU64 pb.sendEpoch)) (relocatable_optChainParamsPBOwn pb.params))
      (relocatable_ptsToU32 pb.direction)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h6 <;> (dsimp only [Tail]; sep_perm)
  set Hlinks := if cap = 0 then emp else SpqrSendDefs.ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
    (if Dfrac.full = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
       block bufPtr (cap * 112) else emp)
  rw [show ptr + 0x10#64 = ptr + 8#64 + 8#64 by bv_omega, show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega,
      show ptr + 0x30#64 = ptr + 8#64 + 40#64 by bv_omega, show ptr + 0x38#64 = ptr + 8#64 + 48#64 by bv_omega,
      show ptr + 0x40#64 = ptr + 8#64 + 56#64 by bv_omega, show ptr + 0x4c#64 = ptr + 8#64 + 68#64 by bv_omega]
  refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ Hlinks ∗ Tail (ptr + 8#64)) ?_
  refine Entails.trans (reloc_tail_with_w0 hrel72 ptr (BitVec.ofNat 64 cap) Hlinks (by bv_omega)) ?_
  apply sepExists_elim; intro tail72; apply sepExists_elim; intro H72
  apply pure_sepConj_elim_left; rintro ⟨htail72, hrec72⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ tail72)
  refine Entails.trans ?_ (sepExists_intro _ H72)
  refine pure_sepConj_intro_left ⟨hch.2.2.1, htail72, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (hrec72 dst (by bv_omega)) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hdst, hch.2⟩ ?_
  dsimp only [Tail, Hlinks]; simp only [BitVec.add_assoc]; sep_perm

theorem chainOwn_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ch : Chain) (hbd : ptr.toNat + 0x58 ≤ 2 ^ 64) :
    ChainOwn block ptr .full ch ⊢
      ∃ₛ (cap : Nat) (tail80 : List (BitVec 8)) (H : SepProp),
        ⌜cap * 112 < 2 ^ 63 ∧ tail80.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full tail80 ∗ H) ⊢
              ChainOwn block dst .full ch)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full tail80 ∗ H := by
  unfold ChainOwn VecDequeChainEpochOwn
  apply sepExists_elim; intro padC; apply pure_sepConj_elim_left; intro ⟨_, hpadC⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  let Tail (p : BitVec 64) : SepProp :=
    ptsToU64 p .full bufPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 head) ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.links.length) ∗
    SpqrByteVecOwn block (p + 24#64) .full ch.nextRoot ∗
    ptsToU64 (p + 48#64) .full ch.currentEpoch ∗ ptsToU64 (p + 56#64) .full ch.sendEpoch ∗
    ptsToU32 (p + 64#64) .full ch.params.maxJump ∗ ptsToU32 (p + 68#64) .full ch.params.maxOooKeys ∗
    ptsToU32 (p + 72#64) .full ch.dir.toI32 ∗ ptsTo (p + 76#64) .full padC
  have hrel80 : Relocatable 80 Tail := by
    have h9 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (relocatable_ptsToU64 bufPtr) (relocatable_ptsToU64 (BitVec.ofNat 64 head)))
      (relocatable_ptsToU64 (BitVec.ofNat 64 ch.links.length)))
      (relocatable_spqrByteVecOwn block ch.nextRoot))
      (relocatable_ptsToU64 ch.currentEpoch)) (relocatable_ptsToU64 ch.sendEpoch))
      (relocatable_ptsToU32 ch.params.maxJump)) (relocatable_ptsToU32 ch.params.maxOooKeys))
      (relocatable_ptsToU32 ch.dir.toI32)) (relocatable_ptsTo padC hpadC)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h9 <;> (dsimp only [Tail]; sep_perm)
  set Hvd := if cap = 0 then emp else
    (if head + ch.links.length ≤ cap then
       ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
       (if Dfrac.full = .full then ptsToUninit bufPtr (head * 112) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112)) ((cap - (head + ch.links.length)) * 112) ∗
          block bufPtr (cap * 112) else emp)
     else
       let firstLen := cap - head
       let wrapLen := ch.links.length - firstLen
       ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take firstLen) ∗
       ChainEpochSliceOwn block bufPtr .full (ch.links.drop firstLen) ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
          block bufPtr (cap * 112) else emp))
  rw [show ptr + 0x10#64 = ptr + 8#64 + 8#64 by bv_omega, show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega,
      show ptr + 0x20#64 = ptr + 8#64 + 24#64 by bv_omega, show ptr + 0x38#64 = ptr + 8#64 + 48#64 by bv_omega,
      show ptr + 0x40#64 = ptr + 8#64 + 56#64 by bv_omega, show ptr + 0x48#64 = ptr + 8#64 + 64#64 by bv_omega,
      show ptr + 0x4c#64 = ptr + 8#64 + 68#64 by bv_omega, show ptr + 0x50#64 = ptr + 8#64 + 72#64 by bv_omega,
      show ptr + 0x54#64 = ptr + 8#64 + 76#64 by bv_omega]
  refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢
    ⌜ptr.toNat + 0x20 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ Hvd ∗ Tail (ptr + 8#64))) ?_
  apply pure_sepConj_elim_left; intro hvd
  refine Entails.trans (reloc_tail_with_w0 hrel80 ptr (BitVec.ofNat 64 cap) Hvd (by bv_omega)) ?_
  apply sepExists_elim; intro tail80; apply sepExists_elim; intro H80
  apply pure_sepConj_elim_left; rintro ⟨htail80, hrec80⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ tail80)
  refine Entails.trans ?_ (sepExists_intro _ H80)
  refine pure_sepConj_intro_left ⟨hvd.2.2.1, htail80, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (hrec80 dst (by bv_omega)) ?_
  dsimp only [Tail]; refine Entails.trans ?_ (sepExists_intro _ padC)
  refine pure_sepConj_intro_left ⟨hdst, hpadC⟩ ?_
  have hvd_re : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 8#64 + 8#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 (dst + 8#64 + 16#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Hvd) ⊢
      VecDequeChainEpochOwn block dst .full ch.links := by
    unfold VecDequeChainEpochOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ head)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨by omega, hvd.2⟩ ?_
    dsimp only [Hvd]; simp only [BitVec.add_assoc]; sep_perm
  refine Entails.trans ?_ (sepConj_mono_left _ hvd_re)
  simp only [BitVec.add_assoc]
  rw [show (8#64 : BitVec 64) + 24#64 = 32#64 from rfl, show (8#64 : BitVec 64) + 48#64 = 56#64 from rfl,
      show (8#64 : BitVec 64) + 56#64 = 64#64 from rfl, show (8#64 : BitVec 64) + 64#64 = 72#64 from rfl,
      show (8#64 : BitVec 64) + 68#64 = 76#64 from rfl, show (8#64 : BitVec 64) + 72#64 = 80#64 from rfl,
      show (8#64 : BitVec 64) + 76#64 = 84#64 from rfl]
  sep_perm

private theorem cap_eq_zero_of_uadd_ovf {cap : Nat} (hlt : cap < 2 ^ 63)
    (h : decide (2 ^ 64 ≤ (BitVec.ofNat 64 cap - 1#64).toNat + (2#64 : BitVec 64).toNat) = true) :
    cap = 0 := by
  by_contra hne
  have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by bv_omega
  have : ¬(2 ^ 64 ≤ (BitVec.ofNat 64 cap - 1#64).toNat + 2) := by omega
  exact this (by simpa [BitVec.uaddOverflow] using h)

section ChainTail

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat)
  (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" b:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ $b $args $pre)

theorem b99_finish_chain (x23 : BitVec 64) (isNone : Bool) (pa sa : Nat) (R : SepProp)
    (hx23 : (isNone = true → x23 = vecNoneNicheWord) ∧ (isNone = false → x23 + 1#64 ≠ 0#64))
    (hret : (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    spqrIR 99, [.i64 x23],
      ((if isNone then OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none
        else ptsToUninit (ab 0 + 0x60#64) 0x50) ∗ m.Heap pa sa ∗ R) := by
  cases isNone with
  | true =>
    simp only [ite_true]; have h1 := hx23.1 rfl; subst h1
    exact b99_check_chain_ok pl m F K B abortPre callocStack ab retQ vecNoneNicheWord none pa sa R
      (fun hne => absurd (by decide) hne) (fun _ => hret)
  | false =>
    simp only [Bool.false_eq_true, ite_false]; have hne := hx23.2 rfl
    ir_enter; ir_branch_bv hbr
    · exact b102_ret_ok _ _ _ _ hret
    · exfalso; exact hne (by simpa using hbr)

/-! ## 2. Error-Cleanup Blocks (`B95..B98`, `B65..B70`, `B57..B59`, `B89..B94`, `B103`) -/

/-- `B95 -> B96..B98 -> B99`: drops `OptVersionNegotiationPBOwn` at `0x30..0x60` and joins `B99`. -/
private theorem b95_drop_vn_to_b99 (optVn : Option VersionNegotiationPB) (x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (hk : spqrIR 99, [.i64 x23], (ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ m.Heap pa sa ∗ R)) :
    spqrIR 95, [.i64 x23], (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_enter; ir_steps; ir_branch_bv hbr
    · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x30#64) vecNoneNicheWord tail 40 htail (by omega)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; revert hbr; decide
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    ir_exists padV; ir_pure_left ⟨_, hpadV⟩
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    ir_exists capA; ir_exists ptrA; ir_pure_left hcA
    have ha1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by bv_omega
    have hreclaim_vn : (ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x30#64 + 8#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x30#64 + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x24#64) .full vn.direction ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x28#64) .full vn.minVersion ∗
        ptsTo (ab 0 + 0x30#64 + 0x2c#64) .full padV) ⊢ |==> ptsToUninit (ab 0 + 0x30#64) 0x30 := by
      iStart as [h0 [h1 [h2 [hcp [h3 [h4 h5]]]]]]
      iMod (optChainParams_to_uninit (ab 0 + 0x30#64 + 0x18#64) vn.chainParams) with [hcp] as hcp'
      iReclaimMerge [h0 h1 h2 hcp' h3 h4 h5] as hu; iModIntro; iExact hu
    ir_enter; ir_steps; ir_branch_bv hbr
    · have hc0 : capA = 0 := by
        have hlt : capA < 2 ^ 63 := hcA.2.2.1
        have h1 : (BitVec.ofNat 64 capA).toInt < (1#64 : BitVec 64).toInt := by simpa [BitVec.slt] using hbr
        have h2 : (BitVec.ofNat 64 capA).toInt = capA := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; simp; omega
        rw [h2] at h1; change (capA : Int) < 1 at h1; omega
      subst hc0; simp only [ite_true]; ir_sep_rw [hreclaim_vn]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · have hcnz : capA ≠ 0 := by intro h; subst h; cases hbr
      simp only [hcnz, ite_false]; ir_enter
      have ha1' : ab 0 + OfNat.ofNat 48 + OfNat.ofNat 8 = ab 0 + 0x38#64 := ha1
      rw [ha1']; ir_steps; rw [← ha1']
      ir_sep_rw [byteVec_buf_to_uninit ptrA vn.authKey capA hcA.2.1 (by omega)]
      ir_sep_rw [hreclaim_vn]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (b97_dealloc_to_b99 pl m F K B abortPre callocStack ab retQ ptrA capA x23 pa sa _ hcA.2.2.2.1
          (VDec.IR.IRReaches.conseq (by sep_perm) hk))

-- Shared `dropGlueFixedSpec(StatesOwn)` + optional `EpochSecret` free + `b95_drop_vn_to_b99`.
set_option hygiene false in
local macro "step_err_drop_states_es" freeFirst:ident st:ident optEs:ident x27:ident x23:ident
    optVn:ident pa:ident sa:ident errVal:term "," hk:ident : tactic => do
  let (n1, n2) ← if freeFirst.getId == `true then
      pure (← `(tactic| (exfalso; revert hbr; decide)),
            ← `(tactic| (ir_enter; exact VDec.IR.IRReaches.conseq (by sep_perm) h95)))
    else
      pure (← `(tactic| (exact VDec.IR.IRReaches.conseq (by sep_perm) h95)),
            ← `(tactic| (exfalso; revert hbr; decide)))
  let someFree ← `(tactic| (
      have hcnz : cap ≠ 0 := by intro h; subst h; revert hbr; decide
      simp only [hcnz, ite_false]; ir_enter
      ir_sep_rw [byteVec_buf_to_uninit $x27 es.secret cap hle (by omega)]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block $x27 cap $pa $sa m.freeStackNeed)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) h95
      · exact ⟨$x27, cap, $pa, $sa, rfl⟩))
  let someSkip ← if freeFirst.getId == `true then
      `(tactic| (
        have hc0 : cap = 0 := cap_eq_zero_of_uadd_ovf hlt (by rw [decide_eq_false_iff_not] at hbr; exact decide_eq_true (by omega))
        subst hc0; simp only [ite_true]; ir_enter; exact VDec.IR.IRReaches.conseq (by sep_perm) h95))
    else
      `(tactic| (
        have hc0 : cap = 0 := cap_eq_zero_of_uadd_ovf hlt hbr
        subst hc0; simp only [ite_true]; exact VDec.IR.IRReaches.conseq (by sep_perm) h95))
  let (s1, s2) := if freeFirst.getId == `true then (someFree, someSkip) else (someSkip, someFree)
  `(tactic| (
    have h95 := b95_drop_vn_to_b99 pl m F K B abortPre callocStack ab retQ $optVn $x23 $pa $sa
      (SendResultOwn m.Block sretPtr .full (.error (.err $errVal)) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ R)
      (VDec.IR.IRReaches.conseq (by sep_perm) $hk)
    cases ($optEs : Option _) with
    | none =>
      dsimp only; ir_pure_left hesCap; subst hesCap
      ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0 (StatesOwn m.Block (ab 0 + 0x190#64) .full $st) $pa $sa (64 + m.freeStackNeed))
      · ir_steps; ir_branch_bv hbr
        · $n1:tactic
        · $n2:tactic
      · exact ⟨ab 0 + 0x190#64, $st, $pa, $sa, rfl⟩
      · rfl
    | some es =>
      dsimp only; ir_exists cap; ir_pure_left ⟨hesCap, hle, hlt, hnz, hbnd⟩; subst hesCap
      ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0 (StatesOwn m.Block (ab 0 + 0x190#64) .full $st) $pa $sa (64 + m.freeStackNeed))
      · ir_steps; ir_branch_bv hbr
        · $s1:tactic
        · $s2:tactic
      · exact ⟨ab 0 + 0x190#64, $st, $pa, $sa, rfl⟩
      · rfl
  ))

/-- `B66 -> B67/B69 -> B95 -> B99`: stores `Err(err)` into `sretPtr`, drops `StatesOwn` at `0x190`,
drops optional `EpochSecret` buffer if `some`, drops `OptVn`, and joins `B99`. -/
theorem b66_err_drop_to_b99 (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (err : Error) (errBs : List (BitVec 8)) (herrBs : SpqrErrorBytesMatch errBs err)
    (st : States spqrPolyApi (spqrAuthApi F))
    (optEs : Option EpochSecret) (esCap x27 x23 : BitVec 64)
    (optVn : Option VersionNegotiationPB) (pa sa : Nat) (R : SepProp)
    (hk : spqrIR 99, [.i64 x23],
      (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
       ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ m.Heap pa sa ∗ R)) :
    spqrIR 66,
      [.i64 sretPtr, .v128 (word128OfBytesLE (errBs.take 16) 0),
       .i64 (word64OfBytesLE (errBs.drop 16) 0), .i64 esCap, .i64 x27, .i64 x23],
      (ptsToUninit sretPtr 0x48 ∗ errPayloadProp err errBs ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       (match optEs with
        | none => ⌜esCap = vecNoneNicheWord⌝
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            (if cap = 0 then emp
             else ptsTo x27 .full es.secret ∗
               ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
               m.Block x27 cap)) ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
  have hlen24 : errBs.length = 24 := herrBs.1
  ir_alloca_split sretPtr, [8, 16, 8, 40]
  ir_enter; ir_steps
  rw [q16_roundtrip (by simp [hlen24])]
  have hu64_err : ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (errBs.drop 16) 0) =
      ptsTo (sretPtr + 0x18#64) .full (errBs.drop 16) := by
    unfold ptsToU64; rw [w64_roundtrip (by simp [hlen24])]
  ir_sep_rw [hu64_err]
  have hj_err := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x18#64) (errBs.take 16) (errBs.drop 16) 16 8
    (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
  rw [List.take_append_drop] at hj_err; ir_sep_rw [hj_err]
  ir_materialize_uninit (sretPtr + 32#64), tail40, htail40
  ir_sep_rw [pack_sendErr m.Block sretPtr hsret err errBs tail40 herrBs htail40]
  step_err_drop_states_es true st optEs x27 x23 optVn pa sa err, hk

/-- `B68 -> B69/B95 -> B99`: `Error.chainNotAvailable`. -/
theorem b68_chain_not_avail_to_b99 (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (optEs : Option EpochSecret) (esCap x27 x23 : BitVec 64)
    (optVn : Option VersionNegotiationPB) (pa sa : Nat) (R : SepProp)
    (hk : spqrIR 99, [.i64 x23],
      (SendResultOwn m.Block sretPtr .full (.error (.err .chainNotAvailable)) ∗
       ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ m.Heap pa sa ∗ R)) :
    spqrIR 68, [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 x23],
      (ptsToUninit sretPtr 0x48 ∗ StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       (match optEs with
        | none => ⌜esCap = vecNoneNicheWord⌝
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            (if cap = 0 then emp
             else ptsTo x27 .full es.secret ∗
               ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
               m.Block x27 cap)) ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
  ir_alloca_split sretPtr, [8, 1, 23, 40]
  ir_enter; ir_steps
  ir_materialize_uninit (sretPtr + 9#64), errRest, herrRest
  ir_materialize_uninit (sretPtr + 32#64), tail40, htail40
  have hj_err := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 9#64) [0xf#8] errRest 1 23
    (by bv_omega) rfl herrRest (by bv_omega)
  have hmatch_err : SpqrErrorBytesMatch (0xf#8 :: errRest) .chainNotAvailable := by
    dsimp only [SpqrErrorBytesMatch, SpqrSendDefs.spqrErrorTag]; exact ⟨by simp [herrRest], rfl, trivial⟩
  have hsendErr : (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
      ptsToU8 (sretPtr + 8#64) .full 0xf#8 ∗ ptsTo (sretPtr + 9#64) .full errRest ∗
      ptsTo (sretPtr + 32#64) .full tail40) ⊢
      SendResultOwn m.Block sretPtr .full (.error (.err .chainNotAvailable)) := by
    refine Entails.trans ?_ (pack_sendErr m.Block sretPtr hsret .chainNotAvailable (0xf#8 :: errRest) tail40 hmatch_err htail40)
    change _ ⊢ _ ∗ ptsTo (sretPtr + 8#64) .full ([0xf#8] ++ errRest) ∗ emp ∗ _
    rw [← hj_err]; change _ ⊢ _ ∗ (ptsToU8 (sretPtr + 8#64) .full 0xf#8 ∗ _) ∗ _ ∗ _; sep_perm
  ir_sep_rw [hsendErr]
  step_err_drop_states_es false st optEs x27 x23 optVn pa sa .chainNotAvailable, hk

set_option hygiene false in
local macro "drop_es2_and_join" nilLhs:term "," consLhs:term : tactic =>
  `(tactic| (
    cases hes2_eq : es2 with
    | nil =>
      have hs20 : s2Len = 0 := by simp [hes2_eq] at hs2; omega
      simp only [List.isEmpty_nil, ite_true, hs20]
      ir_call (dropSliceChainEpochEmptySpec m.Heap bufPtr pa sa (32 + m.freeStackNeed))
      · ir_steps; ir_branch_bv hcz
        · exfalso; rw [hfin_cap] at hcz; cases hcz
        · have hm := hmerge hcap0
          simp only [hes1_eq, hes2_eq, List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hm
          ir_sep_rw [Entails.trans (by sep_perm : $nilLhs ⊢ _) hm]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hcont_after_1
      · exact Or.inr ⟨bufPtr, pa, sa, rfl⟩
    | cons e2 tl2 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have hs2_eq : s2Len = (e2 :: tl2).length := by rw [← hes2_eq]; exact hs2.2.symm
      ir_call (dropSliceChainEpochFixedSpec m.Heap m.Block bufPtr (e2 :: tl2) pa sa (32 + m.freeStackNeed))
      · ir_steps; ir_branch_bv hcz
        · exfalso; rw [hfin_cap] at hcz; cases hcz
        · have hm := hmerge hcap0
          simp only [hes1_eq, hes2_eq, List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hm
          ir_sep_rw [Entails.trans (by sep_perm : $consLhs ⊢ _) hm]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hcont_after_1
      · exact Or.inl ⟨bufPtr, e2 :: tl2, pa, sa, rfl⟩
      · exact ⟨rfl, by rw [hs2_eq], by omega, by omega⟩
  ))

/-- `B90..B94 -> B95 -> B99`: drops `VecDeque<ChainEpoch>` slices + backing buffer, `nextRoot`,
`StatesOwn` at `0x190`, and `OptVn` at `0x30`. -/
private theorem b90_drop_chain_to_b99 (cap : Nat) (bufPtr : BitVec 64)
    (s1Start s1End s2Len : Nat) (es1 es2 : List ChainEpoch)
    (hcap_lt : cap * 112 < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hs1 : s1Start ≤ s1End ∧ s1End ≤ cap ∧ es1.length = s1End - s1Start)
    (hs2 : s2Len ≤ cap ∧ es2.length = s2Len)
    (nextRoot : List (BitVec 8)) (st : States spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (x23 : BitVec 64) (pa sa : Nat)
    (UninitRest R : SepProp)
    (hmerge : cap ≠ 0 →
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) (es1.length * 112) ∗
       ptsToUninit bufPtr (es2.length * 112) ∗ UninitRest) ⊢ ptsToUninit bufPtr (cap * 112))
    (hk : spqrIR 99, [.i64 x23],
      (ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       ptsToUninit (ab 0 + 0x598#64) 8 ∗ ptsToUninit (ab 0 + 0x5b0#64) 24 ∗ m.Heap pa sa ∗ R)) :
    spqrIR 90,
      [.i64 (BitVec.ofNat 64 s1End), .i64 (BitVec.ofNat 64 s1Start),
       .i64 (BitVec.ofNat 64 s2Len), .i64 (BitVec.ofNat 64 cap), .i64 x23],
      (ptsToU64 (ab 0 + 0x598#64) .full bufPtr ∗
       (if cap = 0 then emp
        else (if es1.isEmpty then emp else ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (s1Start * 112)) .full es1) ∗
             (if es2.isEmpty then emp else ChainEpochSliceOwn m.Block bufPtr .full es2) ∗
             UninitRest ∗ m.Block bufPtr (cap * 112)) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
  have hk92 : spqrIR 92, [.i64 x23],
      (ptsToUninit (ab 0 + 0x598#64) 8 ∗ SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x5b0#64) nextRoot]
    ir_exists capR; ir_exists ptrR; ir_pure_left hcR
    have ha1 : ab 0 + 0x5b0#64 + 8#64 = ab 0 + 0x5b8#64 := by bv_omega
    have hk94 : spqrIR 94, [.i64 x23],
        (ptsToUninit (ab 0 + 0x598#64) 8 ∗ ptsToUninit (ab 0 + 0x5b0#64) 24 ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
      ir_enter
      ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0 (StatesOwn m.Block (ab 0 + 0x190#64) .full st) pa sa (64 + m.freeStackNeed))
      · ir_steps
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (b95_drop_vn_to_b99 pl m F K B abortPre callocStack ab retQ optVn x23 pa sa _
            (VDec.IR.IRReaches.conseq (by sep_perm) hk))
      · exact ⟨ab 0 + 0x190#64, st, pa, sa, rfl⟩
    ir_enter; ir_steps; ir_branch_bv hrz
    · have hr0 : capR = 0 := by
        have : (BitVec.ofNat 64 capR).toNat = 0 := by rw [of_decide_eq_true hrz]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      subst hr0; simp only [ite_true]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x5b0#64) 0#64 ptrR (BitVec.ofNat 64 nextRoot.length)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk94
    · have hrnz : capR ≠ 0 := by intro h; subst h; simp at hrz
      simp only [hrnz, ite_false]; ir_enter
      have ha1' : ab 0 + OfNat.ofNat 1456 + OfNat.ofNat 8 = ab 0 + 0x5b8#64 := ha1
      rw [ha1']; ir_steps; rw [← ha1']
      ir_sep_rw [byteVec_buf_to_uninit ptrR nextRoot capR hcR.2.1 (by omega)]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x5b0#64) (BitVec.ofNat 64 capR) ptrR (BitVec.ofNat 64 nextRoot.length)]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block ptrR capR pa sa m.freeStackNeed)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk94
      · exact ⟨ptrR, capR, pa, sa, rfl⟩
      · exact ⟨rfl, hcR.2.2.2.1⟩
  ir_enter; ir_steps
  rw [sub_bv64_ofNat s1End s1Start hs1.1 (by omega), madd112_bv64 bufPtr s1Start (by omega)]
  by_cases hcap0 : cap = 0
  · subst hcap0
    have hs10 : s1End - s1Start = 0 := by omega
    have hs20 : s2Len = 0 := by omega
    simp only [ite_true, hs10, hs20]
    ir_call (dropSliceChainEpochEmptySpec m.Heap (bufPtr + BitVec.ofNat 64 (s1Start * 112)) pa sa (32 + m.freeStackNeed))
    · ir_steps
      ir_call (dropSliceChainEpochEmptySpec m.Heap bufPtr pa sa (32 + m.freeStackNeed))
      · ir_steps; ir_branch_bv hcz
        · ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x598#64) bufPtr]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk92
        · exfalso; simp at hcz
      · exact Or.inr ⟨bufPtr, pa, sa, rfl⟩
    · exact Or.inr ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), pa, sa, rfl⟩
  · simp only [hcap0, ite_false]
    have hcont_after_1 : spqrIR 91, [.i64 (BitVec.ofNat 64 cap), .i64 bufPtr, .i64 x23],
        (ptsToU64 (ab 0 + 0x598#64) .full bufPtr ∗ ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112) ∗
         SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
      ir_enter; rw [mul112_bv64 cap hcap_lt]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block bufPtr (cap * 112) pa sa m.freeStackNeed)
      · ir_steps; ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x598#64) bufPtr]
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk92
      · exact ⟨bufPtr, cap * 112, pa, sa, rfl⟩
    have hfin_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1; omega
    cases hes1_eq : es1 with
    | nil =>
      have hs10 : s1End - s1Start = 0 := by simp [hes1_eq] at hs1; omega
      simp only [List.isEmpty_nil, ite_true, hs10]
      ir_call (dropSliceChainEpochEmptySpec m.Heap (bufPtr + BitVec.ofNat 64 (s1Start * 112)) pa sa (32 + m.freeStackNeed))
      · ir_steps
        drop_es2_and_join UninitRest, (ptsToUninit bufPtr ((e2 :: tl2).length * 112) ∗ UninitRest)
      · exact Or.inr ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), pa, sa, rfl⟩
    | cons e1 tl1 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have hs1_eq : s1End - s1Start = (e1 :: tl1).length := by rw [← hes1_eq]; exact hs1.2.2.symm
      ir_call (dropSliceChainEpochFixedSpec m.Heap m.Block (bufPtr + BitVec.ofNat 64 (s1Start * 112)) (e1 :: tl1) pa sa (32 + m.freeStackNeed))
      · ir_steps
        drop_es2_and_join (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) ((e1 :: tl1).length * 112) ∗ UninitRest),
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) ((e1 :: tl1).length * 112) ∗
           ptsToUninit bufPtr ((e2 :: tl2).length * 112) ∗ UninitRest)
      · exact Or.inl ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), e1 :: tl1, pa, sa, rfl⟩
      · exact ⟨rfl, by rw [hs1_eq], by omega, by
          have hb : (bufPtr + BitVec.ofNat 64 (s1Start * 112)).toNat = bufPtr.toNat + s1Start * 112 := by
            have hmul : s1Start * 112 + (e1 :: tl1).length * 112 ≤ cap * 112 := by
              have := Nat.mul_le_mul_right 112 (by omega : s1Start + (e1 :: tl1).length ≤ cap)
              rwa [Nat.add_mul] at this
            have : 112 ≤ (e1 :: tl1).length * 112 := by simp
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega⟩

/-- `B57 -> B58/B70 -> B59/B89 -> B90..B95 -> B99`: `Chain::send_key` returned `Err(err)`. -/
theorem b57_send_key_err_to_b99 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (err : Error) (errBs : List (BitVec 8)) (herrBs : SpqrErrorBytesMatch errBs err)
    (ch : Chain) (st : States spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : spqrIR 99, [.i64 x23],
      (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
       ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x58 ∗ ptsToUninit (ab 0 + 0x126c#64) 20 ∗ m.Heap pa sa ∗ R)) :
    spqrIR 57, [.i64 sretPtr, .i64 ((word32OfBytesLE (errBs.take 4) 0).zeroExtend 64), .i64 x23],
      (ptsToUninit sretPtr 0x48 ∗ ptsTo (ab 0 + 0x126c#64) .full (errBs.drop 4) ∗
       errPayloadProp err errBs ∗ ChainOwn m.Block (ab 0 + 0x590#64) .full ch ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) := by
  have hlen24 : errBs.length = 24 := herrBs.1
  have hsp_e1 := ptsTo_split2 (ab 0 + 0x126c#64) (errBs.drop 4) 4 16 (by simp [hlen24]) (by bv_omega)
  have hsp_e2 := ptsTo_split2 (ab 0 + 0x1270#64) ((errBs.drop 4).drop 4) 8 8 (by simp [hlen24]) (by bv_omega)
  rw [show ab 0 + 0x126c#64 + 4#64 = ab 0 + 0x1270#64 by bv_omega] at hsp_e1
  rw [show ab 0 + 0x1270#64 + 8#64 = ab 0 + 0x1278#64 by bv_omega] at hsp_e2
  ir_sep_rw [hsp_e1, hsp_e2]
  dsimp only [ChainOwn, VecDequeChainEpochOwn]
  ir_exists padC; ir_pure_left ⟨hch_bd, hpadC⟩
  ir_exists cap; ir_exists head; ir_exists bufPtr; ir_pure_left hvd
  rw [show ab 0 + OfNat.ofNat 1424 + 8#64 = ab 0 + 0x598#64 by bv_omega,
      show ab 0 + OfNat.ofNat 1424 + 16#64 = ab 0 + 0x5a0#64 by bv_omega,
      show ab 0 + OfNat.ofNat 1424 + 24#64 = ab 0 + 0x5a8#64 by bv_omega,
      show ab 0 + OfNat.ofNat 1424 + 32#64 = ab 0 + 0x5b0#64 by bv_omega]
  ir_alloca_split sretPtr, [8, 8, 8, 8, 40]
  ir_enter; ir_steps
  rw [show BitVec.truncate 32 ((word32OfBytesLE (errBs.take 4) 0).zeroExtend 64) =
      word32OfBytesLE (errBs.take 4) 0 by bv_omega]
  have hpost57 : ∀ (bid : VDec.IR.BlockId) (args : List Val) (Q : SepProp),
      (spqrIR bid, args,
        (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
         ptsToUninit (ab 0 + 0x126c#64) 20 ∗ ptsToUninit (ab 0 + 0x590#64) 8 ∗
         ptsToUninit (ab 0 + 0x5a8#64) 8 ∗ ptsToUninit (ab 0 + 0x5c8#64) 32 ∗ Q)) →
      (spqrIR bid, args,
        (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
         ptsToU64 (sretPtr + 8#64) .full
           (BitVec.zeroExtend 64 (word32OfBytesLE (errBs.take 4) 0) |||
            BitVec.zeroExtend 64 (word32OfBytesLE ((errBs.drop 4).take 4) 0) <<< 32) ∗
         ptsToU64 (sretPtr + 0x10#64) .full (word64OfBytesLE (((errBs.drop 4).drop 4).take 8) 0) ∗
         ptsToU64 (sretPtr + 0x18#64) .full (word64OfBytesLE (((errBs.drop 4).drop 4).drop 8) 0) ∗
         ptsToUninit (sretPtr + 32#64) 40 ∗ errPayloadProp err errBs ∗
         ptsTo (ab 0 + 0x126c#64) .full ((errBs.drop 4).take 4) ∗
         ptsTo (ab 0 + 0x1270#64) .full (((errBs.drop 4).drop 4).take 8) ∗
         ptsTo (ab 0 + 0x1278#64) .full (((errBs.drop 4).drop 4).drop 8) ∗
         ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (ab 0 + 0x5a8#64) .full (BitVec.ofNat 64 ch.links.length) ∗
         ptsToU64 (ab 0 + 0x590#64 + 0x38#64) .full ch.currentEpoch ∗
         ptsToU64 (ab 0 + 0x590#64 + 0x40#64) .full ch.sendEpoch ∗
         ptsToU32 (ab 0 + 0x590#64 + 0x48#64) .full ch.params.maxJump ∗
         ptsToU32 (ab 0 + 0x590#64 + 0x4c#64) .full ch.params.maxOooKeys ∗
         ptsToU32 (ab 0 + 0x590#64 + 0x50#64) .full ch.dir.toI32 ∗
         ptsTo (ab 0 + 0x590#64 + 0x54#64) .full padC ∗ Q)) := by
    intro bid args Q hcont
    ir_sep_rw [ptsToU64_eq_ptsTo (sretPtr + 8#64)]
    ir_sep_rw [ptsToU64_eq_ptsTo (sretPtr + 0x10#64)]
    ir_sep_rw [ptsToU64_eq_ptsTo (sretPtr + 0x18#64)]
    rw [leBytes64_of_u32_pair, w32_roundtrip (by simp [hlen24]), w32_roundtrip (by simp [hlen24]),
        w64_roundtrip (by simp [hlen24]), w64_roundtrip (by simp [hlen24])]
    have hcat_err : errBs.take 4 ++ (errBs.drop 4).take 4 ++ ((errBs.drop 4).drop 4).take 8 ++
        ((errBs.drop 4).drop 4).drop 8 = errBs := by
      rw [List.append_assoc, List.take_append_drop, List.append_assoc, List.take_append_drop,
          List.take_append_drop]
    have hj1 := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x10#64)
      (errBs.take 4 ++ (errBs.drop 4).take 4) (((errBs.drop 4).drop 4).take 8) 8 8
      (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
    have hj2 := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x18#64)
      ((errBs.take 4 ++ (errBs.drop 4).take 4) ++ ((errBs.drop 4).drop 4).take 8)
      (((errBs.drop 4).drop 4).drop 8) 16 8 (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
    rw [hcat_err] at hj2; ir_sep_rw [hj1, hj2]
    ir_materialize_uninit (sretPtr + 32#64), tail40, htail40
    ir_sep_rw [pack_sendErr m.Block sretPtr hsret err errBs tail40 herrBs htail40]
    ir_alloca_reclaim (ab 0 + 0x126c#64), 20
    ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 cap)]
    ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x5a8#64) (BitVec.ofNat 64 ch.links.length)]
    ir_alloca_reclaim (ab 0 + 0x5c8#64), 32
    exact VDec.IR.IRReaches.conseq (by sep_perm) hcont
  have hk99_re : spqrIR 99, [.i64 x23],
      (ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       ptsToUninit (ab 0 + 0x598#64) 8 ∗ ptsToUninit (ab 0 + 0x5b0#64) 24 ∗ m.Heap pa sa ∗
       (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
        ptsToUninit (ab 0 + 0x590#64) 8 ∗ ptsToUninit (ab 0 + 0x5a0#64) 8 ∗
        ptsToUninit (ab 0 + 0x5a8#64) 8 ∗ ptsToUninit (ab 0 + 0x5c8#64) 32 ∗
        ptsToUninit (ab 0 + 0x126c#64) 20 ∗ R)) := by
    ir_alloca_reclaim (ab 0 + 0x590#64), 88
    exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  ir_branch_bv hlen0
  · refine VDec.IR.IRReaches.conseq (by sep_perm) (hpost57 _ _ _ ?_)
    have hl0 : ch.links.length = 0 := by
      have : (BitVec.ofNat 64 ch.links.length).toNat = 0 := by rw [of_decide_eq_true hlen0]; rfl
      rw [BitVec.toNat_ofNat] at this; omega
    have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero hl0
    ir_enter; ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)]
    have hle_cap : head ≤ cap := by
      by_cases hc0 : cap = 0
      · have := hvd.2.2.2.1 hc0; omega
      · have := hvd.2.2.2.2.1 (by omega); omega
    simp only [hnil, List.length_nil, Nat.add_zero, hle_cap, ite_true, ChainEpochSliceOwn]
    refine VDec.IR.IRReaches.conseq ?_
      (b90_drop_chain_to_b99 pl m F K B abortPre callocStack ab retQ cap bufPtr 0 0 0 [] []
        hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨Nat.le_refl _, Nat.zero_le _, rfl⟩ ⟨Nat.zero_le _, rfl⟩
        ch.nextRoot st optVn x23 pa sa
        (ptsToUninit bufPtr (head * 112) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) ((cap - head) * 112))
        _ (fun hc => by
          have hh : head < cap := hvd.2.2.2.2.1 (by omega)
          have hm := uninit_pair bufPtr (head * 112) ((cap - head) * 112) (by omega)
          rw [show head * 112 + (cap - head) * 112 = cap * 112 by omega] at hm
          simp only [List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero]
          exact Entails.trans (by sep_perm) (Entails.of_eq hm)) hk99_re)
    by_cases hc0 : cap = 0 <;> simp only [hc0, ite_true, ite_false, List.isEmpty_nil] <;> sep_perm
  · refine VDec.IR.IRReaches.conseq (by sep_perm) (hpost57 _ _ _ ?_)
    have hlnz : ch.links.length ≠ 0 := by intro h; rw [h] at hlen0; simp at hlen0
    have hcap_nz : cap ≠ 0 := by omega
    have hhead_lt : head < cap := hvd.2.2.2.2.1 (by omega)
    simp only [hcap_nz, ite_false]; ir_enter; ir_steps
    have hcc : ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 head) (BitVec.ofNat 64 cap)) = true := by
      rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq]
      change (BitVec.ofNat 64 head).toNat < (BitVec.ofNat 64 cap).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp only [hcc, ↓reduceIte, BitVec.sub_zero]
    rw [sub_bv64_ofNat cap head (by omega) (by omega), AtomSep.conditionHolds_LS_subPState]
    ir_branch_bv hls
    · ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)]
      have hnowrap : head + ch.links.length ≤ cap := by
        have h1 : (BitVec.ofNat 64 ch.links.length).toNat ≤ (BitVec.ofNat 64 (cap - head)).toNat := of_decide_eq_true hls
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega
      simp only [hnowrap, ite_true]; ir_enter; rw [add_bv64_ofNat head ch.links.length (by omega)]
      refine VDec.IR.IRReaches.conseq ?_
        (b90_drop_chain_to_b99 pl m F K B abortPre callocStack ab retQ cap bufPtr
          head (head + ch.links.length) 0 ch.links []
          hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨by omega, hnowrap, by omega⟩ ⟨Nat.zero_le _, rfl⟩
          ch.nextRoot st optVn x23 pa sa
          (ptsToUninit bufPtr (head * 112) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112)) ((cap - (head + ch.links.length)) * 112))
          _ (fun _ => by
            have hm1 := uninit_pair bufPtr (head * 112) (ch.links.length * 112) (by omega)
            rw [show head * 112 + ch.links.length * 112 = (head + ch.links.length) * 112 by omega] at hm1
            have hm2 := uninit_pair bufPtr ((head + ch.links.length) * 112) ((cap - (head + ch.links.length)) * 112) (by omega)
            rw [show (head + ch.links.length) * 112 + (cap - (head + ch.links.length)) * 112 = cap * 112 by omega] at hm2
            simp only [List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero]
            sep_rw [hm1, hm2]; sep_perm) hk99_re)
      have hne_emp : ch.links.isEmpty = false := by cases h : ch.links with | nil => simp [h] at hlnz | cons _ _ => rfl
      simp only [hcap_nz, hne_emp, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false]; sep_perm
    · ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)]
      have hwrap : ¬(head + ch.links.length ≤ cap) := by
        intro hle
        have h1 : decide (BitVec.ofNat 64 ch.links.length ≤ BitVec.ofNat 64 (cap - head)) = true := by
          rw [decide_eq_true_eq]
          change (BitVec.ofNat 64 ch.links.length).toNat ≤ (BitVec.ofNat 64 (cap - head)).toNat
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [h1] at hls; cases hls
      simp only [hwrap, ite_false]; ir_enter
      rw [sub_bv64_ofNat ch.links.length (cap - head) (by omega) (by omega)]
      let es1 := ch.links.take (cap - head); let es2 := ch.links.drop (cap - head)
      have hes1_len : es1.length = cap - head := by simp [es1]; omega
      have hes2_len : es2.length = ch.links.length - (cap - head) := by simp [es2]
      have hes1_ne : es1.isEmpty = false := by cases h : es1 with | nil => simp [h] at hes1_len; omega | cons _ _ => rfl
      have hes2_ne : es2.isEmpty = false := by cases h : es2 with | nil => simp [h] at hes2_len; omega | cons _ _ => rfl
      refine VDec.IR.IRReaches.conseq ?_
        (b90_drop_chain_to_b99 pl m F K B abortPre callocStack ab retQ cap bufPtr
          head cap (ch.links.length - (cap - head)) es1 es2
          hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨by omega, Nat.le_refl _, hes1_len⟩ ⟨by omega, hes2_len⟩
          ch.nextRoot st optVn x23 pa sa
          (ptsToUninit (bufPtr + BitVec.ofNat 64 ((ch.links.length - (cap - head)) * 112))
            ((head - (ch.links.length - (cap - head))) * 112))
          _ (fun _ => by
            rw [hes1_len, hes2_len]; let wl := ch.links.length - (cap - head)
            have hwl_le : wl ≤ head := by have := hvd.2.1; omega
            have hm1 := uninit_pair bufPtr (wl * 112) ((head - wl) * 112) (by omega)
            rw [show wl * 112 + (head - wl) * 112 = head * 112 by omega] at hm1
            have hm2 := uninit_pair bufPtr (head * 112) ((cap - head) * 112) (by omega)
            rw [show head * 112 + (cap - head) * 112 = cap * 112 by omega] at hm2
            sep_rw [hm1, hm2]; sep_perm) hk99_re)
      simp only [hcap_nz, hes1_ne, hes2_ne, Bool.false_eq_true, ite_false]; sep_perm

/-! ## 3. Success Tail (`B73..B75 -> B76/B80 -> B186 -> B99`, `B64 -> B73`) -/

set_option maxHeartbeats 400000 in
/-- `B73..B75 -> B76/B80 -> B186 -> B99`: serializes `Message`, converts `States::into_pb`,
assembles `PqRatchetStatePBOwn` at `0x1260`, encodes it via `b76/b80`, packs `SendResultOwn` via
`b186`, and joins `B99`. -/
theorem b73_serialize_encode_drop_ok (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (msg : Message spqrPolyApi) (idx : BitVec 32)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbok : BOkTight (F := F) st)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (chainCap : BitVec 64) (chainTail : List (BitVec 8)) (chainHeap : SepProp)
    (hchainTail_len : chainTail.length = 72)
    (hchainW : (optCh = none → chainCap = vecNoneNicheWord) ∧
               (∀ ch : ChainPB, optCh = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hchainRec : ∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chainCap ∗ ptsTo (dst + 8#64) .full chainTail ∗ chainHeap) ⊢
        OptChainPBOwn m.Block dst .full optCh)
    (keyBs : List (BitVec 8)) (keyCap : Nat) (keyPtr : BitVec 64)
    (hkey : keyBs.length ≤ keyCap ∧ keyCap < 2 ^ 63 ∧ keyPtr ≠ 0#64 ∧ keyPtr.toNat + keyCap ≤ 2 ^ 64)
    (dropCap : Nat) (dropPtr dropFlag x23 : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (encodePhysNeed encodeSlotsNeed pa sa : Nat)
    (letSt : PqRatchetState := { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := optCh })
    (hletSt : letSt = { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := optCh })
    (hfit : (encodeState letSt).length ≤ MAX_MALLOC_REQ)
    (henc_p : mallocPhysCost (encodeState letSt).length ≤ encodePhysNeed)
    (henc_s : mallocSlotsCost (encodeState letSt).length ≤ encodeSlotsNeed)
    (hpa : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (R : SepProp)
    (hk : ∀ pa' sa',
      pa - (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤ pa' →
      sa - (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤ sa' →
      spqrIR 99, [.i64 x23],
        (SendResultOwn m.Block sretPtr .full
          (.ok { state := encodeState letSt, msg := msg.serialize idx,
                 key := if keyBs.isEmpty then none else some keyBs }) ∗
         ptsToUninit (ab 0 + 0x04#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28 ∗
         ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
         ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
         MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa' sa' ∗ R)) :
    spqrIR 73,
      [.i64 (idx.zeroExtend 64), .i64 chainCap, .i64 dropFlag, .i64 (BitVec.ofNat 64 keyBs.length),
       .i64 sretPtr, .i64 (BitVec.ofNat 64 dropCap), .i64 dropPtr, .i64 x23],
      (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0 + 0x04#64) 4 ∗
       ptsToU64 (ab 0 + 0x08#64) .full keyPtr ∗ ptsToUninit (ab 0 + 0x10#64) 0x18 ∗
       ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 keyCap) ∗
       (if keyCap = 0 then emp
        else ptsTo keyPtr .full keyBs ∗
          ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap) ∗
       (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
        then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗ ptsTo (ab 0 + 0xd90#64) .full chainTail ∗ chainHeap ∗
       ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
       MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (VDec.Lift.abiCallSpecSret 2 0 (messageSerializeCallSpec m.Heap m.Block (ab 0 + 0x1d70#64)
    (ab 0 + 0xff0#64) .full msg idx pa sa B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack))
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    obtain ⟨msgTl, hmsgCons⟩ := message_serialize_cons_one msg idx
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0xff0#64) (msg.serialize idx)]
    ir_exists capM; ir_exists ptrM; ir_pure_left hcM
    rw [show ab 0 + OfNat.ofNat 4080 + OfNat.ofNat 8 = ab 0 + 0xff8#64 by bv_omega,
        show ab 0 + OfNat.ofNat 4080 + OfNat.ofNat 16 = ab 0 + 0x1000#64 by bv_omega]
    ir_steps
    have hlen_pos : 0 < (msg.serialize idx).length := by rw [hmsgCons]; simp
    have hcapM_nz : capM ≠ 0 := by omega
    simp only [hcapM_nz, ite_false]; ir_branch_bv hml0
    · exfalso
      have : (BitVec.ofNat 64 (msg.serialize idx).length).toNat = 0 := by rw [of_decide_eq_true hml0]; rfl
      rw [BitVec.toNat_ofNat] at this; omega
    · ir_enter
      ir_alloca_split (ab 0 + 0x1260#64), [1, 927]
      have hml_eq : (msg.serialize idx).length = 1 + msgTl.length := by rw [hmsgCons]; simp; omega
      rw [hmsgCons]
      have hsp_m := ptsTo_split2 ptrM (1#8 :: msgTl) 1 msgTl.length (by simp; omega) (by omega)
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hsp_m
      ir_sep_rw [hsp_m]; ir_steps; ir_branch_bv hb0_ne
      · exfalso; simp at hb0_ne
      · ir_enter
        ir_sep_rw [ptsTo_join2 ptrM (ptrM + 1#64) [1#8] msgTl 1 msgTl.length rfl rfl rfl (by omega)]
        rw [show [1#8] ++ msgTl = msg.serialize idx from hmsgCons.symm, ← hmsgCons]
        ir_alloca_reclaim (ab 0 + 0x1260#64), 928
        have hreM := pack_spqrByteVecOwn m.Block (ab 0 + 0xff0#64) ptrM capM (msg.serialize idx) hcM
        simp only [hcapM_nz, ite_false] at hreM
        rw [show ab 0 + 0xff0#64 + 8#64 = ab 0 + 0xff8#64 by bv_omega,
            show ab 0 + 0xff0#64 + 16#64 = ab 0 + 0x1000#64 by bv_omega] at hreM
        ir_sep_rw [hreM]; ir_steps
        have h190_bd : (ab 0 + 0x190#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
        ir_sep_rw [(statesOwn_iff_tag_and_body m.Block (ab 0 + 0x190#64) .full st h190_bd).1]
        ir_sep_rw [relocatable_statesBodyOwn m.Block st (ab 0 + 0x190#64 + 8#64) (by bv_omega)]
        ir_exists stBodyBs; ir_exists stH; ir_pure_left ⟨hstBodyLen, hstBodyRec⟩
        ir_sep_rw [ptsTo_join2 (ab 0 + 0x190#64) (ab 0 + 0x190#64 + 8#64)
          (leBytes64 (statesTagWord st)) stBodyBs 8 0x398 rfl rfl hstBodyLen h190_bd]
        ir_call (memcpyUninitSpec .full (leBytes64 (statesTagWord st) ++ stBodyBs))
        · ir_alloca_reclaim (ab 0 + 0x190#64), 0x3a0
          have hsp_st := ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 (statesTagWord st) ++ stBodyBs) 8 0x398
            (by simp [leBytes64, hstBodyLen]) (by bv_omega)
          rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp_st
          ir_sep_rw [hsp_st, hstBodyRec (ab 0 + 0x1260#64 + 8#64) (by bv_omega)]
          ir_sep_rw [(statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full st (by bv_omega)).2]
          ir_steps
          ir_call (VDec.Lift.abiCallSpecSret 1 0 (statesIntoPbSpec m.Heap m.Block (ab 0 + 0x1260#64)
            (ab 0 + 0x590#64) st pa1 sa1 B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack))
          · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
            ir_sep_rw [optVn_reloc_with_word0 m.Block (ab 0 + 0x30#64) optVn (by bv_omega)]
            ir_exists vnW0; ir_exists vnTail40; ir_exists vnH
            ir_pure_left ⟨hvnTailLen, hvnW0_none, hvnW0_some, hvnRec⟩
            let vnBs := leBytes64 vnW0 ++ vnTail40
            have hvnLen : vnBs.length = 48 := by simp [vnBs, leBytes64, hvnTailLen]
            ir_sep_rw [relocatable_v1StatePBOwn m.Block st.into_pb (ab 0 + 0x590#64) (by bv_omega)]
            ir_exists v1Bs; ir_exists v1H; ir_pure_left ⟨hv1Len, hv1Rec⟩
            ir_alloca_split (ab 0 + 0x1260#64), [48, 80, 224, 576]
            ir_alloca_split (ab 0 + 0x1260#64), [16, 16, 16]
            ir_alloca_split (ab 0 + 0x1260#64 + 48#64), [8, 16, 16, 16, 16, 8]
            ir_alloca_split (ab 0 + 0x1260#64 + 128#64), [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
            ir_alloca_split (ab 0 + 0x10#64), [8, 8, 8]
            ir_sep_rw [ptsTo_split_3x16 (ab 0 + 0x30#64) vnBs hvnLen (by bv_omega)]
            ir_sep_rw [ptsTo_split_4x16_8 (ab 0 + 0xd90#64) chainTail hchainTail_len (by bv_omega)]
            ir_sep_rw [ptsTo_split_14x16 (ab 0 + 0x590#64) v1Bs hv1Len (by bv_omega)]
            ir_steps
            refine ir_cond_elim fun bid hbid => ?_
            ir_alloca_reclaim (ab 0 + 0x30#64), 48
            ir_alloca_reclaim (ab 0 + 0xd90#64), 72
            ir_alloca_reclaim (ab 0 + 0x590#64), 224
            repeat (rw [q16_roundtrip] <;> [skip; simp [hvnLen, hchainTail_len, hv1Len]])
            ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1260#64 + 48#64 + 72#64)]
            rw [w64_roundtrip (by simp [hchainTail_len])]
            have hvn_tk16 : vnBs.take 16 = leBytes64 vnW0 ++ vnTail40.take 8 := by
              simp only [vnBs, List.take_append, show (leBytes64 vnW0).length = 8 from rfl]; simp
            have hvn_w0_read : word64OfBytesLE ((vnBs.take 16).take 8) 0 = vnW0 := by
              rw [hvn_tk16, List.take_left' (by simp [leBytes64]), AtomSep.Pure.word64OfBytesLE_leBytes64]
            rw [q16_roundtrip (by simp [hvnLen]), hvn_w0_read] at hbid
            rw [hvn_w0_read]
            have hvn_j := (ptsTo_split_3x16 (ab 0 + 0x1260#64) vnBs hvnLen (by bv_omega)).symm
            have hch_j := (ptsTo_split_4x16_8 (ab 0 + 0x1290#64 + 8#64) chainTail hchainTail_len (by bv_omega)).symm
            rw [show ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1260#64 + 48#64 + 8#64 by bv_omega,
                show ab 0 + 0x1260#64 + 48#64 + 8#64 + 16#64 = ab 0 + 0x1260#64 + 48#64 + 24#64 by bv_omega,
                show ab 0 + 0x1260#64 + 48#64 + 8#64 + 32#64 = ab 0 + 0x1260#64 + 48#64 + 40#64 by bv_omega,
                show ab 0 + 0x1260#64 + 48#64 + 8#64 + 48#64 = ab 0 + 0x1260#64 + 48#64 + 56#64 by bv_omega,
                show ab 0 + 0x1260#64 + 48#64 + 8#64 + 64#64 = ab 0 + 0x1260#64 + 48#64 + 72#64 by bv_omega] at hch_j
            have hv1_j := (ptsTo_split_14x16 (ab 0 + 0x12e0#64) v1Bs hv1Len (by bv_omega)).symm
            rw [show ab 0 + 0x12e0#64 = ab 0 + 0x1260#64 + 128#64 by bv_omega] at hv1_j
            ir_sep_rw [hvn_j, hvnRec (ab 0 + 0x1260#64) (by bv_omega)]
            ir_sep_rw [hch_j]
            have hch_re := hchainRec (ab 0 + 0x1290#64) (by bv_omega)
            rw [show ab 0 + 0x1290#64 = ab 0 + 0x1260#64 + 48#64 by bv_omega] at hch_re
            ir_sep_rw [hch_re]
            ir_sep_rw [hv1_j]
            have hv1_re := hv1Rec (ab 0 + 0x12e0#64) (by bv_omega)
            rw [show ab 0 + 0x12e0#64 = ab 0 + 0x1260#64 + 128#64 by bv_omega] at hv1_re
            ir_sep_rw [hv1_re]
            ir_alloca_split (ab 0 + 0x590#64), [24, 200]
            have hchain_isNone : (chainCap + 1#64 == 0#64) = letSt.chain.isNone := by
              cases hoptC : optCh with
              | none => simp [hletSt, hoptC, hchainW.1 hoptC, vecNoneNicheWord]
              | some ch =>
                obtain ⟨c, hc, rfl⟩ := hchainW.2 ch hoptC
                simp only [hletSt, hoptC, Option.isNone_some, beq_eq_false_iff_ne]
                intro h; have : (BitVec.ofNat 64 c + 1#64).toNat = 0 := by rw [h]; rfl
                rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; omega
            have hk186 : ∀ (bufPtr : BitVec 64) (capS : Nat),
                (capS = (encodeState letSt).length ∧
                 (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧
                 bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
                spqrIR 186, [.i64 sretPtr, .i64 (BitVec.ofNat 64 dropCap), .i64 dropPtr, .i64 chainCap, .i64 x23],
                  (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) ∗
                   (if capS = 0 then emp else m.Block bufPtr capS) ∗
                   m.Heap (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                          (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
                   OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full letSt.versionNegotiation ∗
                   OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full letSt.chain ∗
                   OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full letSt.inner ∗
                   ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
                   ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 keyBs.length) ∗
                   ptsToUninit (ab 0 + 4#64) 4 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
                   (ptsToUninit sretPtr 0x48 ∗
                    SpqrByteVecOwn m.Block (ab 0 + 0xff0#64) .full (msg.serialize idx) ∗
                    ptsToU64 (ab 0 + 0x08#64) .full keyPtr ∗ ptsToU64 (ab 0 + 0x20#64) .full dropFlag ∗
                    ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 keyCap) ∗
                    (if keyCap = 0 then emp
                     else ptsTo keyPtr .full keyBs ∗
                       ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap) ∗
                    (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
                     then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
                    ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
                    ptsToUninit (ab 0 + 0x590#64 + 24#64) 200 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
                    ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x160#64) 0x240 ∗
                    ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗ MessageOwn (ab 0 + 0x1d70#64) .full msg ∗ R)) := by
              intro bufPtr capS ⟨hcapS, h590b, hcapS_lt, hbuf_nz, hbuf_bd⟩
              have hS_own : (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) ∗
                  (if capS = 0 then emp else m.Block bufPtr capS)) ⊢
                  SpqrByteVecOwn m.Block (ab 0 + 0x590#64) .full (encodeState letSt) := by
                by_cases h0 : capS = 0
                · subst h0; simp only [ite_true]; unfold SpqrByteVecCapOwn; rw [sepConj_emp]
                  refine pure_sepConj_elim_left fun hp => ?_
                  exact Entails.trans (by simp only [ite_true]; sep_perm) (pack_spqrByteVecOwn m.Block (ab 0 + 0x590#64) bufPtr 0 (encodeState letSt) hp)
                · simp only [h0, ite_false]
                  exact spqrByteVecCapOwn_to_byteVecOwn m.Block (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) (by omega)
              have hPb_own : (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full letSt.versionNegotiation ∗
                  OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full letSt.chain ∗
                  OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full letSt.inner) ⊢
                  PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full letSt := by
                unfold PqRatchetStatePBOwn
                rw [show ab 0 + 0x1260#64 + 0x30#64 = ab 0 + 0x1290#64 by bv_omega,
                    show ab 0 + 0x1260#64 + 0x80#64 = ab 0 + 0x12e0#64 by bv_omega]
                exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
              have hk99 := hk (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS))
                (by split <;> simp_all <;> omega) (by split <;> simp_all <;> omega)
              ir_sep_rw [hS_own, hPb_own]
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b186_store_send_and_drop_ok pl m F K B abortPre callocStack ab retQ dqJt sretPtr hsret
                  (encodeState letSt) (msg.serialize idx) keyBs keyCap keyPtr hkey
                  dropCap dropPtr dropFlag hdropCap hdrop letSt chainCap x23 hchain_isNone
                  (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                  (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS)) _ ?_)
              ir_alloca_reclaim (ab 0 + 0x08#64), 40
              ir_alloca_reclaim (ab 0 + 0x590#64), 224
              ir_alloca_reclaim (ab 0 + 0x1260#64), 928
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk99
            ir_pure_left _
            rw [show ab 0 + OfNat.ofNat 16 + OfNat.ofNat 8 = ab 0 + 0x18#64 by bv_omega,
                show ab 0 + OfNat.ofNat 16 + OfNat.ofNat 16 = ab 0 + 0x20#64 by bv_omega,
                show ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 48 = ab 0 + 0x1290#64 by bv_omega,
                show ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 128 = ab 0 + 0x12e0#64 by bv_omega]
            cases hoptV : optVn with
            | none =>
              have hw0 : vnW0 = vecNoneNicheWord := hvnW0_none hoptV; subst hw0
              rcases hbid with ⟨rfl, _⟩ | ⟨_, hbr⟩
              · exact VDec.IR.IRReaches.conseq (by rw [hletSt]; dsimp only [OptPqRatchetInnerPBOwn]; rw [hoptV]; sep_perm)
                  (b80_encode_state_ok pl m F K B abortPre callocStack ab retQ dqJt letSt (by rw [hletSt]; exact hoptV)
                    chainCap (by rw [hletSt]; exact hchainW) hfit pa2 sa2 (by omega) (by omega)
                    (BitVec.ofNat 64 keyBs.length) sretPtr (BitVec.ofNat 64 dropCap) dropPtr x23 (by bv_omega) _ hk186)
              · exfalso; revert hbr; decide
            | some vn =>
              obtain ⟨vnCap, hvnCap, rfl⟩ := hvnW0_some vn hoptV
              rcases hbid with ⟨_, hbr⟩ | ⟨rfl, _⟩
              · exfalso
                have hcond_f : ConditionHolds CondCode.EQ (AtomSep.addPState (BitVec.ofNat 64 vnCap) 1#64) = false := by
                  unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry
                  simp only [Bool.false_eq_true, ite_false, BitVec.zero_add]
                  rw [show BitVec.truncate 64 (BitVec.zeroExtend 65 1#64 + BitVec.zeroExtend 65 (BitVec.ofNat 64 vnCap)) =
                      BitVec.ofNat 64 vnCap + 1#64 by bv_omega, beq_eq_false_iff_ne]
                  intro heq; have : (BitVec.ofNat 64 vnCap + 1#64).toNat = 0 := by rw [heq]; rfl
                  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
                rw [hcond_f] at hbr; cases hbr
              · exact VDec.IR.IRReaches.conseq (by rw [hletSt]; dsimp only [OptPqRatchetInnerPBOwn]; rw [hoptV]; sep_perm)
                  (b76_encode_state_ok pl m F K B abortPre callocStack ab retQ dqJt letSt vn (by rw [hletSt]; exact hoptV)
                    vnCap hvnCap chainCap (by rw [hletSt]; exact hchainW) hfit pa2 sa2 (by omega) (by omega)
                    (BitVec.ofNat 64 keyBs.length) sretPtr (BitVec.ofNat 64 dropCap) dropPtr x23 (by bv_omega) _ hk186)
          · exact ⟨ab 0 + 0x1260#64, ab 0 + 0x590#64, st, pa1, sa1, hbok, rfl⟩
          · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by omega, by omega⟩
        · exact ⟨.full, leBytes64 (statesTagWord st) ++ stBodyBs, rfl⟩
        · exact ⟨by simp [leBytes64, hstBodyLen], by bv_omega, by bv_omega⟩
  · exact ⟨ab 0 + 0x1d70#64, ab 0 + 0xff0#64, .full, msg, idx, pa, sa, rfl⟩
  · exact ⟨rfl, by bv_omega, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by omega, by omega⟩

/-- `B64 -> B73`: converts `ch2` via `Chain::into_pb` (`#20`) and enters `b73_serialize_encode_drop_ok`. -/
theorem b64_into_pb_to_b73 (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (msg : Message spqrPolyApi) (idx : BitVec 32) (keyBs : List (BitVec 8))
    (ch2 : Chain) (hch2_mal : 112 * ch2.links.length ≤ MAX_MALLOC_REQ)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbok : BOkTight (F := F) st)
    (optVn : Option VersionNegotiationPB)
    (dropCap : Nat) (dropPtr dropFlag x23 : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (encodePhysNeed encodeSlotsNeed pa sa : Nat)
    (letSt : PqRatchetState := { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := some ch2.intoPb })
    (hletSt : letSt = { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := some ch2.intoPb })
    (hfit : (encodeState letSt).length ≤ MAX_MALLOC_REQ)
    (henc_p : mallocPhysCost (encodeState letSt).length ≤ encodePhysNeed)
    (henc_s : mallocSlotsCost (encodeState letSt).length ≤ encodeSlotsNeed)
    (hpa : optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa : optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (R : SepProp)
    (hk : ∀ pa' sa',
      pa - (optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤ pa' →
      sa - (optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤ sa' →
      spqrIR 99, [.i64 x23],
        (SendResultOwn m.Block sretPtr .full
          (.ok { state := encodeState letSt, msg := msg.serialize idx,
                 key := if keyBs.isEmpty then none else some keyBs }) ∗
         ptsToUninit (ab 0 + 0x04#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28 ∗
         ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
         ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
         MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa' sa' ∗ R)) :
    spqrIR 64,
      [.i64 (idx.zeroExtend 64), .i64 dropFlag, .i64 sretPtr,
       .i64 (BitVec.ofNat 64 dropCap), .i64 dropPtr, .i64 x23],
      (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0 + 0x04#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28 ∗
       (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
        then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       ChainOwn m.Block (ab 0 + 0x590#64) .full ch2 ∗
       ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0xe0 - 0x58) ∗
       ptsToUninit (ab 0 + 0xd90#64) 72 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1260#64) 16 ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1270#64) .full keyBs ∗
       ptsToUninit (ab 0 + 0x1288#64) (0x3a0 - 40) ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
       MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1270#64) keyBs]
  ir_exists keyCap; ir_exists keyPtr; ir_pure_left hkey
  rw [show ab 0 + OfNat.ofNat 4720 + OfNat.ofNat 8 = ab 0 + 0x1278#64 by bv_omega,
      show ab 0 + OfNat.ofNat 4720 + OfNat.ofNat 16 = ab 0 + 0x1280#64 by bv_omega]
  ir_sep_rw [relocatable_chainOwn m.Block ch2 (ab 0 + 0x590#64) (by bv_omega)]
  ir_exists chBs; ir_exists chH; ir_pure_left ⟨hchLen, hchRec⟩
  ir_alloca_split (ab 0 + 0x08#64), [8, 24, 8]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x1288#64) 888)]
  ir_alloca_split (ab 0 + 0x1288#64), [8, 16, 16, 8, 840]
  ir_sep_rw [ptsTo_split_5x16_8 (ab 0 + 0x590#64) chBs hchLen (by bv_omega)]
  ir_enter; ir_steps
  ir_sep_rw [ptsTo_u64_pair_eq_leBytes128 (ab 0 + 0x1270#64) (ab 0 + 0x1278#64)
    (word128OfBytesLE ((chBs.drop 16).take 16) 0) (by bv_omega) (by bv_omega)]
  ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x12b0#64)]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x590#64 + 0x58#64) 136)]
  ir_alloca_reclaim (ab 0 + 0x590#64), 224
  repeat (rw [q16_roundtrip] <;> [skip; simp [hchLen]])
  rw [w64_roundtrip (by simp [hchLen])]
  have hch_j := (ptsTo_split_5x16_8 (ab 0 + 0x1260#64) chBs hchLen (by bv_omega)).symm
  rw [show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by bv_omega,
      show ab 0 + 0x1260#64 + 32#64 = ab 0 + 0x1280#64 by bv_omega,
      show ab 0 + 0x1260#64 + 48#64 = ab 0 + 0x1288#64 + 8#64 by bv_omega,
      show ab 0 + 0x1260#64 + 64#64 = ab 0 + 0x1288#64 + 24#64 by bv_omega,
      show ab 0 + 0x1260#64 + 80#64 = ab 0 + 0x12b0#64 by bv_omega] at hch_j
  ir_sep_rw [hch_j, hchRec (ab 0 + 0x1260#64) (by bv_omega)]
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (chainIntoPbSpec m.Heap m.Block (ab 0 + 0x1260#64)
    (ab 0 + 0x1060#64) ch2 pa sa m.mallocStackNeed m.freeStackNeed))
  · ir_alloca_reclaim (ab 0 + 0x1260#64), 928
    ir_sep_rw [chainPB_reloc_with_word0 m.Block (ab 0 + 0x1060#64) ch2.intoPb (by bv_omega)]
    ir_exists chPbCap; ir_exists chPbTail; ir_exists chPbH
    ir_pure_left ⟨hchPbCap, hchPbTailLen, hchPbRec⟩
    ir_sep_rw [ptsTo_split_4x16_8 (ab 0 + 0x1060#64 + 8#64) chPbTail hchPbTailLen (by bv_omega)]
    ir_alloca_split (ab 0 + 0xd90#64), [16, 16, 16, 16, 8]
    ir_steps
    ir_alloca_reclaim (ab 0 + 0x1060#64), 80
    ir_alloca_split (ab 0 + 0x1060#64), [48, 32]
    ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0xd90#64 + 64#64)]
    repeat (rw [q16_roundtrip] <;> [skip; simp [hchPbTailLen]])
    rw [w64_roundtrip (by simp [hchPbTailLen])]
    ir_sep_rw [(ptsTo_split_4x16_8 (ab 0 + 0xd90#64) chPbTail hchPbTailLen (by bv_omega)).symm]
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (b73_serialize_encode_drop_ok pl m F K B abortPre callocStack ab retQ dqJt hab_al hab_bnd
        sretPtr hsret msg idx st hbok optVn (some ch2.intoPb) (BitVec.ofNat 64 chPbCap) chPbTail chPbH
        hchPbTailLen ⟨(fun h => by cases h), fun _ _ => ⟨chPbCap, hchPbCap, rfl⟩⟩
        (fun dst hdst => hchPbRec dst hdst) keyBs keyCap keyPtr hkey.2 dropCap dropPtr dropFlag x23
        hdropCap hdrop encodePhysNeed encodeSlotsNeed
        (pa - optAllocPhysCost (112 * ch2.links.length)) (sa - optAllocSlotsCost (112 * ch2.links.length))
        letSt hletSt hfit henc_p henc_s (by omega) (by omega)
        (ptsToUninit (ab 0 + 0x1060#64 + 0x30#64) 0x20 ∗ R)
        fun pa' sa' hpa' hsa' => by
          have hk' := hk pa' sa' (by omega) (by omega)
          ir_alloca_reclaim (ab 0 + 0x1060#64), 80
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk')
  · exact ⟨ab 0 + 0x1260#64, ab 0 + 0x1060#64, ch2, pa, sa, rfl⟩
  · exact ⟨rfl, rfl, by bv_omega, hch2_mal, by omega, by omega⟩

end ChainTail

end LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail
