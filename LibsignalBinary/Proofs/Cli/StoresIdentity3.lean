/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import GeneratedLean.CliAtoms

/-!
# Shared Peer-Identity Helpers & `IdentityFiles::is_trusted_identity::{closure#0}` (`Cli.StoresIdentity3`)

Proves shared peer-identity helpers and `poll_is_trusted_identity_ok` (`128i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_add sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length readSlice_writeSlice_same readSlice_writeSlice_disjoint readSlice_append_left readSlice_append_right)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn ResultNeg2Own ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (isTrustedIdentityPollAtom evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32TrustOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS identitiesDirBytes decodeIdentityKey DirValidRead dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30 publicKeyEqSpec_frameX16
  publicKeyEqSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap reaches_materialize_uninit leBytes64_word64_exact leBytes128_word128_exact ptsToU64_pair_eq headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (identitiesDirAtom rodata_identities_dir_ptsTo dirGetOpt_eq dirValidRead_iff)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30
  identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30 publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30

/-! ## 1. Shared Peer-Identity, `CliAddressRef`, & Chunked `writeSlice` Helpers -/

@[expose] def CsAboveX27 (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23,
      x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27, x29 := r.x29, sp := r.sp } r

theorem csAboveX27_refl (r : MachineRegs) : CsAboveX27 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem csAboveX27_call {rb0 rS r2 r3 : MachineRegs} (hc : CalleeSavedPreserved r2 r3) (hs : CsAboveX27 rb0 rS) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX27 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc.10.trans hx28, rfl, rfl, hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14),
   hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16), hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18), hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

theorem csAboveX27_regs {rb0 rS : MachineRegs} (r2 : MachineRegs) (hs : CsAboveX27 rb0 rS) (hx28 : r2.x28 = rb0.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX27 rb0 r2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx28, rfl, rfl,
   hd8.trans hs.13, hd9.trans hs.14, hd10.trans hs.15, hd11.trans hs.16, hd12.trans hs.17, hd13.trans hs.18, hd14.trans hs.19, hd15.trans hs.20⟩

theorem reaches_sep_apply {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Src P Q R : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ Q) (hperm : Src ⊢ P ∗ R) (hk : Reaches onExit pc (Q ∗ R) post) : Reaches onExit pc Src post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ h)) hk

theorem ws_len {s patch : List (BitVec 8)} {off n : Nat} (hs : s.length = n)
    (hb : off + patch.length ≤ n := by simp only [List.length_append, List.length_cons, List.length_nil,
      AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length]; omega) :
    (writeSlice s off patch).length = n := (writeSlice_length (hs ▸ hb)).trans hs

theorem step_ws {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat)
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp} (_hperm : P ⊢ ptsTo addr .full bs ∗ R) (hl : bs.length = len)
    (hk : bs.length = len → Reaches onExit pc P post) : Reaches onExit pc P post := hk hl

theorem ptsToU64_pair_dq (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  have ha : (leBytes64 a).length = 8 := rfl; have hb : (leBytes64 b).length = 8 := rfl
  unfold ptsToU64; rw [ptsTo_append (by omega), ha]

theorem cliAddressRef_open (block : BitVec 64 → Nat → SepProp) (addrPtr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressRef block addrPtr dq nameBytes devId ⊢ ∃ₛ namePtr : BitVec 64, ∃ₛ Hrest : SepProp,
      ⌜addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
        ((ptsTo (addrPtr + 8#64) dq (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo namePtr dq nameBytes ∗ Hrest) ⊢ CliAddressRef block addrPtr dq nameBytes devId)⌝ ∗
      ptsTo (addrPtr + 8#64) dq (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo namePtr dq nameBytes ∗ Hrest := by
  change (⌜addrPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block addrPtr dq nameBytes ∗ ptsToU8 (addrPtr + 24#64) dq devId) ⊢ _
  unfold RustVecU8Own; apply pure_sepConj_elim_left; intro haddr; rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr; rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hc63, hne, hbuf⟩
  let tail : SepProp := if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 nameBytes.length) (cap - nameBytes.length) ∗ block bufPtr cap else emp
  let Hrest : SepProp := ptsToU64 addrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU8 (addrPtr + 24#64) dq devId ∗ tail
  have hclose : (ptsTo (addrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo bufPtr dq nameBytes ∗ Hrest) ⊢ CliAddressRef block addrPtr dq nameBytes devId := by
    unfold CliAddressRef RustVecU8Own; rw [ptsToU64_pair_dq, show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 by bv_omega]
    refine pure_sepConj_intro_left haddr (Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbuf⟩ Entails.rfl))
    dsimp only [Hrest, tail]; by_cases hc : cap = 0
    · subst hc; have hnil := List.eq_nil_of_length_eq_zero (by omega : nameBytes.length = 0); subst hnil; simp [ptsTo_nil]; sep_cancel
    · simp only [hc, ↓reduceIte]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); refine Entails.trans ?_ (sepExists_intro _ Hrest); refine pure_sepConj_intro_left ⟨haddr, by omega, hclose⟩ ?_
  rw [ptsToU64_pair_dq, show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 by bv_omega]; dsimp only [Hrest, tail]; by_cases hc : cap = 0
  · subst hc; have hnil := List.eq_nil_of_length_eq_zero (by omega : nameBytes.length = 0); subst hnil; simp [ptsTo_nil]; sep_cancel
  · simp only [hc, ↓reduceIte]; sep_perm

theorem dirEntrySliceOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :
    ExtDepsTypes.DirEntrySliceOwn block p dq ch = StoresDrop1.DirEntrySliceOwn block p dq ch := by
  induction ch generalizing p with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsTypes.DirEntrySliceOwn, StoresDrop1.DirEntrySliceOwn, ih]

theorem dirOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :
    ExtDepsTypes.DirOwn block ptr pathPtr pathLen dq ch = StoresDrop1.DirOwn block ptr pathPtr pathLen dq ch := by
  unfold ExtDepsTypes.DirOwn StoresDrop1.DirOwn; simp only [dirEntrySliceOwn_eq]

theorem evalPeerIdentity_eq (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) :
    evalPeerIdentity entries chPeers nameBytes =
      match dirGetOpt entries identitiesDirBytes chPeers nameBytes with | none => none | some [] => some none | some bs => (decodeIdentityKey bs).toOption.map some := by
  unfold evalPeerIdentity; rw [dirGetOpt_eq]; rfl

theorem identityKey_beq_eq (a b : IdentityKey) : (a == b) = (a.publicKey == b.publicKey) := by
  rcases a with ⟨pa⟩; rcases b with ⟨pb⟩; simp [BEq.beq]

theorem truncate32_zeroExtend64 (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem truncate8_zeroExtend64 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem truncate8_mov32 (w : BitVec 64) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w)) = BitVec.truncate 8 w := by
  ext i hi; simp only [BitVec.truncate, BitVec.zeroExtend, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, show i < 32 by omega, decide_true, Bool.true_and]

theorem orr_u16_b6_32 (u16 : BitVec 16) (b6 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 u16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b6 <<< 16)) = BitVec.zeroExtend 32 u16 ||| BitVec.zeroExtend 32 b6 <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem uninit_split (p : BitVec 64) (m n k : Nat) (p2 : BitVec 64)
    (hk : m + n = k := by rfl) (hp : p + BitVec.ofNat 64 m = p2 := by bv_omega) (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit p k = (ptsToUninit p m ∗ ptsToUninit p2 n) := by subst hk hp; exact ptsToUninit_add hm

theorem bfm_if_false {α : Type} (a b : α) : (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then a else b) = b := rfl

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem split_len4 {v : List (BitVec 8)} (hv : v.length = 4) : v = readSlice v 0 3 ++ [v.getD 3 0#8] := by
  rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp_all [readSlice]

theorem take_drop_step {xs : List (BitVec 8)} (a b : Nat) :
    xs.drop a = readSlice xs a b ++ xs.drop (a + b) := by unfold readSlice; simp

theorem readSlice16_0 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 16) 0 = word64OfBytesLE (readSlice bs off 8) 0 := by
  have h : ∀ i, i < 8 → (readSlice bs off 16).getD i 0#8 = (readSlice bs off 8).getD i 0#8 := fun i hi => by
    simp [readSlice, List.getD, hi, show i < 16 by omega]
  unfold word64OfBytesLE word32OfBytesLE; rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
    h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]

theorem readSlice16_8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 16) 8 = word64OfBytesLE (readSlice bs (off + 8) 8) 0 := by
  have h : ∀ i, i < 8 → (readSlice bs off 16).getD (8 + i) 0#8 = (readSlice bs (off + 8) 8).getD i 0#8 := fun i hi => by
    simp [readSlice, List.getD, List.getElem?_drop, hi, show 8 + i < 16 by omega, Nat.add_assoc]
  unfold word64OfBytesLE word32OfBytesLE; rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
    h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]

theorem writeSlice_zero_prefix {u patch : List (BitVec 8)} :
    writeSlice u 0 patch = patch ++ u.drop patch.length := by simp [writeSlice]

theorem writeSlice_at_off (next : Nat) {pref u patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hn : off + patch.length = next) :
    writeSlice (pref ++ u.drop off) off patch = (pref ++ patch) ++ u.drop next := by
  subst ho hn; rw [AtomSep.Pure.writeSlice_append_right (Nat.le_refl _), Nat.sub_self,
    writeSlice_zero_prefix, List.drop_drop, List.append_assoc]

theorem writeSlice_mid_exact {pref mid tail patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hm : mid.length = patch.length) :
    writeSlice (pref ++ (mid ++ tail)) off patch = (pref ++ patch) ++ tail := by
  subst ho; rw [AtomSep.Pure.writeSlice_append_right (Nat.le_refl _), Nat.sub_self,
    writeSlice_zero_prefix, ← hm, List.drop_append_length, List.append_assoc]

theorem writeSlice_end_exact {pref rest patch : List (BitVec 8)} {off : Nat}
    (ho : pref.length = off) (hm : rest.length = patch.length) :
    writeSlice (pref ++ rest) off patch = pref ++ patch := by
  simpa using writeSlice_mid_exact (tail := []) (by simpa using ho) (by simpa using hm)

theorem unpack_x26_bits (u32 : BitVec 32) (u16 : BitVec 16) (b6 : BitVec 8) :
    let x26 := BitVec.zeroExtend 64 u32 |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u16 ||| (BitVec.zeroExtend 32 b6 <<< 16)) <<< 32)
    BitVec.truncate 32 x26 = u32 ∧ BitVec.truncate 16 (x26 >>> 32) = u16 ∧ BitVec.truncate 8 (x26 >>> 48) = b6 := by
  intro x26; refine ⟨?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and]
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    rw [BitVec.getLsbD_of_ge u32 _ (by omega), Nat.add_sub_cancel_left]
    simp only [Bool.and_false, Bool.false_or, hi, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, show i < 64 by omega,
      show i < 32 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · simp only [x26, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    rw [BitVec.getLsbD_of_ge u32 _ (by omega), show 48 + i - 32 = 16 + i by omega, BitVec.getLsbD_of_ge u16 _ (by omega), Nat.add_sub_cancel_left]
    simp only [Bool.and_false, Bool.false_or, hi, show 48 + i < 64 by omega, show ¬(48 + i < 32) by omega, show 16 + i < 64 by omega,
      show 16 + i < 32 by omega, show ¬(16 + i < 16) by omega, show i < 32 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]

theorem reconstruct_pk32 {u32 pkBs : List (BitVec 8)} (hu : u32.length = 32) (hpk : pkBs.length = 32) :
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
    let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    let s1 := writeSlice u32 0 (leBytes32 (BitVec.truncate 32 x26)); let s2 := writeSlice s1 6 [BitVec.truncate 8 (x26 >>> 48)]
    let s3 := writeSlice s2 4 (leBytes16 (BitVec.truncate 16 (x26 >>> 32)))
    let s4 := writeSlice s3 7 (leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0))
    let s5 := writeSlice s4 15 (leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0))
    let s6 := writeSlice s5 23 (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0))
    writeSlice s6 31 [(readSlice pkBs 31 1).getD 0 0#8] = pkBs := by
  intro w10 w9 w8 x26 s1 s2 s3 s4 s5 s6
  have l04 : (readSlice pkBs 0 4).length = 4 := readSlice_length (by omega); have l42 : (readSlice pkBs 4 2).length = 2 := readSlice_length (by omega)
  have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega); have l78 : (readSlice pkBs 7 8).length = 8 := readSlice_length (by omega)
  have l15 : (readSlice pkBs 15 8).length = 8 := readSlice_length (by omega); have l23 : (readSlice pkBs 23 8).length = 8 := readSlice_length (by omega)
  have l31 : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
  have hx26 : leBytes32 (BitVec.truncate 32 x26) = readSlice pkBs 0 4 ∧
      leBytes16 (BitVec.truncate 16 (x26 >>> 32)) = readSlice pkBs 4 2 ∧
      [BitVec.truncate 8 (x26 >>> 48)] = readSlice pkBs 6 1 := by
    dsimp only [x26, w10, w9, w8]
    rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0) (word16OfBytesLE (readSlice pkBs 4 2) 0)
      ((readSlice pkBs 6 1).getD 0 0#8) with ⟨e0, e4, e6⟩
    refine ⟨by rw [e0, leBytes32_word32_exact l04],
      by rw [e4, AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)],
      by rw [e6]; rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all⟩
  have hb31 : [(readSlice pkBs 31 1).getD 0 0#8] = readSlice pkBs 31 1 := by
    rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have hs3 : s3 = (readSlice pkBs 0 4 ++ readSlice pkBs 4 2 ++ readSlice pkBs 6 1) ++ u32.drop 7 := by
    have hs1 : s1 = readSlice pkBs 0 4 ++ u32.drop 4 := by dsimp only [s1]; rw [hx26.1, writeSlice_zero_prefix, l04]
    have hs2 : s2 = readSlice pkBs 0 4 ++ ((u32.drop 4).take 2 ++ (readSlice pkBs 6 1 ++ u32.drop 7)) := by
      dsimp only [s2]; rw [hs1, hx26.2.2, AtomSep.Pure.writeSlice_append_right (by omega), l04]
      unfold writeSlice; simp [l61, List.drop_drop, List.append_assoc]
    dsimp only [s3]; rw [hs2, hx26.2.1, writeSlice_mid_exact l04 (by simp [hu, l42])]; simp [List.append_assoc]
  have hs6 : s6 = (readSlice pkBs 0 4 ++ readSlice pkBs 4 2 ++ readSlice pkBs 6 1 ++ readSlice pkBs 7 8 ++
      readSlice pkBs 15 8 ++ readSlice pkBs 23 8) ++ u32.drop 31 := by
    dsimp only [s6, s5, s4]
    rw [hs3, leBytes64_word64_exact l78, writeSlice_at_off 15 (by simp [l04, l42, l61]) (by simp [l78]),
        leBytes64_word64_exact l15, writeSlice_at_off 23 (by simp [l04, l42, l61, l78]) (by simp [l15]),
        leBytes64_word64_exact l23, writeSlice_at_off 31 (by simp [l04, l42, l61, l78, l15]) (by simp [l23])]
  rw [hs6, hb31, writeSlice_at_off 32 (by simp [l04, l42, l61, l78, l15, l23]) (by simp [l31]),
      List.drop_eq_nil_of_le (by omega : u32.length ≤ 32), List.append_nil]
  change _ = pkBs.drop 0
  conv_rhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, take_drop_step 7 8,
    take_drop_step 15 8, take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
  simp only [List.append_nil, List.append_assoc]

theorem ok_prefix9_init {u : List (BitVec 8)} (w : BitVec 64) (b : BitVec 8) (hu : u.length = 48) :
    let s := writeSlice (writeSlice u 0 (leBytes64 w)) 8 [b]
    s.length = 48 ∧ s.take 9 = leBytes64 w ++ [b] := by
  dsimp only; have hs : writeSlice (writeSlice u 0 (leBytes64 w)) 8 [b] = (leBytes64 w ++ [b]) ++ u.drop 9 := by
    rw [writeSlice_zero_prefix, show (leBytes64 w).length = 8 from rfl, writeSlice_at_off 9 (by rfl) (by rfl)]
  rw [hs]; refine ⟨by simp [hu], ?_⟩; have hl9 : (leBytes64 w ++ [b]).length = 9 := rfl; rw [← hl9, List.take_append_length]

theorem ok_prefix9_step {s patch : List (BitVec 8)} {off : Nat} {w : BitVec 64} {b : BitVec 8}
    (hs : s.length = 48 ∧ s.take 9 = leBytes64 w ++ [b]) (hoff : 9 ≤ off) (hbnd : off + patch.length ≤ 48) :
    (writeSlice s off patch).length = 48 ∧ (writeSlice s off patch).take 9 = leBytes64 w ++ [b] := by
  refine ⟨by rw [writeSlice_length (by omega)]; exact hs.1, ?_⟩; unfold writeSlice
  rw [List.append_assoc, List.take_append_of_le_length (by simp [hs.1]; omega), List.take_take, show min 9 off = 9 by omega, hs.2]

theorem pack_bool_ok_of_prefix9 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {s : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hs : s.length = 48 ∧ s.take 9 = leBytes64 resultOkNeg2Word ++ [if b then 1#8 else 0#8]) :
    ptsTo p .full s ⊢ PollReadyBoolResultOwn block p (some b) := by
  have hcat : s = leBytes64 resultOkNeg2Word ++ [if b then 1#8 else 0#8] ++ s.drop 9 := by rw [← hs.2, List.take_append_drop]
  unfold PollReadyBoolResultOwn ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ (s.drop 9)); refine pure_sepConj_intro_left ⟨hp, by simp [hs.1]⟩ ?_; conv_lhs => rw [hcat]
  rw [List.append_assoc, ptsTo_append (by simp [hs.1]), show (leBytes64 resultOkNeg2Word).length = 8 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [if b then 1#8 else 0#8]) (bs2 := s.drop 9) (by simp [hs.1]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 by bv_omega]; exact Entails.rfl

theorem u48_copy_tail9 {u : List (BitVec 8)} {n : Nat} {w8 : BitVec 64} {b : BitVec 8}
    (o1 o2 : Nat) (h1 : o1 + 9 ≤ n) (h2 : o2 + 9 ≤ o1) (hu : u.length = n) :
    let u1 := writeSlice (writeSlice u (o1 + 8) [b]) o1 (leBytes64 w8)
    let u2 := writeSlice (writeSlice u1 o2 (leBytes64 (word64OfBytesLE (readSlice u1 o1 8) 0))) (o2 + 8) [(readSlice u1 (o1 + 8) 1).getD 0 0#8]
    word64OfBytesLE (readSlice u2 o2 8) 0 = w8 ∧ (readSlice u2 (o2 + 8) 1).getD 0 0#8 = b := by
  intro u1 u2; have hwlen : (leBytes64 w8).length = 8 := rfl
  have hl0 : (writeSlice u (o1 + 8) [b]).length = n := by rw [writeSlice_length (by simp [hu]; omega)]; exact hu
  have hl1 : u1.length = n := by dsimp only [u1]; rw [writeSlice_length (by simp [hl0, hwlen]; omega)]; exact hl0
  have hr1 : readSlice u1 o1 8 = leBytes64 w8 := readSlice_writeSlice_same (by simp [hl0, hwlen]; omega)
  have hr2 : (readSlice u1 (o1 + 8) 1).getD 0 0#8 = b := by
    have ha : readSlice u1 (o1 + 8) 1 = readSlice (writeSlice u (o1 + 8) [b]) (o1 + 8) 1 :=
      readSlice_writeSlice_disjoint (bs := writeSlice u (o1 + 8) [b]) (by simp [hl0, hwlen]; omega) (by omega)
    have hb : readSlice (writeSlice u (o1 + 8) [b]) (o1 + 8) 1 = [b] := readSlice_writeSlice_same (by simp [hu]; omega)
    rw [ha, hb]; rfl
  dsimp only [u2]; rw [hr1, AtomSep.Pure.word64OfBytesLE_leBytes64, hr2]; set v := writeSlice u1 o2 (leBytes64 w8)
  have hlv : v.length = n := by dsimp only [v]; rw [writeSlice_length (by simp [hl1, hwlen]; omega)]; exact hl1
  have hv1 : readSlice v o2 8 = leBytes64 w8 := readSlice_writeSlice_same (by simp [hl1, hwlen]; omega)
  have hv2 : readSlice (writeSlice v (o2 + 8) [b]) (o2 + 8) 1 = [b] := readSlice_writeSlice_same (by simp [hlv]; omega)
  refine ⟨?_, by rw [hv2]; rfl⟩; rw [readSlice_writeSlice_disjoint (bs := v) (by simp [hlv]; omega) (by omega), hv1, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem spill7_roundtrip {uSpill q16 : List (BitVec 8)} (off : Nat) (hsp : off + 7 ≤ uSpill.length) (hq : q16.length = 16) :
    let sp1 := writeSlice (writeSlice uSpill off (leBytes32 (word32OfBytesLE (readSlice q16 9 4) 0))) (off + 3)
      (leBytes32 (word32OfBytesLE (readSlice q16 12 4) 0))
    readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 off 4) 0)) 0 3 = readSlice q16 9 3 ∧
    leBytes32 (word32OfBytesLE (readSlice sp1 (off + 3) 4) 0) = readSlice q16 12 4 := by
  dsimp only; set w9 := leBytes32 (word32OfBytesLE (readSlice q16 9 4) 0)
  set w12 := leBytes32 (word32OfBytesLE (readSlice q16 12 4) 0); set u0 := writeSlice uSpill off w9; set sp1 := writeSlice u0 (off + 3) w12
  have hl0 : u0.length = uSpill.length := writeSlice_length (by change off + 4 ≤ _; omega)
  have hl1 : sp1.length = uSpill.length := (writeSlice_length (by change (off + 3) + 4 ≤ u0.length; omega)).trans hl0
  have h12 : leBytes32 (word32OfBytesLE (readSlice sp1 (off + 3) 4) 0) = readSlice q16 12 4 := by
    have hr : readSlice sp1 (off + 3) 4 = w12 := readSlice_writeSlice_same (by change (off + 3) + 4 ≤ u0.length; omega)
    rw [hr]; dsimp only [w12]; rw [AtomSep.Pure.word32OfBytesLE_leBytes32, leBytes32_word32_exact (readSlice_length (by omega))]
  have h03 : readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 off 4) 0)) 0 3 = readSlice q16 9 3 := by
    rw [leBytes32_word32_exact (readSlice_length (by omega))]
    have hs : readSlice (readSlice sp1 off 4) 0 3 = readSlice sp1 off 3 := by unfold readSlice; simp [List.take_take]
    have hd : readSlice sp1 off 3 = readSlice u0 off 3 := readSlice_writeSlice_disjoint (bs := u0) (by change (off + 3) + 4 ≤ u0.length; omega) (by omega)
    have hs4 : readSlice u0 off 4 = readSlice q16 9 4 :=
      (readSlice_writeSlice_same (bs := uSpill) (off := off) (patch := w9) (by change off + 4 ≤ _; omega)).trans (leBytes32_word32_exact (readSlice_length (by omega)))
    have hs3 : readSlice u0 off 3 = readSlice (readSlice u0 off 4) 0 3 := by unfold readSlice; simp [List.take_take]
    rw [hs, hd, hs3, hs4]; unfold readSlice; simp [List.take_take]
  exact ⟨h03, h12⟩

/-! ## 2. `IdentityFiles::is_trusted_identity::{closure#0}` (`128i`) -/

private theorem pack_trust_bool_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {uSret : List (BitVec 8)} {b15 b40 : BitVec 8} {h13 : BitVec 16} {w41 w9 w44 : BitVec 32} {x32 x21 x22 : BitVec 64}
    (hp : p.toNat + 48 ≤ 2 ^ 64) (hu : uSret.length = 48) :
    ptsTo p .full
      (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice
        (writeSlice (writeSlice uSret 0 (leBytes64 resultOkNeg2Word)) 8 [if b then 1#8 else 0#8])
        15 [b15]) 13 (leBytes16 h13)) 32 (leBytes64 x32)) 40 [b40]) 41 (leBytes32 w41))
        9 (leBytes32 w9)) 16 (leBytes64 x21 ++ leBytes64 x22)) 44 (leBytes32 w44)) ⊢
      PollReadyBoolResultOwn block p (some b) := by
  have h := ok_prefix9_init resultOkNeg2Word (if b then 1#8 else 0#8) hu
  replace h := ok_prefix9_step (ok_prefix9_step (ok_prefix9_step h (off := 15) (patch := [b15]) (by decide) (by simp))
    (off := 13) (patch := leBytes16 h13) (by decide) (by simp)) (off := 32) (patch := leBytes64 x32) (by decide) (by simp)
  replace h := ok_prefix9_step (ok_prefix9_step (ok_prefix9_step h (off := 40) (patch := [b40]) (by decide) (by simp))
    (off := 41) (patch := leBytes32 w41) (by decide) (by simp)) (off := 9) (patch := leBytes32 w9) (by decide) (by simp)
  replace h := ok_prefix9_step (ok_prefix9_step h (off := 16) (patch := leBytes64 x21 ++ leBytes64 x22) (by decide) (by simp))
    (off := 44) (patch := leBytes32 w44) (by decide) (by simp)
  exact pack_bool_ok_of_prefix9 block p b hp h

theorem unpack_lsr8_word (w : BitVec 64) :
    [BitVec.truncate 8 w] ++ leBytes32 (BitVec.truncate 32 (w >>> 8)) ++
      leBytes16 (BitVec.truncate 16 ((w >>> 8) >>> 32)) ++ [BitVec.truncate 8 ((w >>> 8) >>> 48)] =
    leBytes64 w := by
  unfold leBytes64 leBytes32 leBytes16; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem pack_trust_spe40 {uSret u48 uSpill bsTail : List (BitVec 8)} {w0 w23 : BitVec 64}
    (hsret : uSret.length = 48) (hu48 : u48.length = 48) (hsp : uSpill.length = 8) (ht : bsTail.length = 40)
    (hw23 : BitVec.truncate 8 w23 = BitVec.truncate 8 (word64OfBytesLE (readSlice bsTail 0 8) 0)) :
    let w_head := word64OfBytesLE (readSlice bsTail 0 8) 0; let x26 := w_head >>> 8
    let x21 := word64OfBytesLE (readSlice bsTail 8 8) 0; let x22 := word64OfBytesLE (readSlice bsTail 16 8) 0
    let u48_q := writeSlice u48 32 (leBytes128 (word128OfBytesLE (readSlice bsTail 24 16) 0))
    let x8_24 := word64OfBytesLE (readSlice u48_q 32 8) 0; let b32 := (readSlice u48_q 40 1).getD 0 0#8
    let sp1 := writeSlice (writeSlice uSpill 0 (leBytes32 (word32OfBytesLE (readSlice u48_q 41 4) 0))) 3
      (leBytes32 (word32OfBytesLE (readSlice u48_q 44 4) 0))
    let u48_f := writeSlice (writeSlice (writeSlice (writeSlice u48_q 16 (leBytes64 x8_24)) 24 [b32]) 0 (leBytes64 x8_24)) 8 [b32]
    let s1 := writeSlice uSret 0 (leBytes64 w0); let s2 := writeSlice s1 8 [BitVec.truncate 8 w23]
    let s3 := writeSlice s2 15 [BitVec.truncate 8 (x26 >>> 48)]; let s4 := writeSlice s3 13 (leBytes16 (BitVec.truncate 16 (x26 >>> 32)))
    let s5 := writeSlice s4 32 (leBytes64 (word64OfBytesLE (readSlice u48_f 0 8) 0))
    let s6 := writeSlice s5 40 [(readSlice u48_f 8 1).getD 0 0#8]
    let s7 := writeSlice s6 41 (leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0))
    let s8 := writeSlice s7 9 (leBytes32 (BitVec.truncate 32 x26))
    let s9 := writeSlice s8 16 (leBytes64 x21 ++ leBytes64 x22)
    writeSlice s9 44 (leBytes32 (word32OfBytesLE (readSlice sp1 3 4) 0)) = leBytes64 w0 ++ bsTail := by
  intro w_head x26 x21 x22 u48_q x8_24 b32 sp1 u48_f s1 s2 s3 s4 s5 s6 s7 s8 s9
  let q16 := readSlice bsTail 24 16; have hql : q16.length = 16 := readSlice_length (by omega)
  have hu48_q : u48_q = u48.take 32 ++ q16 := by
    dsimp only [u48_q]; rw [leBytes128_word128_exact hql]; unfold writeSlice
    rw [List.drop_eq_nil_of_le (by omega : u48.length ≤ 32 + q16.length), List.append_nil]
  have hq_sl : ∀ k n, readSlice u48_q (32 + k) n = readSlice q16 k n := fun k n => by
    rw [hu48_q, readSlice_append_right (by simp [hu48]), show 32 + k - (u48.take 32).length = k by simp [hu48]]
  have hsp_rt : readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0)) 0 3 = readSlice q16 9 3 ∧
      leBytes32 (word32OfBytesLE (readSlice sp1 3 4) 0) = readSlice q16 12 4 := by
    dsimp only [sp1]; rw [hq_sl 9 4, hq_sl 12 4]; exact spill7_roundtrip 0 (by omega) hql
  have lq08 : (readSlice q16 0 8).length = 8 := readSlice_length (by omega); have lq81 : (readSlice q16 8 1).length = 1 := readSlice_length (by omega)
  have lq93 : (readSlice q16 9 3).length = 3 := readSlice_length (by omega); have lq12 : (readSlice q16 12 4).length = 4 := readSlice_length (by omega)
  have lb08 : (readSlice bsTail 0 8).length = 8 := readSlice_length (by omega); have lb88 : (readSlice bsTail 8 8).length = 8 := readSlice_length (by omega)
  have lb16 : (readSlice bsTail 16 8).length = 8 := readSlice_length (by omega)
  have hu48_f : leBytes64 (word64OfBytesLE (readSlice u48_f 0 8) 0) = readSlice q16 0 8 ∧
      [(readSlice u48_f 8 1).getD 0 0#8] = readSlice q16 8 1 := by
    set m := writeSlice (writeSlice u48_q 16 (leBytes64 x8_24)) 24 [b32]
    have hm_f : u48_f = (leBytes64 x8_24 ++ [b32]) ++ m.drop 9 := by
      dsimp only [u48_f]; rw [writeSlice_zero_prefix, show (leBytes64 x8_24).length = 8 from rfl, writeSlice_at_off 9 (by rfl) (by rfl)]
    have hx8 : leBytes64 x8_24 = readSlice q16 0 8 := by dsimp only [x8_24]; rw [hq_sl 0 8]; exact leBytes64_word64_exact lq08
    have hb : [b32] = readSlice q16 8 1 := by
      dsimp only [b32]; rw [hq_sl 8 1]; rcases hr : readSlice q16 8 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    refine ⟨?_, ?_⟩
    · rw [hm_f, List.append_assoc, readSlice_append_left (by simp), AtomSep.Pure.readSlice_zero_exact (by rfl),
          AtomSep.Pure.word64OfBytesLE_leBytes64, hx8]
    · rw [hm_f, List.append_assoc, readSlice_append_right (a := leBytes64 x8_24) (by simp),
          show 8 - (leBytes64 x8_24).length = 0 from rfl, readSlice_append_left (a := [b32]) (by simp)]; exact hb
  set p16 := (leBytes64 w0 ++ [BitVec.truncate 8 w23]) ++
    ((uSret.drop 9).take 4 ++ (leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++ [BitVec.truncate 8 (x26 >>> 48)]))
  have hp16 : p16.length = 16 := by dsimp only [p16]; simp [hsret]
  have hs4 : s4 = p16 ++ uSret.drop 16 := by
    have hs2 : s2 = (leBytes64 w0 ++ [BitVec.truncate 8 w23]) ++ uSret.drop 9 := by
      dsimp only [s2, s1]; rw [writeSlice_zero_prefix, show (leBytes64 w0).length = 8 from rfl, writeSlice_at_off 9 (by rfl) (by rfl)]
    have hs3 : s3 = ((leBytes64 w0 ++ [BitVec.truncate 8 w23]) ++ (uSret.drop 9).take 4) ++
        ((uSret.drop 13).take 2 ++ ([BitVec.truncate 8 (x26 >>> 48)] ++ uSret.drop 16)) := by
      dsimp only [s3]; rw [hs2, AtomSep.Pure.writeSlice_append_right (by simp),
        show 15 - (leBytes64 w0 ++ [BitVec.truncate 8 w23]).length = 6 from rfl]; unfold writeSlice
      have ht6 : (uSret.drop 9).take 6 = (uSret.drop 9).take 4 ++ (uSret.drop 13).take 2 := by
        simpa [List.take_take, List.drop_take, List.drop_drop] using (List.take_append_drop 4 ((uSret.drop 9).take 6)).symm
      rw [ht6]; simp [List.drop_drop, List.append_assoc]
    dsimp only [s4, p16]; rw [hs3, writeSlice_mid_exact (by simp [hsret]) (by simp [hsret])]; simp only [List.append_assoc]
  have hs7 : s7 = (leBytes64 w0 ++ [BitVec.truncate 8 w23]) ++ ((uSret.drop 9).take 4 ++
      ((leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++ [BitVec.truncate 8 (x26 >>> 48)]) ++
        (uSret.drop 16).take 16 ++ readSlice q16 0 8 ++ readSlice q16 8 1 ++
        leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0) ++ uSret.drop 45)) := by
    have hpre : p16 ++ uSret.drop 16 = (p16 ++ (uSret.drop 16).take 16) ++ uSret.drop 32 := by
      conv_lhs => rw [take_drop_step 16 16]
      unfold readSlice; exact (List.append_assoc p16 _ _).symm
    dsimp only [s7, s6, s5]; rw [hs4, hpre, hu48_f.1, writeSlice_at_off 40 (by simp [hp16, hsret]) (by simp [lq08]),
      hu48_f.2, writeSlice_at_off 41 (by simp [hp16, hsret, lq08]) (by simp [lq81]),
      writeSlice_at_off 45 (by simp [hp16, hsret, lq08, lq81]) (by rfl)]
    dsimp only [p16]; simp only [List.append_assoc]
  have hs8 : s8 = (leBytes64 w0 ++ readSlice bsTail 0 8) ++ ((uSret.drop 16).take 16 ++
      (readSlice q16 0 8 ++ readSlice q16 8 1 ++ leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0) ++ uSret.drop 45)) := by
    dsimp only [s8]; rw [hs7, writeSlice_mid_exact (by rfl) (by simp [hsret])]
    have hw08 : leBytes64 w0 ++ [BitVec.truncate 8 w23] ++ leBytes32 (BitVec.truncate 32 x26) ++
        (leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++ [BitVec.truncate 8 (x26 >>> 48)]) =
        leBytes64 w0 ++ readSlice bsTail 0 8 := by
      rw [hw23]; dsimp only [x26, w_head]
      have := unpack_lsr8_word (word64OfBytesLE (readSlice bsTail 0 8) 0)
      rw [leBytes64_word64_exact lb08] at this; simp only [List.append_assoc] at this ⊢; rw [this]
    simp only [← List.append_assoc] at hw08 ⊢; rw [hw08]
  rcases (⟨_, (split_len4 (AtomSep.Pure.leBytes32_length _)).trans (congrArg (· ++ _) hsp_rt.1)⟩ :
      ∃ b44, leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0) = readSlice q16 9 3 ++ [b44]) with ⟨b44, hv4⟩
  have hs9 : s9 = (leBytes64 w0 ++ readSlice bsTail 0 8 ++ readSlice bsTail 8 8 ++ readSlice bsTail 16 8 ++
      readSlice q16 0 8 ++ readSlice q16 8 1 ++ readSlice q16 9 3) ++ ([b44] ++ uSret.drop 45) := by
    dsimp only [s9, x21, x22]; rw [leBytes64_word64_exact lb88, leBytes64_word64_exact lb16, hs8,
      writeSlice_mid_exact (by simp [lb08]) (by simp [hsret, lb88, lb16]), hv4]
    simp only [List.append_assoc]
  rw [hs9, hsp_rt.2, writeSlice_end_exact (by simp [lb08, lb88, lb16, lq08, lq81, lq93]) (by simp [hsret, lq12])]
  have hq_cat : readSlice q16 0 8 ++ readSlice q16 8 1 ++ readSlice q16 9 3 ++ readSlice q16 12 4 = q16 := by
    change _ = q16.drop 0
    conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 1, take_drop_step 9 3, take_drop_step 12 4, List.drop_eq_nil_of_le (by omega : q16.length ≤ 16)]
    simp only [List.append_nil, List.append_assoc]
  have hbs_cat : readSlice bsTail 0 8 ++ (readSlice bsTail 8 8 ++ (readSlice bsTail 16 8 ++ q16)) = bsTail := by
    dsimp only [q16]; change _ = bsTail.drop 0
    conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 8, take_drop_step 16 8, take_drop_step 24 16, List.drop_eq_nil_of_le (by omega : bsTail.length ≤ 40)]
    simp only [List.append_nil]
  simp only [List.append_assoc] at hq_cat hbs_cat ⊢; rw [hq_cat, hbs_cat]

private def isTrustedIdentityPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr addrPtr namePtr keyPtr : BitVec 64) (dir : BitVec 8)
    (dqPeers dqAddr dqKey dqIdDir dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik : IdentityKey) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧ DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyBoolResultOwn m.Block sretPtr
      ((evalPeerIdentity entries chPeers nameBytes).map fun peerOpt => match peerOpt with | none => true | some known => known == ik) ∗
    BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 1#8 ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)

local macro "sync_ws " a:term "," n:term : tactic => `(tactic| refine step_ws $a $n (by sep_frame; exact Entails.rfl) (ws_len ‹_›) fun _ => ?_)

set_option maxHeartbeats 400000 in
private theorem is_trusted_step_18c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityPollAtom pl) (rbInit : MachineRegs) {r : MachineRegs} (sretPtr futPtr spF : BitVec 64)
    (stCap : Nat) {uSret u48 uSp : List (BitVec 8)} (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 192 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64) (huSret : uSret.length = 48) (hu48 : u48.length = 48)
    (huSp : uSp.length = 8) (hcs : CsAboveX27 rbInit r) (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗
      ptsTo (futPtr + 24#64) .full [0#8] ∗ ptsTo spF .full u48 ∗ ptsTo (spF + 120#64) .full uSp ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsAboveX27 rbInit rbJ →
      let s1 := writeSlice uSret 0 (leBytes64 r.x25); let s2 := writeSlice s1 8 [BitVec.truncate 8 r.x23]
      let s3 := writeSlice s2 15 [BitVec.truncate 8 (r.x26 >>> 48)]; let s4 := writeSlice s3 13 (leBytes16 (BitVec.truncate 16 (r.x26 >>> 32)))
      let s5 := writeSlice s4 32 (leBytes64 (word64OfBytesLE (readSlice u48 0 8) 0)); let s6 := writeSlice s5 40 [(readSlice u48 8 1).getD 0 0#8]
      let s7 := writeSlice s6 41 (leBytes32 (word32OfBytesLE (readSlice uSp 0 4) 0)); let s8 := writeSlice s7 9 (leBytes32 (BitVec.truncate 32 r.x26))
      let s9 := writeSlice s8 16 (leBytes64 r.x21 ++ leBytes64 r.x22); let sOut := writeSlice s9 44 (leBytes32 (word32OfBytesLE (readSlice uSp 3 4) 0))
      Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64)
        (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full sOut ∗
          ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsTo spF .full u48 ∗ ptsTo (spF + 120#64) .full uSp ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 96#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl) :
    Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x18c#64) P post := by
  have _ := hcode; have _ := hsp16; have _ := hspBnd; have _ := hsret; have _ := hfut; have _ := huSret; have _ := hu48; have _ := huSp
  refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := spF, x29 := spF + 96#64, x20 := sretPtr, x19 := futPtr } := by cases r; dsimp only at hsp hx29 hx20 hx19; subst hsp hx29 hx20 hx19; rfl
  conv in regsOwn r => rw [hr]
  sym_steps to 0x198; sync_ws sretPtr, 48; sym_steps to 0x19c; sync_ws sretPtr, 48; sym_steps to 0x1a4; sync_ws sretPtr, 48
  sym_steps to 0x1ac; sync_ws sretPtr, 48; sym_steps to 0x1b4; sync_ws sretPtr, 48; sym_steps to 0x1bc; sync_ws sretPtr, 48
  sym_steps to 0x1c4; sync_ws sretPtr, 48; sym_steps to 0x1c8; sync_ws sretPtr, 48; sym_steps to 0x1cc; sync_ws sretPtr, 48; sym_steps to 0x1d4
  rw [show ptsTo (futPtr + 24#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))] = ptsToU8 (futPtr + 24#64) .full 1#8 from rfl]
  simp only [truncate8_zeroExtend64]; sym_bind_regs rbJ
  exact Reaches.mono_pre (by sep_cancel) (hk rbJ rfl (csAboveX27_regs rbJ hcs (hx28 := hcs.10)))

private theorem is_trusted_finish_bool_18c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityPollAtom pl) (block : BitVec 64 → Nat → SepProp) (b : Bool)
    (rbInit : MachineRegs) {r : MachineRegs} (sretPtr futPtr spF : BitVec 64) (stCap : Nat) {uSret u48 uSp : List (BitVec 8)}
    (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 192 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64)
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (hcs : CsAboveX27 rbInit r)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗
      ptsTo spF .full u48 ∗ ptsTo (spF + 120#64) .full uSp ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsAboveX27 rbInit rbJ → Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ PollReadyBoolResultOwn block sretPtr (some b) ∗
        ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsToUninit spF 48 ∗ ptsToUninit (spF + 120#64) 8 ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 96#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl)
    (hx25 : r.x25 = resultOkNeg2Word := by rfl) (hw23 : BitVec.truncate 8 r.x23 = (if b then 1#8 else 0#8) := by rfl) :
    Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x18c#64) P post := by
  refine is_trusted_step_18c hcode rbInit sretPtr futPtr spF stCap hsp16 hspBnd hsret hfut huSret hu48 huSp hcs hperm (fun rbJ hspJ hcsJ => ?_) hsp hx29 hx20 hx19
  dsimp only; rw [hx25, hw23]
  exact reaches_sep_apply (pack_trust_bool_ok block sretPtr b hsret huSret) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo spF 48 (by sep_frame; exact Entails.rfl) hu48
      (reaches_forget_ptsTo (spF + 120#64) 8 (by sep_frame; exact Entails.rfl) huSp (Reaches.mono_pre (by sep_cancel) (hk rbJ hspJ hcsJ))))

set_option maxHeartbeats 400000 in
private theorem is_trusted_step_err_13c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityPollAtom pl) (block : BitVec 64 → Nat → SepProp) (rbInit : MachineRegs) {r : MachineRegs}
    (sretPtr futPtr spF : BitVec 64) (stCap : Nat) {uSret u48 uSp bsTail : List (BitVec 8)} {w0 : BitVec 64} {Hspe : SepProp}
    (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 192 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64)
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (htail : bsTail.length = 40)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn block dst .full)
    (hcs : CsAboveX27 rbInit r) (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗
      ptsTo spF .full (writeSlice u48 32 (leBytes128 (word128OfBytesLE (readSlice bsTail 24 16) 0))) ∗ ptsTo (spF + 120#64) .full uSp ∗ Hspe ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsAboveX27 rbInit rbJ → Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ PollReadyBoolResultOwn block sretPtr none ∗
        ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsToUninit spF 48 ∗ ptsToUninit (spF + 120#64) 8 ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 96#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl)
    (hx25 : r.x25 = w0 := by rfl) (hx26 : r.x26 = word64OfBytesLE (readSlice bsTail 0 8) 0 >>> 8 := by rfl)
    (hx21 : r.x21 = word64OfBytesLE (readSlice bsTail 8 8) 0 := by rfl) (hx22 : r.x22 = word64OfBytesLE (readSlice bsTail 16 8) 0 := by rfl)
    (hw23 : BitVec.truncate 8 r.x23 = BitVec.truncate 8 (word64OfBytesLE (readSlice bsTail 0 8) 0) := by rfl) :
    Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x13c#64) P post := by
  have _ := hsp16; have _ := hspBnd; refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := spF, x29 := spF + 96#64, x20 := sretPtr, x19 := futPtr } := by cases r; dsimp only at hsp hx29 hx20 hx19; subst hsp hx29 hx20 hx19; rfl
  conv in regsOwn r => rw [hr]
  sync_ws spF, 48; sym_steps to 0x150; sync_ws spF, 48; sym_steps to 0x158; sync_ws spF, 48; sync_ws (spF + 120#64), 8
  sym_steps to 0x160; sync_ws (spF + 120#64), 8; sync_ws spF, 48; sym_steps to 0x18c; sync_ws spF, 48; sym_bind_regs r18c
  refine is_trusted_step_18c hcode rbInit sretPtr futPtr spF stCap hsp16 hspBnd hsret hfut huSret ‹_› ‹_›
    (csAboveX27_regs r18c hcs (hx28 := hcs.10)) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ => ?_
  dsimp only [r18c]; simp only [truncate8_zeroExtend64]
  have hspe_eq := pack_trust_spe40 (w0 := w0) huSret hu48 huSp htail hw23; dsimp only at hspe_eq
  rw [hx25, hx26, hx21, hx22, hspe_eq, ptsTo_append (addr := sretPtr) (bs1 := leBytes64 w0) (bs2 := bsTail) (by simp [htail]),
      show (leBytes64 w0).length = 8 from rfl, show ptsTo sretPtr .full (leBytes64 w0) = ptsToU64 sretPtr .full w0 from rfl]
  exact reaches_sep_apply (hrec_spe sretPtr hsret) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo spF 48 (by sep_frame; exact Entails.rfl) (ws_len (ws_len (ws_len (ws_len (ws_len hu48)))))
      (reaches_forget_ptsTo (spF + 120#64) 8 (by sep_frame; exact Entails.rfl) (ws_len (ws_len huSp))
        (Reaches.mono_pre (by unfold PollReadyBoolResultOwn; dsimp only; sep_cancel) (hk rbJ hspJ hcsJ))))

set_option maxHeartbeats 400000 in
private theorem identity_files_is_trusted_identity_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr namePtr keyPtr : BitVec 64) (dir : BitVec 8) (dqPeers dqAddr dqKey dqIdDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (ik : IdentityKey) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollAtomSpec m sretPtr futPtr selfPtr addrPtr namePtr keyPtr dir
        dqPeers dqAddr dqKey dqIdDir dqFs entries chPeers nameBytes ik physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers isTrustedIdentityPollAtom.id 0x40; have hv64 := hpl.no_veneers isTrustedIdentityPollAtom.id 0x64
  have hvd8 := hpl.no_veneers isTrustedIdentityPollAtom.id 0xd8; have hv12c := hpl.no_veneers isTrustedIdentityPollAtom.id 0x12c
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hf_le : m.freeStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have hget_st : 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ 8608 + maxSt := Nat.le_refl _
  have _ : 96 ≤ 8608 + maxSt := by omega
  have _ : 80 ≤ 8608 + maxSt := by omega
  have _ : m.freeStackNeed ≤ 8608 + maxSt := by omega
  apply AbiCallOk.of_exact_stack; intro rb hsp_al; dsimp only [isTrustedIdentityPollAtomSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hiddir_bnd, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture32TrustOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr)]
  rw [show 8800 + maxSt = 192 + (8608 + maxSt) by omega]; sym_stack_alloc 192; rw [show 192 + (8608 + maxSt) - 192 = 8608 + maxSt by omega]
  have hspF : (rb.sp - 192#64).toNat + 192 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 192 + 192 ≤ _; omega
  have hspF16 : (rb.sp - 192#64).toNat % 16 = 0 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; change (_ - 192) % 16 = 0; omega
  have hsp48_48 : ((rb.sp - 192#64) + 48#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp48_32 : ((rb.sp - 192#64) + 48#64).toNat + 32 ≤ 2 ^ 64 := by omega
  sym_steps to 0x40
  have hsp96_split := uninit_split (rb.sp - 192#64) 48 48 96 ((rb.sp - 192#64) + 48#64)
  have hun96_8_40 : (ptsToUninit (rb.sp - 192#64) 48 ∗ ptsToUninit ((rb.sp - 192#64) + 48#64) 8 ∗ ptsToUninit ((rb.sp - 192#64) + 56#64) 40) = ptsToUninit (rb.sp - 192#64) 96 := by
    rw [← uninit_split ((rb.sp - 192#64) + 48#64) 8 40 48 ((rb.sp - 192#64) + 56#64), ← hsp96_split]
  rw [hsp96_split]
  refine reaches_materialize_uninit rb.x8 48 (by sep_frame; exact Entails.rfl) fun uSret huSret =>
    reaches_materialize_uninit (rb.sp - 192#64) 48 (by sep_frame; exact Entails.rfl) fun u48 hu48 =>
      reaches_materialize_uninit ((rb.sp - 192#64) + 120#64) 8 (by sep_frame; exact Entails.rfl) fun uSpill huSpill => ?_
  have hget_pre : ((rb.sp - 192#64) + 48#64).toNat + 48 ≤ 2 ^ 64 ∧ (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries identitiesDirBytes chPeers nameBytes ∧ DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail :=
    ⟨hsp48_48, hiddir_bnd, hnm_bnd, hvread, hphys, hslots⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 192#64) + 48#64) (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr dqPeers dqIdDir dqAddr dqFs entries identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hcs0 : CsAboveX27 rb rb_ret := csAboveX27_call ‹_› (csAboveX27_refl rb); sym_bind_regs rbAfterGet
  let p1 := physAvail - DIR_GET_PHYS; let s1 := slotsAvail - DIR_GET_SLOTS
  let jPost (res : Option Bool) : SepProp :=
    ∃ₛ rbJ : MachineRegs, ⌜rbJ.sp = rb.sp - 192#64 ∧ CsAboveX27 rb rbJ⌝ ∗ regsOwn rbJ ∗ StackBelow (rb.sp - 192#64) (8608 + maxSt) ∗
      PollReadyBoolResultOwn m.Block rb.x8 res ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗ ptsToU8 (rb.x0 + 24#64) .full 1#8 ∗
      IdentityKeyAt keyPtr dqKey ik ∗ ptsToUninit (rb.sp - 192#64) 96 ∗ ptsToUninit ((rb.sp - 192#64) + 120#64) 8 ∗ m.Heap p1 s1
  have close_j : ∀ {res : Option Bool} {S : SepProp} (rbJ : MachineRegs) (hspJ : rbJ.sp = rb.sp - 192#64) (hcs : CsAboveX27 rb rbJ)
      (hS : S ⊢ regsOwn rbJ ∗ StackBelow (rb.sp - 192#64) (8608 + maxSt) ∗ PollReadyBoolResultOwn m.Block rb.x8 res ∗
        ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗ ptsToU8 (rb.x0 + 24#64) .full 1#8 ∗ IdentityKeyAt keyPtr dqKey ik ∗
        ptsToUninit (rb.sp - 192#64) 96 ∗ ptsToUninit ((rb.sp - 192#64) + 120#64) 8 ∗ m.Heap p1 s1),
      Reaches onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64) S (fun pc' => ⌜pc' = pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64⌝ ∗ jPost res) :=
    fun rbJ hspJ hcs hS => Reaches.mono_post
      (fun _ => sepConj_mono_right _ (by refine Entails.trans ?_ (sepExists_intro _ rbJ); exact pure_sepConj_intro_left ⟨hspJ, hcs⟩ hS)) (ReachesAt.refl onExit _ _)
  have hjoin : ReachesAt onExit (pl.atomAddr isTrustedIdentityPollAtom.id + 0x44#64) (pl.atomAddr isTrustedIdentityPollAtom.id + 0x1d4#64)
      (ctx ∗ regsOwn rbAfterGet ∗ StackBelow (rb.sp - 192#64) (8608 + maxSt) ∗ ptsTo rb.x8 .full uSret ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗
        ptsTo (rb.x0 + 24#64) .full [0#8] ∗ IdentityKeyAt keyPtr dqKey ik ∗ ptsTo (rb.sp - 192#64) .full u48 ∗ ptsTo ((rb.sp - 192#64) + 120#64) .full uSpill ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) ((rb.sp - 192#64) + 48#64) .full (dirGetOpt entries identitiesDirBytes chPeers nameBytes) ∗ m.Heap p1 s1)
      (jPost ((evalPeerIdentity entries chPeers nameBytes).map fun peerOpt => match peerOpt with | none => true | some known => known == ik)) := by
    rw [evalPeerIdentity_eq]
    cases hget : dirGetOpt entries identitiesDirBytes chPeers nameBytes with
    | none =>
      dsimp only [Option.map, ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]
      refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 192#64) + 48#64) hsp48_48]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [show ptsToU64 ((rb.sp - 192#64) + 48#64) .full w0 = ptsTo ((rb.sp - 192#64) + 48#64) .full (leBytes64 w0) from rfl,
          show ((rb.sp - 192#64) + 48#64) + 8#64 = (rb.sp - 192#64) + 56#64 by bv_omega]; sym_steps to 0x50; sym_branch hbr_cmn
      · sym_steps to 0x13c; rw [readSlice16_0 bsTail 8, readSlice16_8 bsTail 8]; sym_bind_regs rCur
        refine is_trusted_step_err_13c hcode m.Block rb rb.x8 rb.x0 (rb.sp - 192#64) (8608 + maxSt) hspF16 hspF hsret hfut_bnd huSret hu48 huSpill htail_len
          hrec_spe (csAboveX27_regs rCur hcs0) (by sep_frame; exact Entails.rfl) (fun rbJ hspJ hcsJ => ?_)
          (hw23 := by dsimp only [rCur]; generalize word64OfBytesLE (readSlice bsTail 0 8) 0 = z; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, truncate8_mov32, truncate8_mov32])
        exact reaches_forget_ptsTo ((rb.sp - 192#64) + 48#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 192#64) + 56#64) 40 (by sep_frame; exact Entails.rfl) htail_len
            (reaches_sep_apply (Entails.of_eq hun96_8_40) (by sep_frame; exact Entails.rfl) (close_j rbJ hspJ hcsJ (by sep_cancel))))
      · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
    | some bs =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show ((rb.sp - 192#64) + 48#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 192#64) + 80#64 by bv_omega]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
      rw [show ((rb.sp - 192#64) + 48#64) + 8#64 = (rb.sp - 192#64) + 56#64 by bv_omega, show ((rb.sp - 192#64) + 56#64) + 8#64 = (rb.sp - 192#64) + 64#64 by bv_omega]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 192#64) + 48#64) resultOkNeg2Word (BitVec.ofNat 64 capB)),
              Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 192#64) + 64#64) bufB (BitVec.ofNat 64 bs.length))]; sym_steps to 0x54
      have hun48 : (ptsToUninit ((rb.sp - 192#64) + 48#64) 16 ∗ ptsToUninit ((rb.sp - 192#64) + 64#64) 16 ∗ ptsToUninit ((rb.sp - 192#64) + 80#64) 16) = ptsToUninit ((rb.sp - 192#64) + 48#64) 48 := by
        rw [← uninit_split ((rb.sp - 192#64) + 64#64) 16 16 32 ((rb.sp - 192#64) + 80#64), ← uninit_split ((rb.sp - 192#64) + 48#64) 16 32 48 ((rb.sp - 192#64) + 64#64)]
      refine reaches_forget_ptsTo ((rb.sp - 192#64) + 48#64) 16 (by sep_frame; exact Entails.rfl) rfl
        (reaches_forget_ptsTo ((rb.sp - 192#64) + 64#64) 16 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 192#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) hpad16
            (reaches_sep_apply (Entails.of_eq hun48) (by sep_frame; exact Entails.rfl) ?_)))
      cases bs with
      | nil =>
        dsimp only [Option.map]; sym_branch hcbz_len
        by_cases hc0 : capB = 0
        · subst hc0; simp only [↓reduceIte]; sym_steps to 0xf0; sync_ws (rb.sp - 192#64), 48; sym_steps to 0x18c; sync_ws (rb.sp - 192#64), 48; sym_bind_regs rCur
          exact is_trusted_finish_bool_18c hcode m.Block true rb rb.x8 rb.x0 (rb.sp - 192#64) (8608 + maxSt) hspF16 hspF hsret hfut_bnd huSret ‹_› huSpill
            (csAboveX27_regs rCur hcs0) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ =>
            reaches_sep_apply (Entails.of_eq hsp96_split.symm) (by sep_frame; exact Entails.rfl) (close_j rbJ hspJ hcsJ (by sep_cancel))
        · simp only [hc0, ↓reduceIte]; sym_steps to 0xc8; sym_branch hcbz_cap
          · exfalso; exact hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbz_cap))
          · refine reaches_forget_vec_data bufB capB [] hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
            sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
            have hcs1 := csAboveX27_call ‹_› hcs0; sym_steps to 0xf0; sync_ws (rb.sp - 192#64), 48; sym_steps to 0x18c; sync_ws (rb.sp - 192#64), 48; sym_bind_regs rCur
            exact is_trusted_finish_bool_18c hcode m.Block true rb rb.x8 rb.x0 (rb.sp - 192#64) (8608 + maxSt) hspF16 hspF hsret hfut_bnd huSret ‹_› huSpill
              (csAboveX27_regs rCur hcs1) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ =>
              reaches_sep_apply (Entails.of_eq hsp96_split.symm) (by sep_frame; exact Entails.rfl) (close_j rbJ hspJ hcsJ (by sep_cancel))
      | cons b0 rest =>
        have hc_ne0 : capB ≠ 0 := by dsimp at hleB; omega
        simp only [hc_ne0, ↓reduceIte]; sym_branch hcbz_len
        · exfalso; have := (ofNat64_eq_zero_iff (n := (b0 :: rest).length) (by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc ⊢; omega)).mp (by simpa using hcbz_len); simp at this
        · sym_steps to 0x64
          have _ : rest.length + 1 < 2 ^ 63 := by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc; omega
          have _ : bufB.toNat + (rest.length + 1) ≤ 2 ^ 64 := by dsimp at hleB; omega
          sym_call (hext.identity_key_decode_ok ((rb.sp - 192#64) + 48#64) bufB .full (b0 :: rest)); have hcs1 := csAboveX27_call ‹_› hcs0
          refine reaches_forget_vec_data bufB capB (b0 :: rest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
          cases hdec : decodeIdentityKey (b0 :: rest) with
          | error err =>
            dsimp only [ResultNeg2Own, Except.toOption, Option.map]
            refine Reaches.mono_pre (by sep_rw [(speOwn_to_any (block := m.Block) (err := err)).trans (headRelocatable_speAnyOwn m.Block ((rb.sp - 192#64) + 48#64) hsp48_48)]; exact Entails.rfl) ?_
            sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
            rw [show ptsToU64 ((rb.sp - 192#64) + 48#64) .full w0 = ptsTo ((rb.sp - 192#64) + 48#64) .full (leBytes64 w0) from rfl,
                show ((rb.sp - 192#64) + 48#64) + 8#64 = (rb.sp - 192#64) + 56#64 by bv_omega]; sym_steps to 0x70; sym_branch hbr_cmn2
            · sym_steps to 0x17c
              refine reaches_forget_ptsTo ((rb.sp - 192#64) + 48#64) 8 (by sep_frame; exact Entails.rfl) rfl
                (reaches_forget_ptsTo ((rb.sp - 192#64) + 56#64) 40 (by sep_frame; exact Entails.rfl) htail_len ?_); sym_branch hcbnz_cap
              · sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
                have hcs2 := csAboveX27_call ‹_› hcs1; sym_steps to 0x13c; rw [readSlice16_0 bsTail 0, readSlice16_8 bsTail 0]; sym_bind_regs rCur
                exact is_trusted_step_err_13c hcode m.Block rb rb.x8 rb.x0 (rb.sp - 192#64) (8608 + maxSt) hspF16 hspF hsret hfut_bnd huSret hu48 huSpill
                  htail_len hrec_spe (csAboveX27_regs rCur hcs2) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ =>
                  reaches_sep_apply (Entails.of_eq hun96_8_40) (by sep_frame; exact Entails.rfl) (close_j rbJ hspJ hcsJ (by sep_cancel))
              · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))
            · exfalso; simp at hbr_cmn2; exact cmn_neg2_ne hw0_ne hbr_cmn2
          | ok known =>
            dsimp only [ResultNeg2Own, Except.toOption, Option.map]; unfold IdentityKeyAt PublicKeyAt; sym_open_inv as ⟨pad8, _, _, hpad8, _⟩
            have hpk_len : known.publicKey.bytes.toList.length = 32 := known.publicKey.bytes.2
            rw [show ptsToU64 ((rb.sp - 192#64) + 48#64) .full resultOkNeg2Word = ptsTo ((rb.sp - 192#64) + 48#64) .full (leBytes64 resultOkNeg2Word) from rfl,
                show ((rb.sp - 192#64) + 48#64) + 8#64 = (rb.sp - 192#64) + 56#64 by bv_omega,
                show ((rb.sp - 192#64) + 48#64) + BitVec.ofNat 64 (8 + 32) = (rb.sp - 192#64) + 88#64 by bv_omega]
            sym_steps to 0x9c; sync_ws (rb.sp - 192#64), 48; sym_steps to 0xa4; sync_ws (rb.sp - 192#64), 48
            have hun32_16 : (ptsToUninit ((rb.sp - 192#64) + 48#64) 8 ∗ ptsToUninit ((rb.sp - 192#64) + 56#64) 32 ∗ ptsToUninit ((rb.sp - 192#64) + 88#64) 8) =
                (ptsToUninit ((rb.sp - 192#64) + 48#64) 32 ∗ ptsToUninit ((rb.sp - 192#64) + 80#64) 16) := by
              rw [← uninit_split ((rb.sp - 192#64) + 56#64) 32 8 40 ((rb.sp - 192#64) + 88#64),
                  ← uninit_split ((rb.sp - 192#64) + 48#64) 8 40 48 ((rb.sp - 192#64) + 56#64),
                  uninit_split ((rb.sp - 192#64) + 48#64) 32 16 48 ((rb.sp - 192#64) + 80#64)]
            refine reaches_forget_ptsTo ((rb.sp - 192#64) + 48#64) 8 (by sep_frame; exact Entails.rfl) rfl
              (reaches_forget_ptsTo ((rb.sp - 192#64) + 56#64) 32 (by sep_frame; exact Entails.rfl) hpk_len
                (reaches_forget_ptsTo ((rb.sp - 192#64) + 88#64) 8 (by sep_frame; exact Entails.rfl) hpad8
                  (reaches_sep_apply (Entails.of_eq hun32_16) (by sep_frame; exact Entails.rfl) ?_))); sym_branch hcbnz_cap
            · sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
              have hcs2 := csAboveX27_call ‹_› hcs1
              refine reaches_materialize_uninit ((rb.sp - 192#64) + 48#64) 32 (by sep_frame; exact Entails.rfl) fun uPk huPk => ?_
              sym_steps to 0xf0; sync_ws (rb.sp - 192#64), 48; sym_steps to 0x10c; sync_ws (rb.sp - 192#64), 48; sync_ws ((rb.sp - 192#64) + 48#64), 32
              sym_steps to 0x110; sync_ws ((rb.sp - 192#64) + 48#64), 32; sym_steps to 0x118; sync_ws ((rb.sp - 192#64) + 48#64), 32
              sym_steps to 0x120; sync_ws ((rb.sp - 192#64) + 48#64), 32; sym_steps to 0x124; sync_ws ((rb.sp - 192#64) + 48#64), 32
              sym_steps to 0x128; sync_ws ((rb.sp - 192#64) + 48#64), 32; sym_steps to 0x12c; simp only [truncate8_zeroExtend64]
              have hpk_eq := reconstruct_pk32 huPk hpk_len; dsimp only at hpk_eq
              rcases u48_copy_tail9 (w8 := word64OfBytesLE (readSlice known.publicKey.bytes.toList 23 8) 0)
                (b := (readSlice known.publicKey.bytes.toList 31 1).getD 0 0#8) 32 16 (by decide) (by decide) hu48 with ⟨hu48_w, hu48_b⟩
              rw [orr_u16_b6_32, hu48_w, hu48_b, hpk_eq]
              refine reaches_sep_apply (show ptsTo ((rb.sp - 192#64) + 48#64) .full known.publicKey.bytes.toList ⊢ PublicKeyAt ((rb.sp - 192#64) + 48#64) .full known.publicKey from
                  pure_sepConj_intro_left hsp48_32 Entails.rfl) (by sep_frame; exact Entails.rfl)
                (reaches_sep_apply (show ptsTo keyPtr dqKey ik.publicKey.bytes.toList ⊢ PublicKeyAt keyPtr dqKey ik.publicKey from
                    pure_sepConj_intro_left ‹keyPtr.toNat + 32 ≤ 2 ^ 64› Entails.rfl) (by sep_frame; exact Entails.rfl) ?_)
              sym_call (hext.public_key_eq_ok ((rb.sp - 192#64) + 48#64) keyPtr .full dqKey known.publicKey ik.publicKey)
              sym_open_inv as ⟨heq_ret⟩; have hcs3 := csAboveX27_call ‹_› hcs2; (conv in PublicKeyAt ((rb.sp - 192#64) + 48#64) _ _ => unfold PublicKeyAt); sym_open_inv as ⟨_⟩
              refine reaches_forget_ptsTo ((rb.sp - 192#64) + 48#64) 32 (by sep_frame; exact Entails.rfl) hpk_len ?_
              sym_steps to 0x18c; rw [identityKey_beq_eq]; sym_bind_regs rCur
              have hun96 : (ptsToUninit (rb.sp - 192#64) 48 ∗ ptsToUninit ((rb.sp - 192#64) + 48#64) 32 ∗ ptsToUninit ((rb.sp - 192#64) + 80#64) 16) = ptsToUninit (rb.sp - 192#64) 96 := by
                rw [← uninit_split ((rb.sp - 192#64) + 48#64) 32 16 48 ((rb.sp - 192#64) + 80#64), ← hsp96_split]
              refine is_trusted_finish_bool_18c hcode m.Block (known.publicKey == ik.publicKey) rb rb.x8 rb.x0 (rb.sp - 192#64) (8608 + maxSt)
                hspF16 hspF hsret hfut_bnd huSret ?_ huSpill (csAboveX27_regs rCur hcs3) (by sep_frame; exact Entails.rfl)
                (fun rbJ hspJ hcsJ => reaches_sep_apply (Entails.of_eq hun96) (by sep_frame; exact Entails.rfl)
                  (close_j rbJ hspJ hcsJ (by unfold IdentityKeyAt; sep_cancel)))
                (hw23 := by dsimp only [rCur]; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, truncate8_mov32, truncate8_mov32, heq_ret]; cases known.publicKey == ik.publicKey <;> rfl)
              exact ws_len (ws_len (ws_len (ws_len hu48)))
            · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))
  refine reaches_bind_framed (by unfold ptsToU8; sep_frame; exact Entails.rfl) hjoin ?_
  dsimp only [jPost]; sym_open_inv as ⟨rbJ, hspJ, hcsJ⟩
  have hrJ : rbJ = { rbJ with sp := rb.sp - 192#64 } := by cases rbJ; subst hspJ; rfl
  rw [hrJ]; sym_steps; sym_stack_free; rw [show 8608 + maxSt + 192 = 8800 + maxSt by omega]
  dsimp only [CsAboveX27] at hcsJ; rcases hcsJ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr).symm]; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

theorem poll_is_trusted_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8) (dqPeers dqAddr dqKey dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS ≤ physNeed) (hslots : DIR_GET_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.isTrustedIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dir
        dqPeers dqAddr dqKey dqFs entries chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro rb cap hsp hcap; dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; rw [dirOwn_eq, dirValidRead_iff]
  sym_open_inv as ⟨hx8, hx0, _, hsret, hself, _hnm_le, hvread, hp, hs⟩
  refine Reaches.mono_pre (by sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]; exact Entails.rfl) ?_
  sym_open_inv as ⟨namePtr, Hrest, haddr, hnm_bnd, hclose⟩; have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
  refine Reaches.mono_pre (by sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]; exact Entails.rfl) ?_; sym_open_inv as ⟨hiddir_bnd⟩
  have hcall := identity_files_is_trusted_identity_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr addrPtr namePtr keyPtr
    dir dqPeers dqAddr dqKey .discarded dqFs entries chPeers nameBytes ik physAvail slotsAvail rb cap hsp (Nat.le_trans hstack hcap)
  dsimp only [isTrustedIdentityPollAtomSpec] at hcall; refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (Reaches.frame Hrest hcall))
  · refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hiddir_bnd, hvread, by omega, by omega⟩ Entails.rfl)))))
    dsimp only [identitiesDirAtom]; sep_cancel
  · intro pc'; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpc; rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcs
    refine pure_sepConj_intro_left hpc (Entails.trans ?_ (sepExists_intro _ rb')); refine pure_sepConj_intro_left hcs ?_
    set pa' := physAvail - DIR_GET_PHYS; set sa' := slotsAvail - DIR_GET_SLOTS
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hclose)))))))
    dsimp only [identitiesDirAtom]; sep_cancel

end LibsignalBinary.Proofs.Cli.StoresIdentity3
