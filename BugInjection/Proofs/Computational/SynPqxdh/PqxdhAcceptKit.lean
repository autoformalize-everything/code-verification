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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand

/-!
# Shared `<Pqxdh as Handshake>::accept` Proof Kit (`Common.PqxdhAcceptKit`)

Shared pure bitvector, byte-slice, uninit-segment, stack-frame/params layout,
HMAC/OKM/`sret` packing, `RecipientParamsOwn`/`RustBoxSliceOwn` repacking, and
callee-saved tracking helpers used across `Bug09.PqxdhAccept`,
`PrekeyReject.Bug05Pqxdh`, and `SynPqxdh.Bug10Accept`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit

open Arm64 AtomSep
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.HKDF (hkdf hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey SignalProtocolError)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoAtom)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurveAgreementResultOwn)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractAtom hkdfExtractRawBytes
  hkdfExtractRawBytes_length hkdfExtractSpec HkdfSaltRegs HkdfSaltMem
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30 hkdf_extract_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (OptKeyPairAt HandshakeKeysAt RecipientParamsOwn
  pqxdhInfoBytes pqxdhDeriveKeys hkdfExpand_96_length)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom PqxdhAcceptResultOwn
  leBytes128_pair_of_len32 split_bytes96 simdCsEq_trans_csp reaches_split_uninit intro_ro_pqxdhInfo_of_ro)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (SimdCsEq pure_eq_emp simdCsEq_refl
  simdCsEq_v8_15 reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_symAddr_apply
  shiftAtomPl_no_veneers codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom codeAtomLoaded_of_checkTwin)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30

/-! ## 1. Pure Bitvector & Byte-Slice Helpers -/

theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hp_lt := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rcases i with _ | i
  · rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [show (p.toNat + 1) % 2 = 1 by omega]
  · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 =
    List.replicate 32 0xff#8 := by decide

theorem bit0_true_of_trunc32_eq_one {v : BitVec 64}
    (h : BitVec.truncate 32 v = 1#32) : v.getLsbD 0 = true := by
  simpa [BitVec.truncate, BitVec.getLsbD_setWidth] using congrArg (fun w : BitVec 32 => w.getLsbD 0) h

theorem split_byte_cons_16 (pad15 : List (BitVec 8)) (h15 : pad15.length = 15) :
    ∃ b1 b2 b3 b4 b5 b6 b7 tail8,
      pad15 = b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8 ∧ tail8.length = 8 := by
  rcases pad15 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail8⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp at h15)
  exact ⟨b1, b2, b3, b4, b5, b6, b7, tail8, rfl, by omega⟩

theorem split_kpk3168 {kpkSec : List (BitVec 8)} (h3168 : kpkSec.length = 3168) :
    ∃ k0 kTail, kpkSec = k0 :: kTail ∧ kTail.length = 3167 := by
  rcases kpkSec with _ | ⟨k0, kTail⟩
  · simp at h3168
  · exact ⟨k0, kTail, rfl, by simp at h3168; omega⟩

theorem split_ct1570 {ctBs : List (BitVec 8)} (h1570 : ctBs.length = 1570) :
    ∃ b0 c0 cMid cLast,
      ctBs = b0 :: c0 :: (cMid ++ [cLast]) ∧ cMid.length = 1567 ∧
      ctBs.take 1569 = b0 :: c0 :: cMid := by
  rcases ctBs with _ | ⟨b0, _ | ⟨c0, rest⟩⟩
  · simp at h1570
  · simp at h1570
  · have hrest : rest.length = 1568 := by simp at h1570; omega
    have hne : rest ≠ [] := by intro h; simp [h] at hrest
    let cMid := rest.dropLast; let cLast := rest.getLast hne
    have hcat : cMid ++ [cLast] = rest := List.dropLast_append_getLast hne
    have hmid : cMid.length = 1567 := by simp [cMid, hrest]
    refine ⟨b0, c0, cMid, cLast, by rw [hcat], hmid, ?_⟩
    rw [← hcat]; simp only [List.take_succ_cons, List.take_left' hmid]

theorem split_bytes_hd (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (tail : List (BitVec 8)) (hlt : 1 + tail.length ≤ 2 ^ 64) :
    ptsTo addr dq (b :: tail) = (ptsToU8 addr dq b ∗ ptsTo (addr + 1#64) dq tail) := by
  rw [show b :: tail = [b] ++ tail from rfl, ptsTo_append (by simpa using hlt)]; rfl

theorem pq_join_byte_hd (base off : BitVec 64) (b : BitVec 8) (tail : List (BitVec 8))
    (hlt : 1 + tail.length ≤ 2 ^ 64) :
    (ptsToU8 (base + off) .full b ∗ ptsTo (base + (off + 1#64)) .full tail) =
      ptsTo (base + off) .full (b :: tail) := by
  simpa only [BitVec.add_assoc] using (split_bytes_hd (base + off) .full b tail hlt).symm

theorem split_ct_b0_c0 (addr : BitVec 64) (dq : Dfrac) (b0 c0 : BitVec 8)
    (tail : List (BitVec 8)) (hlt : 2 + tail.length ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: c0 :: tail) =
      (ptsToU8 addr dq b0 ∗ ptsToU8 (addr + 1#64) dq c0 ∗ ptsTo (addr + 2#64) dq tail) := by
  rw [split_bytes_hd addr dq b0 (c0 :: tail) (by simp; omega),
      split_bytes_hd (addr + 1#64) dq c0 tail (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. Generic Uninit Segments, Stack-Frame Shorthand & Forgetting Combinators -/

@[expose] def pqSegSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + pqSegSum ns

@[expose] def PqUninitSegs (addr : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit addr n
  | n :: ns => ptsToUninit addr n ∗ PqUninitSegs (addr + BitVec.ofNat 64 n) ns

theorem ptsToUninit_eq_segs (addr : BitVec 64) (ns : List Nat)
    (hle : pqSegSum ns ≤ 2 ^ 64) :
    ptsToUninit addr (pqSegSum ns) = PqUninitSegs addr ns := by
  induction ns generalizing addr with
  | nil => exact ptsToUninit_zero addr
  | cons n ns ih =>
    cases ns with
    | nil => simp [pqSegSum, PqUninitSegs]
    | cons m ms =>
      have hsub : pqSegSum (m :: ms) ≤ 2 ^ 64 := by simp [pqSegSum] at hle ⊢; omega
      change ptsToUninit addr (n + pqSegSum (m :: ms)) =
        ptsToUninit addr n ∗ PqUninitSegs (addr + BitVec.ofNat 64 n) (m :: ms)
      rw [ptsToUninit_add hle, ih (addr + BitVec.ofNat 64 n) hsub]

theorem reaches_bupd_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hb : A ⊢ |==> B) (hpre : P ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hpre (Entails.trans (sepConj_mono_left _ hb)
    (bupd_frame_r _ _))) hk

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr n hk)

theorem pq_ptsTo_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen; exact ptsTo_uninit_of_full addr bs

theorem pq_u64_uninit (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  pq_ptsTo_uninit (AtomSep.Pure.leBytes64_length w)

theorem pq_u128_uninit (addr : BitVec 64) (w : BitVec 128) :
    ptsTo addr .full (leBytes128 w) ⊢ |==> ptsToUninit addr 16 :=
  pq_ptsTo_uninit (AtomSep.Pure.leBytes128_length w)

theorem pq_qpair_uninit (addr : BitVec 64) (a b : BitVec 128) :
    ptsTo addr .full (leBytes128 a ++ leBytes128 b) ⊢ |==> ptsToUninit addr 32 :=
  pq_ptsTo_uninit (by simp [AtomSep.Pure.leBytes128_length])

theorem pq_u64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  dsimp only [ptsToU64]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]

theorem pq_forget_dh24_split (addr : BitVec 64) (w0 : BitVec 64) (bs16 : List (BitVec 8))
    (h16 : bs16.length = 16) :
    (ptsToU64 addr .full w0 ∗ ptsTo (addr + 8#64) .full bs16) ⊢ |==> ptsToUninit addr 24 := by
  sep_rw [pq_u64_uninit addr w0, pq_ptsTo_uninit h16]
  have h := ptsToUninit_eq_segs addr [8, 16] (by decide)
  simp only [pqSegSum, PqUninitSegs] at h
  exact Entails.trans (by rw [h]; sep_cancel) (bupd_intro _)

theorem pq_sec_merge_192 (secPtr : BitVec 64) (secPre : List (BitVec 8)) (hle : secPre.length ≤ 192) :
    (ptsTo secPtr .full secPre ∗
      ptsToUninit (secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ⊢
    |==> ptsToUninit secPtr 192 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full secPtr secPre))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  conv_rhs => rw [show (192 : Nat) = secPre.length + (192 - secPre.length) by omega,
                  ptsToUninit_add (by omega)]
  exact Entails.rfl

theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16 ∗ ptsToUninit (addr + 96#64) 16 ∗
        ptsToUninit (addr + 112#64) 16 ∗ ptsToUninit (addr + 128#64) 16) := by
  simpa [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs addr [16, 16, 16, 16, 16, 16, 16, 16, 16] (by decide)

theorem split_uninit96_6 (addr : BitVec 64) :
    ptsToUninit addr 96 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16) := by
  simpa [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs addr [16, 16, 16, 16, 16, 16] (by decide)

theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗ ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗ ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗ ptsToUninit (sretPtr + 100#64) 4) := by
  simpa [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs sretPtr [4, 16, 16, 16, 16, 16, 16, 4] (by decide)

theorem split_sret104_err (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗
        ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 48) := by
  simpa [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs sretPtr [4, 4, 16, 8, 24, 48] (by decide)

theorem pq_forget_u64_3 (addr : BitVec 64) (a b c : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗
      ptsToU64 (addr + 16#64) .full c) ⊢ |==> ptsToUninit addr 24 := by
  sep_rw [pq_u64_uninit addr a, pq_u64_uninit (addr + 8#64) b, pq_u64_uninit (addr + 16#64) c]
  have h := ptsToUninit_eq_segs addr [8, 8, 8] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at h
  exact Entails.trans (by rw [h]; sep_cancel) (bupd_intro _)

theorem pq_forget_dh24_off (base off dhPtr : BitVec 64) :
    (ptsToU64 (base + off) .full 0#64 ∗ ptsToU64 (base + (off + 8#64)) .full dhPtr ∗
      ptsToU64 (base + (off + 16#64)) .full 32#64) ⊢ |==> ptsToUninit (base + off) 24 := by
  simpa only [BitVec.add_assoc] using pq_forget_u64_3 (base + off) 0#64 dhPtr 32#64

theorem pq_forget_ss32_merge96 (addr : BitVec 64) (w0 w1 : BitVec 128) :
    (ptsTo addr .full (leBytes128 w0) ∗ ptsTo (addr + 16#64) .full (leBytes128 w1) ∗
      ptsToUninit (addr + 32#64) 64) ⊢ |==> ptsToUninit addr 96 := by
  sep_rw [pq_u128_uninit addr w0, pq_u128_uninit (addr + 16#64) w1]
  have h := ptsToUninit_eq_segs addr [16, 16, 64] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at h
  exact Entails.trans (by rw [h]; sep_cancel) (bupd_intro _)

theorem pq_forget_6x16 (addr : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 128) :
    (ptsTo addr .full (leBytes128 w0) ∗ ptsTo (addr + 16#64) .full (leBytes128 w1) ∗
      ptsTo (addr + 32#64) .full (leBytes128 w2) ∗ ptsTo (addr + 48#64) .full (leBytes128 w3) ∗
      ptsTo (addr + 64#64) .full (leBytes128 w4) ∗ ptsTo (addr + 80#64) .full (leBytes128 w5)) ⊢
    |==> ptsToUninit addr 96 := by
  sep_rw [pq_u128_uninit addr w0, pq_u128_uninit (addr + 16#64) w1,
          pq_u128_uninit (addr + 32#64) w2, pq_u128_uninit (addr + 48#64) w3,
          pq_u128_uninit (addr + 64#64) w4, pq_u128_uninit (addr + 80#64) w5]
  exact Entails.trans (by rw [split_uninit96_6 addr]; sep_cancel) (bupd_intro _)

abbrev PqHmac9 (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
  ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
  ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
  ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
  ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
  ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
  ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
  ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
  ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))

abbrev PqSaved80Pairs (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 0x1310#64) .full (leBytes64 rb0.x28) ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
  ptsTo (sp + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev PqVecHdr (sp secPtr len : BitVec 64) : SepProp :=
  ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
  ptsToU64 (sp + 16#64) .full secPtr ∗ ptsToU64 (sp + 24#64) .full len

theorem pq_forget_saved80_pairs (sp : BitVec 64) (rb0 : MachineRegs) :
    PqSaved80Pairs sp rb0 ⊢ |==> ptsToUninit (sp + 0x1300#64) 80 := by
  dsimp only [PqSaved80Pairs]
  have h16 : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := fun _ _ => by
    simp [AtomSep.Pure.leBytes64_length]
  sep_rw [pq_ptsTo_uninit (h16 rb0.x29 rb0.x30),
          pq_ptsTo_uninit (AtomSep.Pure.leBytes64_length rb0.x28),
          pq_ptsTo_uninit (h16 rb0.x24 rb0.x23), pq_ptsTo_uninit (h16 rb0.x22 rb0.x21),
          pq_ptsTo_uninit (h16 rb0.x20 rb0.x19)]
  have h := ptsToUninit_eq_segs (sp + 0x1300#64) [16, 8, 8, 16, 16, 16] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at h
  exact Entails.trans (by rw [h]; sep_cancel) (bupd_intro _)

theorem pq_forget_frame4864 (sp secBuf secLen : BitVec 64) :
    (ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
      ptsToU64 (sp + 16#64) .full secBuf ∗ ptsToU64 (sp + 24#64) .full secLen ∗
      ptsToUninit (sp + 0x20#64) 176 ∗ ptsToUninit (sp + 0xd0#64) 2992 ∗
      ptsToUninit (sp + 0xc80#64) 144 ∗ ptsToUninit (sp + 0xd10#64) 1424 ∗
      ptsToUninit (sp + 0x12a0#64) 96) ⊢ |==> ptsToUninit sp 4864 := by
  have hf := pq_forget_u64_3 (sp + 8#64) 192#64 secBuf secLen
  have hm := ptsToUninit_eq_segs sp [8, 24, 176, 2992, 144, 1424, 96] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hf hm
  sep_rw [hf]; exact Entails.trans (by rw [hm]; sep_cancel) (bupd_intro _)

theorem pq_forget_saved80_merge4944 (sp : BitVec 64) (rb0 : MachineRegs) :
    (ptsToUninit sp 4864 ∗ PqSaved80Pairs sp rb0) ⊢ |==> ptsToUninit sp 4944 := by
  sep_rw [pq_forget_saved80_pairs sp rb0]
  have hm := ptsToUninit_eq_segs sp [4864, 80] (by decide)
  simp only [pqSegSum, PqUninitSegs] at hm
  exact Entails.trans (by rw [hm]; sep_cancel) (bupd_intro _)

/-! ## 3. HMAC / OKM / `sret` / Secrets-Buffer Packing Helpers -/

theorem split_bytes32_qpair (addr : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs =>
    rw [← leBytes128_pair_of_len32 h32,
        ptsTo_append (addr := addr) (by simp [AtomSep.Pure.leBytes128_length]),
        AtomSep.Pure.leBytes128_length]

theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 144) :
    ptsTo addr .full bs = PqHmac9 addr bs := by
  dsimp only [PqHmac9]
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  repeat rw [ptsTo_append (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_hmac144_5 (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full
          (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full
          (leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full
          (leBytes128 (word128OfBytesLE bs 80) ++ leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full
          (leBytes128 (word128OfBytesLE bs 112) ++ leBytes128 (word128OfBytesLE bs 128))) := by
  rw [split_hmac144_9_single addr bs hlen]
  dsimp only [PqHmac9]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  repeat rw [ptsTo_append (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_hmac144_at (F : ShaCompress) (addr : BitVec 64) (prk bufPad : List (BitVec 8))
    (hal4 : addr.toNat % 4 = 0) (hbnd : addr.toNat + 144 ≤ 2 ^ 64) (hpad : bufPad.length = 63) :
    PqHmac9 addr (hmacSha256Bytes F prk [] bufPad) ⊢ HmacSha256At F addr .full prk [] := by
  dsimp only [HmacSha256At]
  refine Entails.trans ?_ (sepExists_intro _ bufPad)
  rw [split_hmac144_9_single addr _ (hmacSha256Bytes_length F prk [] bufPad hpad)]
  exact pure_sepConj_intro_left ⟨hal4, hbnd, hpad⟩ Entails.rfl

theorem forget_hmacAt_entails (F : ShaCompress) (addr : BitVec 64) (prk : List (BitVec 8)) :
    HmacSha256At F addr .full prk [] ⊢ |==> ptsToUninit addr 144 :=
  sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, _, hbp⟩ =>
    pq_ptsTo_uninit (hmacSha256Bytes_length F prk [] bp hbp)

theorem pq_forget_hmac5_reorg (sp : BitVec 64) (infoAddr infoLen : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 128) :
    (ptsToU64 (sp + 0x20#64) .full infoAddr ∗ ptsToU64 (sp + 0x28#64) .full infoLen ∗
      ptsToUninit (sp + 0x30#64) 16 ∗ ptsTo (sp + 0x40#64) .full (leBytes128 w0) ∗
      ptsTo (sp + 0x50#64) .full (leBytes128 w1 ++ leBytes128 w2) ∗
      ptsTo (sp + 0x70#64) .full (leBytes128 w3 ++ leBytes128 w4) ∗
      ptsTo (sp + 0x90#64) .full (leBytes128 w5 ++ leBytes128 w6) ∗
      ptsTo (sp + 0xb0#64) .full (leBytes128 w7 ++ leBytes128 w8)) ⊢
    |==> (ptsToUninit (sp + 0x20#64) 32 ∗ ptsToUninit (sp + 0x40#64) 32 ∗
      ptsToUninit (sp + 0x60#64) 32 ∗ ptsToUninit (sp + 0x80#64) 80) := by
  sep_rw [pq_u64_uninit (sp + 0x20#64) infoAddr, pq_u64_uninit (sp + 0x28#64) infoLen,
          pq_u128_uninit (sp + 0x40#64) w0, pq_qpair_uninit (sp + 0x50#64) w1 w2,
          pq_qpair_uninit (sp + 0x70#64) w3 w4, pq_qpair_uninit (sp + 0x90#64) w5 w6,
          pq_qpair_uninit (sp + 0xb0#64) w7 w8]
  have h1 := ptsToUninit_eq_segs (sp + 0x20#64) [8, 8, 16, 16, 32, 32, 32, 32] (by decide)
  have h2 := ptsToUninit_eq_segs (sp + 0x20#64) [32, 32, 32, 80] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  exact Entails.trans (by rw [← h2, h1]; sep_cancel) (bupd_intro _)

theorem pq_regroup_ck_pq (addr : BitVec 64) (ck0 ck1 pq0 pq1 : BitVec 128) :
    (ptsTo addr .full (leBytes128 ck0 ++ leBytes128 ck1) ∗
      ptsTo (addr + 32#64) .full (leBytes128 pq0 ++ leBytes128 pq1)) ⊢
    (ptsTo addr .full (leBytes128 ck0) ∗
      ptsTo (addr + 16#64) .full (leBytes128 ck1 ++ leBytes128 pq0) ∗
      ptsTo (addr + 48#64) .full (leBytes128 pq1)) := by
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  repeat rw [ptsTo_append (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; exact Entails.rfl

theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have h1 : (okm.take 32).length = 32 := by simp [hokm96]
  have h2 : ((okm.drop 32).take 32).length = 32 := by simp [hokm96]
  have h3 : ((okm.drop 64).take 32).length = 32 := by simp [hokm96]
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32) (by simp [h1, h2, h3]), h1,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by simp [h2, h3]), h2,
        split_bytes32_qpair _ _ h1, split_bytes32_qpair _ _ h2, split_bytes32_qpair _ _ h3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_sret_ok (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (F : ShaCompress) (secrets okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtractRawBytes F none secrets) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) := by
  subst hokm
  set okm := hkdfExpand F (hkdfExtractRawBytes F none secrets) pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F _ pqxdhInfoBytes
  have h1 : (okm.take 32).length = 32 := by simp [hokm96]
  have h2 : ((okm.drop 32).take 32).length = 32 := by simp [hokm96]
  have h3 : ((okm.drop 64).take 32).length = 32 := by simp [hokm96]
  dsimp only [PqxdhAcceptResultOwn, pqxdhDeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
  rw [show CryptoGames.HKDF.hkdfExtract F none secrets = hkdfExtractRawBytes F none secrets from rfl,
      keyToBytes32_bytesToKey32 h2, pure_eq_emp hsret104, emp_sepConj,
      pure_eq_emp (⟨by bv_omega, h1, h3⟩ :
        (sretPtr + 4#64).toNat + 100 ≤ 2 ^ 64 ∧ (okm.take 32).length = 32 ∧
          ((okm.drop 64).take 32).length = 32), emp_sepConj,
      pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
      split_bytes32_qpair (sretPtr + 4#64) (okm.take 32) h1,
      split_bytes32_qpair ((sretPtr + 4#64) + 0x20#64) ((okm.drop 64).take 32) h3,
      split_bytes32_qpair ((sretPtr + 4#64) + 0x40#64) ((okm.drop 32).take 32) h2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel

theorem pack_sret_err_copy {block : BitVec 64 → Nat → SepProp}
    {sretPtr w1 w2 : BitVec 64} {tag : Nat} {err : SignalProtocolError}
    {pad4 pay24 tail48 : List (BitVec 8)}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ pl40, pl40.length = 40 → SpeMatchesModel (.copy tag pl40) err)
    (hpad4 : pad4.length = 4) (hpay24 : pay24.length = 24) (htail48 : tail48.length = 48) :
    (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2) ∗
      ptsTo (sretPtr + 32#64) .full pay24 ∗ ptsTo (sretPtr + 56#64) .full tail48) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error err) := by
  let pl40 : List (BitVec 8) := leBytes64 w1 ++ leBytes64 w2 ++ pay24
  have hpl40 : pl40.length = 40 := by simp [pl40, AtomSep.Pure.leBytes64_length, hpay24]
  have hpts :
      (ptsToU64 (sretPtr + 16#64) .full w1 ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w2) ∗
        ptsTo (sretPtr + 32#64) .full pay24) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full pl40 := by
    dsimp only [pl40, ptsToU64]
    rw [List.append_assoc,
        ptsTo_append (by simp [AtomSep.Pure.leBytes64_length, hpay24]), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp [AtomSep.Pure.leBytes64_length, hpay24]), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← pq_u64_pair_eq (sretPtr + 8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorValOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  rw [pure_eq_emp ⟨hsret104, hpad4, htail48⟩, emp_sepConj]
  sep_frame
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag pl40))
  dsimp only
  rw [pure_eq_emp (hmatch pl40 hpl40), emp_sepConj,
      pure_eq_emp ⟨by bv_omega, hcopy, hpl40⟩, emp_sepConj, ← hpts]
  sep_perm

theorem append_sec32 (secPtr : BitVec 64) (pre dh : List (BitVec 8)) (n : Nat)
    (hpre : pre.length = n) (hdh : dh.length = 32) (hsum : n + 32 ≤ 2 ^ 64) :
    (ptsTo secPtr .full pre ∗ ptsTo (secPtr + BitVec.ofNat 64 n) .full dh) ⊢
    ptsTo secPtr .full (pre ++ dh) := by
  rw [← hpre, ptsTo_append (by omega)]; exact Entails.rfl

theorem pq_append_qpair32 (secPtr : BitVec 64) (pre ss : List (BitVec 8)) (n : Nat)
    (hpre : pre.length = n) (hss : ss.length = 32) (hsum : n + 32 ≤ 2 ^ 64) :
    (ptsTo secPtr .full pre ∗
      ptsTo (secPtr + BitVec.ofNat 64 n) .full
        (leBytes128 (word128OfBytesLE ss 0) ++ leBytes128 (word128OfBytesLE ss 16))) ⊢
    ptsTo secPtr .full (pre ++ ss) := by
  rw [leBytes128_pair_of_len32 hss]; exact append_sec32 secPtr pre ss n hpre hss hsum

theorem merge_sec128 (secBuf : BitVec 64) (dh1 dh2 dh3 : List (BitVec 8))
    (h1 : dh1.length = 32) (h2 : dh2.length = 32) (h3 : dh3.length = 32) :
    (ptsTo secBuf .full
        (leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
          leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 32#64) .full dh1 ∗ ptsTo (secBuf + 64#64) .full dh2 ∗
      ptsTo (secBuf + 96#64) .full dh3) ⊢
    ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
  rw [ff32_eq_qpair]
  sep_rw [append_sec32 secBuf (List.replicate 32 0xff#8) dh1 32 (by decide) h1 (by decide),
    append_sec32 secBuf (List.replicate 32 0xff#8 ++ dh1) dh2 64 (by simp [h1]) h2 (by decide),
    append_sec32 secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2) dh3 96 (by simp [h1, h2]) h3 (by decide)]
  exact Entails.rfl

theorem merge_sec128_split (secBuf : BitVec 64) (dh1 dh2 dh3 : List (BitVec 8))
    (h1 : dh1.length = 32) (h2 : dh2.length = 32) (h3 : dh3.length = 32) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 32#64) .full dh1 ∗ ptsTo (secBuf + 64#64) .full dh2 ∗
      ptsTo (secBuf + 96#64) .full dh3) ⊢
    ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
  have h0 :
      (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) =
      ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        leBytes128 0xffffffffffffffffffffffffffffffff#128) := by
    rw [ptsTo_append (addr := secBuf) (by decide)]; rfl
  sep_rw [h0]; exact merge_sec128 secBuf dh1 dh2 dh3 h1 h2 h3

/-! ## 4. `RustBoxSliceOwn`, `KemKeyPairOwn`, & `RecipientParamsOwn` Helpers -/

abbrev PqParamsKeysAt (paramsPtr : BitVec 64) (dqP : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey) : SepProp :=
  IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
  PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
  PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
  IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗ PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk

abbrev PqParamsTailAt (paramsPtr ctBoxPtr : BitVec 64) (dqP : Dfrac)
    (selfSess : Bool) (pad6 : List (BitVec 8)) : SepProp :=
  ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
  ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
  ptsTo (paramsPtr + 0x12a#64) dqP pad6

theorem pack_rustBoxSlice {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} (dq : Dfrac) {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hlt63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp
       else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp)) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hlt63, hne, hbnd⟩ Entails.rfl

theorem pack_rustBoxSlice_nz {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) (hnz : n ≠ 0)
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hlt63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr dq bs ∗ (if dq = .full then block bufPtr n else emp)) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  subst hlen
  refine Entails.trans ?_ (pack_rustBoxSlice dq hhdr hlt63 hne hbnd)
  simp only [hnz, ↓reduceIte]; sep_perm

theorem unpack_rustBoxSlice_nz {block : BitVec 64 → Nat → SepProp}
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) (hnz : n ≠ 0) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      (∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ n < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq bufPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 n) ∗
        ptsTo bufPtr dq bs ∗ (if dq = .full then block bufPtr n else emp)) := by
  dsimp only [RustBoxSliceOwn]; rw [hlen]; simp only [hnz, ↓reduceIte]; exact Entails.rfl

theorem pack_kemKeyPair {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} (dq : Dfrac) {ek dk : List (BitVec 8)}
    (h32 : ptr.toNat + 32 ≤ 2 ^ 64) (hek : ek.length = 1568) (hdk : dk.length = 3168) :
    (RustBoxSliceOwn block ptr dq ek ∗ RustBoxSliceOwn block (ptr + 16#64) dq dk) ⊢
    KemKeyPairOwn block ptr dq ek dk :=
  pure_sepConj_intro_left ⟨h32, hek, hdk⟩ Entails.rfl

theorem repack_recipientParams {block : BitVec 64 → Nat → SepProp}
    {paramsPtr ctBoxPtr : BitVec 64} {dqP : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec pad6 : List (BitVec 8)} {ourOpkKp : Option KeyPair} {selfSess : Bool}
    (hp304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6) :
    (PqParamsKeysAt paramsPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk ∗
      KemKeyPairOwn block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
      PqParamsTailAt paramsPtr ctBoxPtr dqP selfSess pad6) ⊢
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, PqParamsKeysAt, PqParamsTailAt]
  refine Entails.trans ?_ (sepExists_intro _ pad6)
  refine pure_sepConj_intro_left ⟨hp304, hpad6⟩ ?_
  rw [pure_eq_emp (by bv_omega : paramsPtr.toNat + 64 ≤ 2 ^ 64), emp_sepConj,
      pure_eq_emp (by bv_omega : (paramsPtr + 0x40#64).toNat + 64 ≤ 2 ^ 64), emp_sepConj,
      show (paramsPtr + 0x40#64) + 0x20#64 = paramsPtr + 0x60#64 by bv_omega]
  sep_perm

theorem repack_recipientParams_none {block : BitVec 64 → Nat → SepProp}
    {paramsPtr ctBoxPtr : BitVec 64} {dqP : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec tail64 pad6 : List (BitVec 8)} {selfSess : Bool}
    (hp304 : paramsPtr.toNat + 304 ≤ 2 ^ 64)
    (htail64 : tail64.length = 64) (hpad6 : pad6.length = 6) :
    (PqParamsKeysAt paramsPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk ∗
      KemKeyPairOwn block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64 ∗
      PqParamsTailAt paramsPtr ctBoxPtr dqP selfSess pad6) ⊢
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none selfSess := by
  refine Entails.trans ?_ (repack_recipientParams hp304 hpad6)
  dsimp only [OptKeyPairAt]; sep_frame
  refine Entails.trans ?_ (sepExists_intro _ tail64)
  exact pure_sepConj_intro_left ⟨by bv_omega, htail64⟩ Entails.rfl

theorem repack_recipientParams_some {block : BitVec 64 → Nat → SepProp}
    {paramsPtr ctBoxPtr : BitVec 64} {dqP : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec pad6 : List (BitVec 8)} {opk : KeyPair} {selfSess : Bool}
    (hp304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6) :
    (PqParamsKeysAt paramsPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk ∗
      KemKeyPairOwn block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      ptsToU8 (paramsPtr + 0xe8#64) dqP 1#8 ∗ PublicKeyAt (paramsPtr + 0xe9#64) dqP opk.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x109#64) dqP opk.privateKey ∗
      PqParamsTailAt paramsPtr ctBoxPtr dqP selfSess pad6) ⊢
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (some opk) selfSess := by
  refine Entails.trans ?_ (repack_recipientParams hp304 hpad6)
  dsimp only [OptKeyPairAt, KeyPairAt]
  rw [pure_eq_emp (by bv_omega : (paramsPtr + 0xe8#64).toNat + 65 ≤ 2 ^ 64), emp_sepConj,
      pure_eq_emp (by bv_omega : ((paramsPtr + 0xe8#64) + 1#64).toNat + 64 ≤ 2 ^ 64), emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-! ## 5. Callee-Saved, Register & `AbiCallOk` Helpers -/

abbrev HighCsEq (rb0 rb : MachineRegs) : Prop :=
  rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ SimdCsEq rb0 rb

theorem simdCsEq_trans {rb0 rb1 rb1' rb2 : MachineRegs}
    (h1 : SimdCsEq rb0 rb1) (h2 : SimdCsEq rb1' rb2)
    (h8 : rb1'.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb1'.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb1'.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb1'.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb1'.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb1'.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb1'.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb1'.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCsEq rb0 rb2 :=
  ⟨by rw [h2.1, h8, h1.1], by rw [h2.2.1, h9, h1.2.1],
   by rw [h2.2.2.1, h10, h1.2.2.1], by rw [h2.2.2.2.1, h11, h1.2.2.2.1],
   by rw [h2.2.2.2.2.1, h12, h1.2.2.2.2.1], by rw [h2.2.2.2.2.2.1, h13, h1.2.2.2.2.2.1],
   by rw [h2.2.2.2.2.2.2.1, h14, h1.2.2.2.2.2.2.1],
   by rw [h2.2.2.2.2.2.2.2, h15, h1.2.2.2.2.2.2.2]⟩

theorem highCsEq_of_simd {rb0 rb1 rb2' rb2 : MachineRegs}
    (h1 : HighCsEq rb0 rb1) (hsimd : SimdCsEq rb0 rb2')
    (h25 : rb2.x25 = rb1.x25 := by rfl) (h26 : rb2.x26 = rb1.x26 := by rfl)
    (h27 : rb2.x27 = rb1.x27 := by rfl)
    (h8 : rb2.simd.v8 = rb2'.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb2'.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb2'.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb2'.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb2'.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb2'.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb2'.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb2'.simd.v15 := by rfl) :
    HighCsEq rb0 rb2 :=
  ⟨h25.trans h1.1, h26.trans h1.2.1, h27.trans h1.2.2.1,
   simdCsEq_v8_15 hsimd h8 h9 h10 h11 h12 h13 h14 h15⟩

theorem highCsEq_simd_v8_15 {rb0 rb1 rb2 : MachineRegs} (h : HighCsEq rb0 rb1)
    (h25 : rb2.x25 = rb1.x25 := by rfl) (h26 : rb2.x26 = rb1.x26 := by rfl)
    (h27 : rb2.x27 = rb1.x27 := by rfl)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    HighCsEq rb0 rb2 :=
  highCsEq_of_simd h h.2.2.2 h25 h26 h27 h8 h9 h10 h11 h12 h13 h14 h15

theorem pq_regs_eq (r r' : MachineRegs)
    (h0 : r.x0 = r'.x0 := by rfl) (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl)
    (h8 : r.x8 = r'.x8 := by rfl) (h9 : r.x9 = r'.x9 := by rfl)
    (h19 : r.x19 = r'.x19 := by rfl) (h20 : r.x20 = r'.x20 := by rfl)
    (h21 : r.x21 = r'.x21 := by rfl) (h22 : r.x22 = r'.x22 := by rfl)
    (h23 : r.x23 = r'.x23 := by rfl) (h24 : r.x24 = r'.x24 := by rfl)
    (h25 : r.x25 = r'.x25 := by rfl) (h26 : r.x26 = r'.x26 := by rfl)
    (h27 : r.x27 = r'.x27 := by rfl) (h29 : r.x29 = r'.x29 := by rfl)
    (hsp : r.sp = r'.sp := by rfl)
    (h3 : r.x3 = r'.x3 := by rfl) (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl)
    (h6 : r.x6 = r'.x6 := by rfl) (h7 : r.x7 = r'.x7 := by rfl) (h10 : r.x10 = r'.x10 := by rfl)
    (h11 : r.x11 = r'.x11 := by rfl) (h12 : r.x12 = r'.x12 := by rfl)
    (h13 : r.x13 = r'.x13 := by rfl) (h14 : r.x14 = r'.x14 := by rfl)
    (h15 : r.x15 = r'.x15 := by rfl) (h16 : r.x16 = r'.x16 := by rfl)
    (h17 : r.x17 = r'.x17 := by rfl) (h18 : r.x18 = r'.x18 := by rfl)
    (h28 : r.x28 = r'.x28 := by rfl) (h30 : r.x30 = r'.x30 := by rfl)
    (hp : r.pstate = r'.pstate := by rfl) (hf : r.fpsr = r'.fpsr := by rfl)
    (hs : r.simd = r'.simd := by rfl) : regsOwn r = regsOwn r' := by
  cases r; cases r'; dsimp only at *; subst_vars; rfl

theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit addr ctx spec :=
  AbiCallOk.of_exact_stack fun rb hsp =>
    Reaches.mono_pre
      (Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) Entails.rfl)
        (by dsimp only; sep_perm))
      (h rb spec.stackNeed hsp (Nat.le_refl _))

theorem pq_post_mono {onExit : ProcessOutcome → Prop} {pc x30 : BitVec 64}
    {P : SepProp} {Q1 Q2 : MachineRegs → SepProp}
    (h : ∀ rb', Q1 rb' ⊢ Q2 rb')
    (hr : Reaches onExit pc P (fun pc' => ⌜pc' = x30⌝ ∗ ∃ₛ rb', Q1 rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = x30⌝ ∗ ∃ₛ rb', Q2 rb') :=
  Reaches.mono_post
    (fun _ => pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc (sepExists_mono h)) hr

theorem pq_post_repack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb0 : MachineRegs} {stk : Nat} {P R : SepProp} {B : Nat → Nat → Prop}
    {A1 A2 : Nat → Nat → SepProp}
    (h : ∀ pa sa, A1 pa sa ⊢ A2 pa sa)
    (hr : Reaches onExit pc P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp stk ∗ ∃ₛ pa sa : Nat, ⌜B pa sa⌝ ∗ R ∗ A1 pa sa)) :
    Reaches onExit pc P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp stk ∗ ∃ₛ pa sa : Nat, ⌜B pa sa⌝ ∗ R ∗ A2 pa sa) :=
  pq_post_mono (fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_mono fun pa => sepExists_mono fun sa =>
      sepConj_mono_right _ (sepConj_mono_right _ (h pa sa)))))) hr

theorem unpack_curveAgr_ok {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa : Nat} (ptr : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (h : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa ptr sk pk ⊢
      ∃ₛ dhPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ (ptr + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full dhPtr ∗
        ptsToU64 (ptr + 16#64) .full 32#64 ∗
        ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗
        heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun h24 => ?_
  have hlen : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref _ _).toList_length
  dsimp only [RustBoxSliceOwn]; rw [hlen]; simp only [show ¬(32 = 0) by decide, ↓reduceIte]
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun dhPtr => ?_
  refine Entails.trans ?_ (sepExists_intro _ dhPtr)
  rw [show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega,
      ← sepConj_assoc, sepConj_comm (ptsToU64 ptr .full 0#64), sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h16, _, hne, hbnd⟩ => ?_
  exact pure_sepConj_intro_left ⟨h24, h16, hne, hbnd⟩ (by sep_perm)

/-! ## 6. Shared 300-Byte `hkdf::extract` + `hkdf::expand_multi_info` + `sret` Sub-Atom -/

/-- Closed stock 300-byte (`0x12c`) `hkdf::extract` -> `hkdf::expand_multi_info` -> `sret`
window carved from stock `pqxdhAcceptAtom[0x404..0x530]`. -/
@[expose] def pqxdhExtractExpandStockAtom : CodeAtom :=
  carveSubAtom pqxdhAcceptAtom "__pqxdh_kit" 0x0404 0x12c

/-- Mutant-reloc-parameterized 300-byte (`0x12c`) window matching `pqxdhExtractExpandStockAtom`'s
bytes and relocation layout, used with `checkSubCodeAtom` against mutant `Pqxdh::accept` atoms. -/
@[expose] def pqxdhExtractExpandAtom (extractId expandId infoId : AtomId) : CodeAtom :=
  ⟨pqxdhExtractExpandStockAtom.id, pqxdhExtractExpandStockAtom.debugName,
   pqxdhExtractExpandStockAtom.align, pqxdhExtractExpandStockAtom.bytes,
   [ { offset := 0x18, kind := .call26, target := .atom extractId 0, addend := 0 },
     { offset := 0x20, kind := .adrpHi21, target := .atom infoId 0, addend := 0 },
     { offset := 0x24, kind := .addLo12, target := .atom infoId 0, addend := 0 },
     { offset := 0x7c, kind := .call26, target := .atom expandId 0, addend := 0 } ]⟩

/-- `PlRemap` mapping stock HKDF/info atom IDs back to a mutant's corresponding atom IDs. -/
@[expose] def pqxdhExtractRemap (extractId expandId infoId : AtomId) : PlRemap :=
  { atoms := [
      (hkdfExtractAtom.id, .atom extractId 0),
      (hkdfExpandMultiInfoAtom.id, .atom expandId 0),
      (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id, .atom infoId 0) ] }

theorem pqxdh_extract_expand_sret_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {block : BitVec 64 → Nat → SepProp}
    (parent : CodeAtom) (startOff : Nat) (extractId expandId infoId : AtomId)
    (rb : MachineRegs) (sretPtr secBuf : BitVec 64) (secBytes : List (BitVec 8))
    (rem : Nat) (HeapP Frame : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hnoven : ∀ id off, pl.veneerAt id off = none)
    (hsub : checkSubCodeAtom parent (pqxdhExtractExpandAtom extractId expandId infoId) startOff = true)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (haddr_ext : pl.atomAddr extractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_exp : pl.atomAddr expandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr infoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hsha : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 HeapP stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_bnd : rb.sp.toNat + 4944 ≤ 2 ^ 64)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsec_bnd : secBuf.toNat + secBytes.length ≤ 2 ^ 64)
    (hsec_lt : secBytes.length < 2 ^ 59) (hrem : 5120 ≤ rem)
    (hv0 : rb.simd.v0 = 0#128) (hx0 : rb.x0 = rb.sp + 0x20#64) (hx1 : rb.x1 = 0#64)
    (hx3 : rb.x3 = secBuf) (hx4 : rb.x4 = BitVec.ofNat 64 secBytes.length)
    (hx19 : rb.x19 = sretPtr) (hx23 : rb.x23 = rb.sp + 0x20#64)
    (hx29 : rb.x29 = rb.sp + 4864#64)
    (hne_ext : extractId ≠ pqxdhExtractExpandStockAtom.id := by decide)
    (hne_exp : expandId ≠ pqxdhExtractExpandStockAtom.id := by decide)
    (hne_info : infoId ≠ pqxdhExtractExpandStockAtom.id := by decide)
    (htwin : checkTwinCodeAtom (pqxdhExtractRemap extractId expandId infoId)
      (pqxdhExtractExpandAtom extractId expandId infoId) pqxdhExtractExpandStockAtom = true := by decide +kernel)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x19 = sretPtr →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x23 = rb.sp + 0x20#64 →
      rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.sp + 4864#64 →
      SimdCsEq rb rb' →
      Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + 0x12c))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗
          ptsToUninit (rb.sp + 0x20#64) 176 ∗ ptsToUninit (rb.sp + 0xc80#64) 144 ∗
          ptsToUninit (rb.sp + 0x12a0#64) 96 ∗
          PqxdhAcceptResultOwn block sretPtr .full (.ok (pqxdhDeriveKeys F secBytes)) ∗
          ptsTo secBuf .full secBytes ∗ HeapP ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗
        ptsToUninit (rb.sp + 0x20#64) 176 ∗ ptsToUninit (rb.sp + 0xc80#64) 144 ∗
        ptsToUninit (rb.sp + 0x12a0#64) 96 ∗ ptsToUninit sretPtr 104 ∗
        ptsTo secBuf .full secBytes ∗ HeapP ∗ Frame)
      post := by
  let mRem := pqxdhExtractRemap extractId expandId infoId
  let plBase := shiftAtomPl pl parent.id pqxdhExtractExpandStockAtom.id startOff
  let plSub := mRem.apply plBase
  let ctxSub := CodeAtomLoaded pqxdhExtractExpandStockAtom plSub ∗ ctx
  have hsubLoaded : ctxSub ⊢ CodeAtomLoaded pqxdhExtractExpandStockAtom plSub := sepConj_elim_left _ _
  have hvenSub := mRem.apply_no_veneers
    (shiftAtomPl_no_veneers (parentId := parent.id)
      (subId := pqxdhExtractExpandStockAtom.id) (startOff := startOff) hnoven)
  have _ : plSub.veneerAt pqxdhExtractExpandStockAtom.id 0x18 = none := hvenSub _ _
  have _ : plSub.veneerAt pqxdhExtractExpandStockAtom.id 0x7c = none := hvenSub _ _
  have hself : plSub.atomAddr pqxdhExtractExpandStockAtom.id =
      pl.atomAddr parent.id + BitVec.ofNat 64 startOff := by
    change plBase.atomAddr pqxdhExtractExpandStockAtom.id = _
    exact shiftAtomPl_atomAddr_self pl parent.id pqxdhExtractExpandStockAtom.id startOff
  have hplSub_ext : plSub.atomAddr hkdfExtractAtom.id = pl.atomAddr hkdfExtractAtom.id := by
    change plBase.targetBase (.atom extractId 0) = _
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, plBase]
    rw [shiftAtomPl_atomAddr_ne _ _ _ _ _ hne_ext, haddr_ext]
  have hplSub_exp : plSub.atomAddr hkdfExpandMultiInfoAtom.id =
      pl.atomAddr hkdfExpandMultiInfoAtom.id := by
    change plBase.targetBase (.atom expandId 0) = _
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, plBase]
    rw [shiftAtomPl_atomAddr_ne _ _ _ _ _ hne_exp, haddr_exp]
  have hinfo_plSub : plSub.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id := by
    change plBase.targetBase (.atom infoId 0) = _
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, plBase]
    rw [shiftAtomPl_atomAddr_ne _ _ _ _ _ hne_info, haddr_info]
  have hdup : ctx ⊢ ctxSub :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx
      (Entails.trans hcode (Entails.trans (codeAtomLoaded_subAtom hsub)
        (codeAtomLoaded_of_checkTwin htwin))))
  rw [show pl.atomAddr parent.id + BitVec.ofNat 64 startOff =
      plSub.atomAddr pqxdhExtractExpandStockAtom.id + 0#64 by rw [hself, BitVec.add_zero]]
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  set sp := rb.sp; have hsp_lt := rb.sp.isLt
  have hsimd_v0 : rb.simd = { rb.simd with v0 := 0#128 } := by
    cases h : rb.simd; simp only [h] at hv0; subst hv0; rfl
  rw [split_uninit96_6 (sp + 0x12a0#64),
      pq_regs_eq rb
        { rb with x0 := sp + 0x20#64, x1 := 0#64, x3 := secBuf,
                  x4 := BitVec.ofNat 64 secBytes.length, x19 := sretPtr, x23 := sp + 0x20#64,
                  x29 := sp + 4864#64, simd := { rb.simd with v0 := 0#128 } }
        (h0 := hx0) (h1 := hx1) (h3 := hx3) (h4 := hx4)
        (h19 := hx19) (h23 := hx23) (h29 := hx29) (hs := hsimd_v0)]
  sym_steps
  have hf96 := pq_forget_6x16 (sp + 0x12a0#64) 0#128 0#128 0#128 0#128 0#128 0#128
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf96
  refine reaches_bupd_sub hf96 (by sep_frame; exact Entails.rfl) ?_
  have hext : AbiCallOk onExit (plSub.atomAddr hkdfExtractAtom.id) ctxSub
      (hkdfExtractSpec F HeapP (sp + 0x20#64) 0#64 secBuf .full .full none secBytes) :=
    hplSub_ext.symm ▸ AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hkdf_extract_atom_ok F HeapP (sp + 0x20#64) 0#64 secBuf .full .full none secBytes
        hcrypto hnoven hsha hmemcpy hmemset)
  dsimp only [hkdfExtractAtom, hkdfExtractSpec, HkdfSaltRegs, HkdfSaltMem] at hext
  sym_call hext
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb) hcs
  set prk := hkdfExtractRawBytes F none secBytes
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none secBytes
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, _, hpad63⟩
  set hmacBs := hmacSha256Bytes F prk [] bufPad
  have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hpad63
  rw [split_hmac144_5 (sp + 0x40#64) hmacBs hhmac144]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by sep_frame; exact Entails.rfl) hprk32 ?_
  refine reaches_split_uninit (sp + 0x20#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [split_uninit144_9 (sp + 0xc80#64)]
  let infoPtr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  have hinfo_ctx : ctxSub ⊢ ctxSub ∗ (⌜infoPtr.toNat + 46 ≤ 2 ^ 64⌝ ∗ ptsTo infoPtr .discarded pqxdhInfoBytes) :=
    Entails.trans (sepConj_mono_right _ (intro_ro_pqxdhInfo_of_ro hinfoRo)) (by dsimp only [ctxSub]; sep_perm)
  refine Reaches.mono_pre (by sep_rw [hinfo_ctx]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfo_bnd⟩
  sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack_hmac := pack_hmac144_at F (sp + 0xc80#64) prk bufPad (by bv_omega) (by bv_omega) hpad63
  dsimp only [PqHmac9] at hpack_hmac; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hmac
  refine Reaches.mono_pre (by sep_rw [hpack_hmac]; exact Entails.rfl) ?_
  have hsubLoaded2 : ctxSub ∗ ptsTo infoPtr .discarded pqxdhInfoBytes ∗ ctxSub ⊢
      CodeAtomLoaded pqxdhExtractExpandStockAtom plSub := Entails.trans (sepConj_elim_left _ _) hsubLoaded
  have hexp := hplSub_exp.symm ▸
    AbiCallOk.mono_ctx
      (Entails.trans (sepConj_elim_left _ _)
        (sepConj_elim_right (CodeAtomLoaded pqxdhExtractExpandStockAtom plSub) ctx) :
        ctxSub ∗ ptsTo infoPtr .discarded pqxdhInfoBytes ∗ ctxSub ⊢ ctx)
      (hkdf_expand_multi_info_atom_ok F HeapP (sp + 0xc80#64) (sp + 0x20#64) infoPtr (sp + 0x12a0#64)
        .full .full .discarded prk pqxdhInfoBytes 96 hcrypto hnoven hsha hmemcpy hmemset)
  dsimp only [hkdfExpandMultiInfoAtom] at hexp
  dsimp only [lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom] at hinfo_plSub
  rw [hinfo_plSub, ← pq_u64_pair_eq (sp + 0x20#64),
      show (sp + 0x20#64) + 8#64 = sp + 0x28#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 46#64) =
        BitVec.ofNat 64 pqxdhInfoBytes.length from rfl,
      show (sp + 4864#64) - 0x60#64 = sp + 0x12a0#64 by bv_omega]
  sym_call hexp
  have hs2 := simdCsEq_trans_csp hs1 hcs
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  refine reaches_bupd_sub
    (pq_forget_hmac5_reorg sp infoPtr (BitVec.ofNat 64 pqxdhInfoBytes.length)
      (word128OfBytesLE hmacBs 0) (word128OfBytesLE hmacBs 16) (word128OfBytesLE hmacBs 32)
      (word128OfBytesLE hmacBs 48) (word128OfBytesLE hmacBs 64) (word128OfBytesLE hmacBs 80)
      (word128OfBytesLE hmacBs 96) (word128OfBytesLE hmacBs 112) (word128OfBytesLE hmacBs 128))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub (forget_hmacAt_entails F (sp + 0xc80#64) prk)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 96 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [split_uninit96_6 (sp + 0xc80#64), split_okm96 (sp + 0x12a0#64) okm hokm96, split_sret104 sretPtr]
  sym_steps 22
  set q1_0 := word128OfBytesLE (okm.take 32) 0; set q1_1 := word128OfBytesLE (okm.take 32) 16
  set q2_0 := word128OfBytesLE ((okm.drop 32).take 32) 0
  set q2_1 := word128OfBytesLE ((okm.drop 32).take 32) 16
  set q3_0 := word128OfBytesLE ((okm.drop 64).take 32) 0
  set q3_1 := word128OfBytesLE ((okm.drop 64).take 32) 16
  have hrg := pq_regroup_ck_pq (sp + 0x40#64) q2_0 q2_1 q3_0 q3_1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrg
  refine Reaches.mono_pre (by sep_rw [hrg]; exact Entails.rfl) ?_
  sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack := pack_sret_ok block sretPtr F secBytes okm rfl hsret104
  dsimp only [ptsToU32] at hpack
  refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_
  have hf_mid :
      (ptsTo (sp + 0x20#64) .full (leBytes128 q1_0 ++ leBytes128 q1_1) ∗
        ptsTo (sp + 0x40#64) .full (leBytes128 q2_0) ∗
        ptsTo (sp + 0x50#64) .full (leBytes128 q2_1 ++ leBytes128 q3_0) ∗
        ptsTo (sp + 0x70#64) .full (leBytes128 q3_1) ∗ ptsToUninit (sp + 0x80#64) 80) ⊢
      |==> ptsToUninit (sp + 0x20#64) 176 := by
    sep_rw [pq_qpair_uninit (sp + 0x20#64) q1_0 q1_1, pq_u128_uninit (sp + 0x40#64) q2_0,
            pq_qpair_uninit (sp + 0x50#64) q2_1 q3_0, pq_u128_uninit (sp + 0x70#64) q3_1]
    have hm := ptsToUninit_eq_segs (sp + 0x20#64) [32, 16, 32, 16, 80] (by decide)
    simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hm
    exact Entails.trans (by rw [hm]; sep_cancel) (bupd_intro _)
  have hf6_c80 := pq_forget_6x16 (sp + 0xc80#64) q1_0 q1_1 q3_0 q3_1 q2_0 q2_1
  have hf_12a0 := pq_forget_6x16 (sp + 0x12a0#64) q1_0 q1_1 q2_0 q2_1 q3_0 q3_1
  have hm_c80 := ptsToUninit_eq_segs (sp + 0xc80#64) [96, 48] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hf6_c80 hf_12a0 hm_c80
  refine reaches_bupd_sub hf_mid (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub hf6_c80 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub hf_12a0 (by sep_frame; exact Entails.rfl) ?_
  rw [show plSub.atomAddr pqxdhExtractExpandStockAtom.id + 0x12c#64 =
      pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + 0x12c) by
    rw [hself, BitVec.add_assoc, ← BitVec.ofNat_add]]
  sym_bind_regs rbEnd
  refine Reaches.mono_pre (by dsimp only [ctxSub]; sep_rw [← hm_c80]; sep_cancel)
    (hcont rbEnd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2)

end BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
