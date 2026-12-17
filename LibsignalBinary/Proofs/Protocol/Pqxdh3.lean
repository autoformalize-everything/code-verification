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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.PqxdhAcceptDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `P122` `<Pqxdh as Handshake>::accept` Complete VDec Verification (`LibsignalBinary.Proofs.Protocol.Pqxdh3`)

Verifies `<Pqxdh as Handshake>::accept` (`P122`) against `GeneratedLean.VDec.PqxdhAcceptDecomp`:
the post-decapsulation ML-KEM/HKDF-extract/HKDF-expand stage (`B41..B46 → B59 → B60`), the
complete terminating `AbiCallOk` theorems (`pqxdh_accept_atom_ok`, `pqxdh_accept_sym_ok`), and
the diverging `SampleNttStuckPost` theorems (`pqxdh_accept_atom_stuck_of_decaps_gen`,
`pqxdh_accept_atom_stuck`, `pqxdh_accept_sym_stuck`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists sepExists_intro
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_right pers_dup emp
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (Val IRCallSpec IRReachesExit)
open VDec.Lift (
  FnAbiBridgeSp CalleeAbiEnv CalleeAbiEnvTailSp
  abiCallSpec abiCallSpecSret abiEntryLocsSret abiRetRegs
  calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  checkFnDecompiled_withMaxCalleeStack checkFnMachAtom_mono_got checkFnMachAtom_noGot
  allBlockIn64_withMaxCalleeStack gotSlotsOk_of_noGot
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
  liftFnAtom_reaches_core_sp
)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec
)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx ProtocolRatchetPqxdhCtx
  kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolPqxdhAcceptCtx protocolRatchetPqxdhCtx_to_pqxdhAccept
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn KemKeyPairOwn ChainKeyAt
  PublicKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec
  kyberDecapsTermCallSpec hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractSpec hkdfExtractRawBytes
  hkdfExtractRawBytes_length hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym OptKeyPairAt HandshakeKeysAt RecipientParamsOwn pqxdhInfoBytes
  pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom pqxdhAcceptSpec PqxdhAcceptResultOwn intro_ro_pqxdhInfo_of_ro
  leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  pqxdhAcceptCallees pqxdhAcceptCallees_symAddr_13 pqxdhAcceptCallees_ok
  uninit_split uninit_merge uninit_merge_off forget_ptsTo forget_u64 orr_one_of_align16
  pqxdhAcceptEval_ne_err_of_preDecapsOk
  PqxdhVDecEnv PqxdhReaches pqxdh_b59_dealloc_ret pqxdh_accept_b0_to_b41
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (step_atom_call26_enter)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptMachCFG pqxdhAcceptHints pqxdhAcceptIR
  pqxdhAccept_decompiled pqxdhAccept_all64 pqxdhAccept_noVen
)

export LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Pure Packing & Slice Helpers -/

private theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := addr) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_cons_eq {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tl : List (BitVec 8)}
    (h : tl.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: tl) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq tl) := by
  simpa [ptsToU8] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := tl) (by simp; omega)

private theorem split_uninit4832 (base : BitVec 64) :
    ptsToUninit base 4832 =
      (ptsToUninit base 1 ∗ ptsToUninit (base + 1#64) 3167 ∗
        ptsToUninit (base + 3168#64) 1 ∗ ptsToUninit (base + 3169#64) 1567 ∗
        ptsToUninit (base + 4736#64) 32 ∗ ptsToUninit (base + 4768#64) 64) := by
  rw [AtomSep.ptsToUninit_add (addr := base) (m := 1) (n := 4831) (by decide),
      AtomSep.ptsToUninit_add (addr := base + 1#64) (m := 3167) (n := 1664) (by decide),
      AtomSep.ptsToUninit_add (addr := base + 1#64 + 3167#64) (m := 1) (n := 1663) (by decide),
      AtomSep.ptsToUninit_add (addr := base + 1#64 + 3167#64 + 1#64) (m := 1567) (n := 96) (by decide),
      AtomSep.ptsToUninit_add (addr := base + 1#64 + 3167#64 + 1#64 + 1567#64) (m := 32) (n := 64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32, ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem pqxdhAcceptEval_post_extract (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctRest secPre : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hsecPre : match ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ∧ secPre.length = 128
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes theirEk.bytes).toList ∧ secPre.length = 160)
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (8#8 :: ctRest) ourOpkKp = true) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec (8#8 :: ctRest) ourOpkKp =
    .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest)) := by
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at hpreOk
  obtain ⟨⟨⟨⟨⟨⟨hcOk, hd1Ne⟩, hd2Ne⟩, hd3Ne⟩, hd4Ok⟩, _⟩, _⟩ := hpreOk
  have hd1F : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd1Ne
  have hd2F : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd2Ne
  have hd3F : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd3Ne
  unfold pqxdhAcceptEval; dsimp only; rw [hcOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1F, hd2F, hd3F,
    bne_self_eq_false, List.length_cons, hct1568]
  cases ourOpkKp with
  | none => rw [hsecPre.1]; simp only [List.append_nil, List.append_assoc]
  | some opk =>
    have hd4F : ((x25519Ref opk.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false := by simpa [bne] using hd4Ok
    dsimp only; rw [hd4F]; simp only [Bool.false_eq_true, ↓reduceIte, hsecPre.1, List.append_assoc]

private theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (F : ShaCompress) (sec okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtract F none sec) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn mBlock sretPtr .full (.ok (pqxdhDeriveKeys F sec)) := by
  have hokm96 : okm.length = 96 := by rw [hokm]; exact hkdfExpand_96_length F _ pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  unfold pqxdhDeriveKeys; dsimp only; rw [show hkdf F none sec pqxdhInfoBytes 96 = okm from hokm.symm]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
        keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hpqr32, ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64) (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

/-! ## 2. VDec Post-Decapsulation Stage (`B41..B46 → B59 → B60`) -/

private abbrev pqxdhDp
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) : IRCallSpec → Prop :=
  fun s => ∃ (skPtr ctPtr outPtr : BitVec 64) (dqSk dqCt : Dfrac) (sk ct : List (BitVec 8)),
    s = abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
      skPtr ctPtr outPtr dqSk dqCt sk ct)

private abbrev pqxdhEp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen pa sa : Nat),
    s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa sa)
      hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)

private abbrev pqxdhXp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat),
    s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa sa)
      outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)

set_option maxHeartbeats 800000 in
private theorem pqxdh_accept_b41_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    (e : PqxdhVDecEnv F kyberDecaps ctx m (pqxdhDp kyberDecaps)
      (pqxdhEp F m) (pqxdhXp F m) post tailPost exitHook)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    {secBuf ctPtr : BitVec 64} {pa sa : Nat} {secPre ctRest : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct : e.ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568)
    (hctBox16 : e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hctNe : ctPtr ≠ 0#64) (hctBnd : ctPtr.toNat + 1569 ≤ 2 ^ 64)
    (hsecPre : match e.ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
          (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ∧ secPre.length = 128
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
          (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList ∧ secPre.length = 160)
    (hpreOk : pqxdhBobPreDecapsOk e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.ctBs e.ourOpkKp = true)
    (hterm : Kyber1024DecapsTerminates e.kpkSec)
    (hp32 : mallocPhysCost 32 ≤ pa) (hs32 : mallocSlotsCost 32 ≤ sa)
    (_hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (_hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32)
    (hret_ok : (ctx ∗
      PqxdhAcceptResultOwn m.Block e.sretPtr .full
        (pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp) ∗
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) ⊢ tailPost []) :
    PqxdhReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗
        ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        m.Block secBuf 192 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗ ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
        ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗ (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
        m.Heap pa sa) := by
  have hsecLen_or : secPre.length = 128 ∨ secPre.length = 160 := by
    cases h : e.ourOpkKp <;> rw [h] at hsecPre
    · left; exact hsecPre.2
    · right; exact hsecPre.2
  have hopen_rp : RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
      e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ⊢
      ∃ₛ pad6 : List (BitVec 8), ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
      IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
      IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      ⌜(e.paramsPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 ∧ e.kpkPub.length = 1568 ∧ e.kpkSec.length = 3168⌝ ∗
      RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
      (∃ₛ kpkSecPtr : BitVec 64,
        ⌜(e.paramsPtr + 0xd0#64).toNat + 16 ≤ 2 ^ 64 ∧ e.kpkSec.length < 2 ^ 63 ∧
          kpkSecPtr ≠ 0#64 ∧ kpkSecPtr.toNat + e.kpkSec.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
        ptsToU64 (e.paramsPtr + 0xd8#64) e.dqP (BitVec.ofNat 64 e.kpkSec.length) ∗
        (if e.kpkSec.length = 0 then emp else
          ptsTo kpkSecPtr e.dqP e.kpkSec ∗ if e.dqP = .full then m.Block kpkSecPtr e.kpkSec.length else emp)) ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 := by
    dsimp only [RecipientParamsOwn, KemKeyPairOwn, RustBoxSliceOwn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact AtomSep.sepExists_mono fun _ => by sep_perm
  ir_enter
  ir_sep_apply hopen_rp
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
  ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
  have hkpk_ne0 : e.kpkSec.length ≠ 0 := by omega
  simp only [hkpk_ne0, ↓reduceIte]
  rcases hk_eq : e.kpkSec with _ | ⟨k0, kTail⟩
  · simp [hk_eq] at hkpkSec
  rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
  · simp [hct_eq] at hct1568
  have hkTail3167 : kTail.length = 3167 := by rw [hk_eq] at hkpkSec; simpa using hkpkSec
  have hcTail1567 : cTail.length = 1567 := by rw [hct_eq] at hct1568; simpa using hct1568
  have hsp_kpk := ptsTo_cons_eq (p := kpkSecPtr) (dq := e.dqP) (b := k0) (tl := kTail) (by simp [hkTail3167])
  have hsp_ct : ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) =
      (ptsToU8 ctPtr e.dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) e.dqCt c0 ∗ ptsTo (ctPtr + 2#64) e.dqCt cTail) := by
    rw [ptsTo_cons_eq (by simp [hcTail1567]), ptsTo_cons_eq (by simp [hcTail1567]),
        show (ctPtr + 1#64) + 1#64 = ctPtr + 2#64 by bv_omega]
  ir_sep_rw [hsp_kpk]; ir_sep_rw [hsp_ct]
  ir_alloca_split (e.ab 0 + 24#64) [1, 3167, 1, 1567, 32, 64]
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  have hal24 : (e.ab 0 + 24#64).toNat % 16 = 0 := by have := e.hab_bnd; have := e.hab_mod16; bv_omega
  have hal3192 : (e.ab 0 + 3192#64).toNat % 16 = 0 := by have := e.hab_bnd; have := e.hab_mod16; bv_omega
  ir_steps
  rw [show (e.ab 0 + BitVec.ofInt 64 24) ||| 1#64 = e.ab 0 + 25#64 from by
    rw [show BitVec.ofInt 64 24 = 24#64 from rfl, orr_one_of_align16 _ hal24]; bv_omega]
  ir_call (memcpyUninitSpec e.dqP kTail)
  · ir_pure_left _; ir_steps
    rw [show (e.ab 0 + BitVec.ofInt 64 3192) ||| 1#64 = e.ab 0 + 3193#64 from by
      rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl, orr_one_of_align16 _ hal3192]; bv_omega]
    ir_call (memcpyUninitSpec e.dqCt cTail)
    · ir_pure_left _; ir_steps
      rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 k0) = k0 by bv_omega,
          show BitVec.truncate 8 (BitVec.zeroExtend 32 c0) = c0 by bv_omega]
      have hm_kpk_stk := (ptsTo_cons_eq (p := e.ab 0 + 24#64) (dq := .full) (b := k0) (tl := kTail) (by simp [hkTail3167])).symm
      have hm_ct_stk := (ptsTo_cons_eq (p := e.ab 0 + 3192#64) (dq := .full) (b := c0) (tl := cTail) (by simp [hcTail1567])).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm_kpk_stk hm_ct_stk
      ir_sep_rw [hm_kpk_stk]; ir_sep_rw [hm_ct_stk]
      ir_sep_rw [← hsp_kpk]; ir_sep_rw [← hsp_ct]
      -- Repack `RecipientParamsOwn` and `RustBoxSliceOwn`
      ir_sep_apply (show (ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
          ptsToU64 (e.paramsPtr + 0xd8#64) e.dqP (BitVec.ofNat 64 (k0 :: kTail).length) ∗
          ptsTo kpkSecPtr e.dqP (k0 :: kTail) ∗
          (if e.dqP = .full then m.Block kpkSecPtr (k0 :: kTail).length else emp)) ⊢
          RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP e.kpkSec by
        rw [hk_eq]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hkSecBox, by rw [hk_eq] at hkSecLt63; simpa [List.length_cons] using hkSecLt63,
          hkSecNe, by rw [hk_eq] at hkSecBnd; simpa [List.length_cons] using hkSecBnd⟩ (by sep_frame))
      ir_sep_apply (show (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
          RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP e.kpkSec) ⊢
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec by
        dsimp only [KemKeyPairOwn]; exact pure_sepConj_intro_left ⟨hkem, hkpkPub, hkpkSec⟩ Entails.rfl)
      ir_sep_apply (show (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess by
        dsimp only [RecipientParamsOwn]
        refine Entails.trans ?_ (sepExists_intro _ pad6)
        exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl)
      ir_sep_apply (show (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp)) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs by
        rw [hct, hct_eq]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        have hlen1569 : (8#8 :: c0 :: cTail).length = 1569 := by simp [hcTail1567]
        simp only [hlen1569, show ¬(1569 = 0) by decide, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hctBox16, by decide, hctNe, hctBnd⟩ (by sep_frame))
      -- Call `kyber1024::decapsulate` (sym 5, sret)
      ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
          (e.ab 0 + 24#64) (e.ab 0 + 3192#64) (e.ab 0 + 4760#64) .full .full (k0 :: kTail) (c0 :: cTail)))
      · have hss32 : (kyberDecaps (k0 :: kTail) (c0 :: cTail)).length = 32 :=
          hdecapsLen _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
        ir_call rustNoAllocShimSpec
        ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) with ssBuf
        · ir_pure_left ⟨hssNe, _, _, hssBnd⟩
          ir_steps
          ir_branch hoom
          · exfalso; simp [hssNe] at hoom
          · -- `B42`: copy 32 B `ss` from `ab 0 + 4760` to `ssBuf`, check `192 - secPre.length > 31`
            set ss := kyberDecaps (k0 :: kTail) (c0 :: cTail)
            have hsp_ss : ptsTo (e.ab 0 + 4760#64) .full ss =
                (ptsTo (e.ab 0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
                  ptsTo (e.ab 0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16))) := by
              rw [← leBytes128_pair_of_len32 hss32,
                  ptsTo_append (addr := e.ab 0 + 4760#64) (by simp [AtomSep.Pure.leBytes128_length])]
              simp [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
            ir_enter
            ir_sep_rw [hsp_ss]
            ir_sep_apply (show ptsToUninit ssBuf (BitVec.zeroExtend 64 32#32).toNat ⊢
                ptsToUninit ssBuf 16 ∗ ptsToUninit (ssBuf + 16#64) 16 by
              rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
              exact uninit_split ssBuf 16 16 (by decide))
            ir_steps
            have hls_false :
                (AtomSep.subPState (192#64 - BitVec.ofNat 64 secPre.length) 31#64).c = true ∧
                (192#64 - BitVec.ofNat 64 secPre.length == 31#64) = false := by
              rcases hsecLen_or with h | h <;> rw [h] <;> decide
            ir_branch hls
            · exfalso
              rcases hsecLen_or with h | h <;> rw [h] at hls <;> revert hls <;> decide
            · -- `B43`: copy `ss` into `secBuf + secPre.length`, free `ssBuf`, zero `ab 0 + 4760..4856`, `hkdf::extract`
              ir_enter
              ir_sep_rw [show ptsTo ssBuf .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 0)) 0)) =
                  ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) by
                rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
              ir_sep_rw [show ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 16)) 0)) =
                  ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16)) by
                rw [AtomSep.Pure.word128OfBytesLE_leBytes128]]
              have hsp_sec_tail : ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) =
                  (ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 16 ∗
                    ptsToUninit ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 ∗
                    ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (160 - secPre.length)) := by
                have hadd : ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) + 16#64 =
                    secBuf + BitVec.ofNat 64 (secPre.length + 32) := by
                  rcases hsecLen_or with h | h <;> rw [h] <;> bv_omega
                rw [show 192 - secPre.length = 16 + (16 + (160 - secPre.length)) by rcases hsecLen_or with h | h <;> omega,
                    AtomSep.ptsToUninit_add (addr := secBuf + BitVec.ofNat 64 secPre.length)
                      (m := 16) (n := 16 + (160 - secPre.length)) (by rcases hsecLen_or with h | h <;> omega),
                    AtomSep.ptsToUninit_add (addr := (secBuf + BitVec.ofNat 64 secPre.length) + 16#64)
                      (m := 16) (n := 160 - secPre.length) (by rcases hsecLen_or with h | h <;> omega),
                    hadd]
              ir_sep_rw [hsp_sec_tail]
              ir_steps
              ir_alloca_reclaim ssBuf 32 [16, 16]
              set pa' := pa - mallocPhysCost 32
              set sa' := sa - mallocSlotsCost 32
              ir_call (freeBlockNoRefundSpec m.Heap m.Block ssBuf 32 pa' sa' m.freeStackNeed)
              · ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (k0 :: kTail) 3168 (by simp [hkTail3167]))
                ir_sep_apply (forget_ptsTo (e.ab 0 + 3192#64) (c0 :: cTail) 1568 (by simp [hcTail1567]))
                ir_alloca_reclaim (e.ab 0 + 4760#64) 96 [16, 16, 64]
                ir_alloca_split (e.ab 0 + 4760#64) [16, 16, 16, 16, 16, 16]
                ir_alloca_split (e.ab 0 + 24#64) [176, 2992]
                simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
                -- Merge `secPre ++ ss` at `secBuf`
                have hmerge_sec :
                    (ptsTo secBuf .full secPre ∗
                      ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full
                        (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 0)) 0)) ∗
                      ptsTo (secBuf + (BitVec.ofNat 64 secPre.length + 16#64)) .full
                        (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 16)) 0))) ⊢
                    ptsTo secBuf .full (secPre ++ ss) := by
                  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
                  conv_rhs =>
                    rw [← leBytes128_pair_of_len32 hss32,
                        ptsTo_append (addr := secBuf)
                          (by simp only [List.length_append, AtomSep.Pure.leBytes128_length]; rcases hsecLen_or with h | h <;> omega),
                        ptsTo_append (addr := secBuf + BitVec.ofNat 64 secPre.length) (by simp [AtomSep.Pure.leBytes128_length])]
                    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
                  sep_perm
                ir_sep_apply hmerge_sec
                ir_steps
                ir_undef uSalt
                ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by dsimp only [HkdfSaltMem]; sep_perm)
                -- Call `hkdf::extract` (sym 9)
                have hsec_len_eq : BitVec.ofNat 64 secPre.length + 32#64 = BitVec.ofNat 64 (secPre ++ ss).length := by
                  rw [List.length_append, hss32]; rcases hsecLen_or with h | h <;> rw [h] <;> rfl
                ir_call (hkdfExtractSpec F (m.Heap pa' sa') (e.ab 0 + 24#64) 0#64 secBuf .full .full none (secPre ++ ss))
                · -- Post `hkdf::extract`: unpack `HmacSha256Own`, split 144B into 9x16B, copy to `ab 0 + 3192`
                  set prk := hkdfExtractRawBytes F none (secPre ++ ss)
                  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none (secPre ++ ss)
                  dsimp only [HmacSha256Own, HmacSha256At]
                  ir_exists bufPad
                  ir_pure_left ⟨_, _, hbufPad⟩
                  have h_hmac_addr : ptsTo ((e.ab 0 + 24#64) + 32#64) .full (hmacSha256Bytes F prk [] bufPad) =
                      ptsTo (e.ab 0 + 56#64) .full (hmacSha256Bytes F prk [] bufPad) := by
                    rw [show (e.ab 0 + 24#64) + 32#64 = e.ab 0 + 56#64 by bv_omega]
                  ir_sep_rw [h_hmac_addr]
                  set hmacBs := hmacSha256Bytes F prk [] bufPad
                  have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
                  ir_sep_rw [split_hmac144_9_single (e.ab 0 + 56#64) hmacBs hhmac144]
                  ir_alloca_split (e.ab 0 + 3192#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 1424]
                  ir_alloca_reclaim (e.ab 0 + 24#64) 32 [32]
                  ir_alloca_split (e.ab 0 + 24#64) [16, 16]
                  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
                  ir_sep_apply (forget_ptsTo secBuf (secPre ++ ss) (secPre.length + 32) (by rw [List.length_append, hss32]))
                  ir_sep_apply (uninit_merge secBuf (secPre.length + 32) (160 - secPre.length) (by rcases hsecLen_or with h | h <;> omega))
                  rw [show secPre.length + 32 + (160 - secPre.length) = 192 by rcases hsecLen_or with h | h <;> omega]
                  ir_alloca_reclaim (e.ab 0) 24 [8, 8, 8]
                  -- Step rest of `B43` into `B44`
                  ir_steps
                  rw [pqxdhAcceptCallees_symAddr_13]
                  ir_enter
                  ir_steps
                  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
                  -- Reassemble `HmacSha256At` at `ab 0 + 3192` and `ptsToUninit (ab 0 + 4760) 96`
                  have hpack_hmac :
                      (ptsTo (e.ab 0 + 3192#64) .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
                        ptsTo (e.ab 0 + 3208#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
                        ptsTo (e.ab 0 + 3224#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
                        ptsTo (e.ab 0 + 3240#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
                        ptsTo (e.ab 0 + 3256#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
                        ptsTo (e.ab 0 + 3272#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
                        ptsTo (e.ab 0 + 3288#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
                        ptsTo (e.ab 0 + 3304#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
                        ptsTo (e.ab 0 + 3320#64) .full (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
                      HmacSha256At F (e.ab 0 + 3192#64) .full prk [] := by
                    dsimp only [HmacSha256At]
                    refine Entails.trans ?_ (sepExists_intro _ bufPad)
                    rw [show hmacSha256Bytes F prk [] bufPad = hmacBs from rfl,
                        split_hmac144_9_single (e.ab 0 + 3192#64) hmacBs hhmac144]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    exact pure_sepConj_intro_left
                      ⟨by have := e.hab_bnd; have := e.hab_mod16; bv_omega, e.ab0_bnd 3192 144 (by decide), hbufPad⟩
                      Entails.rfl
                  ir_sep_apply hpack_hmac
                  ir_alloca_reclaim (e.ab 0 + 4760#64) 96 [16, 16, 16, 16, 16, 16]
                  -- Introduce read-only `pqxdhInfoBytes`
                  ir_sep_apply (intro_ro_pqxdhInfo_of_ro (Entails.trans e.hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)))
                  ir_pure_left hinfoBnd
                  -- Call `hkdf::expand_multi_info` (sym 8)
                  ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa' sa')
                    (e.ab 0 + 3192#64) (e.ab 0 + 24#64)
                    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4760#64)
                    .full .full .discarded prk pqxdhInfoBytes 96)
                  · set okm := hkdfExpand F prk pqxdhInfoBytes 96
                    have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
                    ir_alloca_reclaim (e.ab 0 + 24#64) 16 [8, 8]
                    ir_alloca_reclaim (e.ab 0 + 56#64) 144 [16, 16, 16, 16, 16, 16, 16, 16, 16]
                    ir_alloca_split (e.ab 0 + 56#64) [16, 16, 16, 16, 80]
                    have hforget_hmac : HmacSha256At F (e.ab 0 + 3192#64) .full prk [] ⊢
                        |==> ptsToUninit (e.ab 0 + 3192#64) 144 := by
                      dsimp only [HmacSha256At]
                      exact AtomSep.sepExists_elim fun bp =>
                        AtomSep.pure_sepConj_elim_left fun ⟨_, _, hbp⟩ =>
                          forget_ptsTo _ _ 144 (hmacSha256Bytes_length F prk [] bp hbp)
                    ir_sep_apply hforget_hmac
                    ir_alloca_split (e.ab 0 + 3192#64) [16, 16, 16, 16, 16, 16, 48]
                    ir_sep_rw [split_okm96 (e.ab 0 + 4760#64) okm hokm96]
                    ir_alloca_split e.sretPtr [4, 16, 16, 16, 16, 16, 16, 4]
                    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
                    ir_steps
                    ir_enter
                    ir_steps
                    ir_branch h192z
                    · exfalso; revert h192z; decide
                    · ir_enter
                      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
                      ir_alloca_reclaim (e.ab 0) 4856
                        [24, 16, 16, 16, 16, 16, 16, 80, 2992,
                         16, 16, 16, 16, 16, 16, 48, 1424, 16, 16, 16, 16, 16, 16]
                      -- Pack `PqxdhAcceptResultOwn` and finish via `pqxdh_b59_dealloc_ret`
                      have hpack := pack_sret_ok m.Block e.sretPtr F (secPre ++ ss) okm rfl e.hsret104
                      ir_sep_apply hpack
                      have heval_ok :
                          pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                          .ok (pqxdhDeriveKeys F (secPre ++ ss)) := by
                        rw [hct, hct_eq, hk_eq]
                        exact pqxdhAcceptEval_post_extract F kyberDecaps e.ourIk e.ourIdSk e.ourSpkKp
                          e.theirIk e.theirEk (k0 :: kTail) (c0 :: cTail) secPre e.ourOpkKp hsecPre
                          (by rw [← hct_eq]; exact hct1568) (by rw [← hct_eq, ← hct]; exact hpreOk)
                      rw [← heval_ok]
                      exact IRReachesExit.conseq (by sep_frame)
                        (pqxdh_b59_dealloc_ret e
                          (R := ctx ∗
                            PqxdhAcceptResultOwn m.Block e.sretPtr .full
                              (pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp) ∗
                            RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
                              e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
                            RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
                            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)
                          hsecNe (by
                            refine Entails.trans ?_ hret_ok
                            sep_cancel))
                  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
                  · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
                      by have := e.hab_bnd; have := e.hab_mod16; bv_omega, e.ab0_bnd 3192 144 (by decide),
                      e.ab0_bnd 24 16 (by decide), hinfoBnd, by decide, e.ab0_bnd 4760 96 (by decide)⟩
                · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
                · exact ⟨rfl, rfl, rfl, hsec_len_eq, by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
                    e.ab0_bnd 24 176 (by decide),
                    by rw [List.length_append, hss32]; rcases hsecLen_or with h | h <;> omega,
                    by rw [List.length_append, hss32]; rcases hsecLen_or with h | h <;> omega⟩
        · exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
      · exact ⟨_, _, _, _, _, _, _, rfl⟩
      · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567], by rw [← hk_eq]; exact hterm,
          e.ab0_bnd 24 3168 (by decide), e.ab0_bnd 3192 1568 (by decide), e.ab0_bnd 4760 32 (by decide)⟩
    · exact ⟨by rw [hcTail1567]; rfl, e.ab0_bnd 3193 1567 (by decide), by bv_omega⟩
  · exact ⟨by rw [hkTail3167]; rfl, e.ab0_bnd 25 3167 (by decide),
      by rw [hk_eq] at hkSecBnd; simp only [List.length_cons, hkTail3167] at hkSecBnd; bv_omega⟩

/-! ## 3. Top-Level Terminating `AbiCallOk` Contracts (`pqxdh_accept_atom_ok`, `pqxdh_accept_sym_ok`) -/

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit addr ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.mono_pre ?_ (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) (by dsimp only; sep_perm)

private theorem irReachesCore_of_exitFalse {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List Val} {P : SepProp}
    (h : IRReachesExit fn callees allocaBase post tailPost (fun _ _ _ => False) bid args P) :
    VDec.IR.IRReachesCore fn callees allocaBase post tailPost bid args P := by
  induction h with
  | exit_hook hfalse => exact False.elim hfalse
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hblk hwp _ ih => exact .step_block hblk hwp ih

private theorem irReachesExit_abiSret1 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {s : AbiSpec} {args : List Val}
    {exitHook : VDec.IR.BlockId → List Val → SepProp → Prop}
    (h : ∀ a8 a0,
      IRReachesExit fn callees ab
        (fun rv => (abiCallSpecSret 1 0 s).post [.i64 a8, .i64 a0] rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (fun rv => (abiCallSpecSret 1 0 s).post [.i64 a8, .i64 a0] rv)
        exitHook fn.entry [.i64 a8, .i64 a0]
        (s.pre { x8 := a8, x0 := a0 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)) :
    IRReachesExit fn callees ab
      (fun rv => (abiCallSpecSret 1 0 s).post args rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
      (fun rv => (abiCallSpecSret 1 0 s).post args rv)
      exitHook fn.entry args ((abiCallSpecSret 1 0 s).pre args ∗ VDec.IR.allocasUninit ab fn.allocas 0) := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact IRReachesExit.conseq (by dsimp [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret]; sep_perm) (IRReachesExit.pure_left False.elim)
  · cases v0 <;> exact IRReachesExit.conseq (by dsimp [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux]; sep_perm) (IRReachesExit.pure_left False.elim)
  · cases v0 with
    | i64 a8 =>
      cases v1 with
      | i64 a0 => exact h a8 a0
      | i32 _ | v128 _ | flags _ =>
        exact IRReachesExit.conseq (by dsimp [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux]; sep_perm) (IRReachesExit.pure_left False.elim)
    | i32 _ | v128 _ | flags _ =>
      exact IRReachesExit.conseq (by dsimp [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux]; sep_perm) (IRReachesExit.pure_left False.elim)
  · cases v0 <;> (try cases v1) <;>
      exact IRReachesExit.conseq (by dsimp [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux]; sep_perm) (IRReachesExit.pure_left False.elim)

private theorem abiCallOk_pqxdh_sym_of_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {spec : AbiSpec} (hpl : ProtocolPlacementCore pl)
    (h : AbiCallOk onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx spec) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx spec := by
  rwa [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]

section PqxdhAcceptOfCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
  (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
  (m : MallocngIface onExit pl)
  (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
  (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
  (theirIk : IdentityKey) (theirEk : PublicKey)
  (kpkPub kpkSec ctBs : List (BitVec 8))
  (ourOpkKp : Option KeyPair) (selfSess : Bool)
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
  (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
  (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
  (hpl : ProtocolPlacementCore pl)
  (hplCanon : ProtocolPqxdhCanonPlacement pl)
  (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
  (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
  (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
  (hcore : ctx ⊢ ProtocolCoreCtx pl)
  (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
  (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
  (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
  (hcanon : ∀ pkPtr dq pk,
    AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
      (publicKeyIsCanonicalSpec pkPtr dq pk))

include Rep hpNeed hsNeed hstack hpl hplCanon hextCrypto hextSupp hacc
  hcore hcrypto halloc_ctx hcanonCtx hro hrt hm hmemset hcanon

theorem pqxdh_accept_atom_of_ctx_ok :
    AbiCallOk onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpec]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hterm, Nat.le_trans hpNeed hpa, Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpec]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply abiCallOk_absorb_ctx
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
  have hnv : ∀ {sym},
      ∀ r ∈ pqxdhAcceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt pqxdhAcceptAtom.id r.offset = none :=
    fun {_} => pqxdhAccept_noVen pl (fun off _ => hpl.no_veneers pqxdhAcceptAtom.id off)
  have hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)
  have hdp := calleeEntryOk_abi_sret (symId := 5) (symName := kyber1024DecapsulateSym) rfl hnv
    (onExit := onExit) (atom := pqxdhAcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m) (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhDp kyberDecaps)
    fun _ ⟨skPtr, ctPtr, outPtr, dqSk, dqCt, sk, ct, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
        hextSupp.kyber_decaps_term_ok skPtr ctPtr outPtr dqSk dqCt sk ct⟩
  have hep := calleeEntryOk_abi_atom (symId := 8) (calleeId := hkdfExpandMultiInfoAtom.id)
    (by decide) hnv (onExit := onExit) (atom := pqxdhAcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m) (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhEp F m)
    fun _ ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo, prk, info, okmLen, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
        hkdf_expand_multi_info_atom_ok F (m.Heap pa sa) hkdfPtr infoCellPtr infoPtr okmPtr
          dqHkdf dqCell dqInfo prk info okmLen hcrypto hpl.no_veneers
          (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  have hxp := calleeEntryOk_abi_atom (symId := 9) (calleeId := hkdfExtractAtom.id)
    (by decide) hnv (onExit := onExit) (atom := pqxdhAcceptAtom) (pl := pl) (ctx := ctx)
    (maxCalleeStack := pqxdhAcceptSubStack m) (symSigs := pqxdhAcceptMachCFG.symSigs)
    (sretSyms := pqxdhAcceptMachCFG.sretSyms) (P := pqxdhXp F m)
    fun _ ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
        hkdf_extract_atom_ok F (m.Heap pa sa) outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm
          hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  have hcallees := pqxdhAcceptCallees_ok m _ _ _ hpl hplCanon hextCrypto hextSupp
    hcore halloc_ctx hcanonCtx hro hrt hm hcanon hdp hep hxp
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    pqxdhAcceptAtom pqxdhAcceptMachCFG pqxdhAcceptHints pqxdhAcceptIR
    (pqxdhAcceptCallees pl m _ _ _) _ 1 0 (pqxdhAcceptSubStack m)
    hcode pqxdhAccept_decompiled pqxdhAccept_all64 rfl rfl rfl (by dsimp only [pqxdhAcceptSpec]; rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine VDec.Lift.irFnOkWith_abiSret1 fun ab a8 a0 hallBnd => ?_
  dsimp only [pqxdhAcceptSpec]
  have hall0_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT := (hallBnd.1 0 4856 rfl).2
  have hab0_mod16 : (ab 0).toNat % 16 = 8 := by simpa using hallBnd.2 0 8 rfl
  refine VDec.IR.IRReaches.conseq
    (by sep_perm : _ ⊢
      ⌜a8 = sretPtr ∧ a0 = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
          Kyber1024DecapsTerminates kpkSec) ∧
        pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
      (ctx ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail ∗
        VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)) ?_
  refine VDec.IR.IRReaches.pure_left fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
  subst a8 a0
  let postSpec : AbiSpec :=
    { stackNeed := 4944 + pqxdhAcceptSubStack m
      pre := fun rb => ctx ∗ (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)).pre rb
      post := (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)).post }
  let env : PqxdhVDecEnv F kyberDecaps ctx m (pqxdhDp kyberDecaps) (pqxdhEp F m) (pqxdhXp F m)
      (fun retVals =>
        VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr] 0 retVals ∗
        VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)
      (fun retVals => VDec.Lift.abiCallPostSret postSpec [.i64 sretPtr, .i64 paramsPtr] 0 retVals)
      (fun _ _ _ => False) :=
    { ab := ab
      sretPtr := sretPtr, paramsPtr := paramsPtr, ctBoxPtr := ctBoxPtr
      dqP := dqP, dqCt := dqCt
      ourIk := ourIk, ourIdSk := ourIdSk, ourSpkKp := ourSpkKp
      theirIk := theirIk, theirEk := theirEk
      kpkPub := kpkPub, kpkSec := kpkSec, ctBs := ctBs
      ourOpkKp := ourOpkKp, selfSess := selfSess
      physAvail := physAvail, slotsAvail := slotsAvail
      hab_bnd := hall0_bnd, hab_mod16 := hab0_mod16, hsretAl := hsretAl, hsret104 := hsret104
      hpa0 := hpa0, hsa0 := hsa0
      hacc := hacc, hcanonCtx := hcanonCtx
      hpost_of_tail := by dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm
      hret_err := fun err pa sa heval hpa hsa => by
        change _ ⊢ postSpec.post (VDec.Lift.regsOfArgsSret [.i64 sretPtr, .i64 paramsPtr]) {}
        dsimp only [postSpec, pqxdhAcceptSpec]; rw [heval]
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_; sep_cancel }
  exact VDec.IR.IRReaches.conseq (by dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm)
    (irReachesCore_of_exitFalse
      (pqxdh_accept_b0_to_b41 env fun secBuf ctPtr pa sa secPre ctRest
        hsecNe hsecBnd hct hct1568 hctBox16 hctNe hctBnd hsecPre hpreOk hp32 hs32 hpa hsa =>
        pqxdh_accept_b41_to_ret env hextCrypto.decaps_len
          hsecNe hsecBnd hct hct1568 hctBox16 hctNe hctBnd hsecPre hpreOk (hterm_imp hpreOk)
          hp32 hs32 hpa hsa (by
            change _ ⊢ postSpec.post (VDec.Lift.regsOfArgsSret [.i64 sretPtr, .i64 paramsPtr]) {}
            dsimp only [postSpec, pqxdhAcceptSpec]
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 32))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 32))
            refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_; sep_cancel)))

theorem pqxdh_accept_sym_of_ctx_ok :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  abiCallOk_pqxdh_sym_of_atom hpl
    (pqxdh_accept_atom_of_ctx_ok F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp hacc hcore hcrypto halloc_ctx hcanonCtx hro hrt hm hmemset hcanon)

end PqxdhAcceptOfCtx

abbrev pqxdh_accept_atom_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {Rep} F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @pqxdh_accept_atom_of_ctx_ok onExit pl ctx _ Rep F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)

abbrev pqxdh_accept_sym_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {Rep} F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @pqxdh_accept_sym_of_ctx_ok onExit pl ctx _ Rep F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)

/-! ## 4. Divergence / `SampleNttStuckPost` Propagation (`B0..B40` VDec + `0x354..0x398`) -/

theorem pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    {finalPost : BitVec 64 → SepProp}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyber1024DecapsulateSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp (pqxdhAcceptSubStack m) ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        finalPost)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
  have hweaken_stk : StackBelow rb0.sp cap ⊢ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) :=
    AtomSep.stackBelow_shrink hcap
  let hints' := { pqxdhAcceptHints with
    layout := { pqxdhAcceptHints.layout with maxCalleeStack := pqxdhAcceptSubStack m } }
  have hdec' : VDec.Lift.checkFnDecompiled pqxdhAcceptAtom pqxdhAcceptMachCFG hints' pqxdhAcceptIR .sysv = true :=
    checkFnDecompiled_withMaxCalleeStack (pqxdhAcceptSubStack m) pqxdhAccept_decompiled
  have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hdecGot : VDec.Lift.checkFnDecompiledGotAt pqxdhAcceptAtom pqxdhAcceptMachCFG hints' pqxdhAcceptIR .sysv = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
  have hnoGot : pqxdhAcceptMachCFG.hasGotRelocs = false := checkFnMachAtom_noGot hmach
  have hall64' : hints'.allBlockIn64 = true :=
    allBlockIn64_withMaxCalleeStack (pqxdhAcceptSubStack m) pqxdhAccept_all64
  have hcallees := pqxdhAcceptCallees_ok m (fun _ => False) (fun _ => False) (fun _ => False)
    hpl hplCanon hextCrypto hextSupp hcore halloc_ctx hcanonCtx hro hrt hm hcanon
    (calleeEntryOk_data (symId := 5) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
    (calleeEntryOk_data (symId := 8) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
    (calleeEntryOk_data (symId := 9) (symSigs := pqxdhAcceptMachCFG.symSigs)
      (sretSyms := pqxdhAcceptMachCFG.sretSyms))
  let abiSpec : AbiSpec :=
    { stackNeed := 4944 + pqxdhAcceptSubStack m
      pre := fun rb =>
        ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr⌝ ∗
        ctx ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail
      post := fun _ _ => ⌜False⌝ }
  let irSpec : IRCallSpec := abiCallSpecSret 1 0 abiSpec
  let exitHook : (VDec.IR.AllocaId → BitVec 64) → List Val → VDec.IR.BlockId → List Val → SepProp → Prop :=
    fun ab _ bid args P =>
      bid = 41 ∧
      ∃ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)) (Rest : SepProp),
        args = [.i64 paramsPtr, .i64 ctPtr, .i64 sretPtr] ∧
        ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568 ∧
        ctPtr ≠ 0#64 ∧ ctPtr.toNat + 1569 ≤ 2 ^ 64 ∧
        P = (ptsToUninit (ab 0 + 24#64) 4832 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          ptsTo ctPtr dqCt (8#8 :: ctRest) ∗ Rest)
  have hbridge : FnAbiBridgeSp hints' (pqxdhAcceptHints.blockIns[0]'(by decide))
      (fun _ => irSpec) abiSpec .sysv :=
    (VDec.Lift.fnAbiBridge_of_only_sret (argCount := 1) (retCount := 0) rfl rfl rfl
      ⟨fun _ => rfl, fun _ _ => rfl⟩).toSp
  have hcore_run := liftFnAtom_reaches_core_sp
    (inv := fun ab => (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT ∧ (ab 0).toNat % 16 = 8)
    (exitHook := exitHook)
    pqxdhAcceptAtom pqxdhAcceptMachCFG hints' pqxdhAcceptIR
    (pqxdhAcceptCallees pl m (fun _ => False) (fun _ => False) (fun _ => False))
    (fun _ => irSpec) abiSpec (pqxdhAcceptHints.blockIns[0]'(by decide)) rb0 finalPost
    hcode (gotSlotsOk_of_noGot hnoGot) hdecGot hall64' rfl hsp0
    ((hcallees.toTail (Nat.le_add_left _ _)).toSp (rb0.sp - 4944#64) rb0.sp)
    hbridge
    (fun _ hstk hsp16 hall =>
      ⟨hall 0 4856 rfl, by
        have hab_eq : VDec.Lift.allocaBaseOf hints'.layout rb0.sp 0 = (rb0.sp - 4944#64) + 8#64 := by
          unfold VDec.Lift.allocaBaseOf
          dsimp only [hints', pqxdhAcceptHints]; rfl
        rw [hab_eq]
        have hlt := rb0.sp.isLt
        have h4944 : 4944 ≤ rb0.sp.toNat := by dsimp only [hints', pqxdhAcceptHints] at hstk; omega
        bv_omega⟩)
    ?_
    (by
      refine AtomSep.pure_sepConj_elim_left fun _ => AtomSep.sepExists_elim fun _ =>
        AtomSep.pure_sepConj_elim_left fun _ => ?_
      dsimp only [abiSpec]; exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝ ∗ AtomSep.emp)
        (pure_sepConj_elim_left False.elim))
    ?_
  · have hrun : Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗ abiSpec.pre rb0)
        finalPost := by
      simpa [pqxdhAcceptMachCFG, hints', pqxdhAcceptHints] using hcore_run
    refine Reaches.mono_pre ?_ hrun
    dsimp only [abiSpec]
    refine Entails.trans (by rw [← pers_dup ctx]; sep_rw [hweaken_stk]; sep_perm :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail) ⊢
      ((ctx ∗ ctx) ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail)) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
    sep_perm
  · intro ab args ⟨hab_bnd, hab_mod16⟩
    refine irReachesExit_abiSret1 fun a8 a0 => ?_
    dsimp only [abiSpec]
    refine IRReachesExit.conseq
      (by sep_perm : _ ⊢ ⌜a8 = sretPtr ∧ a0 = paramsPtr⌝ ∗
        (ctx ∗ ptsToUninit sretPtr 104 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail ∗
          VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)) ?_
    refine IRReachesExit.pure_left fun ⟨hsretEq, hparEq⟩ => ?_
    subst a8 a0
    let env : PqxdhVDecEnv F kyberDecaps ctx m (fun _ => False) (fun _ => False) (fun _ => False)
        (fun retVals => irSpec.post [.i64 sretPtr, .i64 paramsPtr] retVals ∗
          VDec.IR.allocasUninit ab pqxdhAcceptIR.allocas 0)
        (fun retVals => irSpec.post [.i64 sretPtr, .i64 paramsPtr] retVals)
        (exitHook ab [.i64 sretPtr, .i64 paramsPtr]) :=
      { ab := ab
        sretPtr := sretPtr, paramsPtr := paramsPtr, ctBoxPtr := ctBoxPtr
        dqP := dqP, dqCt := dqCt
        ourIk := ourIk, ourIdSk := ourIdSk, ourSpkKp := ourSpkKp
        theirIk := theirIk, theirEk := theirEk
        kpkPub := kpkPub, kpkSec := kpkSec, ctBs := ctBs
        ourOpkKp := ourOpkKp, selfSess := selfSess
        physAvail := physAvail, slotsAvail := slotsAvail
        hab_bnd := hab_bnd, hab_mod16 := hab_mod16, hsretAl := hsretAl, hsret104 := hsret104
        hpa0 := hpa0, hsa0 := hsa0
        hacc := hacc, hcanonCtx := hcanonCtx
        hpost_of_tail := by dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm
        hret_err := fun err _ _ heval _ _ =>
          False.elim (pqxdhAcceptEval_ne_err_of_preDecapsOk F kyberDecaps
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp hpreOk err heval) }
    exact IRReachesExit.conseq (by dsimp only [VDec.IR.allocasUninit, pqxdhAcceptIR]; sep_perm)
      (pqxdh_accept_b0_to_b41 env fun secBuf ctPtr pa sa secPre ctRest
        _ _ hct hct1568 _ hctNe hctBnd _ _ _ _ _ _ =>
        IRReachesExit.conseq (by sep_perm)
          (IRReachesExit.exit_hook ⟨rfl, ctPtr, ctRest,
            ctx ∗ ptsToU64 (ab 0) .full 192#64 ∗ ptsToU64 (ab 0 + 8#64) .full secBuf ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
              ptsToUninit sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
              ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
              m.Block secBuf 192 ∗ ptsToU64 ctBoxPtr dqCt ctPtr ∗
              ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
              (if dqCt = .full then m.Block ctPtr 1569 else emp) ∗ m.Heap pa sa,
            rfl, hct, hct1568, hctNe, hctBnd, rfl⟩))
  · -- Machine-level `hExitHook` at `B41` (`0x354..0x398` + `bl kyber1024::decapsulate`)
    intro entryArgs bid args P mb bin st0 paramTys rb
      _ hsp_bound hex hmb hbin hinit hrel
    obtain ⟨rfl, ctPtr, ctRest, Rest, rfl, hct, hct1568, hctNe, hctBnd, rfl⟩ := hex
    have hmb_eq : mb = GeneratedLean.VDec.PqxdhAcceptDecomp.pqxdhAccept_blk_41 := by
      simpa [pqxdhAcceptMachCFG] using hmb.symm
    have hbin_eq : bin = pqxdhAcceptHints.blockIns[41]'(by decide) := by
      have h41 : hints'.blockIns[41]? = some (pqxdhAcceptHints.blockIns[41]'(by decide)) := rfl
      exact Option.some.inj (hbin.symm.trans h41)
    subst hmb_eq hbin_eq
    have hinit' : VDec.Lift.initFnBlockState pqxdhAcceptHints.layout
        (pqxdhAcceptHints.blockIns[41]'(by decide)) = some (st0, paramTys) := hinit
    have ⟨hspOff, hnextId, hgpr29, hgpr20, hgpr21⟩ :
        st0.spOff = -4944 ∧ st0.nextId = 3 ∧
        st0.gpr.get 29 = some (.entrySp (-80)) ∧
        st0.gpr.get 20 = some (.ssa 0 .i64) ∧
        st0.gpr.get 21 = some (.ssa 1 .i64) := by
      have hv : Option.map
          (fun p => (p.1.spOff, p.1.nextId, p.1.gpr.get 29, p.1.gpr.get 20, p.1.gpr.get 21))
          (VDec.Lift.initFnBlockState pqxdhAcceptHints.layout (pqxdhAcceptHints.blockIns[41]'(by decide))) =
          some (-4944, 3, some (.entrySp (-80)), some (.ssa 0 .i64), some (.ssa 1 .i64)) := by decide
      rw [hinit'] at hv
      have hv' := Option.some.inj hv
      simp only [Prod.mk.injEq] at hv'
      exact hv'
    have hsp_rb : rb.sp = rb0.sp - 4944#64 := by
      have h := hrel.sp_eq; rw [hspOff] at h; rw [h]; bv_omega
    have hx29_rb : rb.x29 = (rb0.sp - 4944#64) + 4864#64 := by
      have h := (hrel.gpr_ok 29#5 (.entrySp (-80)) (by decide) hgpr29).2
      dsimp only [VDec.Lift.symValDenotes64] at h
      have h' : rb.x29 = rb0.sp + BitVec.ofInt 64 (-80) := h
      rw [h']; bv_omega
    have hx20_rb : rb.x20 = paramsPtr := by
      have h := (hrel.gpr_ok 20#5 (.ssa 0 .i64) (by decide) hgpr20).2
      rw [hnextId] at h
      dsimp only [VDec.Lift.symValDenotes64, VDec.IR.envGet, VDec.Lift.toDeBruijn] at h
      injection h.symm
    have hx21_rb : rb.x21 = ctPtr := by
      have h := (hrel.gpr_ok 21#5 (.ssa 1 .i64) (by decide) hgpr21).2
      rw [hnextId] at h
      dsimp only [VDec.Lift.symValDenotes64, VDec.IR.envGet, VDec.Lift.toDeBruijn] at h
      injection h.symm
    have hab0_eq : VDec.Lift.allocaBaseOf hints'.layout rb0.sp 0 = (rb0.sp - 4944#64) + 8#64 := by
      unfold VDec.Lift.allocaBaseOf; dsimp only [hints', pqxdhAcceptHints]; rfl
    rw [hab0_eq, show ((rb0.sp - 4944#64) + 8#64) + 24#64 = (rb0.sp - 4944#64) + 0x20#64 by bv_omega]
    dsimp only [GeneratedLean.VDec.PqxdhAcceptDecomp.pqxdhAccept_blk_41]
    have hsp_lt := rb0.sp.isLt
    have hsp4944 : 4944 ≤ rb0.sp.toNat := by dsimp only [hints', pqxdhAcceptHints] at hsp_bound; omega
    have hr_eq : rb = { rb with sp := rb0.sp - 4944#64, x20 := paramsPtr, x21 := ctPtr, x29 := (rb0.sp - 4944#64) + 4864#64 } := by
      cases rb; subst hsp_rb hx20_rb hx21_rb hx29_rb; rfl
    rw [hr_eq]; clear hr_eq
    dsimp only [RecipientParamsOwn, KemKeyPairOwn]
    sym_open_inv as ⟨_pad6, _hpar304, _hpad6, _hkem, _hkpkPub, hkpkSec3168⟩
    conv in RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) _ _ =>
      dsimp only [RustBoxSliceOwn]
    sym_open_inv as ⟨kpkSecPtr, _, _, _, hkSecPtrBnd⟩
    rcases hk_eq : kpkSec with _ | ⟨k0, kTail⟩
    · simp [hk_eq] at hkpkSec3168
    rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
    · simp [hct_eq] at hct1568
    have hkTail3167 : kTail.length = 3167 := by rw [hk_eq] at hkpkSec3168; simpa using hkpkSec3168
    have hcTail1567 : cTail.length = 1567 := by rw [hct_eq] at hct1568; simpa using hct1568
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
    have hsp_kpk := ptsTo_cons_eq (p := kpkSecPtr) (dq := dqP) (b := k0) (tl := kTail) (by simp [hkTail3167])
    have hsp_ct : ptsTo ctPtr dqCt (8#8 :: c0 :: cTail) =
        (ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗ ptsTo (ctPtr + 2#64) dqCt cTail) := by
      rw [ptsTo_cons_eq (by simp [hcTail1567]), ptsTo_cons_eq (by simp [hcTail1567]),
          show (ctPtr + 1#64) + 1#64 = ctPtr + 2#64 by bv_omega]
    have hsp_stk := split_uninit4832 ((rb0.sp - 4944#64) + 0x20#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_stk
    dsimp only [hints', pqxdhAcceptHints, ptsToU8] at hsp_kpk hsp_ct ⊢
    rw [hsp_kpk, hsp_ct, hsp_stk,
        show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega,
        show (BitVec.ofNat 64 852 : BitVec 64) = 0x354#64 from rfl]
    have v36c := hpl.no_veneers pqxdhAcceptAtom.id 0x36c
    have v388 := hpl.no_veneers pqxdhAcceptAtom.id 0x388
    have v398 := hpl.no_veneers pqxdhAcceptAtom.id 0x398
    have hmc_kpk : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqP kTail) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dqP kTail hpl.runtime.sym_memcpy)
    have hmc_ct : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqCt cTail) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dqCt cTail hpl.runtime.sym_memcpy)
    sym_steps to 0x36c
    have hal_sp20 : ((rb0.sp - 4944#64) + 0x20#64).toNat % 16 = 0 := by bv_omega
    have hal_spc80 : ((rb0.sp - 4944#64) + 0xc80#64).toNat % 16 = 0 := by bv_omega
    rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0x20#64) hal_sp20,
        show ((rb0.sp - 4944#64) + 0x20#64) + 1#64 = (rb0.sp - 4944#64) + 33#64 by bv_omega,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) = BitVec.ofNat 64 kTail.length by rw [hkTail3167]; rfl,
        show (3167 : Nat) = (BitVec.ofNat 64 kTail.length).toNat by rw [hkTail3167]; rfl]
    sym_call hmc_kpk
    sym_steps to 0x388
    rw [orr_one_of_align16 ((rb0.sp - 4944#64) + 0xc80#64) hal_spc80,
        show ((rb0.sp - 4944#64) + 0xc80#64) + 1#64 = (rb0.sp - 4944#64) + 3201#64 by bv_omega,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) = BitVec.ofNat 64 cTail.length by rw [hcTail1567]; rfl,
        show (1567 : Nat) = (BitVec.ofNat 64 cTail.length).toNat by rw [hcTail1567]; rfl]
    sym_call hmc_ct
    sym_steps to 0x398
    have hk0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 := by ext i hi; simp
    have hc0_tr : BitVec.truncate 8 (BitVec.zeroExtend 64 c0) = c0 := by ext i hi; simp
    have hmerge_kpk := (ptsTo_cons_eq (p := (rb0.sp - 4944#64) + 0x20#64) (dq := .full) (b := k0) (tl := kTail) (by simp [hkTail3167])).symm
    have hmerge_ct := (ptsTo_cons_eq (p := (rb0.sp - 4944#64) + 0xc80#64) (dq := .full) (b := c0) (tl := cTail) (by simp [hcTail1567])).symm
    dsimp only [ptsToU8] at hmerge_kpk hmerge_ct
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmerge_kpk hmerge_ct
    rw [hk0_tr, hc0_tr]
    sep_rw [hmerge_kpk]; sep_rw [hmerge_ct]
    sym_bind_regs rbPreCall
    change Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + BitVec.ofNat 64 0x398) _ _
    refine Reaches.mono_pre ?_
      (step_atom_call26_enter (rb := rbPreCall)
        (R := StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
          ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full (k0 :: kTail) ∗
          ptsTo ((rb0.sp - 4944#64) + 0xc80#64) .full (c0 :: cTail) ∗
          ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 32)
        (atom := pqxdhAcceptAtom) (off := 0x398)
        (r := { offset := 0x398, kind := .call26,
                target := .sym kyber1024DecapsulateSym false, addend := 0 })
        hcode (by atom_decide) rfl rfl rfl v398 (by atom_decide) (by decide) ?_)
    · sep_cancel
    have htb : pl.targetBase (.sym kyber1024DecapsulateSym false) =
        pl.symAddr kyber1024DecapsulateSym := rfl
    rw [htb]
    refine Reaches.mono_pre ?_
      (hdecaps_stuck { rbPreCall with x30 := (pl.atomAddr pqxdhAcceptAtom.id + BitVec.ofNat 64 0x398) + 4#64 }
        (c0 :: cTail) emp (by dsimp only [rbPreCall]; bv_omega) hkpkSec3168 (by rw [← hct_eq]; exact hct1568) hdiv)
    dsimp only [rbPreCall, hints', pqxdhAcceptHints]
    rw [hk_eq, show (rb0.sp - 4944#64) + 4864#64 - 96#64 = (rb0.sp - 4944#64) + 0x12a0#64 by bv_omega]
    sep_cancel

abbrev pqxdh_accept_atom_stuck :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {heap} {Rep} F kyberDecaps m rb0
      sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
      hcore halloc_ctx hcanonCtx hro hrt hm hcanon =>
    @pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx onExit pl ctx _ heap Rep (SampleNttStuckPost pl)
      F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
      hcore halloc_ctx hcanonCtx hro hrt hm hcanon
      (fun rbDec _ _ _ hkLen _ hdiv' => by
        refine Reaches.mono_pre ?_
          (Reaches.refl_post onExit (pl.symAddr kyber1024DecapsulateSym) (SampleNttStuckPost pl))
        unfold SampleNttStuckPost
        refine Entails.trans ?_ (sepExists_intro _ rbDec)
        refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
        refine Entails.trans ?_ (sepExists_intro _ kpkSec)
        refine Entails.trans ?_ (sepExists_intro _ emp)
        refine pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hkLen, hdiv'⟩)) ?_; sep_cancel)

abbrev pqxdh_accept_sym_stuck :=
  fun {onExit} {pl : LinkPlacement} {ctx} [SepPersistent ctx] {heap} {Rep} F kyberDecaps m rb0
      sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      (hpl : ProtocolPlacementCore pl) hplCanon hextCrypto hextSupp hrat hcore halloc_ctx hcanonCtx hro hrt hm hcanon
      hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0 =>
    (show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51).symm ▸
      (@pqxdh_accept_atom_stuck onExit pl ctx _ heap Rep F kyberDecaps m rb0
        sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
        hpl hplCanon hextCrypto hextSupp hrat hcore halloc_ctx hcanonCtx hro hrt hm hcanon
        hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0)

end LibsignalBinary.Proofs.Protocol.Pqxdh3
