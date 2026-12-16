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
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Block -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.LibsignalAesCbc
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv

/-!
# Shared Placement, Context, Pure CBC-PKCS#7 Lemmas, & `AbiSpec`s (`Crypto.Aes.CbcDefs`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDefs

open Arm64
open AtomSep (SepProp SepPersistent Dfrac AbiSpec CodeAtomLoaded RODataAtomLoaded ptsTo ptsToUninit ptsToU8 ptsToU64)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc aes256Dec)
open CryptoGames.CBC (
  AesKey Block Plain cbcEncrypt cbcDecryptBlocks chunks16 blockToBytesLE bytesToBlock
  padLen nBlocks pkcs7Bytes pkcs7Blocks pkcs7Unpad cbcDecRaw
)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey blockToBytes)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
  rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom
)
open LibsignalBinary.Generated.Protocol (
  rNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encryptAtom
  rNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decryptAtom
  lanon_b2e906ae7460179022d5dd0225b3d3a2_77Atom lanon_b2e906ae7460179022d5dd0225b3d3a2_78Atom
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  featuresAesStorageSym featuresAesInitInnerSym AesHwStorageInv
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (
  armv8Encrypt15Atom armv8Decrypt15Atom armv8DecryptPar17Atom
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom dropDecryptorAes256Atom u128ToBytesLE_bytesToU128LE
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (Armv8ExpandKeyCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE u128ToBytesLE)

/-! ## 1. Mangled Symbols, Atom Aliases, Placement, & Persistent Context -/

@[expose] def aes256CbcEncryptSym : String :=
  "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encrypt"

@[expose] def aes256CbcDecryptSym : String :=
  "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt"

abbrev aes256CbcEncryptAtom : AtomSep.ObjLink.CodeAtom :=
  rNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encryptAtom

abbrev aes256CbcDecryptAtom : AtomSep.ObjLink.CodeAtom :=
  rNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decryptAtom

abbrev aesDecFailedErrAtom : AtomSep.ObjLink.ObjDataAtom :=
  lanon_b2e906ae7460179022d5dd0225b3d3a2_77Atom

abbrev aesDecBadLenErrAtom : AtomSep.ObjLink.ObjDataAtom :=
  lanon_b2e906ae7460179022d5dd0225b3d3a2_78Atom

/-- Static symbol-to-atom placement equalities for hardware AES-256-CBC. -/
structure AesCbcPlacement (pl : LinkPlacement) : Prop where
  sym_aes_cbc_encrypt : pl.symAddr aes256CbcEncryptSym = pl.atomAddr aes256CbcEncryptAtom.id := by decide
  sym_aes_cbc_decrypt : pl.symAddr aes256CbcDecryptSym = pl.atomAddr aes256CbcDecryptAtom.id := by decide
  sym_features_aes_storage :
    pl.symAddr featuresAesStorageSym =
      pl.atomAddr rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom.id := by decide
  sym_features_aes_init_inner :
    pl.symAddr featuresAesInitInnerSym =
      pl.atomAddr rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id := by decide
  sym_getauxval_hwcap :
    pl.symAddr getauxvalHwcapSym =
      pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id := by decide
  ven_init_inner :
    pl.veneerAt rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none := by decide
  ven_getauxval_hwcap :
    pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none := by decide
  no_veneer_enc : ∀ off, pl.veneerAt aes256CbcEncryptAtom.id off = none := by intro _; rfl
  no_veneer_dec : ∀ off, pl.veneerAt aes256CbcDecryptAtom.id off = none := by intro _; rfl

/-- Persistent code + `.rodata` context for hardware ARMv8 AES-256-CBC. -/
@[expose] def AesCbcHwCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded aes256CbcEncryptAtom pl ∗
  CodeAtomLoaded aes256CbcDecryptAtom pl ∗
  CodeAtomLoaded armv8Encrypt15Atom pl ∗
  CodeAtomLoaded armv8Decrypt15Atom pl ∗
  CodeAtomLoaded armv8DecryptPar17Atom pl ∗
  CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗
  CodeAtomLoaded dropDecryptorAes256Atom pl ∗
  Armv8ExpandKeyCtx pl ∗
  CodeAtomLoaded rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl ∗
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl ∗
  RODataAtomLoaded aesDecFailedErrAtom pl ∗
  RODataAtomLoaded aesDecBadLenErrAtom pl

instance instSepPersistentAesCbcHwCtx (pl : LinkPlacement) :
    SepPersistent (AesCbcHwCtx pl) := by unfold AesCbcHwCtx; infer_instance

/-! ## 2. Little-Endian Block/Key Bridges -/

theorem bytesToKey_eq_bytesToKey32 (bs : List (BitVec 8)) : bytesToKey bs = bytesToKey32 bs := rfl
theorem u128ToBytesLE_eq_blockToBytesLE (b : Block) : u128ToBytesLE b = blockToBytesLE b := rfl

theorem bytesToU128LE_eq_bytesToBlock {bs : List (BitVec 8)} (h : bs.length = 16) :
    bytesToU128LE bs = bytesToBlock bs :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv.bytesToU128LE_eq_bytesToBlock h

theorem blockToBytesLE_bytesToBlock {bs : List (BitVec 8)} (h : bs.length = 16) :
    blockToBytesLE (bytesToBlock bs) = bs := by
  rw [← bytesToU128LE_eq_bytesToBlock h, ← u128ToBytesLE_eq_blockToBytesLE]
  exact u128ToBytesLE_bytesToU128LE h

/-! ## 3. Pure CBC-PKCS#7 Encryption Decomposition Lemmas -/

@[expose] def cbcEncBlocks (f : Block → Block) (prev : Block) : List Block → List Block
  | [] => []
  | b :: bs => let c := f (b ^^^ prev); c :: cbcEncBlocks f c bs

@[expose] def cbcChain (f : Block → Block) (prev : Block) : List Block → Block
  | [] => prev
  | b :: bs => cbcChain f (f (b ^^^ prev)) bs

theorem cbcEncBlocks_append (f : Block → Block) (prev : Block) (xs ys : List Block) :
    cbcEncBlocks f prev (xs ++ ys) =
      cbcEncBlocks f prev xs ++ cbcEncBlocks f (cbcChain f prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons b _ ih => simp only [List.cons_append, cbcEncBlocks, cbcChain, ih]

theorem cbcChain_append (f : Block → Block) (prev : Block) (xs ys : List Block) :
    cbcChain f prev (xs ++ ys) = cbcChain f (cbcChain f prev xs) ys := by
  induction xs generalizing prev with | nil => rfl | cons _ _ ih => exact ih _

private theorem toList_cbcEncrypt (f : Block → Block) :
    ∀ {n : Nat} (prev : Block) (v : List.Vector Block n),
      (cbcEncrypt f prev v).toList = cbcEncBlocks f prev v.toList
  | 0, _, ⟨[], _⟩ => rfl
  | n + 1, prev, ⟨b :: bs, hl⟩ => by
    have hbs : bs.length = n := by simp at hl; omega
    exact congrArg (f (b ^^^ prev) :: ·) (toList_cbcEncrypt f (f (b ^^^ prev)) ⟨bs, hbs⟩)

theorem length_blockToBytesLE (b : Block) : (blockToBytesLE b).length = 16 := by
  simp [blockToBytesLE]

theorem length_flatMap_blockToBytesLE (cs : List Block) :
    (cs.flatMap blockToBytesLE).length = 16 * cs.length := by
  induction cs with | nil => rfl | cons _ _ ih => simp [length_blockToBytesLE, ih]; omega

theorem length_cbcEncBlocks_flatMap (f : Block → Block) (prev : Block) (bs : List Block) :
    ((cbcEncBlocks f prev bs).flatMap blockToBytesLE).length = 16 * bs.length := by
  induction bs generalizing prev with
  | nil => rfl
  | cons _ _ ih => simp only [cbcEncBlocks, List.flatMap_cons, List.length_append,
      List.length_cons, length_blockToBytesLE, ih]; omega

@[expose] def ptFullBlocks (pt : List (BitVec 8)) : List Block :=
  List.ofFn fun i : Fin (pt.length / 16) => bytesToBlock ((pt.drop (16 * i.val)).take 16)

theorem length_ptFullBlocks (pt : List (BitVec 8)) : (ptFullBlocks pt).length = pt.length / 16 := by
  simp [ptFullBlocks]

theorem ptFullBlocks_take_zero (pt : List (BitVec 8)) : (ptFullBlocks pt).take 0 = [] := rfl

theorem ptFullBlocks_take_all (pt : List (BitVec 8)) :
    (ptFullBlocks pt).take (pt.length / 16) = ptFullBlocks pt :=
  List.take_of_length_le (by simp [ptFullBlocks])

theorem ptFullBlocks_take_succ (pt : List (BitVec 8)) {i : Nat} (hi : i < pt.length / 16) :
    (ptFullBlocks pt).take (i + 1) =
      (ptFullBlocks pt).take i ++ [bytesToBlock ((pt.drop (16 * i)).take 16)] := by
  have hi' : i < (ptFullBlocks pt).length := by simp [ptFullBlocks, hi]
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some]; simp [ptFullBlocks]

theorem cbcEncBlocks_take_succ_flatMap (f : Block → Block) (iv : Block)
    (pt : List (BitVec 8)) {i : Nat} (hi : i < pt.length / 16) :
    (cbcEncBlocks f iv ((ptFullBlocks pt).take (i + 1))).flatMap blockToBytesLE =
      (cbcEncBlocks f iv ((ptFullBlocks pt).take i)).flatMap blockToBytesLE ++
        blockToBytesLE (f (bytesToBlock ((pt.drop (16 * i)).take 16) ^^^
          cbcChain f iv ((ptFullBlocks pt).take i))) := by
  rw [ptFullBlocks_take_succ pt hi, cbcEncBlocks_append, List.flatMap_append]; simp [cbcEncBlocks]

theorem cbcChain_take_succ (f : Block → Block) (iv : Block)
    (pt : List (BitVec 8)) {i : Nat} (hi : i < pt.length / 16) :
    cbcChain f iv ((ptFullBlocks pt).take (i + 1)) =
      f (bytesToBlock ((pt.drop (16 * i)).take 16) ^^^
        cbcChain f iv ((ptFullBlocks pt).take i)) := by
  rw [ptFullBlocks_take_succ pt hi, cbcChain_append]; rfl

@[expose] def pkcs7TailBytes (pt : List (BitVec 8)) : List (BitVec 8) :=
  pt.drop (16 * (pt.length / 16)) ++
    List.replicate (padLen pt.length) (BitVec.ofNat 8 (padLen pt.length))

theorem pkcs7TailBytes_length (pt : List (BitVec 8)) : (pkcs7TailBytes pt).length = 16 := by
  unfold pkcs7TailBytes padLen; rw [List.length_append, List.length_drop, List.length_replicate]; omega

private theorem toList_pkcs7Blocks_eq (pt : List (BitVec 8)) :
    (pkcs7Blocks (⟨pt, rfl⟩ : Plain pt.length)).toList =
      ptFullBlocks pt ++ [bytesToBlock (pkcs7TailBytes pt)] := by
  apply List.ext_getElem
  · simp [pkcs7Blocks, ptFullBlocks, nBlocks]
  · intro i hi1 _
    simp only [pkcs7Blocks, List.Vector.toList_ofFn, List.getElem_ofFn]
    have hq : i ≤ pt.length / 16 := by simp [pkcs7Blocks, nBlocks] at hi1; omega
    by_cases hlt : i < pt.length / 16
    · rw [List.getElem_append_left (by simp [ptFullBlocks]; exact hlt)]
      simp only [ptFullBlocks, List.getElem_ofFn, pkcs7Bytes, List.Vector.toList_mk]
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · have hi_eq : i = pt.length / 16 := by omega
      subst hi_eq; rw [List.getElem_append_right (by simp [ptFullBlocks])]
      simp only [ptFullBlocks, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
        pkcs7Bytes, List.Vector.toList_mk]
      rw [List.drop_append_of_le_length (by omega),
        show pt.drop (16 * (pt.length / 16)) ++ _ = pkcs7TailBytes pt from rfl,
        List.take_of_length_le (by rw [pkcs7TailBytes_length])]

theorem aesCbcEncrypt_split_tail (E : AesKey → Block → Block) (k : AesKey)
    (iv : Block) (pt : List (BitVec 8)) :
    aesCbcEncrypt E k iv pt =
      (cbcEncBlocks (E k) iv (ptFullBlocks pt)).flatMap blockToBytesLE ++
        blockToBytesLE (E k (bytesToBlock (pkcs7TailBytes pt) ^^^
          cbcChain (E k) iv (ptFullBlocks pt))) := by
  unfold aesCbcEncrypt
  change ((cbcEncrypt (E k) iv (pkcs7Blocks (⟨pt, rfl⟩ : Plain pt.length))).toList).flatMap
      blockToBytesLE = _
  rw [toList_cbcEncrypt, toList_pkcs7Blocks_eq, cbcEncBlocks_append, List.flatMap_append]
  simp [cbcEncBlocks]

theorem aesCbcEncrypt_length (E : AesKey → Block → Block) (k : AesKey)
    (iv : Block) (pt : List (BitVec 8)) :
    (aesCbcEncrypt E k iv pt).length = (pt.length / 16 + 1) * 16 := by
  rw [aesCbcEncrypt_split_tail, List.length_append, length_cbcEncBlocks_flatMap, length_blockToBytesLE]
  simp only [ptFullBlocks, List.length_ofFn]; omega

/-! ## 4. Pure CBC-PKCS#7 Decryption & Unpadding Lemmas -/

theorem aesCbcDecrypt_of_badLen (D : AesKey → Block → Block) (k : AesKey) (iv : Block)
    {ct : List (BitVec 8)} (hbad : ct.length = 0 ∨ ct.length % 16 ≠ 0) :
    aesCbcDecrypt D k iv ct = none := by
  unfold aesCbcDecrypt cbcDecRaw
  have hbad' : ct = [] ∨ ct.length % 16 ≠ 0 :=
    hbad.imp List.eq_nil_of_length_eq_zero id
  simp only [hbad', ↓reduceIte]

theorem aesCbcDecrypt_of_aligned (D : AesKey → Block → Block) (k : AesKey) (iv : Block)
    {ct : List (BitVec 8)} (hnb : ¬ (ct.length = 0 ∨ ct.length % 16 ≠ 0)) :
    aesCbcDecrypt D k iv ct =
      pkcs7Unpad ((cbcDecryptBlocks (D k) iv (chunks16 ct)).flatMap blockToBytesLE) := by
  unfold aesCbcDecrypt cbcDecRaw
  have hnb' : ¬ (ct = [] ∨ ct.length % 16 ≠ 0) := fun h =>
    hnb (h.imp (fun h0 => by subst h0; rfl) id)
  simp only [hnb', ↓reduceIte]

private def cbcLastBlock (prev : Block) : List Block → Block
  | [] => prev
  | c :: cs => cbcLastBlock c cs

private theorem cbcDecryptBlocks_append (g : Block → Block) (prev : Block) (xs ys : List Block) :
    cbcDecryptBlocks g prev (xs ++ ys) =
      cbcDecryptBlocks g prev xs ++ cbcDecryptBlocks g (cbcLastBlock prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl | cons _ _ ih => simp only [List.cons_append, cbcDecryptBlocks, cbcLastBlock, ih]

private theorem cbcLastBlock_snoc (prev c : Block) (xs : List Block) :
    cbcLastBlock prev (xs ++ [c]) = c := by
  induction xs generalizing prev with | nil => rfl | cons _ _ ih => exact ih _

@[expose] def cbcChainAt (iv ct : List (BitVec 8)) (m : Nat) : List (BitVec 8) :=
  if m = 0 then iv else (ct.drop (16 * (m - 1))).take 16

theorem cbcChainAt_zero (iv ct : List (BitVec 8)) : cbcChainAt iv ct 0 = iv := rfl

theorem cbcChainAt_succ (iv ct : List (BitVec 8)) (m : Nat) :
    cbcChainAt iv ct (m + 1) = (ct.drop (16 * m)).take 16 := by simp [cbcChainAt]

theorem cbcChainAt_length {iv ct : List (BitVec 8)} {m : Nat}
    (hiv : iv.length = 16) (hm : 16 * m ≤ ct.length) : (cbcChainAt iv ct m).length = 16 := by
  unfold cbcChainAt; split; · exact hiv
  rw [List.length_take, List.length_drop]; omega

theorem chunks16_length (ct : List (BitVec 8)) : (chunks16 ct).length = ct.length / 16 := by
  simp [chunks16]

theorem chunks16_getElem (ct : List (BitVec 8)) (i : Nat) (hi : i < (chunks16 ct).length) :
    (chunks16 ct)[i] = bytesToBlock ((ct.drop (16 * i)).take 16) := by simp [chunks16]

theorem chunks16_take_succ {ct : List (BitVec 8)} {m : Nat} (hm : m < ct.length / 16) :
    (chunks16 ct).take (m + 1) =
      (chunks16 ct).take m ++ [bytesToBlock ((ct.drop (16 * m)).take 16)] := by
  have hm' : m < (chunks16 ct).length := by rw [chunks16_length]; exact hm
  rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some, chunks16_getElem ct m hm']

private theorem cbcLastBlock_chunks16_take {iv ct : List (BitVec 8)} {m : Nat}
    (hm : m ≤ ct.length / 16) :
    cbcLastBlock (bytesToBlock iv) ((chunks16 ct).take m) = bytesToBlock (cbcChainAt iv ct m) := by
  induction m with
  | zero => rfl
  | succ m _ => rw [chunks16_take_succ (ct := ct) (by omega), cbcLastBlock_snoc, cbcChainAt_succ]

@[expose] def cbcPrefixBytes (key iv ct : List (BitVec 8)) (m : Nat) : List (BitVec 8) :=
  (cbcDecryptBlocks (aes256Dec (bytesToKey32 key)) (bytesToBlock iv)
    ((chunks16 ct).take m)).flatMap blockToBytesLE

theorem cbcPrefixBytes_zero (key iv ct : List (BitVec 8)) : cbcPrefixBytes key iv ct 0 = [] := rfl

theorem cbcPrefixBytes_length {key iv ct : List (BitVec 8)} {m : Nat}
    (hm : m ≤ ct.length / 16) : (cbcPrefixBytes key iv ct m).length = 16 * m := by
  have hdec (g : Block → Block) (p : Block) (xs : List Block) :
      (cbcDecryptBlocks g p xs).length = xs.length := by
    induction xs generalizing p with | nil => rfl | cons _ _ ih => simp [cbcDecryptBlocks, ih]
  unfold cbcPrefixBytes
  rw [length_flatMap_blockToBytesLE, hdec, List.length_take, chunks16_length, Nat.min_eq_left hm, Nat.mul_comm]

theorem cbcPrefixBytes_full (key iv ct : List (BitVec 8)) :
    cbcPrefixBytes key iv ct (ct.length / 16) =
      (cbcDecryptBlocks (aes256Dec (bytesToKey32 key)) (bytesToBlock iv)
        (chunks16 ct)).flatMap blockToBytesLE := by
  unfold cbcPrefixBytes; rw [List.take_of_length_le (by rw [chunks16_length])]

theorem cbcPrefixBytes_step1 (key iv ct : List (BitVec 8)) {m : Nat} (hm : m < ct.length / 16) :
    cbcPrefixBytes key iv ct m ++
        blockToBytesLE (aes256Dec (bytesToKey32 key) (bytesToBlock ((ct.drop (16 * m)).take 16)) ^^^
          bytesToBlock (cbcChainAt iv ct m)) =
      cbcPrefixBytes key iv ct (m + 1) := by
  unfold cbcPrefixBytes
  rw [chunks16_take_succ hm, cbcDecryptBlocks_append, List.flatMap_append,
      cbcLastBlock_chunks16_take (Nat.le_of_lt hm)]
  simp [cbcDecryptBlocks]

private theorem getLast?_eq_getD_last {bs : List (BitVec 8)} (hpos : 0 < bs.length) :
    bs.getLast? = some (bs.getD (bs.length - 1) 0#8) := by
  have hne : bs ≠ [] := List.ne_nil_of_length_pos hpos
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem pkcs7Unpad_of_bad_last {bs : List (BitVec 8)} {numBlocks : Nat}
    (hlen : bs.length = 16 * numBlocks) (hpos : 0 < numBlocks)
    (hbad : ¬ (1 ≤ (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ∧
               (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ 16)) :
    pkcs7Unpad bs = none := by
  unfold pkcs7Unpad
  rw [getLast?_eq_getD_last (by omega), show bs.length - 1 = 16 * (numBlocks - 1) + 15 by omega]
  dsimp only; set last := bs.getD (16 * (numBlocks - 1) + 15) 0#8
  simp only [show last.toNat = 0 ∨ last.toNat > 16 ∨ last.toNat > bs.length by omega, ↓reduceIte]

theorem pkcs7Unpad_of_mismatch {bs : List (BitVec 8)} {numBlocks j : Nat}
    (hlen : bs.length = 16 * numBlocks) (hpos : 0 < numBlocks)
    (hlo : 1 ≤ (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat)
    (hhi : (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ 16)
    (hj1 : 16 - (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ j) (hj2 : j < 15)
    (hne : bs.getD (16 * (numBlocks - 1) + j) 0#8 ≠ bs.getD (16 * (numBlocks - 1) + 15) 0#8) :
    pkcs7Unpad bs = none := by
  unfold pkcs7Unpad
  rw [getLast?_eq_getD_last (by omega), show bs.length - 1 = 16 * (numBlocks - 1) + 15 by omega]
  dsimp only; set last := bs.getD (16 * (numBlocks - 1) + 15) 0#8
  have h1 : ¬ (last.toNat = 0 ∨ last.toNat > 16 ∨ last.toNat > bs.length) := by omega
  have h2 : (bs.drop (bs.length - last.toNat)).all (· == last) = false := by
    rw [List.all_eq_false]
    have hlt : j - (16 - last.toNat) < (bs.drop (bs.length - last.toNat)).length := by
      rw [List.length_drop]; omega
    refine ⟨bs[16 * (numBlocks - 1) + j]'(by omega), ?_, ?_⟩
    · rw [← show (bs.drop (bs.length - last.toNat))[j - (16 - last.toNat)]'hlt =
        bs[16 * (numBlocks - 1) + j]'(by omega) by rw [List.getElem_drop]; congr 1; omega]
      exact List.getElem_mem hlt
    · simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hne
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

theorem pkcs7Unpad_of_all_eq {bs : List (BitVec 8)} {numBlocks : Nat}
    (hlen : bs.length = 16 * numBlocks) (hpos : 0 < numBlocks)
    (hlo : 1 ≤ (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat)
    (hhi : (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ 16)
    (hall : ∀ j, 16 - (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ j → j < 15 →
      bs.getD (16 * (numBlocks - 1) + j) 0#8 = bs.getD (16 * (numBlocks - 1) + 15) 0#8) :
    pkcs7Unpad bs =
      some (bs.take (16 * numBlocks - (bs.getD (16 * (numBlocks - 1) + 15) 0#8).toNat)) := by
  unfold pkcs7Unpad
  rw [getLast?_eq_getD_last (by omega), show bs.length - 1 = 16 * (numBlocks - 1) + 15 by omega]
  dsimp only; set last := bs.getD (16 * (numBlocks - 1) + 15) 0#8
  have h1 : ¬ (last.toNat = 0 ∨ last.toNat > 16 ∨ last.toNat > bs.length) := by omega
  have h2 : (bs.drop (bs.length - last.toNat)).all (· == last) = true := by
    rw [List.all_eq_true]; intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_drop] at hk; rw [List.getElem_drop, beq_iff_eq]
    set j := (16 - last.toNat) + k
    rw [show bs[(bs.length - last.toNat) + k]'(by omega) = bs.getD (16 * (numBlocks - 1) + j) 0#8 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1; omega]
    by_cases hj15 : j = 15
    · rw [hj15]
    · exact hall j (by omega) (by omega)
  simp only [h1, h2, ↓reduceIte]; rw [hlen]

/-! ## 5. `AbiSpec` Contracts for `aes_256_cbc_encrypt` and `aes_256_cbc_decrypt` -/

/-- Output `Result<Vec<u8>, EncryptionError>` ownership at `sretPtr` for `aes_256_cbc_encrypt`. -/
@[expose] def AesCbcEncResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (keyBytes ivBytes pt : List (BitVec 8)) : SepProp :=
  let ctBytes := aesCbcEncrypt aes256Enc (bytesToKey keyBytes) (bytesToBlock ivBytes) pt
  let outLen := (pt.length / 16 + 1) * 16
  ∃ₛ outPtr : BitVec 64,
    ⌜outPtr ≠ 0#64⌝ ∗
    ptsToU64 sretPtr .full (BitVec.ofNat 64 outLen) ∗
    ptsToU64 (sretPtr + 8#64) .full outPtr ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outLen) ∗
    block outPtr outLen ∗
    ptsTo outPtr .full ctBytes

/-- AAPCS64 contract for `signal_crypto::aes_cbc::aes_256_cbc_encrypt` when `STORAGE = 1#8`. -/
@[expose] def aes256CbcEncryptHw1Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (storageAddr sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack : Nat) : AbiSpec where
  stackNeed := 4336 + Nat.max 256 allocStack
  pre := fun rb =>
    let outLen := (pt.length / 16 + 1) * 16
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ptPtr ∧ rb.x1 = BitVec.ofNat 64 pt.length ∧
      rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
      keyBytes.length = 32 ∧ ivBytes.length = 16 ∧ outLen < 2 ^ 63 ∧ outLen ≤ maxReq ∧
      ptPtr.toNat + pt.length < 2 ^ 64 ∧ mallocSlotsCost outLen ≤ slotsAvail ∧
      mallocPhysCost outLen ≤ physAvail⌝ ∗
    (ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 storageAddr dqSt 1#8 ∗ heap physAvail slotsAvail)
  post := fun _ _ =>
    let outLen := (pt.length / 16 + 1) * 16
    AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗
      ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
      ptsToU8 storageAddr dqSt 1#8 ∗
      heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

/-- Lazy-init AAPCS64 contract for `signal_crypto::aes_cbc::aes_256_cbc_encrypt`. -/
@[expose] def aes256CbcEncryptSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack initStack : Nat) : AbiSpec where
  stackNeed := 4336 + Nat.max 256 (Nat.max allocStack initStack)
  pre := fun rb =>
    let outLen := (pt.length / 16 + 1) * 16
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ptPtr ∧ rb.x1 = BitVec.ofNat 64 pt.length ∧
      rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
      keyBytes.length = 32 ∧ ivBytes.length = 16 ∧ outLen < 2 ^ 63 ∧ outLen ≤ maxReq ∧
      ptPtr.toNat + pt.length < 2 ^ 64 ∧ mallocSlotsCost outLen ≤ slotsAvail ∧
      mallocPhysCost outLen ≤ physAvail⌝ ∗
    (ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap physAvail slotsAvail)
  post := fun _ _ =>
    let outLen := (pt.length / 16 + 1) * 16
    AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗
      ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
      heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

#derive_abi_frames aes256CbcEncryptSpec

/-- Output `Result<Vec<u8>, DecryptionError>` ownership at `sretPtr` for `aes_256_cbc_decrypt`. -/
@[expose] def AesCbcDecResultOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (keyBytes ivBytes ct : List (BitVec 8)) : SepProp :=
  match aesCbcDecrypt aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) ct with
  | some pt =>
    ∃ₛ outPtr : BitVec 64,
      ⌜outPtr ≠ 0#64 ∧ pt.length < ct.length⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (sretPtr + 8#64) .full outPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pt.length) ∗
      block outPtr ct.length ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length)
  | none =>
    let (errPtr, errLen) :=
      if ct.length = 0 ∨ ct.length % 16 ≠ 0 then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64)
      else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)
    ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
    ptsToU64 (sretPtr + 8#64) .full errPtr ∗
    ptsToU64 (sretPtr + 16#64) .full errLen

/-- AAPCS64 contract for `signal_crypto::aes_cbc::aes_256_cbc_decrypt` when `STORAGE = 1#8`. -/
@[expose] def aes256CbcDecryptHw1Spec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (storageAddr sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack deallocStack : Nat) : AbiSpec where
  stackNeed := 4016 + Nat.max 256 (Nat.max allocStack deallocStack)
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = BitVec.ofNat 64 ct.length ∧
      rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
      keyBytes.length = 32 ∧ ivBytes.length = 16 ∧ ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧
      ctPtr.toNat + ct.length < 2 ^ 64 ∧ mallocSlotsCost ct.length ≤ slotsAvail ∧
      mallocPhysCost ct.length ≤ physAvail⌝ ∗
    (ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 storageAddr dqSt 1#8 ∗ heap physAvail slotsAvail)
  post := fun _ _ =>
    ∃ₛ (physAvail' slotsAvail' : Nat),
      ⌜physAvail - mallocPhysCost ct.length ≤ physAvail' ∧
        slotsAvail - mallocSlotsCost ct.length ≤ slotsAvail'⌝ ∗
      (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗
        ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
        ptsToU8 storageAddr dqSt 1#8 ∗ heap physAvail' slotsAvail')

/-- Lazy-init AAPCS64 contract for `signal_crypto::aes_cbc::aes_256_cbc_decrypt`. -/
@[expose] def aes256CbcDecryptSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack deallocStack initStack : Nat) : AbiSpec where
  stackNeed := 4016 + Nat.max 256 (Nat.max allocStack (Nat.max deallocStack initStack))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = BitVec.ofNat 64 ct.length ∧
      rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
      keyBytes.length = 32 ∧ ivBytes.length = 16 ∧ ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧
      ctPtr.toNat + ct.length < 2 ^ 64 ∧ mallocSlotsCost ct.length ≤ slotsAvail ∧
      mallocPhysCost ct.length ≤ physAvail⌝ ∗
    (ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
      ptsTo ivPtr dqIv ivBytes ∗ AesHwStorageInv pl ∗ heap physAvail slotsAvail)
  post := fun _ _ =>
    ∃ₛ (physAvail' slotsAvail' : Nat),
      ⌜physAvail - mallocPhysCost ct.length ≤ physAvail' ∧
        slotsAvail - mallocSlotsCost ct.length ≤ slotsAvail'⌝ ∗
      (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗
        ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
        AesHwStorageInv pl ∗ heap physAvail' slotsAvail')

#derive_abi_frames aes256CbcDecryptSpec

end LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
