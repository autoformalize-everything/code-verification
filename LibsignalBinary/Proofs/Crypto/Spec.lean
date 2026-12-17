/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.StaticTypes
public import ProofLib.Process.FastElf
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` Cryptographic Primitives Subsystem Specification (Live Scope)

Module-level placement, 5 `libcrux_ml_kem` `SampleNTT` entry-point symbol bindings, single-pass
`SymBst` `.symtab` + `.strtab` verifier (`fastCheckSampleNttSymtab`), loaded-code context, and
specification contract for `GeneratedLean.CryptoAtoms` (`aes`, `cpufeatures`, `curve25519-dalek`,
`x25519-dalek`, `sha2`, `libcrux-sha2`, `libcrux-hmac`, and `libcrux-ml-kem` in `LibsignalBinary`).

## Live Call-Graph Scope
- **Pruned (`Call::Keygen`)**: `kyber1024::generate_key_pair` (`kyber_generate_keypair::<4>`),
  `Scalar52::mul`, `<&Scalar as Mul>::mul`, `<&Scalar as Add>::add`, and `Scalar::reduce`
  (XEdDSA verification uses `Scalar::from_bytes_mod_order_wide` + `Scalar52::montgomery_mul` +
  `EdwardsPoint::vartime_double_scalar_mul_basepoint` only).
- **Pruned (`AT_HWCAP = 0x2319fb#64`)**: `aes::soft::fixslice*` (`cpufeatures` sets `STORAGE = 1#8`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Spec

open Arm64
open Arm64.Process (ElfImage ProcessOutcome listReadU16LE listReadU32LE listReadU64LE findSymtabShdr)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit)
open VerifiedLibraries.MuslRust (getauxvalSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym getauxvalHwcapSpec)
open AtomSep.Process (
  drop4Raw drop8Raw drop24Raw headU16NonZeroB headU32B fastDropBytes fastLenAndDropBytes fastTake
  withList withNat
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
  rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom
  rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom
)

/-- Symbol name of `libcrux_ml_kem::mlkem1024::kyber::encapsulate`. -/
@[expose] def kyberEncapsSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate"

/-- Symbol name of `libcrux_ml_kem::mlkem1024::kyber::decapsulate`. -/
@[expose] def kyberDecapsSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"

/-- Symbol name of `libcrux_ml_kem::mlkem1024::kyber::generate_key_pair`. -/
@[expose] def kyberKeyGenSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair"

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::KeyPairCompressedBytes::from_seed`. -/
@[expose] def mlkemFromSeedSym : String :=
  "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed"

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::encapsulate1`. -/
@[expose] def mlkemEncaps1Sym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1"

/-- Symbol name of `libcrux_ml_kem::mlkem768::incremental::decapsulate_compressed_key`. -/
@[expose] def mlkemDecapsSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key"

/-- Static symbol-to-atom placement invariants for the 6 `SampleNTT` entry points in
`GeneratedLean.CryptoAtoms` (DEV-CLI22). -/
structure CryptoSampleNttPlacement (pl : LinkPlacement) : Prop where
  sym_kyber_encaps :
    pl.symAddr kyberEncapsSym =
      pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom.id := by
    decide
  sym_kyber_decaps :
    pl.symAddr kyberDecapsSym =
      pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom.id := by
    decide
  sym_mlkem_from_seed :
    pl.symAddr mlkemFromSeedSym =
      pl.atomAddr
        rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom.id := by
    decide
  sym_mlkem_encaps1 :
    pl.symAddr mlkemEncaps1Sym =
      pl.atomAddr
        rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom.id := by
    decide
  sym_mlkem_decaps :
    pl.symAddr mlkemDecapsSym =
      pl.atomAddr
        rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom.id := by
    decide
  sym_kyber_keygen :
    pl.symAddr kyberKeyGenSym =
      pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom.id := by
    decide

/-- Ties `elf.symbols` (`Obj.lookupUnique`) on the 6 `SampleNTT` entry points to `pl.symAddr`
so `MlKemSampleNttStuckAt elf u` transfers cleanly from `AtomSep.ObjLink` `CodeAtom` reachability. -/
structure CryptoSampleNttSymtab (elf : ElfImage) (pl : LinkPlacement) : Prop where
  lookup_kyber_encaps : Obj.lookupUnique kyberEncapsSym elf.symbols = some (pl.symAddr kyberEncapsSym)
  lookup_kyber_decaps : Obj.lookupUnique kyberDecapsSym elf.symbols = some (pl.symAddr kyberDecapsSym)
  lookup_mlkem_from_seed :
    Obj.lookupUnique mlkemFromSeedSym elf.symbols = some (pl.symAddr mlkemFromSeedSym)
  lookup_mlkem_encaps1 :
    Obj.lookupUnique mlkemEncaps1Sym elf.symbols = some (pl.symAddr mlkemEncaps1Sym)
  lookup_mlkem_decaps :
    Obj.lookupUnique mlkemDecapsSym elf.symbols = some (pl.symAddr mlkemDecapsSym)
  lookup_kyber_keygen :
    Obj.lookupUnique kyberKeyGenSym elf.symbols = some (pl.symAddr kyberKeyGenSym)

/-- MSB-first path-compressed binary radix trie grouping defined `STT_FUNC` symbol `st_value`s by
`st_name` offset (`depth ≤ 20` for `.strtab ≤ 1 MiB`) so `.strtab` can be scanned in one monotonic
forward pass (`0` quadratic BST chains). -/
inductive SymTrie where
  | empty
  | leaf (off : Nat) (vals : List (BitVec 64))
  | branch (l r : SymTrie)

/-- Insert `(off, v)` into `SymTrie` branching MSB-first from bit `bit - 1` down to `0`. -/
@[expose] def SymTrie.insertAt : Nat → Nat → BitVec 64 → SymTrie → Option SymTrie
  | 0, off, v, .empty => some (.leaf off [v])
  | 0, off, v, .leaf k vs =>
    bif Nat.beq off k then some (.leaf k (v :: vs)) else none
  | 0, _, _, .branch _ _ => none
  | _ + 1, off, v, .empty => some (.leaf off [v])
  | bit + 1, off, v, .branch l r =>
    bif Nat.beq ((off >>> bit) &&& 1) 0 then
      (SymTrie.insertAt bit off v l).map (fun l' => .branch l' r)
    else
      (SymTrie.insertAt bit off v r).map (fun r' => .branch l r')
  | bit + 1, off, v, .leaf k vs =>
    bif Nat.beq off k then
      some (.leaf k (v :: vs))
    else
      let l0 : SymTrie := bif Nat.beq ((k >>> bit) &&& 1) 0 then .leaf k vs else .empty
      let r0 : SymTrie := bif Nat.beq ((k >>> bit) &&& 1) 0 then .empty else .leaf k vs
      bif Nat.beq ((off >>> bit) &&& 1) 0 then
        (SymTrie.insertAt bit off v l0).map (fun l' => .branch l' r0)
      else
        (SymTrie.insertAt bit off v r0).map (fun r' => .branch l0 r')

/-- Flatten `SymTrie` in ascending `off` order. -/
@[expose] def SymTrie.toListAux :
    SymTrie → List (Nat × List (BitVec 64)) → List (Nat × List (BitVec 64))
  | .empty, acc => acc
  | .leaf k vs, acc => (k, vs) :: acc
  | .branch l r, acc => l.toListAux (r.toListAux acc)

/-- Read an 8-byte little-endian `BitVec 64` at the head of `xs` via `headU32B`. -/
@[expose] noncomputable def headU64B (xs : List (BitVec 8)) : BitVec 64 :=
  BitVec.ofNat 64 (headU32B xs ||| (headU32B (drop4Raw xs) <<< 32))

/-- Collect all defined `STT_FUNC` (`st_name > 0`) entries across `n` 24-byte `Elf64_Sym`
records into `SymTrie`, returning `(tr, cursorAtSymEnd)`. -/
@[expose] noncomputable def collectFuncSyms (strSize depth : Nat) :
    Nat → List (BitVec 8) → SymTrie → Option (SymTrie × List (BitVec 8))
  | 0, cur, tr => some (tr, cur)
  | n + 1, cur, tr =>
    withList (drop24Raw cur) fun nextCur =>
    match drop4Raw cur with
    | [] => none
    | b4 :: s5 =>
      bif Nat.beq (b4.toFin.val &&& 0xf) 2 then
        match s5 with
        | [] => none
        | _ :: s6 =>
          bif headU16NonZeroB s6 then
            withNat (headU32B cur) fun stName =>
            bif Nat.beq stName 0 then
              collectFuncSyms strSize depth n nextCur tr
            else bif Nat.blt stName strSize then
              let stVal := headU64B (drop8Raw cur)
              match tr.insertAt depth stName stVal with
              | none => none
              | some tr' => collectFuncSyms strSize depth n nextCur tr'
            else none
          else collectFuncSyms strSize depth n nextCur tr
      else collectFuncSyms strSize depth n nextCur tr

/-- Prefix byte match on `List (BitVec 8)` failing on the first mismatching byte (`0` allocations). -/
@[expose] def fastStartsWith : List (BitVec 8) → List (BitVec 8) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: xs =>
    bif Nat.beq p.toFin.val x.toFin.val then fastStartsWith ps xs else false

/-- Update match counts for `(pat, expAddr)` targets at one unique `.strtab` offset `off`. -/
@[expose] def updateCountsForBucket (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    List (List (BitVec 8) × BitVec 64) → List Nat → Option (List Nat)
  | [], [] => some []
  | (pat, expAddr) :: ts, c :: cs =>
    if pat.length ≤ rem && fastStartsWith pat cur then
      match vals with
      | [v] =>
        if v == expAddr && c == 0 then
          (updateCountsForBucket rem cur vals ts cs).map ((c + 1) :: ·)
        else none
      | _ => none
    else
      (updateCountsForBucket rem cur vals ts cs).map (c :: ·)
  | _, _ => none

/-- Walk sorted `(st_name, vals)` buckets in one monotonic forward pass over `.strtab`. -/
@[expose] noncomputable def walkSortedStrtab (strSize : Nat)
    (targets : List (List (BitVec 8) × BitVec 64)) :
    Nat → List (BitVec 8) → List (Nat × List (BitVec 64)) → List Nat → Bool
  | _, _, [], counts => counts.all (· == 1)
  | prevOff, cur, (off, vals) :: rest, counts =>
    if off < prevOff || off ≥ strSize then false
    else
      withList (fastDropBytes (off - prevOff) cur) fun cur' =>
      match updateCountsForBucket (strSize - off) cur' vals targets counts with
      | none => false
      | some counts' => walkSortedStrtab strSize targets off cur' rest counts'

/-- Pure kernel-reducible ASCII + trailing NUL byte sequence of `s` (`s.toList`, `0` `ByteArray`). -/
@[expose] def asciiNulBytes (s : String) : List (BitVec 8) :=
  (s.toList.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

/-- Single-pass `O(|ELF|)` kernel-reducible `.symtab` + `.strtab` verifier for the 5 `SampleNTT`
entry points: drops once to `symStart` via `fastLenAndDropBytes`, collects global `STT_FUNC`
symbols into `SymBst`, and walks `.strtab` in one monotonic cursor pass. -/
@[expose] noncomputable def fastCheckSampleNttSymtab (elfBytes : List (BitVec 8))
    (fileSize symStart : Nat) (pl : LinkPlacement) : Bool :=
  let (actualLen, atSym) := fastLenAndDropBytes symStart elfBytes
  if actualLen != fileSize || fileSize < 64 || symStart > fileSize then
    false
  else
    let ehdr := fastTake 64 elfBytes
    let eShoff := listReadU64LE ehdr 40
    let eShentsize := listReadU16LE ehdr 58
    let eShnum := listReadU16LE ehdr 60
    if eShoff == 0 || eShnum == 0 || eShentsize != 64 || eShoff < symStart || eShoff + eShnum * 64 > fileSize then
      false
    else
      let shTable := fastTake (eShnum * 64) (fastDropBytes (eShoff - symStart) atSym)
      match findSymtabShdr eShnum shTable with
      | none => false
      | some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize) =>
        let totalEntries := shSize / 24
        let nGlob := totalEntries - shInfo
        let symEnd := symStart + totalEntries * 24
        let strSh := shTable.drop (shLink * 64)
        let strType := listReadU32LE strSh 4
        let strFlags := listReadU64LE strSh 8
        let strOffset := listReadU64LE strSh 24
        let strSize := listReadU64LE strSh 32
        if (shFlags &&& 0x800) != 0 || shEntsize != 24 || shSize % 24 != 0 || shInfo > totalEntries ||
           shOffset != symStart || symEnd > strOffset ||
           shLink >= eShnum || strType != 3 || (strFlags &&& 0x800) != 0 ||
           strOffset + strSize > fileSize then
          false
        else
          let depth := if strSize ≤ 1048576 then 20 else 32
          match collectFuncSyms strSize depth shInfo atSym .empty with
          | none => false
          | some (tr1, atGlob) =>
            match collectFuncSyms strSize depth nGlob atGlob tr1 with
            | none => false
            | some (tr, afterSym) =>
              withList (fastDropBytes (strOffset - symEnd) afterSym) fun atStr =>
              let targets : List (List (BitVec 8) × BitVec 64) :=
                [(asciiNulBytes kyberEncapsSym, pl.symAddr kyberEncapsSym),
                 (asciiNulBytes kyberDecapsSym, pl.symAddr kyberDecapsSym),
                 (asciiNulBytes mlkemFromSeedSym, pl.symAddr mlkemFromSeedSym),
                 (asciiNulBytes mlkemEncaps1Sym, pl.symAddr mlkemEncaps1Sym),
                 (asciiNulBytes mlkemDecapsSym, pl.symAddr mlkemDecapsSym),
                 (asciiNulBytes kyberKeyGenSym, pl.symAddr kyberKeyGenSym)]
              walkSortedStrtab strSize targets 0 atStr (tr.toListAux []) [0, 0, 0, 0, 0, 0]

/-- Persistent code atoms for the 5 `SampleNTT` entry points and ARMv8 hardware-AES feature
detection (`getauxval_hwcap`, `features_aes::init_get::init_inner`) in `CryptoAtoms`. -/
@[expose] def CryptoLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl ∗
  CodeAtomLoaded
    rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom pl ∗
  CodeAtomLoaded
    rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom pl ∗
  CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom pl ∗
  CodeAtomLoaded
    rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom pl

instance instSepPersistentCryptoLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CryptoLoadedCtx pl) := by
  unfold CryptoLoadedCtx
  infer_instance

/-- Initial writable `.data` statics for `aes::armv8::features::features_aes::STORAGE`,
`sha2::sha256::sha2_hwcap::STORAGE`, and `sha2::sha512::sha3_hwcap::STORAGE` (`0xff#8` at
`execve(2)` entry, lazily initialized via `getauxval_hwcap` to `1#8` under `AT_HWCAP = 0x2319fb#64`). -/
@[expose] def CryptoWritableInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl ∗
  RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom pl ∗
  RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom pl

/-- Abstract `SatisfiesModule` bundle for the cryptographic primitives subsystem (`CryptoAtoms` in
`LibsignalBinary`). -/
structure CryptoSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : CryptoSampleNttPlacement pl
  symtab_sound :
    ∀ {elfBytes : List (BitVec 8)} {fileSize symStart : Nat} {elf : ElfImage},
      fastCheckSampleNttSymtab elfBytes fileSize symStart pl = true →
      ElfImage.parse elfBytes = .ok elf →
      CryptoSampleNttSymtab elf pl
  getauxval_hwcap_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {libcAddr auxvPtr : BitVec 64} {dqLibc dqAuxv : Dfrac}
      {pairs : List (BitVec 64 × BitVec 64)},
      (ctx ⊢ CryptoLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "getauxval") ctx
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) →
      pl.symAddr getauxvalHwcapSym =
        pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id →
      pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs)

end LibsignalBinary.Proofs.Crypto.Spec
