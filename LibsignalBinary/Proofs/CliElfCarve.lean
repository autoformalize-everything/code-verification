/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import ProofLib.Process.StaticCarve
public import GeneratedLean.LibsignalCliBinPlacement -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Concrete `cliElfBytes` Static ELF64 Carving & Context Projection (`LibsignalBinary.Proofs.CliElfCarve`)

Carves the `StaticAtomEntry` slices of `CryptoVerification.SignalSession.cliElfBytes`
(`libsignalCliBinPl`, `phdrAddr = 0x200040#64`, `entryAddr = 0x241ad0#64`,
`tdataVaddr = 0x342138#64`, `phnum = 9`, `tlsIdx = 5`) and discharges
`LibsignalCliFullPlacement`, `MuslRustTlsPhdrLayout`, `libsignalCliBin_loaded_ok`, and
`libsignalCliBin_writable_ok` in an isolated `CliElfLib` leaf module (`< 16 GiB` RSS, parallel with
`CliElfSymtab`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace LibsignalBinary.Proofs.CliElfCarve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo codeAt
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.SignalSession (cliElfBytes)
open LibsignalBinary.Generated (
  libsignalCliBinPl libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes
  libsignalCliBinStaticConfig
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPqxdhCanonPlacement)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (KeygenCryptoPrimaryCtx)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  LibsignalCliStaticLoaded MuslRustWritableInit LibsignalCliRustStdWritable
  LibsignalCliStaticWritable
)

/-- Header-only config synthesizing `FastElfDesc`, `libsignalCliBinHdr_parse_ok`, and
`libsignalCliBinHdr_hdr_eq` without `StaticCarve.lean`'s dead `maxRecDepth 100000` interval check. -/
@[expose] def libsignalCliBinEmptyConfig : StaticElfConfig :=
  { libsignalCliBinStaticConfig with
    elfRelPath := some ".GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin"
    entries := #[] }

/-- Full `2,330`-entry static carve configuration for `cliElfBytes`. -/
@[expose] def libsignalCliBinCarveConfig : StaticElfConfig :=
  { libsignalCliBinStaticConfig with
    elfRelPath := some ".GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin" }

private def natBytesLE : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | k + 1, v => BitVec.ofNat 8 (Nat.land v 255) :: natBytesLE k (Nat.shiftRight v 8)

private theorem nat_land_255 (v : Nat) : Nat.land v 255 = v % 256 :=
  Nat.and_two_pow_sub_one_eq_mod v 8

private theorem nat_shiftRight_8 (v : Nat) : Nat.shiftRight v 8 = v / 256 :=
  Nat.shiftRight_eq_div_pow v 8

private theorem bv8_ofNat_land255 (v : Nat) :
    BitVec.ofNat 8 (Nat.land v 255) = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  rw [nat_land_255]
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_mod v 256

private theorem natBytesLE_length : ∀ (k v : Nat), (natBytesLE k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp [natBytesLE, natBytesLE_length k]

private theorem natBytesLE_mod_pow2 : ∀ (k m v : Nat), 8 * k ≤ m →
    natBytesLE k (v % 2 ^ m) = natBytesLE k v
  | 0, _, _, _ => rfl
  | k + 1, m, v, h => by
    have hpow : 2 ^ m = 256 * 2 ^ (m - 8) := by
      have hm : m = 8 + (m - 8) := by omega
      calc 2 ^ m = 2 ^ (8 + (m - 8)) := by rw [← hm]
        _ = 2 ^ 8 * 2 ^ (m - 8) := Nat.pow_add 2 8 (m - 8)
        _ = 256 * 2 ^ (m - 8) := rfl
    simp only [natBytesLE]
    have h1 : Nat.land (v % 2 ^ m) 255 = Nat.land v 255 := by
      rw [nat_land_255, nat_land_255, hpow, Nat.mod_mul_right_mod]
    have h2 : Nat.shiftRight (v % 2 ^ m) 8 = (Nat.shiftRight v 8) % 2 ^ (m - 8) := by
      rw [nat_shiftRight_8, nat_shiftRight_8, hpow, Nat.mod_mul_right_div_self]
    rw [h1, h2, natBytesLE_mod_pow2 k (m - 8) (Nat.shiftRight v 8) (by omega)]

private theorem natBytesLE_land_mask (k m v : Nat) (h : 8 * k ≤ m) :
    natBytesLE k (Nat.land v (Nat.sub (Nat.shiftLeft 1 m) 1)) = natBytesLE k v := by
  have hsh : Nat.shiftLeft 1 m = 2 ^ m := by
    change 1 <<< m = 2 ^ m
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  change natBytesLE k (v &&& (2 ^ m - 1)) = natBytesLE k v
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact natBytesLE_mod_pow2 k m v h

private theorem natBytesLE_add : ∀ (a b v : Nat),
    natBytesLE (a + b) v = natBytesLE a v ++ natBytesLE b (Nat.shiftRight v (8 * a))
  | 0, b, v => by simp [natBytesLE]
  | a + 1, b, v => by
    rw [Nat.succ_add]
    simp only [natBytesLE, List.cons_append]
    rw [natBytesLE_add a b (Nat.shiftRight v 8)]
    have hsr : Nat.shiftRight (Nat.shiftRight v 8) (8 * a) = Nat.shiftRight v (8 * (a + 1)) := by
      change (v >>> 8) >>> (8 * a) = v >>> (8 * (a + 1))
      rw [← Nat.shiftRight_add]
      congr 1; omega
    rw [hsr]

private theorem natBytesLE_drop (n off v : Nat) (h : off ≤ n) :
    (natBytesLE n v).drop off = natBytesLE (n - off) (Nat.shiftRight v (8 * off)) := by
  have hadd := natBytesLE_add off (n - off) v
  rw [show off + (n - off) = n by omega] at hadd
  rw [hadd, List.drop_left' (natBytesLE_length off v)]

private theorem natBytesLE_take (n len v : Nat) (h : len ≤ n) :
    (natBytesLE n v).take len = natBytesLE len v := by
  have hadd := natBytesLE_add len (n - len) v
  rw [show len + (n - len) = n by omega] at hadd
  rw [hadd, List.take_left' (natBytesLE_length len v)]

private theorem unpack8_eq_natBytesLE (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack8 v tail = natBytesLE 8 v ++ tail := by
  unfold AsmCore.Process.FileBytes.unpack8
  simp only [natBytesLE, List.cons_append, List.nil_append, bv8_ofNat_land255,
    nat_shiftRight_8, Nat.div_div_eq_div_mul]
  rfl

private def p256 (n : Nat) : Nat := Nat.pow 256 n

private theorem unpackPair_eq_natBytesLE
    {f : Nat → List (BitVec 8) → List (BitVec 8)} {n base : Nat}
    (hf : ∀ v tail, f v tail = natBytesLE n v ++ tail)
    (hbase : base = p256 n) (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpackPair f base v tail = natBytesLE (2 * n) v ++ tail := by
  rw [AsmCore.Process.FileBytes.unpackPair, hf, hf, ← List.append_assoc, hbase, p256]
  have hpow : 256 ^ n = 2 ^ (8 * n) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  change natBytesLE n (v % 256 ^ n) ++ natBytesLE n (v / 256 ^ n) ++ tail = _
  rw [hpow, natBytesLE_mod_pow2 n (8 * n) v (Nat.le_refl _)]
  have hsr : v / 2 ^ (8 * n) = Nat.shiftRight v (8 * n) := (Nat.shiftRight_eq_div_pow v (8 * n)).symm
  rw [hsr, ← natBytesLE_add, Nat.two_mul]

private theorem mul_p256_eq {a n n2 : Nat} (ha : a = p256 n) (hn : n + n = n2) :
    Nat.mul a a = p256 n2 := by
  rw [ha, ← hn, p256, p256]
  exact (Nat.pow_add 256 n n).symm

private theorem base8_eq    : AsmCore.Process.FileBytes.base8    = p256 8    := rfl
private theorem base16_eq   : AsmCore.Process.FileBytes.base16   = p256 16   := mul_p256_eq base8_eq rfl
private theorem base32_eq   : AsmCore.Process.FileBytes.base32   = p256 32   := mul_p256_eq base16_eq rfl
private theorem base64_eq   : AsmCore.Process.FileBytes.base64   = p256 64   := mul_p256_eq base32_eq rfl
private theorem base128_eq  : AsmCore.Process.FileBytes.base128  = p256 128  := mul_p256_eq base64_eq rfl
private theorem base256_eq  : AsmCore.Process.FileBytes.base256  = p256 256  := mul_p256_eq base128_eq rfl
private theorem base512_eq  : AsmCore.Process.FileBytes.base512  = p256 512  := mul_p256_eq base256_eq rfl
private theorem base1024_eq : AsmCore.Process.FileBytes.base1024 = p256 1024 := mul_p256_eq base512_eq rfl
private theorem base2048_eq : AsmCore.Process.FileBytes.base2048 = p256 2048 := mul_p256_eq base1024_eq rfl

private theorem unpack16_eq_natBytesLE   (v tail) : AsmCore.Process.FileBytes.unpack16 v tail   = natBytesLE 16 v ++ tail   := unpackPair_eq_natBytesLE unpack8_eq_natBytesLE base8_eq v tail
private theorem unpack32_eq_natBytesLE   (v tail) : AsmCore.Process.FileBytes.unpack32 v tail   = natBytesLE 32 v ++ tail   := unpackPair_eq_natBytesLE unpack16_eq_natBytesLE base16_eq v tail
private theorem unpack64_eq_natBytesLE   (v tail) : AsmCore.Process.FileBytes.unpack64 v tail   = natBytesLE 64 v ++ tail   := unpackPair_eq_natBytesLE unpack32_eq_natBytesLE base32_eq v tail
private theorem unpack128_eq_natBytesLE  (v tail) : AsmCore.Process.FileBytes.unpack128 v tail  = natBytesLE 128 v ++ tail  := unpackPair_eq_natBytesLE unpack64_eq_natBytesLE base64_eq v tail
private theorem unpack256_eq_natBytesLE  (v tail) : AsmCore.Process.FileBytes.unpack256 v tail  = natBytesLE 256 v ++ tail  := unpackPair_eq_natBytesLE unpack128_eq_natBytesLE base128_eq v tail
private theorem unpack512_eq_natBytesLE  (v tail) : AsmCore.Process.FileBytes.unpack512 v tail  = natBytesLE 512 v ++ tail  := unpackPair_eq_natBytesLE unpack256_eq_natBytesLE base256_eq v tail
private theorem unpack1024_eq_natBytesLE (v tail) : AsmCore.Process.FileBytes.unpack1024 v tail = natBytesLE 1024 v ++ tail := unpackPair_eq_natBytesLE unpack512_eq_natBytesLE base512_eq v tail
private theorem unpack2048_eq_natBytesLE (v tail) : AsmCore.Process.FileBytes.unpack2048 v tail = natBytesLE 2048 v ++ tail := unpackPair_eq_natBytesLE unpack1024_eq_natBytesLE base1024_eq v tail
private theorem unpack4096_eq_natBytesLE (v tail) : AsmCore.Process.FileBytes.unpack4096 v tail = natBytesLE 4096 v ++ tail := unpackPair_eq_natBytesLE unpack2048_eq_natBytesLE base2048_eq v tail

private theorem concat_eq_append {a b : List (BitVec 8) → List (BitVec 8)} {xs ys : List (BitVec 8)}
    (ha : ∀ tail, a tail = xs ++ tail) (hb : ∀ tail, b tail = ys ++ tail) :
    ∀ tail, AsmCore.Process.FileBytes.concat a b tail = (xs ++ ys) ++ tail := fun tail => by
  rw [AsmCore.Process.FileBytes.concat, ha, hb, List.append_assoc]

private def fastUnpack8 (w : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  BitVec.ofNat 8 (Nat.land w 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 8) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 16) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 24) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 32) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 40) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 48) 255) ::
  BitVec.ofNat 8 (Nat.land (Nat.shiftRight w 56) 255) :: tail

private def fastUnpackSmall : Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | 0, _, tail => tail
  | k + 1, w, tail => BitVec.ofNat 8 (Nat.land w 255) :: fastUnpackSmall k (Nat.shiftRight w 8) tail

private def fastUnpackWordsFuel : Nat → Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | 0, k, v, tail => natBytesLE (k * 8) v ++ tail
  | _ + 1, 0, _, tail => tail
  | _ + 1, 1, v, tail => fastUnpack8 v tail
  | fuel + 1, k' + 2, v, tail =>
    let half := (k' + 2) / 2
    let rest := (k' + 2) - half
    let bits := half * 64
    fastUnpackWordsFuel fuel half (Nat.land v (Nat.sub (Nat.shiftLeft 1 bits) 1))
      (fastUnpackWordsFuel fuel rest (Nat.shiftRight v bits) tail)

private def fastUnpackWords (k v : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  fastUnpackWordsFuel 16 k v tail

private theorem fastUnpack8_eq (v : Nat) (tail : List (BitVec 8)) :
    fastUnpack8 v tail = natBytesLE 8 v ++ tail := by
  unfold fastUnpack8
  simp only [natBytesLE, List.cons_append, List.nil_append]
  have hsr : ∀ a b, Nat.shiftRight (Nat.shiftRight v a) b = Nat.shiftRight v (a + b) := fun a b => by
    change (v >>> a) >>> b = v >>> (a + b)
    exact (Nat.shiftRight_add v a b).symm
  simp only [hsr]

private theorem fastUnpackSmall_eq : ∀ (n v : Nat) (tail : List (BitVec 8)),
    fastUnpackSmall n v tail = natBytesLE n v ++ tail
  | 0, _, _ => rfl
  | k + 1, v, tail => by
    simp only [fastUnpackSmall, natBytesLE, List.cons_append, fastUnpackSmall_eq k]

private theorem fastUnpackWordsFuel_eq : ∀ (fuel k v : Nat) (tail : List (BitVec 8)),
    fastUnpackWordsFuel fuel k v tail = natBytesLE (k * 8) v ++ tail
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | _ + 1, 1, v, tail => by
    simp only [fastUnpackWordsFuel, Nat.one_mul]; exact fastUnpack8_eq v tail
  | fuel + 1, k' + 2, v, tail => by
    simp only [fastUnpackWordsFuel]
    rw [fastUnpackWordsFuel_eq fuel, fastUnpackWordsFuel_eq fuel, ← List.append_assoc,
      natBytesLE_land_mask _ _ _ (by omega)]
    have hbits : (k' + 2) / 2 * 64 = 8 * ((k' + 2) / 2 * 8) := by omega
    rw [hbits, ← natBytesLE_add]
    congr 2; omega

private theorem fastUnpackWords_eq (k v : Nat) (tail : List (BitVec 8)) :
    fastUnpackWords k v tail = natBytesLE (k * 8) v ++ tail :=
  fastUnpackWordsFuel_eq 16 k v tail

private inductive ElfChunkTree
  | natChunk (len : Nat) (v : Nat)
  | node (l r : ElfChunkTree) (totalLen : Nat)

private def ElfChunkTree.eval : ElfChunkTree → List (BitVec 8)
  | .natChunk len v => natBytesLE len v
  | .node l r _ => l.eval ++ r.eval

private def ElfChunkTree.byteLen : ElfChunkTree → Nat
  | .natChunk len _ => len
  | .node _ _ totalLen => totalLen

private def ElfChunkTree.WF : ElfChunkTree → Prop
  | .natChunk _ _ => True
  | .node l r totalLen => l.WF ∧ r.WF ∧ totalLen = l.byteLen + r.byteLen

private theorem ElfChunkTree.eval_length : ∀ {t : ElfChunkTree}, t.WF → t.eval.length = t.byteLen
  | .natChunk len v, _ => natBytesLE_length len v
  | .node l r _, ⟨hl, hr, hlen⟩ => by
    simp only [ElfChunkTree.eval, ElfChunkTree.byteLen, List.length_append,
      ElfChunkTree.eval_length hl, ElfChunkTree.eval_length hr, hlen]

private def ElfChunkTree.sliceFast : ElfChunkTree → Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | .natChunk _ v, off, len, tail =>
    let q := len / 8
    let r := len % 8
    let v0 := Nat.shiftRight v (off * 8)
    let vq := if Nat.beq q 0 then 0 else Nat.land v0 (Nat.sub (Nat.shiftLeft 1 (q * 64)) 1)
    let vr := if Nat.beq r 0 then 0 else Nat.land (Nat.shiftRight v0 (q * 64)) 0xffffffffffffffff
    fastUnpackWords q vq (fastUnpackSmall r vr tail)
  | .node l r _, off, len, tail =>
    let llen := l.byteLen
    if Nat.ble (off + len) llen then
      l.sliceFast off len tail
    else if Nat.ble llen off then
      r.sliceFast (off - llen) len tail
    else
      let len1 := llen - off
      l.sliceFast off len1 (r.sliceFast 0 (len - len1) tail)

private theorem ElfChunkTree.sliceFast_eq : ∀ {t : ElfChunkTree}, t.WF →
    ∀ (off len : Nat) (tail : List (BitVec 8)),
      off + len ≤ t.byteLen →
      t.sliceFast off len tail = (t.eval.drop off).take len ++ tail
  | .natChunk n v, _, off, len, tail, hbound => by
    simp only [ElfChunkTree.sliceFast, ElfChunkTree.eval, ElfChunkTree.byteLen] at hbound ⊢
    rw [fastUnpackWords_eq, fastUnpackSmall_eq, ← List.append_assoc]
    have hq : natBytesLE (len / 8 * 8)
        (if Nat.beq (len / 8) 0 then 0 else Nat.land (Nat.shiftRight v (off * 8)) (Nat.sub (Nat.shiftLeft 1 (len / 8 * 64)) 1)) =
        natBytesLE (len / 8 * 8) (Nat.shiftRight v (off * 8)) := by
      cases hq0 : Nat.beq (len / 8) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact natBytesLE_land_mask _ _ _ (by omega)
      · have : len / 8 = 0 := Nat.eq_of_beq_eq_true hq0
        simp [this, natBytesLE]
    have hr : natBytesLE (len % 8)
        (if Nat.beq (len % 8) 0 then 0 else Nat.land (Nat.shiftRight (Nat.shiftRight v (off * 8)) (len / 8 * 64)) 0xffffffffffffffff) =
        natBytesLE (len % 8) (Nat.shiftRight (Nat.shiftRight v (off * 8)) (8 * (len / 8 * 8))) := by
      cases hr0 : Nat.beq (len % 8) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hbits : len / 8 * 64 = 8 * (len / 8 * 8) := by omega
        rw [hbits]
        have hmask : (0xffffffffffffffff : Nat) = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
        rw [hmask]
        exact natBytesLE_land_mask _ 64 _ (by omega)
      · have : len % 8 = 0 := Nat.eq_of_beq_eq_true hr0
        simp [this, natBytesLE]
    rw [hq, hr, ← natBytesLE_add]
    have hlen : len / 8 * 8 + len % 8 = len := by omega
    rw [hlen, Nat.mul_comm off 8, natBytesLE_drop n off v (by omega), natBytesLE_take (n - off) len _ (by omega)]
  | .node l r totalLen, ⟨hl, hr, htot⟩, off, len, tail, hbound => by
    simp only [ElfChunkTree.byteLen] at hbound
    simp only [ElfChunkTree.sliceFast, ElfChunkTree.eval]
    have hllen : l.eval.length = l.byteLen := ElfChunkTree.eval_length hl
    cases h1 : Nat.ble (off + len) l.byteLen
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt1 : l.byteLen < off + len := Nat.lt_of_not_le fun hle => by
        have := Nat.ble_eq.mpr hle; rw [this] at h1; cases h1
      cases h2 : Nat.ble l.byteLen off
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt2 : off < l.byteLen := Nat.lt_of_not_le fun hle => by
          have := Nat.ble_eq.mpr hle; rw [this] at h2; cases h2
        rw [ElfChunkTree.sliceFast_eq hr 0 (len - (l.byteLen - off)) tail (by omega)]
        rw [ElfChunkTree.sliceFast_eq hl off (l.byteLen - off) _ (by omega)]
        rw [← List.append_assoc, List.drop_zero, List.drop_append, hllen]
        have hsub0 : off - l.byteLen = 0 := by omega
        rw [hsub0, List.drop_zero, List.take_append, List.length_drop, hllen]
        have ht1 : List.take (l.byteLen - off) (List.drop off l.eval) = List.drop off l.eval :=
          List.take_of_length_le (by rw [List.length_drop, hllen])
        have ht2 : List.take len (List.drop off l.eval) = List.drop off l.eval :=
          List.take_of_length_le (by rw [List.length_drop, hllen]; omega)
        rw [ht1, ht2]
      · simp only [↓reduceIte]
        have hge : l.byteLen ≤ off := Nat.le_of_ble_eq_true h2
        rw [ElfChunkTree.sliceFast_eq hr (off - l.byteLen) len tail (by omega)]
        have hd : List.drop off l.eval = [] := List.drop_of_length_le (by omega)
        rw [List.drop_append, hd, List.nil_append, hllen]
    · simp only [↓reduceIte]
      have hle : off + len ≤ l.byteLen := Nat.le_of_ble_eq_true h1
      rw [ElfChunkTree.sliceFast_eq hl off len tail hle]
      rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop, hllen]; omega)]

private theorem leaf_slice_match {t : ElfChunkTree} (hwf : t.WF)
    {off len : Nat} {slice : List (BitVec 8)}
    (hbound : Nat.ble (off + len) t.byteLen = true)
    (heq : t.sliceFast off len [] = slice) :
    slice.length = len ∧ slice = (t.eval.drop off).take len := by
  have hb : off + len ≤ t.byteLen := Nat.le_of_ble_eq_true hbound
  have hsf := ElfChunkTree.sliceFast_eq hwf off len [] hb
  rw [List.append_nil] at hsf
  have h1 : slice = (t.eval.drop off).take len := heq.symm.trans hsf
  have hlen : slice.length = len := by
    rw [h1, List.length_take, List.length_drop, ElfChunkTree.eval_length hwf]
    omega
  exact ⟨hlen, h1⟩

private theorem fileBytes_eq_of_builder {f : List (BitVec 8) → List (BitVec 8)} {xs : List (BitVec 8)}
    (hf : ∀ tail, f tail = xs ++ tail) :
    f [] = xs := by
  rw [hf, List.append_nil]

private meta partial def parseFileBytesTree (e : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Nat × Lean.Expr × Lean.Expr) := do
  if e.isAppOfArity ``AsmCore.Process.FileBytes.concat 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (tl, ll, wfl, eql) ← parseFileBytesTree a
    let (tr, lr, wfr, eqr) ← parseFileBytesTree b
    let tot := ll + lr
    let totE := Lean.mkNatLit tot
    let nodeE := Lean.mkApp3 (Lean.mkConst ``ElfChunkTree.node) tl tr totE
    let eqTotTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) totE
      (Lean.mkApp2 (Lean.mkConst ``Nat.add) (Lean.mkApp (Lean.mkConst ``ElfChunkTree.byteLen) tl)
        (Lean.mkApp (Lean.mkConst ``ElfChunkTree.byteLen) tr))
    let wfR := Lean.mkApp (Lean.mkConst ``ElfChunkTree.WF) tr
    let wfPrf := Lean.mkAppN (Lean.mkConst ``And.intro) #[
      Lean.mkApp (Lean.mkConst ``ElfChunkTree.WF) tl,
      Lean.mkApp2 (Lean.mkConst ``And) wfR eqTotTy,
      wfl,
      Lean.mkAppN (Lean.mkConst ``And.intro) #[
        wfR, eqTotTy, wfr,
        Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) totE
      ]]
    let eqPrf := Lean.mkAppN (Lean.mkConst ``concat_eq_append) #[
      a, b,
      Lean.mkApp (Lean.mkConst ``ElfChunkTree.eval) tl,
      Lean.mkApp (Lean.mkConst ``ElfChunkTree.eval) tr,
      eql, eqr]
    return (nodeE, tot, wfPrf, eqPrf)
  else
    let fn := e.getAppFn
    let v := e.appArg!
    let (n, thmNm) : Nat × Lean.Name :=
      if fn.isConstOf ``AsmCore.Process.FileBytes.unpack4096 then (4096, ``unpack4096_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack2048 then (2048, ``unpack2048_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack1024 then (1024, ``unpack1024_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack512  then (512,  ``unpack512_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack256  then (256,  ``unpack256_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack128  then (128,  ``unpack128_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack64   then (64,   ``unpack64_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack32   then (32,   ``unpack32_eq_natBytesLE)
      else if fn.isConstOf ``AsmCore.Process.FileBytes.unpack16   then (16,   ``unpack16_eq_natBytesLE)
      else (8, ``unpack8_eq_natBytesLE)
    let leafE := Lean.mkApp2 (Lean.mkConst ``ElfChunkTree.natChunk) (Lean.mkNatLit n) v
    return (leafE, n, Lean.mkConst ``True.intro, Lean.mkApp (Lean.mkConst thmNm) v)

local elab "__cli_chunk_tree%" : term => do
  let env ← Lean.getEnv
  let some (.defnInfo di) := env.find? ``CryptoVerification.SignalSession.cliElfBytes | throwError "no cliElfBytes"
  let (t, _, _, _) ← parseFileBytesTree di.value.appFn!
  return t

local elab "__cli_chunk_tree_wf%" : term => do
  let env ← Lean.getEnv
  let some (.defnInfo di) := env.find? ``CryptoVerification.SignalSession.cliElfBytes | throwError "no cliElfBytes"
  let (_, _, wf, _) ← parseFileBytesTree di.value.appFn!
  return wf

local elab "__cli_elf_eq_tree%" : term => do
  let env ← Lean.getEnv
  let some (.defnInfo di) := env.find? ``CryptoVerification.SignalSession.cliElfBytes | throwError "no cliElfBytes"
  let builder := di.value.appFn!
  let (t, _, _, eqPrf) ← parseFileBytesTree builder
  return Lean.mkApp3 (Lean.mkConst ``fileBytes_eq_of_builder) builder (Lean.mkApp (Lean.mkConst ``ElfChunkTree.eval) t) eqPrf

private def cliChunkTree : ElfChunkTree := __cli_chunk_tree%
private theorem cliChunkTree_wf : cliChunkTree.WF := __cli_chunk_tree_wf%
private theorem cliElfBytes_eq_tree : CryptoVerification.SignalSession.cliElfBytes = cliChunkTree.eval := __cli_elf_eq_tree%

private noncomputable def cliSliceTree0 : FastElfCore.SliceTree :=
  __static_carve_slice_tree% 0 libsignalCliBinCarveConfig

private def sliceTreeSub : List Bool → FastElfCore.SliceTree → FastElfCore.SliceTree
  | [], t => t
  | false :: ps, .node l _ => sliceTreeSub ps l
  | true :: ps, .node _ r => sliceTreeSub ps r
  | _, t => t

private theorem allSlicesMatch_split3 {bytes : List (BitVec 8)} {t : FastElfCore.SliceTree}
    {t0 t1 t2 t3 t4 t5 t6 t7 : FastElfCore.SliceTree}
    (ht : t = .node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
    (h0 : AllSlicesMatch bytes t0) (h1 : AllSlicesMatch bytes t1)
    (h2 : AllSlicesMatch bytes t2) (h3 : AllSlicesMatch bytes t3)
    (h4 : AllSlicesMatch bytes t4) (h5 : AllSlicesMatch bytes t5)
    (h6 : AllSlicesMatch bytes t6) (h7 : AllSlicesMatch bytes t7) :
    AllSlicesMatch bytes t := by
  rw [ht]
  exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩

private meta partial def proveAllSlicesMatch (treeConst wfConst sliceTree : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  if sliceTree.isAppOfArity ``FastElfCore.SliceTree.empty 0 then
    return Lean.mkConst ``True.intro
  else if sliceTree.isAppOfArity ``FastElfCore.SliceTree.node 2 then
    let l := sliceTree.appFn!.appArg!
    let r := sliceTree.appArg!
    let pl ← proveAllSlicesMatch treeConst wfConst l
    let pr ← proveAllSlicesMatch treeConst wfConst r
    let evalT := Lean.mkApp (Lean.mkConst ``ElfChunkTree.eval) treeConst
    let tyL := Lean.mkApp2 (Lean.mkConst ``AllSlicesMatch) evalT l
    let tyR := Lean.mkApp2 (Lean.mkConst ``AllSlicesMatch) evalT r
    return Lean.mkApp4 (Lean.mkConst ``And.intro) tyL tyR pl pr
  else if sliceTree.isAppOfArity ``FastElfCore.SliceTree.leaf 3 then
    let args := sliceTree.getAppArgs
    let offE := args[0]!
    let lenE := args[1]!
    let sliceE := args[2]!
    let reflTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
      (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
    let bv8 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)
    let listBv8 := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) bv8
    let reflSlice := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) listBv8 sliceE
    return Lean.mkAppN (Lean.mkConst ``leaf_slice_match)
      #[treeConst, wfConst, offE, lenE, sliceE, reflTrue, reflSlice]
  else
    throwError "unexpected SliceTree node: {sliceTree}"

private meta def sliceTreeSubExpr (k : Nat) (t : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let step (goRight : Bool) (cur : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if cur.isAppOfArity ``FastElfCore.SliceTree.node 2 then
      return if goRight then cur.appArg! else cur.appFn!.appArg!
    else
      throwError "sliceTreeSubExpr: expected SliceTree.node, got {cur}"
  let t1 ← step (k / 4 == 1) t
  let t2 ← step ((k / 2) % 2 == 1) t1
  step (k % 2 == 1) t2

local elab "__prove_cli_slice_sub% " k:num : term => do
  let env ← Lean.getEnv
  let some (.defnInfo di) := env.find? ``cliSliceTree0 | throwError "no cliSliceTree0"
  let sub ← sliceTreeSubExpr k.getNat di.value
  proveAllSlicesMatch (Lean.mkConst ``cliChunkTree) (Lean.mkConst ``cliChunkTree_wf) sub

set_option maxHeartbeats 2000000 in
private theorem cliSliceSub0 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [false, false, false] cliSliceTree0) := __prove_cli_slice_sub% 0
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub1 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [false, false, true]  cliSliceTree0) := __prove_cli_slice_sub% 1
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub2 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [false, true,  false] cliSliceTree0) := __prove_cli_slice_sub% 2
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub3 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [false, true,  true]  cliSliceTree0) := __prove_cli_slice_sub% 3
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub4 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [true,  false, false] cliSliceTree0) := __prove_cli_slice_sub% 4
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub5 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [true,  false, true]  cliSliceTree0) := __prove_cli_slice_sub% 5
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub6 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [true,  true,  false] cliSliceTree0) := __prove_cli_slice_sub% 6
set_option maxHeartbeats 2000000 in
private theorem cliSliceSub7 : AllSlicesMatch cliChunkTree.eval (sliceTreeSub [true,  true,  true]  cliSliceTree0) := __prove_cli_slice_sub% 7

set_option linter.style.nameCheck false in
private theorem __libsignalCliBinHdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.SignalSession.cliElfBytes
      (__static_carve_slice_tree% 0 libsignalCliBinCarveConfig) :=
  cliElfBytes_eq_tree.symm ▸
    allSlicesMatch_split3 rfl cliSliceSub0 cliSliceSub1 cliSliceSub2 cliSliceSub3
      cliSliceSub4 cliSliceSub5 cliSliceSub6 cliSliceSub7

set_option linter.style.nameCheck false in
private def __libsignalCliBinHdr_fast_desc : FastElfCore.FastElfDesc :=
  { entry := 0x241ad0#64, phdrVaddr := 0x200040#64, phent := 56, phnum := 9,
    segments := [], brkStart := 0#64 }

private theorem libsignalCliBinHdr_hdr_eq :
    LibsignalBinary.Generated.libsignalCliBinHdrBytes =
      List.take (64 + 56 * 9) CryptoVerification.SignalSession.cliElfBytes := by
  have h := (leaf_slice_match cliChunkTree_wf (off := 0) (len := 568)
    (slice := LibsignalBinary.Generated.libsignalCliBinHdrBytes) rfl rfl).2
  rw [List.drop_zero] at h
  rw [cliElfBytes_eq_tree]
  exact h

private theorem list_take_prefix_getByte {bs pre : List (BitVec 8)} {n off : Nat}
    (hpre : bs.take n = pre) (hoff : off < n) :
    AsmCore.Process.listGetByte bs off = AsmCore.Process.listGetByte pre off := by
  have hsplit : bs = pre ++ bs.drop n := by rw [← hpre, List.take_append_drop]
  have hlen_le : pre.length ≤ n := by rw [← hpre]; exact List.length_take_le n bs
  by_cases hlt : off < pre.length
  · simp only [AsmCore.Process.listGetByte]
    rw [hsplit, List.drop_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), List.drop_zero]
    cases hd : pre.drop off with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop, List.length_nil] at this
      omega
    | cons b tl => simp
  · have hlen_lt : bs.length < n := by
      rw [← hpre, List.length_take] at hlt
      omega
    have hpre_eq : pre = bs := by rw [← hpre, List.take_of_length_le (Nat.le_of_lt hlen_lt)]
    rw [hpre_eq]

private theorem list_drop_take_prefix {bs pre : List (BitVec 8)} {n k : Nat}
    (hpre : bs.take n = pre) (hlen : pre.length = n) (hk : k ≤ n) :
    bs.drop k = pre.drop k ++ bs.drop n := by
  have hsplit : bs = pre ++ bs.drop n := by rw [← hpre, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [List.drop_append, hlen, Nat.sub_eq_zero_of_le hk, List.drop_zero]

private theorem listReadU16LE_append_of_le {xs ys : List (BitVec 8)} {off : Nat}
    (h : off + 2 ≤ xs.length) :
    AsmCore.Process.listReadU16LE (xs ++ ys) off = AsmCore.Process.listReadU16LE xs off := by
  unfold AsmCore.Process.listReadU16LE
  rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
  cases hd : xs.drop off with
  | nil => have := congrArg List.length hd; rw [List.length_drop, List.length_nil] at this; omega
  | cons b0 tl =>
    cases tl with
    | nil => have := congrArg List.length hd; rw [List.length_drop, List.length_singleton] at this; omega
    | cons b1 tl2 => rfl

private theorem listReadU32LE_append_of_le {xs ys : List (BitVec 8)} {off : Nat}
    (h : off + 4 ≤ xs.length) :
    AsmCore.Process.listReadU32LE (xs ++ ys) off = AsmCore.Process.listReadU32LE xs off := by
  unfold AsmCore.Process.listReadU32LE
  rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
  cases hd : xs.drop off with
  | nil => have := congrArg List.length hd; rw [List.length_drop, List.length_nil] at this; omega
  | cons b0 t1 =>
    cases t1 with
    | nil => have := congrArg List.length hd; rw [List.length_drop, List.length_singleton] at this; omega
    | cons b1 t2 =>
      cases t2 with
      | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
      | cons b2 t3 =>
        cases t3 with
        | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
        | cons b3 t4 => rfl

private theorem listReadU64LE_append_of_le {xs ys : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ xs.length) :
    AsmCore.Process.listReadU64LE (xs ++ ys) off = AsmCore.Process.listReadU64LE xs off := by
  unfold AsmCore.Process.listReadU64LE
  rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
  cases hd : xs.drop off with
  | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
  | cons b0 t1 =>
    cases t1 with
    | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
    | cons b1 t2 =>
      cases t2 with
      | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
      | cons b2 t3 =>
        cases t3 with
        | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
        | cons b3 t4 =>
          cases t4 with
          | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
          | cons b4 t5 =>
            cases t5 with
            | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
            | cons b5 t6 =>
              cases t6 with
              | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
              | cons b6 t7 =>
                cases t7 with
                | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
                | cons b7 t8 => rfl

private theorem parseProgramHeaderFor_append_ph {cfg : AsmCore.Process.ElfArchConfig}
    {bytes ph rest : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat}
    {regs} {phdr : BitVec 64} {mx : Nat}
    (hph : 56 ≤ ph.length) :
    AsmCore.Process.parseProgramHeaderFor cfg bytes fileSize (ph ++ rest) ePhoff ePhBytes regs phdr mx =
      AsmCore.Process.parseProgramHeaderFor cfg bytes fileSize ph ePhoff ePhBytes regs phdr mx := by
  unfold AsmCore.Process.parseProgramHeaderFor
  simp only [
    listReadU32LE_append_of_le (xs := ph) (ys := rest) (off := 0) (by omega),
    listReadU32LE_append_of_le (xs := ph) (ys := rest) (off := 4) (by omega),
    listReadU64LE_append_of_le (xs := ph) (ys := rest) (off := 8) (by omega),
    listReadU64LE_append_of_le (xs := ph) (ys := rest) (off := 16) (by omega),
    listReadU64LE_append_of_le (xs := ph) (ys := rest) (off := 32) (by omega),
    listReadU64LE_append_of_le (xs := ph) (ys := rest) (off := 40) (by omega)]

private theorem parseProgramHeadersFor_append_ph {cfg : AsmCore.Process.ElfArchConfig}
    {bytes : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (ph rest : List (BitVec 8))
      regs (phdr : BitVec 64) (mx : Nat),
      n * 56 ≤ ph.length →
      AsmCore.Process.parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n (ph ++ rest) regs phdr mx =
        AsmCore.Process.parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n ph regs phdr mx
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, ph, rest, regs, phdr, mx, hlen => by
    simp only [AsmCore.Process.parseProgramHeadersFor]
    rw [parseProgramHeaderFor_append_ph (by omega)]
    cases AsmCore.Process.parseProgramHeaderFor cfg bytes fileSize ph ePhoff ePhBytes regs phdr mx with
    | error e => rfl
    | ok res =>
      rcases res with ⟨regs', phdr', mx'⟩
      dsimp only [Bind.bind, Except.bind]
      rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
      exact parseProgramHeadersFor_append_ph k (ph.drop 56) rest regs' phdr' mx'
        (by rw [List.length_drop]; omega)

private theorem readStrtabCString_isSome_of_last_zero
    {strtab : List (BitVec 8)} {strSize : Nat}
    (hlast : strtab[strSize - 1]? = some 0#8) :
    ∀ (rem off : Nat) (acc : List Char),
      off + rem = strSize → rem > 0 →
      ∃ s, AsmCore.Process.readStrtabCString rem (strtab.drop off) acc = some s
  | 0, _, _, _, hpos => by omega
  | 1, off, acc, hsum, _ => by
    have hoff : off = strSize - 1 := by omega
    subst hoff
    have hlt : strSize - 1 < strtab.length := by
      cases hget : strtab[strSize - 1]? with
      | none => rw [hget] at hlast; cases hlast
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    have hd : strtab.drop (strSize - 1) = 0#8 :: strtab.drop strSize := by
      have hcons := List.drop_eq_getElem_cons hlt
      have hval : strtab[strSize - 1] = 0#8 := by
        have := List.getElem?_eq_getElem hlt
        rw [this, Option.some.injEq] at hlast
        exact hlast
      rw [hcons, hval, show strSize - 1 + 1 = strSize by omega]
    rw [hd]
    exact ⟨String.ofList acc.reverse, rfl⟩
  | r + 2, off, acc, hsum, _ => by
    have hlt : off < strtab.length := by
      have hlt2 : strSize - 1 < strtab.length := by
        cases hget : strtab[strSize - 1]? with
        | none => rw [hget] at hlast; cases hlast
        | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
      omega
    have hd : strtab.drop off = strtab[off] :: strtab.drop (off + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd]
    simp only [AsmCore.Process.readStrtabCString]
    split
    · exact ⟨String.ofList acc.reverse, rfl⟩
    · exact readStrtabCString_isSome_of_last_zero hlast (r + 1) (off + 1) _ (by omega) (by omega)

private def ElfChunkTree.readU64 : ElfChunkTree → Nat → Nat
  | .natChunk _ v, off => Nat.land (Nat.shiftRight v (off * 8)) 0xffffffffffffffff
  | .node l r _, off =>
    let llen := l.byteLen
    if Nat.ble (off + 8) llen then l.readU64 off
    else if Nat.ble llen off then r.readU64 (off - llen)
    else AsmCore.Process.listReadU64LE ((ElfChunkTree.node l r (llen + r.byteLen)).sliceFast off 8 []) 0

private theorem nat_lor_div_two (x y : Nat) : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_or]

private theorem nat_lor_shiftLeft_eq_add : ∀ (k a b : Nat), a < 2 ^ k → a ||| (b <<< k) = a + b * 2 ^ k
  | 0, a, b, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | k + 1, a, b, ha => by
    have hsh : b <<< (k + 1) = (b <<< k) * 2 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
    have hdiv : (a ||| (b <<< (k + 1))) / 2 = (a + b * 2 ^ (k + 1)) / 2 := by
      rw [nat_lor_div_two, hsh, Nat.mul_div_cancel _ (by decide : 0 < 2),
          nat_lor_shiftLeft_eq_add k (a / 2) b (by rw [Nat.pow_succ] at ha; omega),
          Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    have hmod : (a ||| (b <<< (k + 1))) % 2 = (a + b * 2 ^ (k + 1)) % 2 := by
      have ht : (a ||| (b <<< (k + 1))).testBit 0 = a.testBit 0 := by
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        simp
      have h1 : (a ||| (b <<< (k + 1))) % 2 = a % 2 := by
        have hlt1 : (a ||| (b <<< (k + 1))) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
        have h1a : decide ((a ||| (b <<< (k + 1))) % 2 = 1) = decide (a % 2 = 1) := by
          rw [← Nat.testBit_zero, ← Nat.testBit_zero, ht]
        revert h1a hlt1 hlt2
        generalize (a ||| (b <<< (k + 1))) % 2 = x
        generalize a % 2 = y
        intro h1a hlt1 hlt2
        rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
          rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp_all
      rw [h1, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have hdm1 := Nat.div_add_mod (a ||| (b <<< (k + 1))) 2
    have hdm2 := Nat.div_add_mod (a + b * 2 ^ (k + 1)) 2
    omega

private theorem natBytesLE8_readU64_fields (w : Nat) (rest : List (BitVec 8)) :
    let xs := natBytesLE 8 w ++ rest
    AsmCore.Process.listReadU32LE xs 0 = Nat.land w 0xffffffff ∧
    AsmCore.Process.listGetByte xs 4 = Nat.land (Nat.shiftRight w 32) 255 ∧
    AsmCore.Process.listReadU16LE xs 6 = Nat.land (Nat.shiftRight w 48) 65535 := by
  have hsr : ∀ a b, Nat.shiftRight (Nat.shiftRight w a) b = Nat.shiftRight w (a + b) := fun a b => by
    change (w >>> a) >>> b = w >>> (a + b)
    exact (Nat.shiftRight_add w a b).symm
  have hb : ∀ k, (BitVec.ofNat 8 (Nat.land (Nat.shiftRight w k) 255)).toNat =
      (w / 2 ^ k) % 256 := fun k => by
    rw [BitVec.toNat_ofNat, nat_land_255, show Nat.shiftRight w k = w / 2 ^ k from Nat.shiftRight_eq_div_pow w k]
    exact Nat.mod_mod _ 256
  have hb0 : (BitVec.ofNat 8 (Nat.land w 255)).toNat = w % 256 := by
    rw [BitVec.toNat_ofNat, nat_land_255]
    exact Nat.mod_mod _ 256
  refine ⟨?_, ?_, ?_⟩
  · simp only [natBytesLE, List.cons_append, AsmCore.Process.listReadU32LE, List.drop_zero,
      hsr, hb0, hb]
    have hm0 : w % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have hm1 : w / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by decide)
    have hm2 : w / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [nat_lor_shiftLeft_eq_add 8 _ _ hm0,
        nat_lor_shiftLeft_eq_add 16 _ _ (by omega),
        nat_lor_shiftLeft_eq_add 24 _ _ (by omega)]
    rw [show Nat.land w 0xffffffff = w % 2 ^ 32 from Nat.and_two_pow_sub_one_eq_mod w 32]
    omega
  · simp only [natBytesLE, List.cons_append, AsmCore.Process.listGetByte, List.drop_succ_cons,
      List.drop_zero, List.head?_cons, hsr, hb]
    rw [nat_land_255, show Nat.shiftRight w 32 = w / 2 ^ 32 from Nat.shiftRight_eq_div_pow w 32]
  · simp only [natBytesLE, List.cons_append, AsmCore.Process.listReadU16LE, List.drop_succ_cons,
      List.drop_zero, hsr, hb, Nat.reduceAdd]
    have hm48 : w / 2 ^ 48 % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    rw [nat_lor_shiftLeft_eq_add 8 _ _ hm48]
    have hmask16 : Nat.land (Nat.shiftRight w 48) 65535 = (w / 2 ^ 48) % 2 ^ 16 := by
      change (w >>> 48) &&& (2 ^ 16 - 1) = (w / 2 ^ 48) % 2 ^ 16
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [hmask16]
    have h56 : w / 2 ^ 56 = (w / 2 ^ 48) / 256 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    rw [h56]
    omega

private theorem ElfChunkTree.drop_eq_natBytesLE8_readU64 : ∀ {t : ElfChunkTree}, t.WF →
    ∀ (off : Nat), off + 8 ≤ t.byteLen →
      ∃ rest, t.eval.drop off = natBytesLE 8 (t.readU64 off) ++ rest
  | .natChunk n v, _, off, hbound => by
    simp only [ElfChunkTree.eval, ElfChunkTree.byteLen, ElfChunkTree.readU64] at hbound ⊢
    rw [natBytesLE_drop n off v (by omega)]
    have hsplit := natBytesLE_add 8 (n - off - 8) (Nat.shiftRight v (8 * off))
    rw [show 8 + (n - off - 8) = n - off by omega] at hsplit
    rw [hsplit, Nat.mul_comm off 8]
    have hmask : (0xffffffffffffffff : Nat) = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
    rw [hmask, natBytesLE_land_mask 8 64 _ (by omega)]
    exact ⟨_, rfl⟩
  | .node l r totalLen, ⟨hl, hr, htot⟩, off, hbound => by
    simp only [ElfChunkTree.byteLen] at hbound
    simp only [ElfChunkTree.readU64, ElfChunkTree.eval]
    have hllen : l.eval.length = l.byteLen := ElfChunkTree.eval_length hl
    have hrlen : r.eval.length = r.byteLen := ElfChunkTree.eval_length hr
    cases h1 : Nat.ble (off + 8) l.byteLen
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : Nat.ble l.byteLen off
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hwf' : (ElfChunkTree.node l r (l.byteLen + r.byteLen)).WF := ⟨hl, hr, rfl⟩
        have hsf := ElfChunkTree.sliceFast_eq hwf' off 8 [] (by
          change off + 8 ≤ l.byteLen + r.byteLen; omega)
        rw [List.append_nil] at hsf
        simp only [ElfChunkTree.eval] at hsf
        have htake_len : (((l.eval ++ r.eval).drop off).take 8).length = 8 := by
          rw [List.length_take, List.length_drop, List.length_append, hllen, hrlen]
          omega
        refine ⟨((l.eval ++ r.eval).drop off).drop 8, ?_⟩
        conv_lhs => rw [← List.take_append_drop 8 ((l.eval ++ r.eval).drop off)]
        congr 1
        rw [hsf]
        generalize hxs : ((l.eval ++ r.eval).drop off).take 8 = xs at htake_len ⊢
        match xs with
        | [b0, b1, b2, b3, b4, b5, b6, b7] =>
          have hpack : ∀ (a b c d e f g h : BitVec 8),
              a.toNat ||| (b.toNat <<< 8) ||| (c.toNat <<< 16) ||| (d.toNat <<< 24) |||
              (e.toNat <<< 32) ||| (f.toNat <<< 40) ||| (g.toNat <<< 48) ||| (h.toNat <<< 56) =
              a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 *
              (e.toNat + 256 * (f.toNat + 256 * (g.toNat + 256 * h.toNat)))))) := by
            intro a b c d e f g h
            have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
            have he := e.isLt; have hf := f.isLt; have hg := g.isLt
            rw [nat_lor_shiftLeft_eq_add 8 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 16 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 24 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 32 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 40 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 48 _ _ (by omega),
                nat_lor_shiftLeft_eq_add 56 _ _ (by omega)]
            omega
          simp only [AsmCore.Process.listReadU64LE, List.drop_zero, hpack]
          have hst : ∀ (b : BitVec 8) (q : Nat),
              BitVec.ofNat 8 (Nat.land (b.toNat + 256 * q) 255) = b ∧
              Nat.shiftRight (b.toNat + 256 * q) 8 = q := fun b q => by
            constructor
            · apply BitVec.eq_of_toNat_eq; rw [nat_land_255, BitVec.toNat_ofNat]; have := b.isLt; omega
            · rw [nat_shiftRight_8]; have := b.isLt; omega
          have hlst : ∀ (b : BitVec 8), BitVec.ofNat 8 (Nat.land b.toNat 255) = b := fun b => by
            apply BitVec.eq_of_toNat_eq; rw [nat_land_255, BitVec.toNat_ofNat]; have := b.isLt; omega
          simp only [natBytesLE, (hst b0 _).1, (hst b0 _).2, (hst b1 _).1, (hst b1 _).2,
            (hst b2 _).1, (hst b2 _).2, (hst b3 _).1, (hst b3 _).2, (hst b4 _).1, (hst b4 _).2,
            (hst b5 _).1, (hst b5 _).2, (hst b6 _).1, (hst b6 _).2, hlst b7]
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
          simp at htake_len
      · simp only [↓reduceIte]
        have hge : l.byteLen ≤ off := Nat.le_of_ble_eq_true h2
        have hd : List.drop off l.eval = [] := List.drop_of_length_le (by omega)
        rw [List.drop_append, hd, List.nil_append, hllen]
        exact ElfChunkTree.drop_eq_natBytesLE8_readU64 hr (off - l.byteLen) (by omega)
    · simp only [↓reduceIte]
      have hle : off + 8 ≤ l.byteLen := Nat.le_of_ble_eq_true h1
      obtain ⟨rest, hrest⟩ := ElfChunkTree.drop_eq_natBytesLE8_readU64 hl off hle
      rw [List.drop_append, hrest, List.append_assoc]
      exact ⟨_, rfl⟩

private def checkSymEntriesTree (t : ElfChunkTree) (strSize : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, off =>
    let w := t.readU64 off
    let ok :=
      if Nat.beq (Nat.land (Nat.shiftRight w 32) 15) 2 &&
         !Nat.beq (Nat.land (Nat.shiftRight w 48) 65535) 0 then
        Nat.blt (Nat.land w 0xffffffff) strSize
      else true
    if ok then checkSymEntriesTree t strSize n (off + 24) else false

private theorem parseSymtabEntries_isOk_of_tree {t : ElfChunkTree} (hwf : t.WF)
    {strtab : List (BitVec 8)} {strSize : Nat}
    (hlast : strtab[strSize - 1]? = some 0#8) :
    ∀ (n off : Nat) (acc : List (String × BitVec 64)),
      off + n * 24 ≤ t.byteLen →
      checkSymEntriesTree t strSize n off = true →
      ∃ syms, AsmCore.Process.parseSymtabEntries strtab strSize n (t.eval.drop off) acc = .ok syms
  | 0, _, acc, _, _ => ⟨acc.reverse, rfl⟩
  | k + 1, off, acc, hbound, hchk => by
    simp only [checkSymEntriesTree] at hchk
    cases hok : (if Nat.beq (Nat.land (Nat.shiftRight (t.readU64 off) 32) 15) 2 &&
        !Nat.beq (Nat.land (Nat.shiftRight (t.readU64 off) 48) 65535) 0 then
        Nat.blt (Nat.land (t.readU64 off) 0xffffffff) strSize else true)
    · rw [hok] at hchk; cases hchk
    · rw [hok] at hchk
      simp only [↓reduceIte] at hchk
      obtain ⟨rest, hrest⟩ := ElfChunkTree.drop_eq_natBytesLE8_readU64 hwf off (by omega)
      have ⟨hu32, hb4, hu16⟩ := natBytesLE8_readU64_fields (t.readU64 off) rest
      rw [← hrest] at hu32 hb4 hu16
      simp only [AsmCore.Process.parseSymtabEntries, List.drop_drop, hu32, hb4, hu16]
      have h15 : (Nat.land (Nat.shiftRight (t.readU64 off) 32) 255 &&& 0xf) =
          Nat.land (Nat.shiftRight (t.readU64 off) 32) 15 := by
        change ((Nat.shiftRight (t.readU64 off) 32 &&& 255) &&& 15) =
          Nat.shiftRight (t.readU64 off) 32 &&& 15
        rw [Nat.and_assoc]
        rfl
      rw [h15]
      by_cases hfunc : ((Nat.land (Nat.shiftRight (t.readU64 off) 32) 15 == 2) &&
          (Nat.land (Nat.shiftRight (t.readU64 off) 48) 65535 != 0)) = true
      · simp only [hfunc, ↓reduceIte]
        have hfunc' : (Nat.beq (Nat.land (Nat.shiftRight (t.readU64 off) 32) 15) 2 &&
            !Nat.beq (Nat.land (Nat.shiftRight (t.readU64 off) 48) 65535) 0) = true := hfunc
        simp only [hfunc', ↓reduceIte] at hok
        have hlt : Nat.land (t.readU64 off) 0xffffffff < strSize := by
          simpa [Nat.blt_eq] using hok
        by_cases hzero : (Nat.land (t.readU64 off) 0xffffffff == 0) = true
        · simp only [hzero, ↓reduceIte]
          exact parseSymtabEntries_isOk_of_tree hwf hlast k (off + 24) acc (by omega) hchk
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Nat.not_le_of_gt hlt]
          obtain ⟨nm, hnm⟩ := readStrtabCString_isSome_of_last_zero hlast
            (strSize - Nat.land (t.readU64 off) 0xffffffff)
            (Nat.land (t.readU64 off) 0xffffffff) [] (by omega) (by omega)
          rw [hnm]
          exact parseSymtabEntries_isOk_of_tree hwf hlast k (off + 24) _ (by omega) hchk
      · simp only [hfunc, Bool.false_eq_true, ↓reduceIte]
        exact parseSymtabEntries_isOk_of_tree hwf hlast k (off + 24) acc (by omega) hchk

private def cliShTable : List (BitVec 8) :=
  cliChunkTree.sliceFast 1522104 1344 []

private theorem cliShTable_eq :
    cliChunkTree.eval.drop 1522104 = cliShTable := by
  have hlen : cliChunkTree.eval.length = 1523448 :=
    (ElfChunkTree.eval_length cliChunkTree_wf).trans rfl
  have hsf := ElfChunkTree.sliceFast_eq cliChunkTree_wf 1522104 1344 [] (by decide)
  rw [List.append_nil] at hsf
  have htake : (cliChunkTree.eval.drop 1522104).take 1344 = cliChunkTree.eval.drop 1522104 :=
    List.take_of_length_le (by rw [List.length_drop, hlen])
  rw [← htake, ← hsf]; rfl

private theorem cliStrtab_last_zero :
    (cliChunkTree.eval.drop 1344977)[177126]? = some 0#8 := by
  have hsf := ElfChunkTree.sliceFast_eq cliChunkTree_wf 1522103 1 [] (by decide)
  rw [List.append_nil] at hsf
  have h1 : cliChunkTree.sliceFast 1522103 1 [] = [0#8] := rfl
  rw [h1] at hsf
  have hlen : cliChunkTree.eval.length = 1523448 :=
    (ElfChunkTree.eval_length cliChunkTree_wf).trans rfl
  have hlt : 1522103 < cliChunkTree.eval.length := by omega
  rw [List.drop_eq_getElem_cons hlt] at hsf
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hsf
  rw [List.getElem?_drop, show 1344977 + 177126 = 1522103 by omega, List.getElem?_eq_getElem hlt, ← hsf]

private theorem cliSymGlobal_ok :
    checkSymEntriesTree cliChunkTree 177127 635 (1197456 + 5504 * 24) = true := rfl

private theorem cliSymLocal_ok :
    checkSymEntriesTree cliChunkTree 177127 5504 1197456 = true := rfl

private theorem parseSymtab_ok_of_abstract {bs : List (BitVec 8)}
    (hsh : bs.drop 1522104 = cliShTable)
    (hgs : ∃ gs, AsmCore.Process.parseSymtabEntries (bs.drop 1344977) 177127 635 (bs.drop (1197456 + 5504 * 24)) [] = .ok gs)
    (hls : ∃ ls, AsmCore.Process.parseSymtabEntries (bs.drop 1344977) 177127 5504 (bs.drop 1197456) [] = .ok ls) :
    ∃ syms, AsmCore.Process.parseSymtab bs 1523448 1522104 64 21 = .ok syms := by
  unfold AsmCore.Process.parseSymtab
  simp only [hsh]
  have hfind : AsmCore.Process.findSymtabShdr 21 cliShTable =
      some (0, 1197456, 147336, 20, 5504, 24) := rfl
  have hstr : AsmCore.Process.listReadU32LE (cliShTable.drop (20 * 64)) 4 = 3 ∧
      AsmCore.Process.listReadU64LE (cliShTable.drop (20 * 64)) 8 = 0 ∧
      AsmCore.Process.listReadU64LE (cliShTable.drop (20 * 64)) 24 = 1344977 ∧
      AsmCore.Process.listReadU64LE (cliShTable.drop (20 * 64)) 32 = 177127 := ⟨rfl, rfl, rfl, rfl⟩
  rw [hfind]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hstr.1, hstr.2.1, hstr.2.2.1, hstr.2.2.2]
  rcases hgs with ⟨gs, hgs⟩
  rcases hls with ⟨ls, hls⟩
  rw [show (147336 / 24 - 5504 : Nat) = 635 by decide]
  simp only [hgs, hls]
  exact ⟨_, rfl⟩

private theorem cliParseSymtab_ok :
    ∃ syms, AsmCore.Process.parseSymtab cliChunkTree.eval 1523448 1522104 64 21 = .ok syms :=
  parseSymtab_ok_of_abstract cliShTable_eq
    (parseSymtabEntries_isOk_of_tree (strSize := 177127)
      cliChunkTree_wf cliStrtab_last_zero
      635 (1197456 + 5504 * 24) [] (by decide) cliSymGlobal_ok)
    (parseSymtabEntries_isOk_of_tree (strSize := 177127)
      cliChunkTree_wf cliStrtab_last_zero
      5504 1197456 [] (by decide) cliSymLocal_ok)

private theorem parse_ok_of_abstract {bs : List (BitVec 8)}
    (hlen : bs.length = 1523448)
    (hhdr : bs.take 568 = LibsignalBinary.Generated.libsignalCliBinHdrBytes)
    (hsym : ∃ syms, AsmCore.Process.parseSymtab bs 1523448 1522104 64 21 = .ok syms) :
    ∃ img : ElfImage,
      ElfImage.parse bs = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN := by
  have hhdr_len : LibsignalBinary.Generated.libsignalCliBinHdrBytes.length = 568 := rfl
  have hsplit : bs = LibsignalBinary.Generated.libsignalCliBinHdrBytes ++ bs.drop 568 := by
    rw [← hhdr, List.take_append_drop]
  have hph_drop : bs.drop 64 = LibsignalBinary.Generated.libsignalCliBinHdrBytes.drop 64 ++ bs.drop 568 :=
    list_drop_take_prefix hhdr hhdr_len (by omega)
  have hparse : ElfImage.parse bs = AsmCore.Process.ElfImage.parseFor Arm64.Process.arm64ElfCfg bs := rfl
  rw [hparse]
  unfold AsmCore.Process.ElfImage.parseFor
  simp only [hlen]
  have hb0 : AsmCore.Process.listGetByte bs 0 = 0x7f := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb1 : AsmCore.Process.listGetByte bs 1 = 0x45 := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb2 : AsmCore.Process.listGetByte bs 2 = 0x4c := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb3 : AsmCore.Process.listGetByte bs 3 = 0x46 := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb4 : AsmCore.Process.listGetByte bs 4 = 2 := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb5 : AsmCore.Process.listGetByte bs 5 = 1 := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hb6 : AsmCore.Process.listGetByte bs 6 = 1 := (list_take_prefix_getByte hhdr (by omega)).trans rfl
  have hu16 : ∀ off, off + 2 ≤ 568 →
      AsmCore.Process.listReadU16LE bs off =
        AsmCore.Process.listReadU16LE LibsignalBinary.Generated.libsignalCliBinHdrBytes off := fun off h => by
    conv_lhs => rw [hsplit]
    exact listReadU16LE_append_of_le (by omega)
  have hu32 : ∀ off, off + 4 ≤ 568 →
      AsmCore.Process.listReadU32LE bs off =
        AsmCore.Process.listReadU32LE LibsignalBinary.Generated.libsignalCliBinHdrBytes off := fun off h => by
    conv_lhs => rw [hsplit]
    exact listReadU32LE_append_of_le (by omega)
  have hu64 : ∀ off, off + 8 ≤ 568 →
      AsmCore.Process.listReadU64LE bs off =
        AsmCore.Process.listReadU64LE LibsignalBinary.Generated.libsignalCliBinHdrBytes off := fun off h => by
    conv_lhs => rw [hsplit]
    exact listReadU64LE_append_of_le (by omega)
  have heType : AsmCore.Process.listReadU16LE bs 16 = 2 := (hu16 16 (by omega)).trans rfl
  have heMach : AsmCore.Process.listReadU16LE bs 18 = 183 := (hu16 18 (by omega)).trans rfl
  have heVer  : AsmCore.Process.listReadU32LE bs 20 = 1 := (hu32 20 (by omega)).trans rfl
  have heEnt  : AsmCore.Process.listReadU64LE bs 24 = 0x241ad0 := (hu64 24 (by omega)).trans rfl
  have hePh   : AsmCore.Process.listReadU64LE bs 32 = 64 := (hu64 32 (by omega)).trans rfl
  have heSh   : AsmCore.Process.listReadU64LE bs 40 = 1522104 := (hu64 40 (by omega)).trans rfl
  have hePhes : AsmCore.Process.listReadU16LE bs 54 = 56 := (hu16 54 (by omega)).trans rfl
  have hePhn  : AsmCore.Process.listReadU16LE bs 56 = 9 := (hu16 56 (by omega)).trans rfl
  have heShes : AsmCore.Process.listReadU16LE bs 58 = 64 := (hu16 58 (by omega)).trans rfl
  have heShn  : AsmCore.Process.listReadU16LE bs 60 = 21 := (hu16 60 (by omega)).trans rfl
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, heType, heMach, heVer, heEnt, hePh, heSh,
    hePhes, hePhn, heShes, heShn, hph_drop,
    parseProgramHeadersFor_append_ph 9 (LibsignalBinary.Generated.libsignalCliBinHdrBytes.drop 64)
      (bs.drop 568) [] 0#64 0 (by rw [List.length_drop, hhdr_len])]
  obtain ⟨syms, hsyms⟩ := hsym
  rw [hsyms]
  have hph_ok :
      AsmCore.Process.parseProgramHeadersFor Arm64.Process.arm64ElfCfg bs 1523448 64 504 9
          (LibsignalBinary.Generated.libsignalCliBinHdrBytes.drop 64) [] 0#64 0 =
        .ok ([
          { start := 0x200000#64, perm := { r := true, w := false, x := false },
            bytes := (bs.drop 0).take 0x32000, nonAnonLen := 0x32000 },
          { start := 0x241000#64, perm := { r := true, w := false, x := true },
            bytes := (bs.drop 0x31000).take 0xf2000, nonAnonLen := 0xf2000 },
          { start := 0x342000#64, perm := { r := true, w := true, x := false },
            bytes := (bs.drop 0x122000).take 0x1a10 ++ List.replicate 0x5f0 0#8, nonAnonLen := 0x2000 },
          { start := 0x353000#64, perm := { r := true, w := true, x := false },
            bytes := (bs.drop 0x123000).take 0x14f0 ++ List.replicate 0x1b10 0#8, nonAnonLen := 0x2000 }
        ], 0x200040#64, 0x356000) := rfl
  let img : ElfImage :=
    { entry := 0x241ad0#64, phdrVaddr := 0x200040#64, phent := 56, phnum := 9,
      segments := [
        { start := 0x200000#64, perm := { r := true, w := false, x := false },
          bytes := (bs.drop 0).take 0x32000, nonAnonLen := 0x32000 },
        { start := 0x241000#64, perm := { r := true, w := false, x := true },
          bytes := (bs.drop 0x31000).take 0xf2000, nonAnonLen := 0xf2000 },
        { start := 0x342000#64, perm := { r := true, w := true, x := false },
          bytes := (bs.drop 0x122000).take 0x1a10 ++ List.replicate 0x5f0 0#8, nonAnonLen := 0x2000 },
        { start := 0x353000#64, perm := { r := true, w := true, x := false },
          bytes := (bs.drop 0x123000).take 0x14f0 ++ List.replicate 0x1b10 0#8, nonAnonLen := 0x2000 }
      ], brkStart := BitVec.ofNat 64 0x356000, symbols := syms }
  have hwf : img.WellFormedFor Arm64.Process.arm64ElfCfg = true := by
    simp only [img, AsmCore.Process.ElfImage.WellFormedFor,
      Arm64.Process.arm64ElfCfg, AsmCore.Process.regionsDisjointAndAlignedFor,
      AsmCore.Process.regionAlignedValidFor, AsmCore.Process.entryInExecRegionFor,
      AsmCore.Obj.pageSize, List.isEmpty, List.any, List.all,
      List.length_append, List.length_take, List.length_drop, List.length_replicate, hlen,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.or_true, Bool.or_false, Bool.false_or, Bool.not_false]
    decide
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hph_ok]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hwf' : (!img.WellFormedFor Arm64.Process.arm64ElfCfg) = false := by
    rw [hwf]; rfl
  change ∃ img' : ElfImage,
    (if (!img.WellFormedFor Arm64.Process.arm64ElfCfg) = true then Except.error _ else Except.ok img) =
      Except.ok img' ∧ _
  simp only [hwf', Bool.false_eq_true, ↓reduceIte]
  exact ⟨img, rfl, hwf, rfl, rfl, rfl, rfl,
    by change (BitVec.ofNat 64 0x356000).toNat ≤ STACK_BASE_MIN; decide⟩

/-- Parsed ELF64 header and segment invariants for `cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse cliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  parse_ok_of_abstract
    (by rw [cliElfBytes_eq_tree, ElfChunkTree.eval_length cliChunkTree_wf]; rfl)
    libsignalCliBinHdr_hdr_eq.symm
    (cliElfBytes_eq_tree.symm ▸ cliParseSymtab_ok)

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `cliElfBytes`. -/
@[expose] def libsignalCliBinLoadedCtx : SepProp :=
  __static_carve_prop% 0 libsignalCliBinCarveConfig

instance instSepPersistentLibsignalCliBinLoadedCtx : SepPersistent libsignalCliBinLoadedCtx :=
  __static_carve_prop% 1 libsignalCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `cliElfBytes`. -/
@[expose] def libsignalCliBinWritableInit : SepProp :=
  __static_carve_prop% 2 libsignalCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse CryptoVerification.SignalSession.cliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (libsignalCliBinLoadedCtx ∗ libsignalCliBinWritableInit) :=
  __static_carve_proof% libsignalCliBinHdr libsignalCliBinCarveConfig
    CryptoVerification.SignalSession.cliElfBytes libsignalCliBinHdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting overlapping `Runtime` code atoms also claimed by
`VerifiedLibraries.{MuslRust,RustStd}` (whose `Runtime` atom IDs are absent from `libsignalCliBinPl`)
to their byte-identical canonical atoms in `libsignalCliBinPl`. -/
@[expose] def aliasCanonId (id : AtomId) : Option AtomId :=
  if Nat.ble 79 id.idx then none
  else match id.idx with
  | 0 =>
    let ub := id.unit.toByteArray.data.toList
    if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [99, 111, 114, 101, 95, 112, 104] then
      some VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [114, 116, 95, 99, 98, 95, 108, 115, 101, 95, 99, 97, 115, 56, 95, 97, 99, 113, 95, 114, 101, 108] then
      some VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [114, 116, 95, 99, 98, 95, 108, 115, 101, 95, 108, 100, 97, 100, 100, 56, 95, 114, 101, 108] then
      some VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [114, 116, 95, 99, 98, 95, 108, 115, 101, 95, 108, 100, 97, 100, 100, 56, 95, 114, 101, 108, 97, 120] then
      some VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [112, 104, 95, 99, 98, 95, 108, 115, 101, 95, 108, 100, 97, 100, 100, 52, 95, 114, 101, 108] then
      some VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id
    else none
  | 1 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
    else none
  | 3 =>
    let ub := id.unit.toByteArray.data.toList
    if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [109, 117, 115, 108, 95, 99, 108, 111, 115, 101] then
      some VerifiedLibraries.MuslRust.aio_closeAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [109, 117, 115, 108, 95, 103, 101, 116, 101, 110, 118] then
      some VerifiedLibraries.MuslRust.getenvAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [109, 117, 115, 108, 95, 98, 99, 109, 112] then
      some VerifiedLibraries.MuslRust.bcmpAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [109, 117, 115, 108, 95, 109, 101, 109, 99, 109, 112] then
      some VerifiedLibraries.MuslRust.memcmpAtom.id
    else none
  | 4 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [109, 117, 115, 108, 95, 99, 108, 111, 115, 101] then
      some VerifiedLibraries.MuslRust.closeAtom.id
    else none
  | 8 =>
    let ub := id.unit.toByteArray.data.toList
    if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if AtomSep.ObjLink.FastStrCore.u8ListBeq ub [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id
    else none
  | 9 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else none
  | 11 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id
    else none
  | 12 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id
    else none
  | 13 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id
    else none
  | 16 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id
    else none
  | 19 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id
    else none
  | 20 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id
    else none
  | 21 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [97, 108, 108, 111, 99, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id
    else none
  | 22 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else none
  | 35 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id
    else none
  | 44 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else none
  | 50 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [99, 111, 114, 101, 95, 99, 108, 105] then
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else none
  | 78 =>
    if AtomSep.ObjLink.FastStrCore.u8ListBeq id.unit.toByteArray.data.toList [115, 116, 100, 95, 112, 104] then
      some VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id
    else none
  | _ => none

private theorem aliasCanonId_matches_runtime :
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id =
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id =
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id =
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id =
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id =
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id =
      some VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.closeAtom.id = some VerifiedLibraries.MuslRust.closeAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.aio_closeAtom.id = some VerifiedLibraries.MuslRust.aio_closeAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.PanicHook.getenvAtom.id = some VerifiedLibraries.MuslRust.getenvAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id =
      some VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id =
      some VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.bcmpAtom.id = some VerifiedLibraries.MuslRust.bcmpAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.memcmpAtom.id = some VerifiedLibraries.MuslRust.memcmpAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.aarch64_cas8_acq_relAtom.id = some VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relAtom.id = some VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relaxAtom.id = some VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom.id = some VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id =
      some VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id =
      some VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id =
      some VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id =
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id =
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id =
      some VerifiedLibraries.RustStd.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id =
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id =
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id =
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id ∧
    aliasCanonId LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id =
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rebind the overlapping `Runtime` code atom IDs in `pl` to their `MuslRust`/`RustStd` canonical
addresses while keeping `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all other `atomAddr`s identical. -/
@[expose] def rebindCliPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `cliElfBytes` unifying the 5 overlapping `Runtime`/`RustStd` atoms. -/
@[expose] def cliBinPl : LinkPlacement :=
  rebindCliPl libsignalCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (aliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindCliPl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (aliasCanonId id).isNone = true) :
    (rebindCliPl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindCliPl
  cases hc : aliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindCliPl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindCliPl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindCliPl_atomAddr_of_isNone pl id h]

private theorem rebindCliPl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef) (a : Int)
    (h : noAliasedTarget t = true) :
    (rebindCliPl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindCliPl_targetBase_of_noAlias pl t h]

private theorem rebindCliPl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindCliPl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindCliPl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindCliPl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindCliPl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindCliPl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindCliPl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindCliPl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindCliPl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindCliPl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindCliPl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindCliPl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindCliPl pl)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindCliPl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindCliPl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindCliPl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindCliPl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindCliPl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindCliPl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindCliPl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindCliPl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindCliPl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindCliPl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindCliPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindCliPl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindCliPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindCliPl pl) := by
  unfold BssDataAtomInit
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindCliPl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindCliPl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindCliPl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``cliBinPl
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTree a
    let (b', hb) ← rebindSepTree b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindCliPl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindCliPl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_sep_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_sep_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def cliBinLoadedCtx : SepProp :=
  __rebind_sep_prop% libsignalCliBinLoadedCtx

private theorem libsignalCliBinLoadedCtx_eq :
    libsignalCliBinLoadedCtx = cliBinLoadedCtx :=
  __rebind_sep_eq% libsignalCliBinLoadedCtx

private instance instSepPersistentCliBinLoadedCtx : SepPersistent cliBinLoadedCtx :=
  libsignalCliBinLoadedCtx_eq ▸ instSepPersistentLibsignalCliBinLoadedCtx

private def cliBinWritableInit : SepProp :=
  __rebind_sep_prop% libsignalCliBinWritableInit

private theorem libsignalCliBinWritableInit_eq :
    libsignalCliBinWritableInit = cliBinWritableInit :=
  __rebind_sep_eq% libsignalCliBinWritableInit

private theorem fast_cliBinPl_symAddr (s : String) (bs : List UInt8) (v : BitVec 64)
    (hb : s.toByteArray.data.toList = bs)
    (hv : LibsignalBinary.Generated._libsignalCliBin_pl_symAddrBytes bs = v) :
    cliBinPl.symAddr s = v := by
  change LibsignalBinary.Generated._libsignalCliBin_pl_symAddrBytes s.toByteArray.data.toList = v
  rw [hb]
  exact hv

private theorem fast_cliBinPl_undefWeak (s : String) (bs : List UInt8) (v : Bool)
    (hb : s.toByteArray.data.toList = bs)
    (hv : LibsignalBinary.Generated._libsignalCliBin_pl_undefWeakBytes bs = v) :
    cliBinPl.undefWeak s = v := by
  change LibsignalBinary.Generated._libsignalCliBin_pl_undefWeakBytes s.toByteArray.data.toList = v
  rw [hb]
  exact hv

private theorem fast_cliBinPl_atomAddr_noAlias (id : AtomId) (bs : List UInt8) (v : BitVec 64)
    (hno : aliasCanonId id = none)
    (hb : id.unit.toByteArray.data.toList = bs)
    (hv : LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes id.idx bs = v) :
    cliBinPl.atomAddr id = v := by
  change (match aliasCanonId id with
    | some canon => libsignalCliBinPl.atomAddr canon
    | none => LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList) = v
  rw [hno, hb]
  exact hv

private theorem fast_cliBinPl_atomAddr_alias (id canon : AtomId) (bsc : List UInt8) (v : BitVec 64)
    (hca : aliasCanonId id = some canon)
    (hbc : canon.unit.toByteArray.data.toList = bsc)
    (hv : LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes canon.idx bsc = v) :
    cliBinPl.atomAddr id = v := by
  change (match aliasCanonId id with
    | some canon' => libsignalCliBinPl.atomAddr canon'
    | none => libsignalCliBinPl.atomAddr id) = v
  rw [hca]
  change LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes canon.idx canon.unit.toByteArray.data.toList = v
  rw [hbc]
  exact hv

private meta def matchCliPlLookup? (e : Lean.Expr) : Option (Nat × Lean.Expr) :=
  if e.isAppOfArity ``LinkPlacement.atomAddr 2 && e.appFn!.appArg!.isConstOf ``cliBinPl then
    some (0, e.appArg!)
  else if e.isAppOfArity ``LinkPlacement.symAddr 2 && e.appFn!.appArg!.isConstOf ``cliBinPl then
    some (1, e.appArg!)
  else if e.isAppOfArity ``LinkPlacement.undefWeak 2 && e.appFn!.appArg!.isConstOf ``cliBinPl then
    some (2, e.appArg!)
  else match e with
  | .app (.proj ``LinkPlacement idx pl) arg =>
    if pl.isConstOf ``cliBinPl && (idx == 0 || idx == 1 || idx == 2) then some (idx, arg) else none
  | _ => none

private meta def evalBv64App (appExpr : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let natVal ← Lean.Meta.whnf (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) (Lean.mkNatLit 64) appExpr)
  match natVal.cleanupAnnotations with
  | .lit (.natVal n) =>
    return some (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit n))
  | .const ``Nat.zero _ =>
    return some (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit 0))
  | _ => return none

private meta def proveCliPlLookup? (kind : Nat) (arg : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if kind == 1 then
    let some s ← AtomSep.ObjLink.evalClosedStringLit? arg | return none
    let (bsExpr, hb) := AtomSep.ObjLink.mkFastStrBytesEq arg s
    let appExpr := Lean.mkApp (Lean.mkConst ``LibsignalBinary.Generated._libsignalCliBin_pl_symAddrBytes) bsExpr
    let some vExpr ← evalBv64App appExpr | return none
    let hv ← Lean.Meta.mkEqRefl vExpr
    return some (vExpr, Lean.mkAppN (Lean.mkConst ``fast_cliBinPl_symAddr) #[arg, bsExpr, vExpr, hb, hv])
  else if kind == 2 then
    let some s ← AtomSep.ObjLink.evalClosedStringLit? arg | return none
    let (bsExpr, hb) := AtomSep.ObjLink.mkFastStrBytesEq arg s
    let appExpr := Lean.mkApp (Lean.mkConst ``LibsignalBinary.Generated._libsignalCliBin_pl_undefWeakBytes) bsExpr
    let vExpr ← Lean.Meta.whnf appExpr
    let hv ← Lean.Meta.mkEqRefl vExpr
    return some (vExpr, Lean.mkAppN (Lean.mkConst ``fast_cliBinPl_undefWeak) #[arg, bsExpr, vExpr, hb, hv])
  else
    let aliasVal ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``aliasCanonId) arg)
    if aliasVal.isAppOfArity ``Option.some 2 then
      let canonE := aliasVal.appArg!
      let unitProj := Lean.mkApp (Lean.mkConst ``AtomId.unit) canonE
      let some unitStr ← AtomSep.ObjLink.evalClosedStringLit? unitProj | return none
      let (bscExpr, hbc) := AtomSep.ObjLink.mkFastStrBytesEq unitProj unitStr
      let idxProj := Lean.mkApp (Lean.mkConst ``AtomId.idx) canonE
      let appExpr := Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes) idxProj bscExpr
      let some vExpr ← evalBv64App appExpr | return none
      let hca ← Lean.Meta.mkEqRefl (Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``AtomId) canonE)
      let hv ← Lean.Meta.mkEqRefl vExpr
      return some (vExpr, Lean.mkAppN (Lean.mkConst ``fast_cliBinPl_atomAddr_alias) #[arg, canonE, bscExpr, vExpr, hca, hbc, hv])
    else
      let unitProj := Lean.mkApp (Lean.mkConst ``AtomId.unit) arg
      let some unitStr ← AtomSep.ObjLink.evalClosedStringLit? unitProj | return none
      let (bsExpr, hb) := AtomSep.ObjLink.mkFastStrBytesEq unitProj unitStr
      let idxProj := Lean.mkApp (Lean.mkConst ``AtomId.idx) arg
      let appExpr := Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Generated._libsignalCliBin_pl_atomAddrBytes) idxProj bsExpr
      let some vExpr ← evalBv64App appExpr | return none
      let hno ← Lean.Meta.mkEqRefl (Lean.mkApp (Lean.mkConst ``Option.none [Lean.Level.zero]) (Lean.mkConst ``AtomId))
      let hv ← Lean.Meta.mkEqRefl vExpr
      return some (vExpr, Lean.mkAppN (Lean.mkConst ``fast_cliBinPl_atomAddr_noAlias) #[arg, bsExpr, vExpr, hno, hb, hv])

private meta partial def splitPropStructGoals (g : Lean.MVarId) (acc : Array Lean.MVarId) :
    Lean.MetaM (Array Lean.MVarId) := do
  let tgt ← Lean.instantiateMVars (← g.getType)
  let tgtR ← g.withContext do Lean.Meta.whnfR tgt
  let isStruct ← g.withContext do
    if let .const cName _ := tgtR.getAppFn then
      if cName == ``And then return true
      if cName == ``Eq || cName == ``Exists then return false
      let env ← Lean.getEnv
      if let some (.inductInfo ind) := env.find? cName then
        if ind.ctors.length == 1 && (← Lean.Meta.isProp tgtR) then
          return true
    return false
  if isStruct then
    let subgoals ← g.constructor
    let mut out := acc
    for sg in subgoals do
      out ← splitPropStructGoals sg out
    return out
  else
    return acc.push g

private meta partial def withLookupDecls
    (lookups : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (idx : Nat)
    (fvars : Array Lean.Expr)
    (fvarMap : Std.HashMap Lean.Expr (Lean.Expr × Lean.FVarId))
    (k : Array Lean.Expr → Std.HashMap Lean.Expr (Lean.Expr × Lean.FVarId) → Lean.MetaM Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  if h : idx < lookups.size then
    let (key, valE, prfE) := lookups[idx]
    let eqTy ← Lean.Meta.mkEq key valE
    Lean.Meta.withLetDecl (Lean.Name.mkSimple s!"h_pl_{idx}") eqTy prfE (nondep := true) fun fvar =>
      withLookupDecls lookups (idx + 1) (fvars.push fvar) (fvarMap.insert key (valE, fvar.fvarId!)) k
  else
    let body ← k fvars fvarMap
    Lean.Meta.mkLetFVars fvars body (usedLetOnly := true) (generalizeNondepLet := false)

private meta def stripAutoParam (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``autoParam 2 then e.appFn!.appArg! else e

private meta def closeCliPlLeaf (g : Lean.MVarId)
    (fvarMap : Std.HashMap Lean.Expr (Lean.Expr × Lean.FVarId)) : Lean.MetaM Unit := do
  g.withContext do
    let tgt := stripAutoParam (← Lean.instantiateMVars (← g.getType))
    if let some (_, lhs, rhs) := tgt.eq? then
      match fvarMap[lhs]?, fvarMap[rhs]? with
      | some (vL, fvL), some (vR, fvR) =>
        if vL == vR then
          g.assign (← Lean.Meta.mkEqTrans (Lean.mkFVar fvL) (← Lean.Meta.mkEqSymm (Lean.mkFVar fvR)))
          return
      | some (vL, fvL), none =>
        if ← Lean.Meta.isDefEq vL rhs then
          g.assign (Lean.mkFVar fvL)
          return
      | none, some (vR, fvR) =>
        if ← Lean.Meta.isDefEq lhs vR then
          g.assign (← Lean.Meta.mkEqSymm (Lean.mkFVar fvR))
          return
      | none, none => pure ()
    let mut cur := g
    let mut curTgt := tgt
    let keysRef : IO.Ref (Array (Lean.Expr × Lean.FVarId)) ← IO.mkRef #[]
    let _ ← Lean.Meta.forEachExpr curTgt fun sub => do
      if !sub.hasLooseBVars && !sub.hasFVar then
        if let some (_, fv) := fvarMap[sub]? then
          keysRef.modify fun arr => arr.push (sub, fv)
    let mut used : Std.HashSet Lean.Expr := {}
    for (k, fv) in (← keysRef.get) do
      if !used.contains k then
        used := used.insert k
        try
          let r ← cur.withContext do cur.rewrite curTgt (Lean.mkFVar fv)
          cur ← cur.replaceTargetEq r.eNew r.eqProof
          curTgt := stripAutoParam (← Lean.instantiateMVars (← cur.getType))
        catch _ => pure ()
    cur.withContext do
      if curTgt.isForall && curTgt.not?.isNone && curTgt.ne?.isNone then
        let prf? ← Lean.Meta.forallTelescope curTgt fun xs body => do
          let bodyW ← Lean.Meta.whnf body
          if let some (_, l, r) := bodyW.eq? then
            if ← Lean.Meta.isDefEq l r then
              return some (← Lean.Meta.mkLambdaFVars xs (← Lean.Meta.mkEqRefl l))
          return none
        if let some prf := prf? then
          cur.assign prf
          return
      if let some (_, l, r) := curTgt.eq? then
        if ← Lean.Meta.isDefEq l r then
          cur.assign (← Lean.Meta.mkEqRefl l)
          return
      else
        let tgtW ← Lean.Meta.whnf curTgt
        if let some (_, l, r) := tgtW.eq? then
          if ← Lean.Meta.isDefEq l r then
            cur.assign (← Lean.Meta.mkEqRefl l)
            return
      let inst ← Lean.Meta.synthInstance (Lean.mkApp (Lean.mkConst ``Decidable) curTgt)
      let reflTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
      cur.assign (Lean.mkApp3 (Lean.mkConst ``of_decide_eq_true) curTgt inst reflTrue)

local elab "__fast_cli_pl%" : term <= expectedType => do
  let expectedType ← Lean.instantiateMVars expectedType
  let seenRef : IO.Ref (Std.HashSet Lean.Expr) ← IO.mkRef {}
  let rawRef : IO.Ref (Array (Lean.Expr × Nat × Lean.Expr)) ← IO.mkRef #[]
  let _ ← Lean.withoutModifyingState do
    let tmp ← Lean.Meta.mkFreshExprMVar (some expectedType)
    let leaves ← splitPropStructGoals tmp.mvarId! #[]
    for leaf in leaves do
      let tgt := stripAutoParam (← Lean.instantiateMVars (← leaf.getType))
      let _ ← Lean.Meta.forEachExpr tgt fun sub => do
        if !sub.hasLooseBVars && !sub.hasFVar then
          if let some (kind, arg) := matchCliPlLookup? sub then
            if !(← seenRef.get).contains sub then
              seenRef.modify fun s => s.insert sub
              rawRef.modify fun arr => arr.push (sub, kind, arg)
  let mut lookups : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for (key, kind, arg) in (← rawRef.get) do
    if let some (valE, prfE) ← proveCliPlLookup? kind arg then
      lookups := lookups.push (key, valE, prfE)
  withLookupDecls lookups 0 #[] {} fun _fvars fvarMap => do
    let root ← Lean.Meta.mkFreshExprMVar (some expectedType)
    let leaves ← splitPropStructGoals root.mvarId! #[]
    for leaf in leaves do
      closeCliPlLeaf leaf fvarMap
    Lean.instantiateMVars root

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `cliBinPl` (`0-sorry`). -/
theorem libsignalCliBinFullPlacement :
    LibsignalCliFullPlacement cliBinPl 0x241ad0#64 :=
  __fast_cli_pl%

/-- Concrete `MuslRustTlsPhdrLayout` proof for `libsignalCliBinPhdrBytes` and
`libsignalCliBinPtTlsInitBytes` (`0-sorry`). -/
theorem libsignalCliBinTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 0x342138#64 5
      libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes :=
  {}

private theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private def relocPairEquiv (pl : LinkPlacement) (r1 r2 : RelocSite) : Bool :=
  r2.offset == r1.offset &&
  r2.kind == r1.kind &&
  r2.addend == r1.addend &&
  pl.targetBase r2.target == pl.targetBase r1.target &&
  pl.gotSlot r2.target == pl.gotSlot r1.target &&
  pl.isUndefWeakTarget r2.target == pl.isUndefWeakTarget r1.target

private def relocListEquiv (pl : LinkPlacement) : List RelocSite → List RelocSite → Bool
  | [], [] => true
  | r1 :: t1, r2 :: t2 => relocPairEquiv pl r1 r2 && relocListEquiv pl t1 t2
  | _, _ => false

private def relocsTargetEqCompat (rs1 rs2 : List RelocSite) : Bool :=
  let ps := rs1.zip rs2
  ps.all fun p => ps.all fun q => (p.1.target == q.1.target) == (p.2.target == q.2.target)

private theorem relocSiteAt_of_equiv_none (pl : LinkPlacement) :
    ∀ {rs1 rs2 : List RelocSite} {off : Nat},
      relocListEquiv pl rs1 rs2 = true →
      relocSiteAt rs1 off = none →
      relocSiteAt rs2 off = none
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, heq, _ => by simp [relocListEquiv] at heq
  | _ :: _, [], _, heq, _ => by simp [relocListEquiv] at heq
  | r1 :: t1, r2 :: t2, off, heq, hnone => by
    simp only [relocListEquiv, Bool.and_eq_true] at heq
    have hoff : r2.offset = r1.offset := by
      simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at heq
      exact heq.1.1.1.1.1.1
    simp only [relocSiteAt, List.find?_cons] at hnone ⊢
    rw [hoff]
    cases hc : (r1.offset == off) with
    | true => simp [hc] at hnone
    | false =>
      simp only [hc] at hnone ⊢
      exact relocSiteAt_of_equiv_none pl heq.2 hnone

private theorem relocSiteAt_of_equiv_some (pl : LinkPlacement) :
    ∀ {rs1 rs2 : List RelocSite} {off : Nat} {r1 : RelocSite},
      relocListEquiv pl rs1 rs2 = true →
      relocSiteAt rs1 off = some r1 →
      ∃ r2, relocSiteAt rs2 off = some r2 ∧
        (r1, r2) ∈ rs1.zip rs2 ∧ relocPairEquiv pl r1 r2 = true
  | [], [], _, _, _, hsome => by simp [relocSiteAt] at hsome
  | [], _ :: _, _, _, heq, _ => by simp [relocListEquiv] at heq
  | _ :: _, [], _, _, heq, _ => by simp [relocListEquiv] at heq
  | r1h :: t1, r2h :: t2, off, r1, heq, hsome => by
    simp only [relocListEquiv, Bool.and_eq_true] at heq
    have hoff : r2h.offset = r1h.offset := by
      simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at heq
      exact heq.1.1.1.1.1.1
    simp only [relocSiteAt, List.find?_cons] at hsome ⊢
    rw [hoff]
    cases hc : (r1h.offset == off) with
    | true =>
      simp only [hc, Option.some.injEq] at hsome ⊢
      subst hsome
      exact ⟨r2h, rfl, List.mem_cons_self, heq.1⟩
    | false =>
      simp only [hc] at hsome ⊢
      obtain ⟨r2, h2, hmem, hp⟩ := relocSiteAt_of_equiv_some pl heq.2 hsome
      exact ⟨r2, h2, List.mem_cons_of_mem _ hmem, hp⟩

private theorem relocPairEquiv_resolve (pl : LinkPlacement) {r1 r2 : RelocSite}
    (hp : relocPairEquiv pl r1 r2 = true) :
    r2.offset = r1.offset ∧ r2.kind = r1.kind ∧ r2.addend = r1.addend ∧
      pl.targetBase r2.target = pl.targetBase r1.target ∧
      pl.gotSlot r2.target = pl.gotSlot r1.target ∧
      pl.isUndefWeakTarget r2.target = pl.isUndefWeakTarget r1.target ∧
      pl.resolveTarget r2.target r2.addend = pl.resolveTarget r1.target r1.addend := by
  simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨hoff, hkind⟩, hadd⟩, htb⟩, hgot⟩, huw⟩
  refine ⟨hoff, hkind, hadd, htb, hgot, huw, ?_⟩
  simp [LinkPlacement.resolveTarget, htb, hadd]

private theorem singleRelocRealizesWord_of_pairEquiv (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) {r1 r2 : RelocSite}
    (hven : pl.veneerAt a2.id off = pl.veneerAt a1.id off)
    (hp : relocPairEquiv pl r1 r2 = true) :
    singleRelocRealizesWord a2.id pl pc off w0 wElf r2 =
      singleRelocRealizesWord a1.id pl pc off w0 wElf r1 := by
  obtain ⟨_, hkind, _, _, hgot, huw, hres⟩ := relocPairEquiv_resolve pl hp
  unfold singleRelocRealizesWord
  rw [hres, hkind, huw, hven, hgot]

private theorem codeAtomRealizesWords_congr (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hbytes : a2.bytes = a1.bytes)
    (hven : ∀ off, pl.veneerAt a2.id off = pl.veneerAt a1.id off)
    (hrel : relocListEquiv pl a1.relocs a2.relocs = true)
    (hcompat : relocsTargetEqCompat a1.relocs a2.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a2 pl base n off atomRest sliceRest =
        codeAtomRealizesWords a1 pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h1 : relocSiteAt a1.relocs off with
    | none =>
      rw [relocSiteAt_of_equiv_none pl hrel h1]
    | some r1 =>
      obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
      rw [h2]
      exact singleRelocRealizesWord_of_pairEquiv a1 a2 pl _ off _ _ (hven off) hp
  | k' + 2, off, atomRest, sliceRest => by
    have htargetEq : ∀ {r1a r2a r1b r2b},
        (r1a, r2a) ∈ a1.relocs.zip a2.relocs →
        (r1b, r2b) ∈ a1.relocs.zip a2.relocs →
        (r2a.target == r2b.target) = (r1a.target == r1b.target) := by
      intro r1a r2a r1b r2b ha hb
      have h1 := List.all_eq_true.mp hcompat (r1a, r2a) ha
      have h2 := List.all_eq_true.mp h1 (r1b, r2b) hb
      exact (beq_iff_eq.mp h2).symm
    have hadrp_eq :
        (match relaxableAdrpAddAt a1 off with
          | none => relaxableAdrpAddAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableAdrpAddAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableAdrpAddAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka]
        cases hc1 : (r1a.kind != .adrpHi21) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, hadda, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .addLo12 && r1a.target == r1b.target && r1a.addend == r1b.addend &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                AtomSep.ObjLink.isAdrpWord (0x90000000#32 ||| (Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32)) &&
                AtomSep.ObjLink.isAddImm64Word (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    have hgot_eq :
        (match relaxableGotPairAt a1 off with
          | none => relaxableGotPairAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableGotPairAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableGotPairAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka, hadda]
        cases hc1 : (r1a.kind != .adrGotPage || r1a.addend != 0) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .ld64GotLo12Nc && r1a.target == r1b.target && r1b.addend == 0 &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    have htls_eq :
        (match relaxableTlsIePairAt a1 off with
          | none => relaxableTlsIePairAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableTlsIePairAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableTlsIePairAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka, hadda]
        cases hc1 : (r1a.kind != .tlsieAdrGottprelPage21 || r1a.addend != 0) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .tlsieLd64GottprelLo12Nc && r1a.target == r1b.target && r1b.addend == 0 &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    simp only [codeAtomRealizesWords]
    cases hadrp1 : relaxableAdrpAddAt a1 off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      rw [hadrp1] at hadrp_eq
      obtain ⟨r2, hadrp2, hp⟩ := hadrp_eq
      obtain ⟨_, _, _, _, _, _, hres⟩ := relocPairEquiv_resolve pl hp
      rw [hadrp2]
      simp only [hres,
        codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
    | none =>
      rw [hadrp1] at hadrp_eq
      rw [hadrp_eq]
      cases hgot1 : relaxableGotPairAt a1 off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        rw [hgot1] at hgot_eq
        obtain ⟨r2, hgot2, hp⟩ := hgot_eq
        obtain ⟨_, _, _, htb, hgot, _, _⟩ := relocPairEquiv_resolve pl hp
        rw [hgot2]
        simp only [htb, hgot,
          codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
      | none =>
        rw [hgot1] at hgot_eq
        rw [hgot_eq]
        cases htls1 : relaxableTlsIePairAt a1 off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          rw [htls1] at htls_eq
          obtain ⟨r2, htls2, hp⟩ := htls_eq
          obtain ⟨_, _, _, htb, hgot, _, _⟩ := relocPairEquiv_resolve pl hp
          rw [htls2]
          simp only [htb, hgot,
            codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
        | none =>
          rw [htls1] at htls_eq
          rw [htls_eq]
          dsimp only
          have hword :
              (match relocSiteAt a2.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord a2.id pl (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt a1.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord a1.id pl (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases h1 : relocSiteAt a1.relocs off with
            | none => rw [relocSiteAt_of_equiv_none pl hrel h1]
            | some r1 =>
              obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
              rw [h2]
              exact singleRelocRealizesWord_of_pairEquiv a1 a2 pl _ off _ _ (hven off) hp
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem codeAtom_of_merged (primary : CodeAtom) {secondary : CodeAtom}
    (hprim : cliBinLoadedCtx ⊢ CodeAtomLoaded primary cliBinPl := by extract_loaded_ctx)
    (haddr : cliBinPl.atomAddr secondary.id = cliBinPl.atomAddr primary.id := by decide)
    (hbytes : secondary.bytes = primary.bytes := by decide)
    (halign : secondary.align = primary.align := by decide)
    (hven : ∀ off, cliBinPl.veneerAt secondary.id off = cliBinPl.veneerAt primary.id off := by
      intro _; rfl)
    (hrel : relocListEquiv cliBinPl primary.relocs secondary.relocs = true := by decide)
    (hcompat : relocsTargetEqCompat primary.relocs secondary.relocs = true := by decide)
    (hrelOffs : secondary.relocs.all
        (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ secondary.bytes.length)) = true := by
      decide) :
    cliBinLoadedCtx ⊢ CodeAtomLoaded secondary cliBinPl := by
  refine Entails.trans hprim ?_
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : codeAtomRealizesSlice secondary cliBinPl slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢
    rw [haddr, hbytes, halign]
    dsimp only at hreal ⊢
    rw [codeAtomRealizesWords_congr primary secondary cliBinPl (cliBinPl.atomAddr primary.id)
      hbytes hven hrel hcompat]
    rw [hbytes] at hrelOffs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨⟨⟨hreal.1.1.1.1.1, hreal.1.1.1.1.2⟩, hreal.1.1.1.2⟩, hreal.1.1.2⟩,
      by simpa using hrelOffs⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜codeAtomRealizesSlice secondary cliBinPl s = true⌝ ∗
      codeAt (cliBinPl.atomAddr secondary.id) s) slice)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size)
    (hrel : relocListEquiv pl a1.relocs a2.relocs = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz]
    split
    · rfl
    · cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
        simp only [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      | some r1 =>
        obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hkind, _, _, _, _, hres⟩ := relocPairEquiv_resolve pl hp
        rw [h2]; dsimp only
        rw [hkind, hres]
        cases r1.kind <;> simp only [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary cliBinPl := by
      extract_loaded_ctx)
    (haddr : cliBinPl.atomAddr secondary.id =
      cliBinPl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hrel : relocListEquiv cliBinPl primary.relocs secondary.relocs = true := by decide)
    (hal : (cliBinPl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by
      decide) :
    ctx ⊢ RODataAtomLoaded secondary cliBinPl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary cliBinPl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr cliBinPl (cliBinPl.atomAddr primary.id) hsz hrel]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary cliBinPl s = true⌝ ∗
      ptsTo (cliBinPl.atomAddr secondary.id) .discarded s) slice)

private def cliBinLoadedCtxPlus : SepProp :=
  cliBinLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.bcmpAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.memcmpAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_cas8_acq_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relaxAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.closeAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aio_closeAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.getenvAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom cliBinPl

private instance instSepPersistentCliBinLoadedCtxPlus : SepPersistent cliBinLoadedCtxPlus := by
  unfold cliBinLoadedCtxPlus
  infer_instance

private theorem cliBinLoadedCtx_to_plus :
    cliBinLoadedCtx ⊢ cliBinLoadedCtxPlus := by
  unfold cliBinLoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.bcmpAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.memcmpAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.closeAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.aio_closeAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.getenvAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom)
      (roData_of_merged VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom))))))))))))))))))))))))

private theorem libsignalCliBin_core_loaded_ok :
    cliBinLoadedCtxPlus ⊢
      LibsignalCliCoreLoaded cliBinPl 0x200040#64 0x342138#64
        libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_panicHook_loaded_ok :
    cliBinLoadedCtxPlus ⊢ PanicHookLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cryptoFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CryptoFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_edwardsTorsionFree_loaded_ok :
    cliBinLoadedCtxPlus ⊢ EdwardsTorsionFreeCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_pqxdhCanonPl_ok :
    cliBinLoadedCtxPlus ⊢
      ⌜EdwardsTorsionFreePlacement cliBinPl ∧ ProtocolPqxdhCanonPlacement cliBinPl⌝ :=
  AtomSep.pure_intro __fast_cli_pl%

private theorem libsignalCliBin_protocolFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_protocolExtRo_loaded_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolExtRoCtx cliBinPl :=
  protocolExtRoCtx_of_siblings libsignalCliBinFullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem libsignalCliBin_spqrFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ SpqrFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_spqrExtRo_loaded_ok :
    cliBinLoadedCtxPlus ⊢ SpqrExtRoCtx cliBinPl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off10Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off68Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)))))))))))))

private theorem libsignalCliBin_wire_loaded_ok :
    cliBinLoadedCtxPlus ⊢ WireLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliHrm_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliHrmLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliHandshakeInit_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliHandshakeInitCodeCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliTryDecrypt_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliTryDecryptCodeCtx cliBinPl := by
  extract_loaded_ctx

private def CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

private theorem libsignalCliBin_cliParsePrimary_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliParsePrimaryCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliParse_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliParseLoadedCtx cliBinPl := by
  refine Entails.trans (dup_entails libsignalCliBin_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem libsignalCliBin_cliStoresDrop_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresDropLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliStores_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliStoresDirPut_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresDirPutCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliSpqrSend_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliSpqrSendLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliMisc_loaded_ok :
    cliBinLoadedCtxPlus ⊢
      MuslAllocDepsCtx cliBinPl ∗
      CodeAtomLoaded memsetAtom cliBinPl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom cliBinPl ∗
      MallocngExtCodeCtx cliBinPl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom cliBinPl ∗
      CodeAtomLoaded init_cpu_featuresAtom cliBinPl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliAll_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliAllLoadedCtx cliBinPl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore libsignalCliBin_cliHrm_loaded_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers libsignalCliBin_cliHrm_loaded_ok)
    (dup_entails libsignalCliBin_cliParse_loaded_ok
    (dup_entails libsignalCliBin_cliStoresDrop_loaded_ok
    (dup_entails libsignalCliBin_cliStores_loaded_ok
    (dup_entails libsignalCliBin_cliSpqrSend_loaded_ok
      libsignalCliBin_cliMisc_loaded_ok)))))

private def LibsignalCliExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

private theorem libsignalCliBin_extraPrimary_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalCliExtraPrimaryCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_extra_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalCliExtraLoaded cliBinPl := by
  refine Entails.trans (dup_entails libsignalCliBin_extraPrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom))) ?_
  unfold LibsignalCliExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

private theorem libsignalCliBin_ratchetPanicLoc_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalBinary.Proofs.LinkBase.LibsignalCliRatchetPanicLocLoaded cliBinPl := by
  dsimp only [LibsignalBinary.Proofs.LinkBase.LibsignalCliRatchetPanicLocLoaded]
  extract_loaded_ctx

private theorem libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ KeygenCryptoPrimaryCtx cliBinPl := by
  dsimp only [KeygenCryptoPrimaryCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_protocolKeygen_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolKeygenLoadedCtx cliBinPl := by
  dsimp only [ProtocolKeygenLoadedCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_cliKeygen_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ CliKeygenLoadedCtx cliBinPl := by
  dsimp only [CliKeygenLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticLoaded` from `libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_loaded_ok :
    libsignalCliBinLoadedCtx ⊢
      LibsignalCliStaticLoaded cliBinPl 0x200040#64 0x342138#64
        libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes := by
  rw [libsignalCliBinLoadedCtx_eq]
  refine Entails.trans cliBinLoadedCtx_to_plus ?_
  unfold LibsignalCliStaticLoaded
  exact dup_entails libsignalCliBin_core_loaded_ok
    (dup_entails libsignalCliBin_panicHook_loaded_ok
      (dup_entails libsignalCliBin_cryptoFull_loaded_ok
        (dup_entails libsignalCliBin_edwardsTorsionFree_loaded_ok
          (dup_entails libsignalCliBin_pqxdhCanonPl_ok
            (dup_entails libsignalCliBin_protocolFull_loaded_ok
              (dup_entails libsignalCliBin_protocolExtRo_loaded_ok
                (dup_entails libsignalCliBin_spqrFull_loaded_ok
                  (dup_entails libsignalCliBin_spqrExtRo_loaded_ok
                    (dup_entails libsignalCliBin_wire_loaded_ok
                      (dup_entails libsignalCliBin_cliAll_loaded_ok
                        (dup_entails libsignalCliBin_cliStoresDirPut_loaded_ok
                          (dup_entails libsignalCliBin_cliHrm_loaded_ok
                            (dup_entails libsignalCliBin_cliHandshakeInit_loaded_ok
                              (dup_entails libsignalCliBin_cliTryDecrypt_loaded_ok
                                (dup_entails libsignalCliBin_extra_loaded_ok
                                  (dup_entails libsignalCliBin_ratchetPanicLoc_loaded_ok
                                    (dup_entails libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok
                                      (dup_entails libsignalCliBin_protocolKeygen_loaded_plus_ok
                                        libsignalCliBin_cliKeygen_loaded_plus_ok))))))))))))))))))

/-- Spatial projection of `KeygenCryptoPrimaryCtx` (`3` CLI crypto code atoms + `SHA512_H0`
`.rodata`) from `libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_keygenCryptoPrimary_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ KeygenCryptoPrimaryCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok

/-- Spatial projection of `ProtocolKeygenLoadedCtx` (`7` `ProtocolAtoms`) from
`libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_protocolKeygen_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ ProtocolKeygenLoadedCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_protocolKeygen_loaded_plus_ok

/-- Spatial projection of `CliKeygenLoadedCtx` (`8` `CliAtoms`) from
`libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_cliKeygen_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ CliKeygenLoadedCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_cliKeygen_loaded_plus_ok

private theorem bssData_eq_of_merged (primary secondary : ObjDataAtom)
    (haddr : cliBinPl.atomAddr secondary.id = cliBinPl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide) :
    BssDataAtomInit secondary cliBinPl = BssDataAtomInit primary cliBinPl := by
  unfold BssDataAtomInit
  rw [haddr, hsz]

/-- Spatial projection of `LibsignalCliStaticWritable` from `libsignalCliBinWritableInit` (`0-sorry`). -/
theorem libsignalCliBin_writable_ok :
    libsignalCliBinWritableInit ⊢ LibsignalCliStaticWritable cliBinPl := by
  rw [libsignalCliBinWritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  rw [bssData_eq_of_merged
    VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
    LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
  extract_writable_init

end LibsignalBinary.Proofs.CliElfCarve
