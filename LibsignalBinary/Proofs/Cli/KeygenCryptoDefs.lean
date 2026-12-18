/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.CreateChainDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import

/-!
# CLI Keygen Cryptographic Leaf Specifications & Contracts (`LibsignalBinary.Proofs.Cli.KeygenCryptoDefs`)

Shared static placement (`KeygenCryptoPlacement`), persistent carved context
(`KeygenCryptoPrimaryCtx`, `KeygenCryptoLoadedCtx`), `sha2::Sha512` struct ownership
(`Sha512HasherAt`), AAPCS64 specifications (`keyPairGenerateCoinsSpec`,
`scalarFromHashSha512Spec`, `xeddsaSignMultipartSpec`), and bundled contract structure
(`KeygenCryptoContracts`) for the three `libsignal_cli` monomorphizations used by `keygen`:
1. `libsignal_core::curve::KeyPair::generate::<Coins>`,
2. `curve25519_dalek::scalar::Scalar::from_hash::<sha2::Sha512>`, and
3. `libsignal_core::curve::PrivateKey::calculate_signature_for_multipart_message::<Coins>`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenCryptoDefs

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName SepProp SepPersistent emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit
)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.RFC7748 (x25519PubFromSecretRef)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym AesPlacement AesLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Compress512Placement Compress512Ctx Sha512HwStorageInv sha512StateBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519Placement Curve25519LoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PrivateKeyAt KeyPairAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolPlacementExtra ProtocolExtraCtx
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (sha512FinalizeState)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
)
open LibsignalBinary.Generated.Cli (
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
  rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
  lanon_003f00a79e91920624d59726495b7b90_0Atom
)

/-! ## 1. Symbol Names, Atoms, Call Offsets, & Static Placement -/

/-- Mangled symbol of `libsignal_core::curve::KeyPair::generate::<Coins>`. -/
@[expose] def keyPairGenerateCoinsSym : String :=
  "_RINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol of `curve25519_dalek::scalar::Scalar::from_hash::<sha2::Sha512>`. -/
@[expose] def scalarFromHashSha512Sym : String :=
  "_RINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol of `PrivateKey::calculate_signature_for_multipart_message::<Coins>`. -/
@[expose] def xeddsaSignMultipartSym : String :=
  "_RINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cli"

abbrev keyPairGenerateCoinsAtom : CodeAtom :=
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

abbrev scalarFromHashSha512Atom : CodeAtom :=
  rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom

abbrev xeddsaSignMultipartAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
#derive_code_word_tree xeddsaSignMultipartAtom

/-- `64`-byte FIPS 180-4 SHA-512 initial state `H⁽⁰⁾` `.rodata` atom in `GeneratedLean.CliAtoms`. -/
abbrev cliSha512IvAtom : ObjDataAtom :=
  lanon_003f00a79e91920624d59726495b7b90_0Atom

/-- Reachable `bl` offsets inside `keyPairGenerateCoinsAtom`. -/
@[expose] def keyPairGenCallOffs : List Nat :=
  [0x002c, 0x005c, 0x006c]

/-- Reachable `bl` offsets inside `scalarFromHashSha512Atom`. -/
@[expose] def scalarFromHashCallOffs : List Nat :=
  [0x0048, 0x0080, 0x00e0, 0x0164]

/-- All `24` reachable `bl` offsets inside `xeddsaSignMultipartAtom` (excluding dead OOM `0x480`). -/
@[expose] def xeddsaSignCallOffs : List Nat :=
  [0x0078, 0x0084, 0x0098, 0x00a4, 0x010c, 0x014c,
   0x0188, 0x01a0, 0x01f0, 0x0218, 0x0230, 0x0288,
   0x0298, 0x02a4, 0x02e8, 0x0324, 0x0360, 0x0374,
   0x03c0, 0x03d8, 0x03f0, 0x0410, 0x041c, 0x0454]

/-- Static symbol-binding, veneer-absence, and `.rodata` placement invariants for the three
CLI keygen crypto atoms (`{}` synthesizes via `decide` on concrete `LinkPlacement`s).
Note: `curve25519 : Curve25519Placement pl` includes all 5 scalar arithmetic atoms
(`Scalar52::mul`, `<&Scalar as Mul>`, `<Scalar as Mul>`, `<&Scalar as Add>`, `<Scalar as Add>`)
and their `SHF_MERGE` `.rodata` pairs, as well as `EdwardsBasepointTable::mul` (the exact `.o`
relocation target at `+0x98`/`+0x298` of `xeddsaSignMultipartAtom`, ICF-merged with
`RistrettoBasepointTable::mul` in the final ELF). `aes` and `compress512` supply the `hwcap`
and `sha2::sha512::compress512` bindings invoked by `Scalar::from_hash` and XEdDSA signing. -/
structure KeygenCryptoPlacement (pl : LinkPlacement) : Prop where
  sym_keypair_generate :
    pl.symAddr keyPairGenerateCoinsSym = pl.atomAddr keyPairGenerateCoinsAtom.id := by decide
  sym_scalar_from_hash :
    pl.symAddr scalarFromHashSha512Sym = pl.atomAddr scalarFromHashSha512Atom.id := by decide
  sym_xeddsa_sign :
    pl.symAddr xeddsaSignMultipartSym = pl.atomAddr xeddsaSignMultipartAtom.id := by decide
  ven_keypair_gen :
    (keyPairGenCallOffs.all fun off => pl.veneerAt keyPairGenerateCoinsAtom.id off == none) = true := by
    decide
  ven_scalar_from_hash :
    (scalarFromHashCallOffs.all fun off => pl.veneerAt scalarFromHashSha512Atom.id off == none) = true := by
    decide
  ven_xeddsa_sign :
    (xeddsaSignCallOffs.all fun off => pl.veneerAt xeddsaSignMultipartAtom.id off == none) = true := by
    decide
  cli_sha512_iv_align : (pl.atomAddr cliSha512IvAtom.id).toNat % 16 = 0 := by decide
  cli_sha512_iv_bound : (pl.atomAddr cliSha512IvAtom.id).toNat + 64 ≤ 2 ^ 64 := by decide
  coins : CoinsPlacement pl := by exact {}
  aes : AesPlacement pl := by exact {}
  compress512 : Compress512Placement pl := by exact {}
  curve25519 : Curve25519Placement pl := by exact {}
  protoExtra : ProtocolPlacementExtra pl := by exact {}
  runtime : RuntimePlacement pl := by exact {}

theorem KeygenCryptoPlacement.ven_keypair_none {pl : LinkPlacement} (h : KeygenCryptoPlacement pl)
    {off : Nat} (hoff : off ∈ keyPairGenCallOffs := by decide) :
    pl.veneerAt keyPairGenerateCoinsAtom.id off = none :=
  eq_of_beq (List.all_eq_true.mp h.ven_keypair_gen off hoff)

theorem KeygenCryptoPlacement.ven_from_hash_none {pl : LinkPlacement} (h : KeygenCryptoPlacement pl)
    {off : Nat} (hoff : off ∈ scalarFromHashCallOffs := by decide) :
    pl.veneerAt scalarFromHashSha512Atom.id off = none :=
  eq_of_beq (List.all_eq_true.mp h.ven_scalar_from_hash off hoff)

theorem KeygenCryptoPlacement.ven_xeddsa_none {pl : LinkPlacement} (h : KeygenCryptoPlacement pl)
    {off : Nat} (hoff : off ∈ xeddsaSignCallOffs := by decide) :
    pl.veneerAt xeddsaSignMultipartAtom.id off = none :=
  eq_of_beq (List.all_eq_true.mp h.ven_xeddsa_sign off hoff)

/-! ## 2. Persistent Carved Contexts (`KeygenCryptoPrimaryCtx`, `KeygenCryptoLoadedCtx`) -/

/-- The `4` primary carved `GeneratedLean.CliAtoms` entries (`3` code + `1` `SHA512_H0` `.rodata`)
for CLI keygen crypto. -/
@[expose] def KeygenCryptoPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keyPairGenerateCoinsAtom pl ∗
  CodeAtomLoaded scalarFromHashSha512Atom pl ∗
  CodeAtomLoaded xeddsaSignMultipartAtom pl ∗
  RODataAtomLoaded cliSha512IvAtom pl

instance instSepPersistentKeygenCryptoPrimaryCtx (pl : LinkPlacement) :
    SepPersistent (KeygenCryptoPrimaryCtx pl) := by
  unfold KeygenCryptoPrimaryCtx; infer_instance

/-- Complete persistent code/`.rodata` context needed by the CLI keygen crypto contracts
(including all 5 Curve25519 scalar mul/add atoms via `Curve25519LoadedCtx`, `getauxval_hwcap` via
`AesLoadedCtx`, and `sha2::sha512::compress512` via `Compress512Ctx`). -/
@[expose] def KeygenCryptoLoadedCtx (pl : LinkPlacement) : SepProp :=
  KeygenCryptoPrimaryCtx pl ∗
  CoinsCodeCtx pl ∗
  AesLoadedCtx pl ∗
  Compress512Ctx pl ∗
  Curve25519LoadedCtx pl ∗
  ProtocolExtraCtx pl ∗
  RuntimeLoadedCtx pl

instance instSepPersistentKeygenCryptoLoadedCtx (pl : LinkPlacement) :
    SepPersistent (KeygenCryptoLoadedCtx pl) := by
  unfold KeygenCryptoLoadedCtx; infer_instance

/-! ## 3. `sha2::Sha512` Struct Ownership & Pure Keygen Helpers -/

/-- Exact `208`-byte (`0xd0` B) memory representation of `sha2::Sha512` at `ptr`:
- `[ptr + 0x00 .. ptr + rem.length)`: buffered tail bytes `rem` (`rem.length < 128`),
- `[ptr + rem.length .. ptr + 0x7f)`: `127 - rem.length` uninitialized buffer tail bytes,
- `[ptr + 0x7f]`: `pos = rem.length` as `u8`,
- `[ptr + 0x80 .. ptr + 0xc0)`: `8 × u64` SHA-512 chaining state (`sha512StateBytes st`),
- `[ptr + 0xc0 .. ptr + 0xd0)`: `u128` compressed block count `blockLen` (lo64, hi64). -/
@[expose] def Sha512HasherAt (ptr : BitVec 64) (rem : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat) : SepProp :=
  ⌜ptr.toNat + 208 ≤ 2 ^ 64 ∧ rem.length < 128 ∧ blockLen < 2 ^ 118⌝ ∗
  ptsTo ptr .full rem ∗
  ptsToUninit (ptr + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
  ptsToU8 (ptr + 0x7f#64) .full (BitVec.ofNat 8 rem.length) ∗
  ptsTo (ptr + 0x80#64) .full (sha512StateBytes st) ∗
  ptsToU64 (ptr + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
  ptsToU64 (ptr + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))

/-- Pure Curve25519 `KeyPair` derived from the 32 bytes drawn from `tape`. -/
@[expose] def keyPairFromTape (tape : List (BitVec 8)) : KeyPair :=
  let raw : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  let sk := clampScalar raw
  ⟨⟨x25519PubFromSecretRef sk⟩, ⟨sk⟩⟩

/-- Pure `Scalar::from_hash::<Sha512>` result (32-byte canonical scalar mod `edOrderL`). -/
@[expose] def scalarFromSha512State (st : List.Vector (BitVec 64) 8)
    (rem : List (BitVec 8)) (blockLen : Nat) : List (BitVec 8) :=
  let finalSt := sha512FinalizeState st rem (blockLen * 128 + rem.length)
  let digest64 := finalSt.toList.flatMap (toBEBytes 8)
  natToLeBytes 32 (leBytesToNat digest64 % edOrderL)

/-! ## 4. AAPCS64 Specifications (`keyPairGenerateCoinsSpec`, `scalarFromHashSha512Spec`, `xeddsaSignMultipartSpec`) -/

/-- AAPCS64 contract for `libsignal_core::curve::KeyPair::generate::<Coins>(out @ x0, coins @ x1)`.
Draws `32` bytes from `CoinsState`, clamps them into `sk`, derives `pk = x25519(sk, 9)`, and writes
`KeyPairAt outPtr .full (keyPairFromTape tape)`. Peak stack `≤ 2048` B (`0x60 + 1808`). -/
@[expose] def keyPairGenerateCoinsSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = coinsPtr ∧ outPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗
    CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length 32
    KeyPairAt outPtr .full (keyPairFromTape tape) ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames keyPairGenerateCoinsSpec

/-- AAPCS64 contract for `Scalar::from_hash::<sha2::Sha512>(out @ x0, hasher @ x1)`.
Consumes the `208`-byte `Sha512HasherAt` at `x1` (leaving it uninitialized), preserves
`Sha512HwStorageInv pl`, and writes the `32`-byte canonical scalar `scalarFromSha512State st rem
blockLen` to `x0`. Peak stack `≤ 4608` B. -/
@[expose] def scalarFromHashSha512Spec (pl : LinkPlacement) (outPtr hasherPtr : BitVec 64)
    (rem : List (BitVec 8)) (st : List.Vector (BitVec 64) 8) (blockLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = hasherPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    Sha512HasherAt hasherPtr rem st blockLen ∗
    Sha512HwStorageInv pl
  post := fun _ _ =>
    ptsTo outPtr .full (scalarFromSha512State st rem blockLen) ∗
    ptsToUninit hasherPtr 208 ∗
    Sha512HwStorageInv pl

#derive_abi_frames scalarFromHashSha512Spec

/-- AAPCS64 contract for
`PrivateKey::calculate_signature_for_multipart_message::<Coins>(out @ x0, priv @ x1, msgPtr @ x2, msgLen @ x3, coins @ x4)`.
Draws `64` bytes from `CoinsState`, preserves `Sha512HwStorageInv pl`, allocates a `64`-byte
`Box<[u8]>` under `DeserHeap0` (`poolAllocPhys 64`, `poolAllocSlots6400 64`), and writes
`Ok(Box<[u8]>)` (`[0#64, boxPtr, 64#64]`) containing `(realXeddsaSignVec sk.bytes msg randVec).toList`.
Peak stack `≤ 8192` B. -/
@[expose] def xeddsaSignMultipartSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac)
    (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outResultPtr ∧ rb.x1 = privKeyPtr ∧
      rb.x2 = msgPtr ∧ rb.x3 = BitVec.ofNat 64 msg.length ∧ rb.x4 = coinsPtr ∧
      outResultPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 61 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit outResultPtr 24 ∗
    PrivateKeyAt privKeyPtr dqSk sk ∗
    ptsTo msgPtr dqMsg msg ∗
    CoinsState pl dqTape nextPtr tape ∗
    Sha512HwStorageInv pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64)
  post := fun _ _ =>
    let nowLen := min tape.length 64
    let randVec : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    ptsToU64 outResultPtr .full 0#64 ∗
    RustBoxSliceOwn (MallocngBlock γ) (outResultPtr + 8#64) .full
      (realXeddsaSignVec sk.bytes msg randVec).toList ∗
    PrivateKeyAt privKeyPtr dqSk sk ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
    Sha512HwStorageInv pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

#derive_abi_frames xeddsaSignMultipartSpec

/-! ## 5. Bundled CLI Keygen Crypto Contracts (`KeygenCryptoContracts`) -/

/-- Complete contract bundle for the three CLI keygen cryptographic leaf functions. -/
structure KeygenCryptoContracts (pl : LinkPlacement) : Prop where
  placement : KeygenCryptoPlacement pl
  keypair_generate_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8))
      {stackNeed : Nat} (_hstack : 2048 ≤ stackNeed := by decide),
      (ctx ⊢ KeygenCryptoLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr keyPairGenerateCoinsSym) ctx
        (keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape stackNeed)
  scalar_from_hash_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {hwcapVal : BitVec 64}
      (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8))
      (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
      {stackNeed : Nat} (_hstack : 4608 ≤ stackNeed := by decide),
      (ctx ⊢ KeygenCryptoLoadedCtx pl) →
      (hwcapVal &&& 0x220000#64) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp) →
      AbiCallOk onExit (pl.symAddr scalarFromHashSha512Sym) ctx
        (scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen stackNeed)
  xeddsa_sign_multipart_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      {hwcapVal : BitVec 64}
      (_hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
      (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
      (dqSk dqMsg dqTape : Dfrac)
      (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
      (sk : PrivateKey) (msg tape : List (BitVec 8))
      {stackNeed : Nat} (_hstack : 8192 ≤ stackNeed := by decide),
      (ctx ⊢ KeygenCryptoLoadedCtx pl) →
      (ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte) →
      (hwcapVal &&& 0x220000#64) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal 32 emp emp) →
      AbiCallOk onExit (pl.symAddr xeddsaSignMultipartSym) ctx
        (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed)

end LibsignalBinary.Proofs.Cli.KeygenCryptoDefs
