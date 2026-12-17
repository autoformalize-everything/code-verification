/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Tests.Binary.ElfRunner
public meta import Computational.Tests.Binary.ElfRunner -- shake: keep
public import Computational.Tests.AEAD.HMACTest
public meta import Computational.Tests.AEAD.HMACTest -- shake: keep
public import LibsignalBinary.Specifications.LibsignalTripleRatchet
public meta import LibsignalBinary.Specifications.LibsignalTripleRatchet -- shake: keep
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public meta import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs -- shake: keep

/-!
# Executable Run Tests for the Triple-Ratchet Session Entry Points (`Program.pureMem`)

Executes the compiled Triple-Ratchet session entry points (`OutgoingTripleRatchet::from_session_state`,
`OutgoingTripleRatchet::encrypt::<Coins>`, `<SignalMessage as TryFrom<&[u8]>>::try_from`,
`try_decrypt_with_state::<Coins>`, and `OutgoingTripleRatchet::apply_to_session_state`) in the
zero-stub static `libsignal-cli.elf` binary under hook-free `Program.pureMem`
with real compiled `sha2`,
`aes`, `x25519_dalek`, `spqr`, `prost`, `mallocng`, and `musl`, checking every output byte,
`coins::NEXT` / `coins::LEFT` cursor update, `spqr::send::<Coins>` frame, and live heap block
against the `LibsignalTripleRatchet` specifications and `LibsignalSession` model.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.TripleRatchetRun

open Arm64 CryptoGames CryptoGames.HMAC CryptoGames.HMAC.Tests CryptoGames.HKDF
open CryptoGames.CBC CryptoGames.LibsignalSession
open CryptoVerification.LibsignalSessionRepr
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec CryptoVerification.ElfRunner

abbrev tryDecryptSym : String :=
  "_RINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1m_"
abbrev otrFromSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_state"
abbrev otrEncryptSym : String :=
  "_RINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1v_"
abbrev otrApplySym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_state"
abbrev tryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
abbrev spqrSendSym : String :=
  "_RINvCs9vWyNfiRYgx_4spqr4sendNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEBs_"
abbrev decodeStateSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr12decode_state"
abbrev coinsNextSym : String :=
  "_RNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT.0"
abbrev coinsLeftSym : String :=
  "_RNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT.0"
abbrev logFilterSym : String :=
  "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER"

abbrev spqrSendStack : Nat := 2 ^ 17
abbrev rootStack : Nat := 2 ^ 18
abbrev smallRootStack : Nat := 2 ^ 16

structure OtrEncryptGhost where
  ret : BitVec 64
  o : BitVec 64
  pqCap : BitVec 64
  pqPtr : BitVec 64
  ot : OutgoingTripleRatchet (List (BitVec 8))
  ptA : BitVec 64
  ptext : List (BitVec 8)
  locA : BitVec 64
  loc : Option AddrGhost
  remA : BitVec 64
  rem : AddrGhost
  cur : BitVec 64
  rest : List (BitVec 8)

def OtrEncryptGhost.addresses (uuidParse : UuidParser) (x : OtrEncryptGhost) :
    Option (List (BitVec 8)) :=
  x.loc.bind fun l => serializeAddresses (serviceIdParse uuidParse) l x.rem

def OtrEncryptGhost.model (C : Crypto) (S : SpqrModel) (uuidParse : UuidParser)
    (x : OtrEncryptGhost) :
    Except SignalProtocolError SignalMessage × OutgoingTripleRatchet (List (BitVec 8)) :=
  Mut.exec (OutgoingTripleRatchet.encrypt C protoSignalCodec S.spqr x.ptext (x.addresses uuidParse)
    x.rest) x.ot

def le (n : ℕ) (v : ℕ) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

def le64 (v : BitVec 64) : List (BitVec 8) := le 8 v.toNat

def hexOf (l : List (BitVec 8)) : String :=
  String.join (l.map fun b =>
    let d (n : ℕ) : Char := "0123456789abcdef".toList[n]!
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

def hexDigit (c : Char) : ℕ :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 0

def hexStr (s : String) : List (BitVec 8) :=
  let rec go : List Char → List (BitVec 8)
    | a :: b :: r => BitVec.ofNat 8 (16 * hexDigit a + hexDigit b) :: go r
    | _ => []
  go s.toList

/-- Converts a byte list to a 32-byte vector, defaulting to zero if `l.length ≠ 32`. -/
def vec32 (l : List (BitVec 8)) : List.Vector (BitVec 8) 32 :=
  if h : l.length = 32 then ⟨l, h⟩ else ⟨List.replicate 32 0, by simp⟩

/-! ## Pure Reference Cryptographic & SPQR Models -/

/-- Multiplication by `x` in GF(2⁸) modulo `x⁸ + x⁴ + x³ + x + 1` (FIPS 197). -/
def xtime (a : ℕ) : ℕ := let b := (a <<< 1) &&& 0xff; if a &&& 0x80 ≠ 0 then b ^^^ 0x1b else b

def gmul (a b : ℕ) : ℕ := Id.run do
  let mut a := a; let mut b := b; let mut p := 0
  for _ in [0:8] do
    if b &&& 1 ≠ 0 then p := p ^^^ a
    a := xtime a; b := b >>> 1
  return p

/-- Multiplicative inverse in GF(2⁸) with `0 ↦ 0`. -/
def ginv (a : ℕ) : ℕ := ((List.range 256).find? fun b => gmul a b == 1).getD 0

def rotl8 (b n : ℕ) : ℕ := ((b <<< n) ||| (b >>> (8 - n))) &&& 0xff

/-- AES S-box (FIPS 197 §5.1.1). -/
def sbox : Array ℕ := (Array.range 256).map fun x =>
  let b := ginv x; b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

def invSbox : Array ℕ := (Array.range 256).foldl (fun acc x => acc.set! sbox[x]! x) (Array.replicate 256 0)

/-- AES-256 key expansion (FIPS 197 §5.2, `Nk = 8`, `Nr = 14`), producing 240 bytes. -/
def expandKey (key : Array ℕ) : Array ℕ := Id.run do
  let rcon := #[0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]
  let mut w := key
  for i in [8:60] do
    let t0 := w[4 * (i - 1)]!; let t1 := w[4 * (i - 1) + 1]!
    let t2 := w[4 * (i - 1) + 2]!; let t3 := w[4 * (i - 1) + 3]!
    let (a, b, c, d) :=
      if i % 8 == 0 then (sbox[t1]! ^^^ rcon[i / 8 - 1]!, sbox[t2]!, sbox[t3]!, sbox[t0]!)
      else if i % 8 == 4 then (sbox[t0]!, sbox[t1]!, sbox[t2]!, sbox[t3]!)
      else (t0, t1, t2, t3)
    w := ((((w.push (w[4 * (i - 8)]! ^^^ a)).push (w[4 * (i - 8) + 1]! ^^^ b)).push
      (w[4 * (i - 8) + 2]! ^^^ c)).push (w[4 * (i - 8) + 3]! ^^^ d))
  return w

def addRK (s w : Array ℕ) (r : ℕ) : Array ℕ := (Array.range 16).map fun i => s[i]! ^^^ w[16 * r + i]!
def subB (s : Array ℕ) : Array ℕ := s.map fun x => sbox[x]!
def invSubB (s : Array ℕ) : Array ℕ := s.map fun x => invSbox[x]!
/-- ShiftRows on column-major state (`s[r + 4c]`). -/
def shiftR (s : Array ℕ) : Array ℕ := (Array.range 16).map fun i =>
  let r := i % 4; let c := i / 4; s[r + 4 * ((c + r) % 4)]!
def invShiftR (s : Array ℕ) : Array ℕ := (Array.range 16).map fun i =>
  let r := i % 4; let c := i / 4; s[r + 4 * ((c + 4 - r) % 4)]!
def mixC (s : Array ℕ) : Array ℕ := (Array.range 16).map fun i =>
  let r := i % 4; let c := i / 4; let a := fun k => s[(r + k) % 4 + 4 * c]!
  gmul 2 (a 0) ^^^ gmul 3 (a 1) ^^^ a 2 ^^^ a 3
def invMixC (s : Array ℕ) : Array ℕ := (Array.range 16).map fun i =>
  let r := i % 4; let c := i / 4; let a := fun k => s[(r + k) % 4 + 4 * c]!
  gmul 14 (a 0) ^^^ gmul 11 (a 1) ^^^ gmul 13 (a 2) ^^^ gmul 9 (a 3)

/-- AES-256 block encryption with expanded key `w` (FIPS 197 §5.1). -/
def aesEnc (w s : Array ℕ) : Array ℕ := Id.run do
  let mut s := addRK s w 0
  for r in [1:14] do s := addRK (mixC (shiftR (subB s))) w r
  return addRK (shiftR (subB s)) w 14

/-- AES-256 block decryption (FIPS 197 §5.3). -/
def aesDec (w s : Array ℕ) : Array ℕ := Id.run do
  let mut s := addRK s w 14
  for j in [0:13] do s := invMixC (addRK (invSubB (invShiftR s)) w (13 - j))
  return addRK (invSubB (invShiftR s)) w 0

def toNats (l : List (BitVec 8)) : Array ℕ := (l.map BitVec.toNat).toArray
def ofNats (a : Array ℕ) : List (BitVec 8) := a.toList.map (BitVec.ofNat 8)

/-- AES-256 block encryption with little-endian 32-byte key and 16-byte block conventions. -/
def aesE (k : AesKey) (b : Block) : Block :=
  bytesToBlock (ofNats (aesEnc (expandKey (toNats (keyToBytes32 k))) (toNats (blockToBytesLE b))))
def aesD (k : AesKey) (b : Block) : Block :=
  bytesToBlock (ofNats (aesDec (expandKey (toNats (keyToBytes32 k))) (toNats (blockToBytesLE b))))

def P : ℕ := 2 ^ 255 - 19
def powMod (b e m : ℕ) : ℕ :=
  ((List.range 256).foldl (fun (acc, sq) i =>
    (if e.testBit i then acc * sq % m else acc, sq * sq % m)) (1, b % m)).1
def leNat (l : List (BitVec 8)) : ℕ := l.foldr (fun b acc => b.toNat + 256 * acc) 0
def natLE32 (n : ℕ) : List (BitVec 8) := (List.range 32).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- RFC 7748 §5 Montgomery ladder `X25519(k, u)`. -/
def x25519Nat (k u : List (BitVec 8)) : ℕ := Id.run do
  let kc := leNat k
  let kc := (kc - kc % 8) % 2 ^ 255 ||| 2 ^ 254
  let x1 := leNat u % 2 ^ 255
  let mut x2 := 1; let mut z2 := 0; let mut x3 := x1; let mut z3 := 1; let mut swap := false
  for j in List.range 255 do
    let t := 254 - j
    let kt := kc.testBit t
    if swap != kt then
      (x2, x3) := (x3, x2); (z2, z3) := (z3, z2)
    swap := kt
    let a := (x2 + z2) % P; let b := (x2 + P - z2) % P
    let aa := a * a % P; let bb := b * b % P
    let e := (aa + P - bb) % P
    let c := (x3 + z3) % P; let d := (x3 + P - z3) % P
    let da := d * a % P; let cb := c * b % P
    x3 := (da + cb) * (da + cb) % P
    z3 := x1 * ((da + P - cb) * (da + P - cb) % P) % P
    x2 := aa * bb % P
    z2 := e * ((aa + 121665 * e) % P) % P
  if swap then
    (x2, x3) := (x3, x2); (z2, z3) := (z3, z2)
  return x2 * powMod z2 (P - 2) P % P

def x25519Ref : Ratchet.X25519Fn :=
  fun k u => ⟨natLE32 (x25519Nat k.toList u.toList), by simp [natLE32]⟩

def pubKeyRef : PubKeyFn := fun k => x25519Ref k (vec32 (9 :: List.replicate 31 0))

/-- Empty-state SPQR 1.6.0 model (`V0`). -/
def S : SpqrModel where
  send := fun st _ => if st = [] then some ([], none, []) else none
  draws := fun _ _ => 0
  recv := fun st msg => if st = [] ∧ msg = [] then .ok ([], none) else .error false
  recvPanics := fun _ _ => false
  sendPanics := fun _ _ => false

def Cr : Crypto := ⟨sha256Compress, aesE, aesD, x25519Ref, pubKeyRef⟩

def hexVal? (c : Char) : Option ℕ :=
  if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

def hexPairs : List Char → Option (List (BitVec 8))
  | [] => some []
  | a :: b :: r => do
    let x ← hexVal? a; let y ← hexVal? b
    return BitVec.ofNat 8 (16 * x + y) :: (← hexPairs r)
  | _ => none

/-- Parses a lowercase hyphenated UUID string `8-4-4-4-12`. -/
def parseUuid (cs : List Char) : Option (List.Vector (BitVec 8) 16) := do
  unless cs.length = 36 ∧ [8, 13, 18, 23].all (fun i => cs[i]? = some '-') do none
  let bs ← hexPairs (cs.filter (· ≠ '-'))
  if h : bs.length = 16 then some ⟨bs, h⟩ else none

def parse : UuidParser := fun name =>
  parseUuid (name.map fun b => Char.ofNat b.toNat)

/-! ## Passive `spqr::send::<Coins>` & Chronological Heap Observation -/

/-- Coin tape buffer in `scratchLo` (`[0x13000000, 0x13004000)`); `coins::NEXT` and `coins::LEFT`
    live at their ELF `.data`/`.bss` symbol addresses. -/
def tapeA : BitVec 64 := 0x13000000#64

/-- Caller struct-shell arena in `scratchHi` (`[0x30000000, 0x30004000)`). -/
def arenaA : BitVec 64 := 0x30000000#64

def calleeSavedRegs : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .fp]

/-- Execution trace summary of the compiled `spqr::send::<Coins>` call under `Program.pureMem`. -/
structure SendObs where
  sp0 : BitVec 64
  lr0 : BitVec 64
  ret : BitVec 64
  stHdr : BitVec 64
  stBytes : List (BitVec 8)
  ctl0 : BitVec 64 × BitVec 64
  k0 : ℕ
  minSp : BitVec 64
  hitDecodeState : Bool := false
  done : Bool := false
  steps : ℕ := 0
  retBytes : List (BitVec 8) := []
  ctl1 : BitVec 64 × BitVec 64 := (0, 0)
  framed : Bool := false

def SendObs.start (coinsNextA coinsLeftA : BitVec 64) (s : State) (k : ℕ) : SendObs :=
  let st := s.readReg64 .x1
  let bytes := s.mem.readBytes (s.mem.read64 (st + 8)) (s.mem.read64 (st + 16)).toNat
  { sp0 := s.sp, lr0 := s.readReg64 .lr, ret := s.readReg64 .x0, stHdr := st, stBytes := bytes
    ctl0 := (s.mem.read64 coinsNextA, s.mem.read64 coinsLeftA), k0 := k, minSp := s.sp }

def SendObs.finish (coinsNextA coinsLeftA : BitVec 64) (o : SendObs) (s : State) (k : ℕ)
    (cs0 : List (BitVec 64)) : SendObs :=
  { o with
    done := true
    steps := k - o.k0
    retBytes := s.mem.readBytes o.ret 72
    ctl1 := (s.mem.read64 coinsNextA, s.mem.read64 coinsLeftA)
    framed := calleeSavedRegs.map s.readReg64 == cs0 }

structure ObsAcc where
  steps    : ℕ := 0
  pendHeap : PendingAlloc := .none
  heapEvs  : Array (Bool × Buf) := #[]
  send     : Option SendObs := none
  sendCs   : List (BitVec 64) := []

/-- Run outcome: final `PagedState`, step count, stack depth, chronological heap events, and `spqr::send` observation. -/
structure RunOut where
  pst     : PagedState
  steps   : ℕ
  callSp  : BitVec 64
  minSp   : BitVec 64
  heapEvs : List (Bool × Buf)
  send    : Option SendObs

def RunOut.sf (r : RunOut) : State := r.pst.st
def RunOut.depth (r : RunOut) : ℕ := r.callSp.toNat - r.minSp.toNat

def returned (sf : State) : Bool := sf.pc == retAddr && sf.status == .Running

/-! ## `Arena`: Raw Struct Shells in `scratchHi` + `mallocng`-Owned `Vec`/`Box` Blocks -/

/-- Input arena tracking `PagedState` (`mem` + `mallocng` heap state), next free scratch address, and
    live input allocator blocks `(ptr, size, align)`. -/
structure Arena where
  elfCtx : ElfCtx
  pst    : PagedState
  cur    : BitVec 64
  live   : List Buf := []

/-- Reserves `n` raw 8-aligned bytes in `scratchHi` outside the allocator block list. -/
def Arena.raw (a : Arena) (n : ℕ) : Arena × BitVec 64 :=
  let p := a.cur
  ({ a with cur := p + BitVec.ofNat 64 ((n + 7) / 8 * 8 + 8) }, p)

/-- Allocates a live `mallocng` heap block of `n` bytes via `__rust_alloc` (`n = 0` returns dangling
    pointer `align` without recording a block). -/
def Arena.block (a : Arena) (n align : ℕ) : Arena × BitVec 64 :=
  if n = 0 then (a, BitVec.ofNat 64 align) else
  let (pst1, p) := allocRawPaged a.elfCtx a.pst n align
  ({ a with pst := pst1, live := a.live ++ [(p, n, align)] }, p)

def Arena.w64 (a : Arena) (p : BitVec 64) (v : BitVec 64) : Arena :=
  { a with pst := a.pst.write64 p v }
def Arena.w32 (a : Arena) (p : BitVec 64) (v : BitVec 32) : Arena :=
  { a with pst := a.pst.write32 p v }
def Arena.w8 (a : Arena) (p : BitVec 64) (v : BitVec 8) : Arena :=
  { a with pst := a.pst.write8 p v }
def Arena.wb (a : Arena) (p : BitVec 64) (bs : List (BitVec 8)) : Arena :=
  { a with pst := a.pst.writeBytes p bs }

/-- Writes a `Vec<u8>` header at `hdr` holding `bs` with `slack` spare capacity. -/
def Arena.vecU8 (a : Arena) (hdr : BitVec 64) (bs : List (BitVec 8)) (slack : ℕ := 0) : Arena :=
  let cap := bs.length + slack
  let (a, p) := a.block cap 1
  ((a.wb p bs).w64 hdr (BitVec.ofNat 64 cap) |>.w64 (hdr + 8) p).w64 (hdr + 16)
    (BitVec.ofNat 64 bs.length)

/-- Writes a `Box<[u8]>` `(ptr, len)` at `a0`. -/
def Arena.boxU8 (a : Arena) (a0 : BitVec 64) (bs : List (BitVec 8)) : Arena :=
  let (a, p) := a.block bs.length 1
  ((a.wb p bs).w64 a0 p).w64 (a0 + 8) (BitVec.ofNat 64 bs.length)

/-- Writes `chain::MessageKey` (104 bytes) in seed form (`messageKeyAt`). -/
def Arena.msgKey (a : Arena) (at_ : BitVec 64) (k : MessageKeyGenerator) : Arena :=
  let a := ((a.vecU8 at_ []).vecU8 (at_ + 24) []).vecU8 (at_ + 48) []
  (a.vecU8 (at_ + 72) k.seed).w32 (at_ + 96) k.counter

/-- Writes `Option<chain::ChainKey>` (32 bytes) at `at_` (`optChainKeyAt`). -/
def Arena.optCk (a : Arena) (at_ : BitVec 64) : Option ChainKey → Arena
  | none => a.w64 at_ optChainKeyNone
  | some ck => (a.vecU8 at_ (keyToBytes32 ck.key)).w32 (at_ + 24) ck.index

/-- Writes a receiver chain (104 bytes, `chainAt`) with `srkExtra` trailing bytes on the serialized key. -/
def Arena.chain (a : Arena) (at_ : BitVec 64) (c : ReceiverChain)
    (srkExtra : List (BitVec 8) := []) : Arena := Id.run do
  let mut a := (a.vecU8 at_ (c.senderRatchetKey.serialize ++ srkExtra)).vecU8 (at_ + 24) []
  let n := c.messageKeys.length
  let (a1, p) := a.block (104 * n) 8
  a := ((a1.w64 (at_ + 48) (BitVec.ofNat 64 n)).w64 (at_ + 56) p).w64 (at_ + 64) (BitVec.ofNat 64 n)
  let mut i : ℕ := 0
  for k in c.messageKeys do
    a := a.msgKey (p + BitVec.ofNat 64 (104 * i)) k
    i := i + 1
  return a.optCk (at_ + 72) c.chainKey

/-- Writes `sender_chain: Option<Chain>` (104 bytes, `optSenderChainAt`). -/
def Arena.sender (a : Arena) (at_ : BitVec 64) : Option SenderChain → Arena
  | none => a.w64 at_ noneCap
  | some sc =>
    let a := (a.vecU8 at_ sc.ratchetKey.publicKey.serialize).vecU8 (at_ + 24)
      sc.ratchetKey.privateKey.bytes.toList
    let a := ((a.w64 (at_ + 48) 0).w64 (at_ + 56) 8).w64 (at_ + 64) 0
    a.optCk (at_ + 72) (some sc.chainKey)

/-- Writes `Option<{ Vec<u8>, tail }>` (`optTailVecAt`). -/
def Arena.optTail (a : Arena) (at_ : BitVec 64) : Option (List (BitVec 8) × List (BitVec 8)) → Arena
  | none => a.w64 at_ noneCap
  | some (v, tail) => (a.vecU8 at_ v).wb (at_ + 24) tail

/-- Unmodeled fields of `SessionStructure`. -/
structure SSExtra where
  alice : List (BitVec 8) := 0x05 :: List.replicate 32 0xbb
  pendingTail : List (BitVec 8) := List.replicate 24 0x11
  kyber : Option (List (BitVec 8) × List (BitVec 8)) := none
  regIds : List (BitVec 8) := [1, 0, 0, 0, 2, 0, 0, 0]
  pqSlack : ℕ := 0

/-- Writes a 344-byte `SessionStructure` holding `st` (`sessionStateAt`) and returns its address. -/
def Arena.ss (a : Arena) (st : SessionState (List (BitVec 8))) (x : SSExtra := {}) :
    Arena × BitVec 64 := Id.run do
  let (a, ss) := a.raw 344
  let mut a := a.vecU8 ss st.localIdentity.serialize
  a := a.vecU8 (ss + 0x18) ((st.remoteIdentity.map IdentityKey.serialize).getD [])
  a := a.vecU8 (ss + 0x30) (keyToBytes32 st.rootKey)
  let n := st.receiverChains.length
  let (a1, p) := a.block (104 * n) 8
  a := ((a1.w64 (ss + 0x48) (BitVec.ofNat 64 n)).w64 (ss + 0x50) p).w64 (ss + 0x58)
    (BitVec.ofNat 64 n)
  let mut i : ℕ := 0
  for c in st.receiverChains do
    a := a.chain (p + BitVec.ofNat 64 (104 * i)) c
    i := i + 1
  a := a.vecU8 (ss + 0x60) x.alice
  a := a.vecU8 (ss + 0x78) st.pqRatchetState x.pqSlack
  a := a.sender (ss + 0x90) st.senderChain
  a := a.optTail (ss + 0xf8)
    (if st.pendingPreKey then some (0x05 :: List.replicate 32 0xbb, x.pendingTail) else none)
  a := a.optTail (ss + 0x128) x.kyber
  a := (a.w32 (ss + 0x148) st.sessionVersion).w32 (ss + 0x14c) st.previousCounter
  return (a.wb (ss + 0x150) x.regIds, ss)

/-- Writes a 200-byte `OutgoingTripleRatchet` holding `ot` (`otrAt`) and returns its address. -/
def Arena.otr (a : Arena) (ot : OutgoingTripleRatchet (List (BitVec 8))) (pqSlack : ℕ := 0) :
    Arena × BitVec 64 :=
  let (a, o) := a.raw 200
  let a := a.vecU8 o ot.pqrState pqSlack
  let a := (a.wb (o + 0x18) ot.senderRatchetKey.publicKey.bytes.toList).wb (o + 0x38)
    ot.senderRatchetKey.privateKey.bytes.toList
  let a := (a.wb (o + 0x58) ot.localIdentityKey.publicKey.bytes.toList).wb (o + 0x78)
    ot.remoteIdentityKey.publicKey.bytes.toList
  let a := (a.wb (o + 0x98) (chainKeyBytes ot.senderChainKey)).w32 (o + 0xbc) ot.previousCounter
  (a.w8 (o + 0xc0) ot.sessionVersion, o)

/-- Writes a 120-byte `SignalMessage` holding `m` (`signalMessageAt`) and returns its address. -/
def Arena.msg (a : Arena) (m : SignalMessage) : Arena × BitVec 64 :=
  let (a, r) := a.raw 120
  let a := ((a.vecU8 r m.pqRatchet).boxU8 (r + 0x18) m.ciphertext).boxU8 (r + 0x28) m.serialized
  let a := a.wb (r + 0x38) m.senderRatchetKey.bytes.toList
  let a := match m.addresses with
    | none => (a.w64 (r + 0x58) 0).w64 (r + 0x60) 0
    | some ad => a.boxU8 (r + 0x58) ad
  let a := ((a.w32 (r + 0x68) m.counter).w32 (r + 0x6c) m.previousCounter).w8 (r + 0x70)
    m.messageVersion
  (a, r)

/-- Writes a 32-byte `ProtocolAddress` (`protocolAddressAt`) and returns its address. -/
def Arena.addr (a : Arena) (name : String) (device : BitVec 8) : Arena × BitVec 64 :=
  let (a, r) := a.raw 32
  ((a.vecU8 r (utf8 name)).w8 (r + 0x18) device, r)

def Arena.bytes (a : Arena) (bs : List (BitVec 8)) : Arena × BitVec 64 :=
  let (a, p) := a.raw bs.length
  (a.wb p bs, p)

def Arena.tape (a : Arena) (coinsNextA coinsLeftA : BitVec 64) (rest : List (BitVec 8)) : Arena :=
  ((a.w64 coinsNextA tapeA).w64 coinsLeftA (BitVec.ofNat 64 rest.length)).wb tapeA rest

def idA : IdentityKey := ⟨⟨vec32 (List.replicate 32 0xa1)⟩⟩
def idB : IdentityKey := ⟨⟨vec32 (List.replicate 32 0xb2)⟩⟩

/-- RFC 7748 §6.1 private keys used as coin material (`KeyPair.generate` clamps). -/
def alicePrivC : BitVec 256 :=
  bytesToKey32 (hexStr "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
def bobPrivC : BitVec 256 :=
  bytesToKey32 (hexStr "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
def bobSpk : KeyPair := KeyPair.generate Cr bobPrivC

def rk0 : RootKey := bytesToKey32 (bs (List.range 32))
def ck0 : BitVec 256 := bytesToKey32 (bs (List.range' 0x20 32))

def stB : SessionState (List (BitVec 8)) := initializeRecipientSession S.spqr idB idA bobSpk rk0 ck0 0

def stA : SessionState (List (BitVec 8)) :=
  match initializeInitiatorSession Cr S.spqr idA idB bobSpk.publicKey rk0 ck0 0 alicePrivC with
  | .ok s => s.setUnacknowledgedPreKeyMessage
  | .error _ => stB

def stA0 : SessionState (List (BitVec 8)) := { stA with senderChain := none }

def nameA : String := "9d0652a3-dcc3-4d11-975f-74d61598733f"
def nameB : String := "796abedb-ca4e-4f18-8803-1fde5b921f9f"

def tape0 : List (BitVec 8) := (List.range 64).map fun i => BitVec.ofNat 8 (0x40 + i)

def ptext0 : List (BitVec 8) := utf8 "hello bob"
def ptext1 : List (BitVec 8) := utf8 "second message, no addresses"

def addrGhost (m : Memory) (a : BitVec 64) : AddrGhost :=
  ⟨⟨m.read64 a, m.read64 (a + 8), m.readBytes (m.read64 (a + 8)) (m.read64 (a + 16)).toNat⟩,
   m.read8 (a + 0x18)⟩

/-- Upper bound above which decoded lengths are rejected as garbage. -/
def lenCap : ℕ := 1 <<< 16

/-- Reads a `Vec<u8>` header at `h` (`none` if invalid) along with its owned block. -/
def rdVec (m : Memory) (h : BitVec 64) : Option (List (BitVec 8)) × List Buf :=
  let cap := (m.read64 h).toNat
  let p := m.read64 (h + 8)
  let n := (m.read64 (h + 16)).toNat
  if n > cap ∨ cap > lenCap ∨ p = 0 then (none, []) else
  (some (m.readBytes p n), if cap = 0 then [] else [(p, cap, 1)])

/-- Reads a `Box<[u8]>` `(ptr, len)` at `a` along with its owned block. -/
def rdBox (m : Memory) (a : BitVec 64) : Option (List (BitVec 8)) × List Buf :=
  let p := m.read64 a
  let n := (m.read64 (a + 8)).toNat
  if n > lenCap ∨ p = 0 then (none, []) else
  (some (m.readBytes p n), if n = 0 then [] else [(p, n, 1)])

theorem readBytes_length (m : Memory) : ∀ (k : ℕ) (a : BitVec 64), (m.readBytes a k).length = k
  | 0, _ => rfl
  | k + 1, a => congrArg Nat.succ (readBytes_length m k (a + 1#64))

def rdKey32 (m : Memory) (a : BitVec 64) : List.Vector (BitVec 8) 32 :=
  ⟨m.readBytes a 32, readBytes_length m 32 a⟩

/-- Reads `Option<chain::ChainKey>` at `a` (`none` if invalid, `some none` at the niche). -/
def rdOptCk (m : Memory) (a : BitVec 64) : Option (Option ChainKey) × List Buf :=
  if m.read64 a = optChainKeyNone then (some none, []) else
  match rdVec m a with
  | (some k, b) => (if k.length = 32 then some (some ⟨bytesToKey32 k, m.read32 (a + 24)⟩) else none, b)
  | (none, b) => (none, b)

/-- Reads a stored `chain::MessageKey` (104 bytes) in seed form. -/
def rdMsgKey (m : Memory) (a : BitVec 64) : Option MessageKeyGenerator × List Buf :=
  let (c, b1) := rdVec m a
  let (k, b2) := rdVec m (a + 24)
  let (i, b3) := rdVec m (a + 48)
  let (s, b4) := rdVec m (a + 72)
  let bufs := b1 ++ b2 ++ b3 ++ b4
  match c, k, i, s with
  | some [], some [], some [], some seed => (some ⟨seed, m.read32 (a + 96)⟩, bufs)
  | _, _, _, _ => (none, bufs)

def rdChain (m : Memory) (a : BitVec 64) : Option ReceiverChain × List Buf := Id.run do
  let (srk, b1) := rdVec m a
  let (_, b2) := rdVec m (a + 24)
  let mkCap := (m.read64 (a + 48)).toNat
  let mkPtr := m.read64 (a + 56)
  let n := (m.read64 (a + 64)).toNat
  if n > mkCap ∨ mkCap > 2000 then return (none, b1 ++ b2)
  let mut bufs := b1 ++ b2 ++ (if mkCap = 0 then [] else [(mkPtr, 104 * mkCap, 8)])
  let mut keys : List MessageKeyGenerator := []
  let mut ok := true
  for i in [0:n] do
    let (k, b) := rdMsgKey m (mkPtr + BitVec.ofNat 64 (104 * i))
    bufs := bufs ++ b
    match k with
    | some k => keys := keys ++ [k]
    | none => ok := false
  let (ck, b) := rdOptCk m (a + 72)
  bufs := bufs ++ b
  match srk.map PublicKey.deserialize, ck with
  | some (.ok pk), some ck => return (if ok then some ⟨pk, ck, keys⟩ else none, bufs)
  | _, _ => return (none, bufs)

def rdSender (m : Memory) (a : BitVec 64) : Option (Option SenderChain) × List Buf :=
  if m.read64 a = noneCap then (some none, []) else
  let (srk, b1) := rdVec m a
  let (pv, b2) := rdVec m (a + 24)
  let mkCap := (m.read64 (a + 48)).toNat
  let n := (m.read64 (a + 64)).toNat
  let b3 := if mkCap = 0 then [] else [(m.read64 (a + 56), 104 * mkCap, 8)]
  let (ck, b4) := rdOptCk m (a + 72)
  let bufs := b1 ++ b2 ++ b3 ++ b4
  match srk.map PublicKey.deserialize, pv, ck with
  | some (.ok pk), some p, some (some ck) =>
    if h : p.length = 32 then
      (if n = 0 then some (some ⟨⟨pk, ⟨⟨p, h⟩⟩⟩, ck⟩) else none, bufs)
    else (none, bufs)
  | _, _, _ => (none, bufs)

/-- Decoded `SessionStructure`: session-model state (`none` if invalid), owned heap blocks, and
unchanged bytes pinned by `SessionGhost.Keeps`. -/
structure SSRead where
  st : Option (SessionState (List (BitVec 8)))
  bufs : List Buf
  kept : List (BitVec 8)
  pqHdr : List (BitVec 8)

def rdRemote (r : Option (List (BitVec 8))) : Option (Option IdentityKey) :=
  match r with
  | some [] => some none
  | some bs => match PublicKey.deserialize bs with
    | .ok pk => some (some ⟨pk⟩)
    | .error _ => none
  | none => none

def rdSS (m : Memory) (ss : BitVec 64) : SSRead := Id.run do
  let (lik, b1) := rdVec m ss
  let (rik, b2) := rdVec m (ss + 0x18)
  let (rk, b3) := rdVec m (ss + 0x30)
  let cCap := (m.read64 (ss + 0x48)).toNat
  let cPtr := m.read64 (ss + 0x50)
  let n := (m.read64 (ss + 0x58)).toNat
  let mut bufs := b1 ++ b2 ++ b3 ++ (if cCap = 0 then [] else [(cPtr, 104 * cCap, 8)])
  let mut chains : List ReceiverChain := []
  let mut ok : Bool := decide (n ≤ cCap ∧ cCap ≤ 64)
  if ok then
    for i in [0:n] do
      let (c, b) := rdChain m (cPtr + BitVec.ofNat 64 (104 * i))
      bufs := bufs ++ b
      match c with
      | some c => chains := chains ++ [c]
      | none => ok := false
  let (_, b4) := rdVec m (ss + 0x60)
  let (pq, b5) := rdVec m (ss + 0x78)
  let (sc, b6) := rdSender m (ss + 0x90)
  let pending := m.read64 (ss + 0xf8) ≠ noneCap
  let b7 := if pending then (rdVec m (ss + 0xf8)).2 else []
  let b8 := if m.read64 (ss + 0x128) ≠ noneCap then (rdVec m (ss + 0x128)).2 else []
  bufs := bufs ++ b4 ++ b5 ++ b6 ++ b7 ++ b8
  let kept := m.readBytes ss 0x30 ++ m.readBytes (ss + 0x60) 24 ++ m.readBytes (ss + 0x150) 8 ++
    (if pending then m.readBytes (ss + 0xf8) 48 else []) ++
    (if m.read64 (ss + 0x128) ≠ noneCap then m.readBytes (ss + 0x128) 32 else [])
  let st : Option (SessionState (List (BitVec 8))) :=
    match lik.map PublicKey.deserialize, rdRemote rik, rk, pq, sc with
    | some (.ok lpk), some rem, some rkb, some pqb, some sc =>
      if ok ∧ rkb.length = 32 then
        some { sessionVersion := m.read32 (ss + 0x148), localIdentity := ⟨lpk⟩,
               remoteIdentity := rem, rootKey := bytesToKey32 rkb,
               previousCounter := m.read32 (ss + 0x14c), senderChain := sc,
               receiverChains := chains, pendingPreKey := pending, pqRatchetState := pqb }
      else none
    | _, _, _, _, _ => none
  return ⟨st, bufs, kept, m.readBytes (ss + 0x78) 24⟩

/-- Decodes a 200-byte `OutgoingTripleRatchet` and its PQ block. -/
def rdOtr (m : Memory) (o : BitVec 64) : Option (OutgoingTripleRatchet (List (BitVec 8))) × List Buf :=
  match rdVec m o with
  | (some pq, b) =>
    (some { senderRatchetKey := ⟨⟨rdKey32 m (o + 0x18)⟩, ⟨rdKey32 m (o + 0x38)⟩⟩,
            senderChainKey := ⟨bytesToKey32 (m.readBytes (o + 0x98) 32), m.read32 (o + 0xb8)⟩,
            previousCounter := m.read32 (o + 0xbc), pqrState := pq,
            sessionVersion := m.read8 (o + 0xc0), localIdentityKey := ⟨⟨rdKey32 m (o + 0x58)⟩⟩,
            remoteIdentityKey := ⟨⟨rdKey32 m (o + 0x78)⟩⟩ }, b)
  | (none, b) => (none, b)

/-- Decodes a 120-byte `SignalMessage` and its owned blocks. -/
def rdMsg (m : Memory) (r : BitVec 64) : Option SignalMessage × List Buf :=
  let (pq, b1) := rdVec m r
  let (ct, b2) := rdBox m (r + 0x18)
  let (ser, b3) := rdBox m (r + 0x28)
  let (ad, b4) : Option (Option (List (BitVec 8))) × List Buf :=
    if m.read64 (r + 0x58) = 0 then (some none, []) else
    let (x, b) := rdBox m (r + 0x58); (x.map some, b)
  let bufs := b1 ++ b2 ++ b3 ++ b4
  match pq, ct, ser, ad with
  | some pq, some ct, some ser, some ad =>
    (some { messageVersion := m.read8 (r + 0x70), senderRatchetKey := ⟨rdKey32 m (r + 0x38)⟩,
            counter := m.read32 (r + 0x68), previousCounter := m.read32 (r + 0x6c),
            ciphertext := ct, pqRatchet := pq, addresses := ad, serialized := ser }, bufs)
  | _, _, _, _ => (none, bufs)

def strRefIs (m : Memory) (a : BitVec 64) (lit : List (BitVec 8)) : Bool :=
  (m.read64 (a + 8)).toNat == lit.length && m.readBytes (m.read64 a) lit.length == lit

/-- Checks `speAt A fnName a e` on memory bytes and returns the blocks owned by the error value. -/
def speIs (m : Memory) (fnName : List (BitVec 8)) (a : BitVec 64) :
    SignalProtocolError → Bool × List Buf
  | .invalidState =>
    let (v, b) := rdVec m (a + 8)
    (m.read64 a == speWord 1 && v.isSome && strRefIs m (a + 32) fnName, b)
  | .ciphertextMessageTooShort n =>
    (m.read64 a == speWord 3 && m.read64 (a + 8) == BitVec.ofNat 64 n, [])
  | .legacyCiphertextVersion v => (m.read64 a == speWord 4 && m.read8 (a + 8) == v, [])
  | .unrecognizedCiphertextVersion v => (m.read64 a == speWord 5 && m.read8 (a + 8) == v, [])
  | .invalidProtobufEncoding => (m.read64 a == speWord 2, [])
  | .noKeyTypeIdentifier => (m.read64 a == speWord 7, [])
  | .badKeyType t => (m.read64 a == speWord 8 && m.read8 (a + 8) == t, [])
  | .badKeyLength n => (m.read64 a == speWord 9 && m.read64 (a + 8) == BitVec.ofNat 64 n, [])
  | .invalidKeyAgreement => (m.read64 a == speWord 10, [])
  | .invalidSessionStructure r =>
    (m.read64 a == speWord 20 && strRefIs m (a + 8) (invalidSessionStructureStr r), [])
  | .duplicatedMessage i c =>
    (m.read64 a == speWord 23 && m.read32 (a + 8) == i && m.read32 (a + 12) == c, [])
  | .invalidMessage t r =>
    let (v, b) := rdVec m (a + 8)
    let strOk := match r with
      | .tooFarInFuture => v == some tooFarInFutureStr
      | .macFailed => v == some macFailedStr
      | .pqRatchet | .badCiphertext => v.isSome
      | .decryptionFailed => false
    (m.read64 a == speWord 24 && strOk && m.read8 (a + 32) == msgTypeByte t, b)
  | .panic => (false, [])

def speShow (m : Memory) (a : BitVec 64) : String :=
  let w (i : ℕ) := hexOf (le64 (m.read64 (a + BitVec.ofNat 64 (8 * i)))).reverse
  let s := match rdVec m (a + 8) with
    | (some v, _) => if v.length ≤ 64 then String.ofList (v.map fun (b : BitVec 8) => Char.ofNat b.toNat) else "?"
    | _ => "-"
  s!"[{w 0} {w 1} {w 2} {w 3} {w 4}] str?={s.quote}"

def msgShow (m : SignalMessage) : String :=
  s!"v={m.messageVersion.toNat} ctr={m.counter.toNat} prev={m.previousCounter.toNat} " ++
    s!"key={hexOf (m.senderRatchetKey.bytes.toList.take 4)}.. ct={m.ciphertext.length}B " ++
    s!"pq={m.pqRatchet.length}B addr={m.addresses.map List.length} ser={m.serialized.length}B"

/-- Verifies chronological allocator events against input blocks `pre` and output blocks `post`:
every free/realloc is of a live block at most once, and `pre + allocs = post + frees` as multisets. -/
def heapCheck (evs : List (Bool × Buf)) (pre post : List Buf) : Option String := Id.run do
  let mut live := pre
  for (isAlloc, b) in evs do
    if isAlloc then
      live := live ++ [b]
    else
      if live.contains b then live := live.erase b
      else return some s!"free of a non-live block {hexOf (le64 b.1).reverse} size {b.2.1}"
  if sameBufs live post then return none
  let leaked := live.filter (!post.contains ·)
  let unknown := post.filter (!live.contains ·)
  return some s!"leaked {leaked.map fun b => (hexOf (le64 b.1).reverse, b.2.1)}; output blocks not allocated {unknown.map fun b => (hexOf (le64 b.1).reverse, b.2.1)}"

def runFuel : ℕ := 3000000
def compactEvery : ℕ := 1000

/-- Arena addresses of all scenario inputs and output buffers. -/
structure Layout where
  a : Arena
  ssA : BitVec 64
  ssB : BitVec 64
  ssA0 : BitVec 64
  addrA : BitVec 64
  addrB : BitVec 64
  pt0 : BitVec 64
  pt1 : BitVec 64
  otr : BitVec 64
  enc0 : BitVec 64
  enc1 : BitVec 64
  otrErr : BitVec 64
  msg : BitVec 64
  dec : BitVec 64
  dec2 : BitVec 64
  msg2 : BitVec 64
  dec3 : BitVec 64
  msgE : BitVec 64
  decE : BitVec 64
  retE : BitVec 64
  scratch : BitVec 64

def mkLayout (elfCtx : ElfCtx) (coinsNextA coinsLeftA : BitVec 64) : Layout :=
  let a : Arena := { elfCtx := elfCtx, pst := elfCtx.bootPaged, cur := arenaA }
  let a := a.tape coinsNextA coinsLeftA tape0
  let (a, ssA) := a.ss stA
  let (a, ssB) := a.ss stB
  let (a, ssA0) := a.ss stA0
  let (a, addrA) := a.addr nameA 1
  let (a, addrB) := a.addr nameB 2
  let (a, pt0) := a.bytes ptext0
  let (a, pt1) := a.bytes ptext1
  let (a, otr) := a.raw 200
  let (a, enc0) := a.raw 120
  let (a, enc1) := a.raw 120
  let (a, otrErr) := a.raw 200
  let (a, msg) := a.raw 120
  let (a, dec) := a.raw 48
  let (a, dec2) := a.raw 48
  let (a, msg2) := a.raw 120
  let (a, dec3) := a.raw 48
  let (a, msgE) := a.raw 120
  let (a, decE) := a.raw 48
  let (a, retE) := a.raw 120
  let (a, scratch) := a.raw 1024
  { a, ssA, ssB, ssA0, addrA, addrB, pt0, pt1, otr, enc0, enc1, otrErr, msg, dec, dec2, msg2, dec3,
    msgE, decE, retE, scratch }

def addrsAB : Option (List (BitVec 8)) := serializeAddresses (serviceIdParse parse)
  ⟨⟨0, 0, utf8 nameA⟩, 1⟩ ⟨⟨0, 0, utf8 nameB⟩, 2⟩
def mFrom := Mut.exec OutgoingTripleRatchet.fromSessionState stA
def otrM : OutgoingTripleRatchet (List (BitVec 8)) :=
  match mFrom.1 with | .ok o => o | .error _ => ⟨bobSpk, ⟨0, 0⟩, 0, [], 0, idA, idB⟩
def mEnc0 := Mut.exec (OutgoingTripleRatchet.encrypt Cr protoSignalCodec S.spqr ptext0 addrsAB tape0) otrM
def mEnc1 := Mut.exec (OutgoingTripleRatchet.encrypt Cr protoSignalCodec S.spqr ptext1 none tape0) mEnc0.2

structure Ctx where
  elfCtx       : ElfCtx
  basePst      : PagedState
  L            : Layout
  coinsNextA   : BitVec 64
  coinsLeftA   : BitVec 64
  logFilterA   : BitVec 64
  sendA        : BitVec 64
  decodeStateA : BitVec 64
  linesRef     : IO.Ref (Array String)

def Ctx.say (c : Ctx) (msg : String) : IO Unit := do
  IO.println msg
  c.linesRef.modify (·.push msg)

def Ctx.check (c : Ctx) (name : String) (b : Bool) (detail : String := "") : IO Unit :=
  c.say s!"{if b then "ok  " else "FAIL"} {name}{if b || detail.isEmpty then "" else " — " ++ detail}"

def Ctx.runLine (c : Ctx) (root : String) (r : RunOut) (ms budget : ℕ) : IO Unit :=
  c.say s!"  [{root}] steps {r.steps}, depth {r.depth} (budget {budget}), returned {returned r.sf}, status {repr r.sf.status}, {ms} ms"

def Ctx.caseRow (c : Ctx) (root case_ : String) (ok : Bool) (r : RunOut) : IO Unit := do
  c.say s!"| {root} | {case_} | {if ok then "match" else "MISMATCH"} | {r.depth} | {r.steps} | - |"
  unless ok do c.check s!"case {root} / {case_}" false

def Ctx.run (c : Ctx) (symName : String) (pstIn : PagedState) (regs : List (Reg × BitVec 64)) :
    IO (RunOut × ℕ) := do
  let entryPc ← c.elfCtx.sym! symName
  let t0 ← IO.monoMsNow
  let p0 := prepPagedCall c.elfCtx pstIn entryPc regs
  let obsStep (s : State) (acc : ObsAcc) : ObsAcc := Id.run do
    let pc := s.pc
    let mut heapEvs := acc.heapEvs
    let mut pend := acc.pendHeap
    match pend with
    | .none => pure ()
    | .alloc retPc entrySp sz al =>
      if pc == retPc && s.sp == entrySp then
        let ptr := s.readReg64 .x0
        if ptr != 0#64 then heapEvs := heapEvs.push (true, (ptr, sz, al))
        pend := .none
    | .realloc retPc entrySp oldPtr oldSz al newSz =>
      if pc == retPc && s.sp == entrySp then
        let newPtr := s.readReg64 .x0
        if newPtr != 0#64 then
          heapEvs := (heapEvs.push (false, (oldPtr, oldSz, al))).push (true, (newPtr, newSz, al))
        pend := .none
    if s.status != .Running || pc == retAddr then
      return { acc with pendHeap := pend, heapEvs := heapEvs }
    if pc == c.elfCtx.allocAddr || pc == c.elfCtx.allocZeroedAddr then
      pend := .alloc (s.readReg64 .x30) s.sp (s.readReg64 .x0).toNat (s.readReg64 .x1).toNat
    else if pc == c.elfCtx.deallocAddr then
      heapEvs := heapEvs.push (false, (s.readReg64 .x0, (s.readReg64 .x1).toNat, (s.readReg64 .x2).toNat))
    else if pc == c.elfCtx.reallocAddr then
      pend := .realloc (s.readReg64 .x30) s.sp
        (s.readReg64 .x0) (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat (s.readReg64 .x3).toNat
    let mut send := acc.send
    let mut sendCs := acc.sendCs
    if let some o := send then
      if !o.done then
        let o1 := if s.sp.toNat < o.minSp.toNat then { o with minSp := s.sp } else o
        let o2 := if pc == c.decodeStateA then { o1 with hitDecodeState := true } else o1
        if pc == o2.lr0 && s.sp == o2.sp0 then
          send := some (o2.finish c.coinsNextA c.coinsLeftA s acc.steps sendCs)
        else
          send := some o2
    else if pc == c.sendA then
      send := some (SendObs.start c.coinsNextA c.coinsLeftA s acc.steps)
      sendCs := calleeSavedRegs.map s.readReg64
    return {
      steps    := acc.steps + 1
      pendHeap := pend
      heapEvs  := heapEvs
      send     := send
      sendCs   := sendCs }
  let log ← IO.lazyPure fun _ => fastRunPagedWith c.elfCtx runFuel retAddr {} obsStep p0
  let t1 ← IO.monoMsNow
  let r : RunOut :=
    { pst     := log.pst
      steps   := log.steps
      callSp  := c.elfCtx.callSp
      minSp   := log.minSp
      heapEvs := log.custom.heapEvs.toList
      send    := log.custom.send }
  pure (r, if r.steps = 0 then 0 else t1 - t0)

def Ctx.settle (_c : Ctx) (r : RunOut) : PagedState := r.pst

def addrSnap (m : Memory) (a : BitVec 64) : List (BitVec 8) :=
  m.readBytes a 25 ++ m.readBytes (m.read64 (a + 8)) (m.read64 (a + 16)).toNat

def word (bs : List (BitVec 8)) (i : ℕ) : BitVec 64 := BitVec.ofNat 64 (leNat ((bs.drop (8 * i)).take 8))

def hex64 (w : BitVec 64) : String := hexOf (le64 w).reverse

/-- Checks the observed execution of the compiled `spqr::send::<Coins>` call against `S.send`. -/
def sendReport (c : Ctx) (o : SendObs) : IO Unit := do
  let w := word o.retBytes
  let d := (o.sp0 - o.minSp).toNat
  c.say s!"  spqr::send: entered at step {o.k0}, done {o.done}, callee-saved restored {o.framed}, steps {o.steps}, own depth {d} (budget spqrSendStack {spqrSendStack})"
  c.say s!"    state arg {o.stBytes.length} B at hdr {hex64 o.stHdr}; sret words {(List.range 9).map fun i => hex64 (w i)}"
  c.say s!"    coins ctl before ({hex64 o.ctl0.1}, {o.ctl0.2.toNat}) after ({hex64 o.ctl1.1}, {o.ctl1.2.toNat}); hitDecodeState={o.hitDecodeState}"
  c.check "D1: spqr::send returned to its caller (lr, sp) with callee-saved registers restored"
    (o.done && o.framed)
  c.check "D1: sret = Ok { state: empty Vec, msg: empty Vec, key: None }, i.e. S.send [] _ = some ([], none, [])"
    ((w 0) ≠ errTag && (w 0).toNat < 2 ^ 63 && (w 1) ≠ 0 && (w 2) == 0 && (w 3).toNat < 2 ^ 63 &&
      (w 4) ≠ 0 && (w 5) == 0 && (w 6) == noneCap)
  c.check "D1: coins cursor and count unchanged (S.draws [] _ = 0)" (o.ctl1 == o.ctl0)
  c.check "D1: compiled spqr::decode_state executed under Program.pureMem (zero external stubs)"
    o.hitDecodeState
  c.check s!"D1: own stack depth {d} ≤ spqrSendStack" (d ≤ spqrSendStack)

/-- Checks a `Result<SignalMessage, SPE>` at `r` against `model` and returns its owned blocks. -/
def checkMsgResult (c : Ctx) (tag : String) (fnName : List (BitVec 8)) (m : Memory) (r : BitVec 64)
    (ok : Bool) (model : Except SignalProtocolError SignalMessage) : IO (Bool × List Buf) := do
  match model with
  | .ok msg =>
    let (b, bufs) := rdMsg m r
    let good := ok && m.read64 r ≠ errTag && b == some msg
    c.check s!"{tag} Ok: sret = model SignalMessage (signalMessageResultAt)" good
      s!"binary {b.map msgShow} word0 {hex64 (m.read64 r)}; model {msgShow msg}"
    pure (good, bufs)
  | .error e =>
    let (good, bufs) := speIs m fnName (r + 8) e
    let good := ok && m.read64 r == errTag && good
    c.check s!"{tag} Err {reprStr e}: sret = errResultAt" good
      s!"binary word0 {hex64 (m.read64 r)} spe {speShow m (r + 8)}"
    pure (good, bufs)

def heapLine (c : Ctx) (tag : String) (r : RunOut) (pre post : List Buf) : IO Unit := do
  let h := heapCheck r.heapEvs pre post
  c.check s!"{tag} heap: frees of live blocks only, allocs + inputs' blocks = frees + outputs' blocks"
    h.isNone (h.getD "")

/-- Runs `from_session_state(x0 = ss, x8 = ret)` and checks the result against `otrFromSpec`. -/
def stageFrom (c : Ctx) (pstIn : PagedState) (ss ret : BitVec 64) (st : SessionState (List (BitVec 8)))
    (case_ : String) : IO PagedState := do
  let m := pstIn.st.mem
  let pre := rdSS m ss
  let (r, ms) ← c.run otrFromSym pstIn [(.x0, ss), (.x8, ret)]
  c.runLine "OTR::from_session_state" r ms smallRootStack
  let mf := r.sf.mem
  let model := Mut.exec OutgoingTripleRatchet.fromSessionState st
  let post := rdSS mf ss
  let (resOk, resBufs) : Bool × List Buf := match model.1 with
    | .ok o =>
      let (b, bs) := rdOtr mf ret
      (mf.read64 ret ≠ errTag && b == some o && mf.readBytes ret 16 == pre.pqHdr.take 16, bs)
    | .error e =>
      let (g, bs) := speIs mf [] (ret + 8) e
      (mf.read64 ret == errTag && g, bs)
  let tag := s!"[from: {case_}]"
  c.check s!"{tag} sret = otrResultAt (model {match model.1 with | .ok _ => "Ok" | .error e => reprStr e}), Ok pq Vec = SS's old one"
    resOk s!"word0 {hex64 (mf.read64 ret)} spe {speShow mf (ret + 8)}"
  let ssOk := post.st == some model.2 && post.kept == pre.kept
  c.check s!"{tag} SS = model final state; IK / alice / reg-id / pending bytes unchanged" ssOk
  heapLine c tag r pre.bufs (post.bufs ++ resBufs)
  c.caseRow "from_session_state" case_ (returned r.sf && resOk && ssOk) r
  pure (c.settle r)

/-- Runs `encrypt(x0 = ret, x1 = otr, x2/x3 = plaintext, x4 = local or 0, x5 = remote)`
and checks the result against `otrEncryptSpec`. -/
def stageEnc (c : Ctx) (pstIn : PagedState) (ret : BitVec 64) (ptA : BitVec 64) (pt : List (BitVec 8))
    (loc : Bool) (ot : OutgoingTripleRatchet (List (BitVec 8))) (case_ : String) : IO PagedState := do
  let m := pstIn.st.mem
  let L := c.L
  let (_, otrBufs) := rdOtr m L.otr
  let snap0 := (m.readBytes ptA pt.length, addrSnap m L.addrA, addrSnap m L.addrB,
    (m.read64 c.coinsNextA, m.read64 c.coinsLeftA), m.readBytes tapeA tape0.length)
  let (r, ms) ← c.run otrEncryptSym pstIn
    [(.x0, ret), (.x1, L.otr), (.x2, ptA), (.x3, BitVec.ofNat 64 pt.length),
     (.x4, if loc then L.addrA else 0), (.x5, L.addrB), (.x6, L.scratch)]
  c.runLine "OTR::encrypt" r ms rootStack
  let tag := s!"[encrypt: {case_}]"
  match r.send with
  | some o => sendReport c o
  | none => c.check s!"{tag} D1: spqr::send was reached" false
  let mf := r.sf.mem
  let x : OtrEncryptGhost := ⟨ret, L.otr, 0, 0, ot, ptA, pt, L.addrA,
    if loc then some (addrGhost m L.addrA) else none, L.addrB, addrGhost m L.addrB, tapeA, tape0⟩
  let model := x.model Cr S parse
  let (resOk, resBufs) ← checkMsgResult c tag (utf8 "encrypt") mf ret (returned r.sf) model.1
  let (o', otrBufs') := rdOtr mf L.otr
  let otrOk := o' == some model.2
  c.check s!"{tag} OTR = model final value (counter {model.2.senderChainKey.index.toNat})" otrOk
  let k := S.draws ot.pqrState tape0
  let snap1 := (mf.readBytes ptA pt.length, addrSnap mf L.addrA, addrSnap mf L.addrB,
    (mf.read64 c.coinsNextA, mf.read64 c.coinsLeftA), mf.readBytes tapeA tape0.length)
  let tapeOk := mf.read64 c.coinsNextA == tapeA + BitVec.ofNat 64 k &&
    mf.read64 c.coinsLeftA == BitVec.ofNat 64 (tape0.length - k)
  c.check s!"{tag} coins cursor advanced by S.draws = {k}; plaintext, addresses, tape bytes unchanged"
    (tapeOk && snap1.1 == snap0.1 && snap1.2.1 == snap0.2.1 && snap1.2.2.1 == snap0.2.2.1 &&
      snap1.2.2.2.2 == snap0.2.2.2.2)
  heapLine c tag r otrBufs (otrBufs' ++ resBufs)
  c.caseRow "OTR::encrypt" case_ (resOk && otrOk && tapeOk) r
  pure (c.settle r)

def mkCtx : IO Ctx := do
  let elfCtx ← loadCtx
  let coinsNextA ← elfCtx.sym! coinsNextSym
  let coinsLeftA ← elfCtx.sym! coinsLeftSym
  let logFilterA ← elfCtx.sym! logFilterSym
  let sendA ← elfCtx.sym! spqrSendSym
  let decodeStateA ← elfCtx.sym! decodeStateSym
  let L := mkLayout elfCtx coinsNextA coinsLeftA
  let linesRef ← IO.mkRef (#[] : Array String)
  pure { elfCtx, basePst := L.a.pst, L, coinsNextA, coinsLeftA, logFilterA, sendA, decodeStateA, linesRef }

def scenarioChecks (c : Ctx) : IO Unit := do
  c.check "ELF image WellFormed, booted to main under Program.pureMem, and log filter = 0 (Off)"
    (c.elfCtx.elf.WellFormed && c.basePst.st.mem.read64 c.logFilterA == 0#64)
  let L := c.L
  c.check "writer ↔ reader: the SSs of Alice, Bob, Alice-without-sender-chain read back as the 7a states"
    ((rdSS c.basePst.st.mem L.ssA).st == some stA && (rdSS c.basePst.st.mem L.ssB).st == some stB &&
      (rdSS c.basePst.st.mem L.ssA0).st == some stA0)
  c.check "scenario: Alice has a sender chain, a pending pre-key, an empty pq state, remote IK ≠ local IK"
    (stA.senderChain.isSome && stA.pendingPreKey && stA.pqRatchetState == [] &&
      stA.remoteIdentity != some stA.localIdentity && stB.remoteIdentity != some stB.localIdentity)
  c.check "scenario: serialize_addresses(Alice, Bob) parses (36 bytes)" (addrsAB.map List.length == some 36)

/-- Runs `try_from(x0/x1 = bytes, x8 = ret)` and checks the result against `tryFromSpec`. -/
def stageTryFrom (c : Ctx) (pstIn : PagedState) (bA : BitVec 64) (n : ℕ) (ret : BitVec 64) (case_ : String) :
    IO PagedState := do
  let bytes := pstIn.st.mem.readBytes bA n
  let (r, ms) ← c.run tryFromSym pstIn [(.x0, bA), (.x1, BitVec.ofNat 64 n), (.x8, ret)]
  c.runLine "try_from" r ms smallRootStack
  let tag := s!"[try_from: {case_}]"
  let (resOk, bufs) ← checkMsgResult c tag [] r.sf.mem ret (returned r.sf)
    (SignalMessage.tryFrom protoSignalCodec bytes)
  c.check s!"{tag} input bytes unchanged" (r.sf.mem.readBytes bA n == bytes)
  heapLine c tag r [] bufs
  c.caseRow "try_from" case_ (resOk && r.sf.mem.readBytes bA n == bytes) r
  pure (c.settle r)

/-- Bytes of `SessionStructure` pinned by `SessionGhost.Keeps`: IK headers, `alice_base_key` header, and registration IDs. -/
def ssFixed (m : Memory) (ss : BitVec 64) : List (BitVec 8) :=
  m.readBytes ss 0x30 ++ m.readBytes (ss + 0x60) 24 ++ m.readBytes (ss + 0x150) 8

def msgSnap (m : Memory) (a : BitVec 64) : List (BitVec 8) × Option SignalMessage :=
  (m.readBytes a 0x71, (rdMsg m a).1)

/-- Runs `try_decrypt_with_state(x0 = ret, x1 = ss, x2 = remote, x3 = local, x4 = msg, w5 = type, w6 = 1)`
and checks the result against `tryDecryptSpec`. -/
def stageDec (c : Ctx) (pstIn : PagedState) (ss msgA ret : BitVec 64) (st : SessionState (List (BitVec 8)))
    (case_ : String) : IO (PagedState × SessionState (List (BitVec 8))) := do
  let m := pstIn.st.mem
  let L := c.L
  let pre := rdSS m ss
  let some msg := (rdMsg m msgA).1
    | do c.check s!"[decrypt: {case_}] input message decodes" false; pure (pstIn, st)
  let cur := m.read64 c.coinsNextA
  let rest := m.readBytes cur (m.read64 c.coinsLeftA).toNat
  let snap0 := (addrSnap m L.addrA, addrSnap m L.addrB, msgSnap m msgA)
  let (r, ms) ← c.run tryDecryptSym pstIn
    [(.x0, ret), (.x1, ss), (.x2, L.addrA), (.x3, L.addrB), (.x4, msgA), (.x5, 2), (.x6, 1),
     (.x7, L.scratch)]
  c.runLine "try_decrypt_with_state" r ms rootStack
  let tag := s!"[decrypt: {case_}]"
  let mf := r.sf.mem
  let model := Mut.exec (SessionState.tryDecryptWithState Cr S.spqr
    (serializeAddresses (serviceIdParse parse) (addrGhost m L.addrA) (addrGhost m L.addrB)) msg .whisper
    (coinsOf rest)) st
  let (resOk, resBufs) : Bool × List Buf := match model.1 with
    | .ok pt =>
      let (v, b) := rdVec mf (ret + 8)
      (mf.read64 ret == okTagVec && v == some pt, b)
    | .error e => speIs mf (utf8 "decrypt") ret e
  c.check s!"{tag} sret = vecResultAt (model {match model.1 with | .ok pt => s!"Ok {pt.length} B" | .error e => reprStr e})"
    (returned r.sf && resOk) s!"word0 {hex64 (mf.read64 ret)} spe {speShow mf ret}"
  let post := rdSS mf ss
  let ok := match model.1 with | .ok _ => true | .error _ => false
  let relOk := ssFixed mf ss == ssFixed m ss &&
    (if ok then mf.read64 (ss + 0xf8) == noneCap && mf.read64 (ss + 0x128) == noneCap
     else post.kept == pre.kept && mf.readBytes (ss + 0x30) 24 == m.readBytes (ss + 0x30) 24 &&
       mf.readBytes (ss + 0x90) 0x60 == m.readBytes (ss + 0x90) 0x60)
  c.check s!"{tag} SS = model final state; AfterTryDecrypt {ok} on the ghost bytes"
    (post.st == some model.2 && relOk)
    s!"SS decodes {post.st.isSome}; relation {relOk}"
  let k := decryptDraws Cr st msg.senderRatchetKey rest
  let tapeOk := mf.read64 c.coinsNextA == cur + BitVec.ofNat 64 k &&
    mf.read64 c.coinsLeftA == BitVec.ofNat 64 (rest.length - k) && mf.readBytes cur rest.length == rest
  let snap1 := (addrSnap mf L.addrA, addrSnap mf L.addrB, msgSnap mf msgA)
  let borrowOk := snap1.1 == snap0.1 && snap1.2.1 == snap0.2.1 && snap1.2.2.1 == snap0.2.2.1 &&
    snap1.2.2.2 == snap0.2.2.2
  c.check s!"{tag} coins cursor advanced by decryptDraws = {k}; addresses and message unchanged"
    (tapeOk && borrowOk)
  heapLine c tag r pre.bufs (post.bufs ++ resBufs)
  c.caseRow "try_decrypt_with_state" case_
    (returned r.sf && resOk && post.st == some model.2 && relOk && tapeOk && borrowOk) r
  pure (c.settle r, model.2)

/-- Runs `apply_to_session_state(x0 = otr, x1 = ss)` and checks the result against `otrApplySpec`. -/
def stageApply (c : Ctx) (pstIn : PagedState) (o ss : BitVec 64) (ot : OutgoingTripleRatchet (List (BitVec 8)))
    (st : SessionState (List (BitVec 8))) (case_ : String) : IO PagedState := do
  let m := pstIn.st.mem
  let pre := rdSS m ss
  let (_, otrBufs) := rdOtr m o
  let pqPin := m.readBytes o 16
  let (r, ms) ← c.run otrApplySym pstIn [(.x0, o), (.x1, ss)]
  c.runLine "OTR::apply_to_session_state" r ms smallRootStack
  let tag := s!"[apply: {case_}]"
  let mf := r.sf.mem
  let post := rdSS mf ss
  let model := ot.applyToSessionState st
  let relOk := ssFixed mf ss == ssFixed m ss && post.kept == pre.kept &&
    mf.readBytes (ss + 0x30) 0x48 == m.readBytes (ss + 0x30) 0x48 &&
    mf.readBytes (ss + 0x90) 0x48 == m.readBytes (ss + 0x90) 0x48 &&
    mf.readBytes (ss + 0x78) 16 == pqPin && mf.readBytes (ss + 0x148) 8 == m.readBytes (ss + 0x148) 8
  let good := returned r.sf && post.st == some model && relOk
  c.check s!"{tag} SS = model applyToSessionState; AfterOutgoingRatchetApply on the ghost bytes (pq pin = OTR's)" good
    s!"returned {returned r.sf}; SS decodes {post.st.isSome}, = model {post.st == some model}; relation {relOk}"
  heapLine c tag r (pre.bufs ++ otrBufs) post.bufs
  c.caseRow "OTR::apply_to_session_state" case_ good r
  pure (c.settle r)

def pstCopy (pst : PagedState) (dst src : BitVec 64) (n : ℕ) : PagedState :=
  pst.writeBytes dst (pst.st.mem.readBytes src n)

/-- Wire `SignalMessage` with a 5-byte ratchet key (`0x34 ‖ {1: 05 01 02 03 04, 2: 0, 4: 16 B} ‖ 8-byte MAC`). -/
def badKeyLenBytes : List (BitVec 8) :=
  [0x34, 0x0a, 0x05, 0x05, 1, 2, 3, 4, 0x10, 0x00, 0x22, 0x10] ++ List.replicate 16 0x77 ++
    List.replicate 8 0x55

/-- Wire `SignalMessage` with key type `0x06` and 32 key bytes. -/
def badKeyTypeBytes : List (BitVec 8) :=
  [0x34, 0x0a, 0x21, 0x06] ++ List.replicate 32 0x09 ++ [0x10, 0x00, 0x22, 0x10] ++
    List.replicate 16 0x77 ++ List.replicate 8 0x55

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  let c ← mkCtx
  scenarioChecks c
  let L := c.L
  let s1 ← stageFrom c c.basePst L.ssA L.otr stA "Alice, empty pq state"
  let s2 ← stageEnc c s1 L.enc0 L.pt0 ptext0 true otrM "local address some"
  let s2 ← stageEnc c s2 L.enc1 L.pt1 ptext1 false mEnc0.2 "local address none"
  c.say s!"stage 1 done at {(← IO.monoMsNow) - t0} ms"
  let ser0 := s2.st.mem.read64 (L.enc0 + 0x28)
  let n0 := (s2.st.mem.read64 (L.enc0 + 0x30)).toNat
  let s3 ← stageTryFrom c s2 ser0 n0 L.msg "message 1 (counter 0, addresses)"
  let s3 ← stageTryFrom c s3 (s3.st.mem.read64 (L.enc1 + 0x28)) (s3.st.mem.read64 (L.enc1 + 0x30)).toNat L.msg2
    "message 2 (counter 1, no addresses)"
  let (s4, stB1) ← stageDec c s3 L.ssB L.msg L.dec stB "message 1: DH step"
  let (s4, stB2) ← stageDec c s4 L.ssB L.msg2 L.dec2 stB1 "message 2: same chain, no DH step"
  let (s4, _) ← stageDec c s4 L.ssB L.msg L.dec3 stB2 "replay of message 1"
  c.say s!"stages 2-3 done at {(← IO.monoMsNow) - t0} ms"
  let stA1 := mFrom.2
  let _ ← stageApply c s4 L.otr L.ssA mEnc1.2 stA1 "after two encrypts"
  let sc := L.scratch
  let flipA := sc
  let pE1 := (pstCopy s3 flipA ser0 n0).write8 (flipA + BitVec.ofNat 64 (n0 - 1))
    (s3.st.mem.read8 (ser0 + BitVec.ofNat 64 (n0 - 1)) ^^^ 1)
  let pE1 := (pstCopy pE1 L.msgE L.msg 120).write64 (L.msgE + 0x28) flipA
  let _ ← stageDec c pE1 L.ssB L.msgE L.decE stB "flipped MAC byte"
  let pE2 := (pstCopy s3 L.msgE L.msg 120).write32 (L.msgE + 0x68) 30000
  let _ ← stageDec c pE2 L.ssB L.msgE L.decE stB "counter 30000 (> 25000 ahead)"
  let vA := sc + 256
  for (case_, b) in [("version byte 0x24 (legacy v2)", (0x24 : BitVec 8)),
                     ("version byte 0x54 (unrecognized v5)", 0x54)] do
    let pV := (pstCopy s3 vA ser0 n0).write8 vA b
    let _ ← stageTryFrom c pV vA n0 L.retE case_
  for (case_, rawBs) in [("ratchet key 5 bytes (bad key length)", badKeyLenBytes),
                         ("ratchet key type 0x06 (bad key type)", badKeyTypeBytes),
                         ("8 bytes (too short)", List.replicate 8 0x34)] do
    let _ ← stageTryFrom c (s3.writeBytes vA rawBs) vA rawBs.length L.retE case_
  let _ ← stageFrom c c.basePst L.ssA0 L.otrErr stA0 "no sender chain"
  c.say s!"all done in {(← IO.monoMsNow) - t0} ms"
  let ls ← c.linesRef.get
  let bad := ls.toList.filter fun l => l.toList.take 4 == ['F', 'A', 'I', 'L']
  unless bad.isEmpty do
    throw (IO.userError s!"{bad.length} checks failed: {bad}")

#eval main

end CryptoVerification.TripleRatchetRun
