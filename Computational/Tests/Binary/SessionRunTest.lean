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
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public meta import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs -- shake: keep
public import LibsignalTestVectors.ChainKeyDerivation
public meta import LibsignalTestVectors.ChainKeyDerivation -- shake: keep

/-!
# Binary Run Tests for Double-Ratchet Chain and Message-Key Methods (`Program.pureMem`)

Executes compiled `ChainKey::next_chain_key`, `ChainKey::message_keys`,
`RatchetState::consume_message_key`, and `RatchetState::find_receiver_chain_key` in the zero-stub
static `libsignal-cli.elf` binary under hook-free `Program.pureMem`
with real compiled `sha2`,
`mallocng`, and `musl`. Verifies that final memory states and `sret` results decode to the exact
outcomes of `CryptoGames.LibsignalSession`, that panics terminate via `SIGABRT` (`.Signaled 6#7`),
that multiset heap balance holds without leaks or double frees, and that bytes pinned by
`RatchetGhost.AgreeExcept` outside the touched receiver chain remain unchanged.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.SessionBin.RunTest

open Arm64 CryptoGames CryptoGames.HMAC CryptoGames.HMAC.Tests CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoVerification.ElfRunner

def nextChainKeySym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_key"

def messageKeysSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keys"

def consumeMessageKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key"

def findReceiverChainKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key"

def logFilterSym : String :=
  "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER"

def check (name : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"ok   {name}"
  else throw (IO.userError s!"FAIL {name}")

def le (n : ℕ) (v : ℕ) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

def le64 (v : BitVec 64) : List (BitVec 8) := le 8 v.toNat
def le32 (v : BitVec 32) : List (BitVec 8) := le 4 v.toNat

def writeVec (m : Memory) (hdr : BitVec 64) (cap : ℕ) (ptr : BitVec 64) (len : ℕ) : Memory :=
  ((m.write64 hdr (BitVec.ofNat 64 cap)).write64 (hdr + 8) ptr).write64 (hdr + 16)
    (BitVec.ofNat 64 len)

def readVecHdr (m : Memory) (hdr : BitVec 64) : ℕ × BitVec 64 × ℕ :=
  ((m.read64 hdr).toNat, m.read64 (hdr + 8), (m.read64 (hdr + 16)).toNat)

def readVecU8 (m : Memory) (hdr : BitVec 64) : List (BitVec 8) :=
  let (_, p, n) := readVecHdr m hdr
  m.readBytes p n

def vecBuf (m : Memory) (hdr : BitVec 64) (stride align : ℕ) : List Buf :=
  let (c, p, _) := readVecHdr m hdr
  if c = 0 then [] else [(p, c * stride, align)]

/-- Byte stride of `session_structure::Chain` and `chain::MessageKey` (104 bytes, align 8). -/
def stride : ℕ := 104

/-- Memory placement parameters for an encoded `RatchetState`, with optional vector capacity slack
and trailing `sender_ratchet_key` bytes. -/
structure Placement where
  selfA    : BitVec 64 := 0x30000000#64
  capSlack : ℕ := 0
  srkExtra : List (BitVec 8) := []

def writeVecPst (pst : PagedState) (hdr : BitVec 64) (cap : ℕ) (ptr : BitVec 64) (len : ℕ) : PagedState :=
  ((pst.write64 hdr (BitVec.ofNat 64 cap)).write64 (hdr + 8) ptr).write64 (hdr + 16)
    (BitVec.ofNat 64 len)

/-- Encodes `st` into `basePst` at `P.selfA`, allocating all owned `Vec` buffers through real
`__rust_alloc` (`mallocng`) under `Program.pureMem` so subsequent `realloc` / `dealloc` calls
operate on genuine allocator chunks. -/
def encode (ctx : ElfCtx) (P : Placement) (st : RatchetState) (basePst : PagedState) : PagedState := Id.run do
  let nc := st.receiverChains.length
  let capC := nc + P.capSlack
  let (pInit, chainsP) :=
    if capC == 0 then (basePst, 8#64)
    else allocRawPaged ctx basePst (stride * capC) 8
  let mut p := writeVecPst pInit P.selfA capC chainsP nc
  let mut i := 0
  for c in st.receiverChains do
    let ca := chainsP + BitVec.ofNat 64 (stride * i)
    let srk := c.senderRatchetKey.serialize ++ P.srkExtra
    let (p1, srkP) := allocBufPaged ctx p srk.length srk 1
    p := writeVecPst p1 ca srk.length srkP srk.length
    -- `sender_ratchet_key_private` at `+24`: empty `Vec`, dangling pointer `1`.
    p := writeVecPst p (ca + 24) 0 1 0
    let nk := c.messageKeys.length
    let capK := nk + P.capSlack
    let (p2, mks) :=
      if capK == 0 then (p, 8#64)
      else allocRawPaged ctx p (stride * capK) 8
    p := writeVecPst p2 (ca + 48) capK mks nk
    let mut j := 0
    for k in c.messageKeys do
      let ka := mks + BitVec.ofNat 64 (stride * j)
      let p0 := writeVecPst (writeVecPst (writeVecPst p ka 0 1 0) (ka + 24) 0 1 0) (ka + 48) 0 1 0
      let (p3, seedP) := allocBufPaged ctx p0 k.seed.length k.seed 1
      let p4 := writeVecPst p3 (ka + 72) k.seed.length seedP k.seed.length
      p := (p4.write32 (ka + 96) k.counter).write32 (ka + 100) 0
      j := j + 1
    match c.chainKey with
    | none =>
      p := p.write64 (ca + 72) LibsignalSessionRepr.optChainKeyNone
    | some ck =>
      let ckBytes := keyToBytes32 ck.key
      let (p5, ckP) := allocBufPaged ctx p 32 ckBytes 1
      p := (writeVecPst p5 (ca + 72) 32 ckP 32).write32 (ca + 96) ck.index
    i := i + 1
  -- `sender_chain`: `Option` tag (`u32`) at `+24`, `SenderChain` (100 bytes, align 4) at `+28`.
  match st.senderChain with
  | none => p := (p.write32 (P.selfA + 24) 0).writeBytes (P.selfA + 28) (List.replicate 100 0)
  | some sc =>
    p := (p.write32 (P.selfA + 24) 1).writeBytes (P.selfA + 28)
      (sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList ++
        keyToBytes32 sc.chainKey.key ++ le32 sc.chainKey.index)
  p := p.writeBytes (P.selfA + 128) (keyToBytes32 st.rootKey)
  p := p.write64 (P.selfA + 160) (BitVec.ofNat 64 st.maxForwardJumps)
  p := (p.write32 (P.selfA + 168) st.previousCounter).write32 (P.selfA + 172) 0
  return p

def vec32 (l : List (BitVec 8)) : List.Vector (BitVec 8) 32 :=
  if h : l.length = 32 then ⟨l, h⟩ else ⟨List.replicate 32 0, by simp⟩

def decMsgKey (m : Memory) (ka : BitVec 64) : MessageKeyGenerator :=
  ⟨readVecU8 m (ka + 72), m.read32 (ka + 96)⟩

/-- Decodes a 104-byte receiver `Chain` at `ca`, returning `none` if key deserialization, empty
auxiliary vectors, or 32-byte chain-key invariants fail. -/
def decChain (m : Memory) (ca : BitVec 64) : Option ReceiverChain := do
  let srk ← (PublicKey.deserialize (readVecU8 m ca)).toOption
  unless (readVecU8 m (ca + 24)).isEmpty do failure
  let (_, kp, nk) := readVecHdr m (ca + 48)
  let keys := (List.range nk).map fun j => kp + BitVec.ofNat 64 (stride * j)
  unless keys.all (fun ka => (readVecU8 m ka).isEmpty && (readVecU8 m (ka + 24)).isEmpty &&
      (readVecU8 m (ka + 48)).isEmpty && !(readVecU8 m (ka + 72)).isEmpty) do failure
  let ck : Option ChainKey :=
    if m.read64 (ca + 72) = LibsignalSessionRepr.optChainKeyNone then none
    else some ⟨bytesToKey32 (readVecU8 m (ca + 72)), m.read32 (ca + 96)⟩
  unless ck.isNone || (readVecU8 m (ca + 72)).length == 32 do failure
  return ⟨srk, ck, keys.map (decMsgKey m)⟩

def decState (selfA : BitVec 64) (m : Memory) : Option RatchetState := do
  let (_, cp, nc) := readVecHdr m selfA
  let chains ← (List.range nc).mapM fun i => decChain m (cp + BitVec.ofNat 64 (stride * i))
  let sc : Option SenderChain ← match (m.read32 (selfA + 24)).toNat with
    | 0 => pure none
    | 1 =>
      let b := m.readBytes (selfA + 28) 100
      pure (some ⟨⟨⟨vec32 (b.take 32)⟩, ⟨vec32 ((b.drop 32).take 32)⟩⟩,
        ⟨bytesToKey32 ((b.drop 64).take 32), m.read32 (selfA + 124)⟩⟩)
    | _ => failure
  return { rootKey := bytesToKey32 (m.readBytes (selfA + 128) 32), senderChain := sc,
           receiverChains := chains, previousCounter := m.read32 (selfA + 168),
           maxForwardJumps := (m.read64 (selfA + 160)).toNat }

/-- Collects all non-empty heap buffers reachable from the `RatchetState` at `selfA`. -/
def stateBufs (selfA : BitVec 64) (m : Memory) : List Buf := Id.run do
  let (_, cp, nc) := readVecHdr m selfA
  let mut out := vecBuf m selfA stride 8
  for i in List.range nc do
    let ca := cp + BitVec.ofNat 64 (stride * i)
    out := out ++ vecBuf m ca 1 1 ++ vecBuf m (ca + 24) 1 1 ++ vecBuf m (ca + 48) stride 8
    let (_, kp, nk) := readVecHdr m (ca + 48)
    for j in List.range nk do
      let ka := kp + BitVec.ofNat 64 (stride * j)
      out := out ++ vecBuf m ka 1 1 ++ vecBuf m (ka + 24) 1 1 ++ vecBuf m (ka + 48) 1 1 ++
        vecBuf m (ka + 72) 1 1
    if m.read64 (ca + 72) ≠ LibsignalSessionRepr.optChainKeyNone then
      out := out ++ vecBuf m (ca + 72) 1 1
  return out

/-- Reads all byte slices of the receiver chain at `ca` pinned by `RatchetGhost.AgreeExcept` when
the chain is untouched (104-byte header, key vectors, stored `MessageKey`s, and `ChainKey` bytes). -/
def chainPinBytes (m : Memory) (ca : BitVec 64) : List (List (BitVec 8)) := Id.run do
  let mut out := [m.readBytes ca 104, readVecU8 m ca, readVecU8 m (ca + 24)]
  let (_, kp, nk) := readVecHdr m (ca + 48)
  for j in List.range nk do
    let ka := kp + BitVec.ofNat 64 (stride * j)
    out := out ++ [m.readBytes ka 104, readVecU8 m ka, readVecU8 m (ka + 24),
      readVecU8 m (ka + 48), readVecU8 m (ka + 72)]
  if m.read64 (ca + 72) ≠ LibsignalSessionRepr.optChainKeyNone then
    out := out ++ [readVecU8 m (ca + 72)]
  return out

/-- Reads the state bytes pinned by `ConsumeMessageKeyGhost` across a call that may touch chain
`skip`: the `receiver_chains` header, `chainPinBytes` of untouched chains, and the ratchet-key
fields of chain `skip`. -/
def ghostBytes (selfA : BitVec 64) (m : Memory) (skip : Option ℕ) : List (List (BitVec 8)) := Id.run do
  let (_, cp, nc) := readVecHdr m selfA
  let mut out := [m.readBytes selfA 24]
  for i in List.range nc do
    let ca := cp + BitVec.ofNat 64 (stride * i)
    if skip = some i then
      out := out ++ [m.readBytes ca 48, readVecU8 m ca, readVecU8 m (ca + 24)]
    else out := out ++ chainPinBytes m ca
  return out

def tooFarStr : List (BitVec 8) :=
  "message from too far into the future".toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat

/-- `CiphertextMessageType` (`#[repr(u8)]`): `Whisper = 2`, `PreKey = 3`. -/
def msgTypeByte : MessageType → BitVec 8
  | .whisper => 2
  | .preKey => 3

/-- Decodes the 88-byte `Result<MessageKeyGenerator, SignalProtocolError>` `sret` at `r` and
collects its owned heap buffers. -/
def decResult (m : Memory) (r : BitVec 64) (t : MessageType) :
    Option (Except SignalProtocolError MessageKeyGenerator × List Buf) :=
  match (m.read32 r).toNat with
  | 1 =>
    let (c, p, _) := readVecHdr m (r + 8)
    some (.ok ⟨readVecU8 m (r + 8), m.read32 (r + 32)⟩, if c = 0 then [] else [(p, c, 1)])
  | 2 =>
    let w := m.read64 (r + 8)
    if w = 0x8000000000000017#64 then
      some (.error (.duplicatedMessage (m.read32 (r + 16)) (m.read32 (r + 20))), [])
    else if w = 0x8000000000000018#64 then
      let (c, p, n) := readVecHdr m (r + 16)
      if m.readBytes p n = tooFarStr && m.read8 (r + 40) = msgTypeByte t then
        some (.error (.invalidMessage t .tooFarInFuture), if c = 0 then [] else [(p, c, 1)])
      else none
    else none
  | _ => none

/-- Multiset heap balance across `s0 → sf`: initial state buffers plus allocations equal final
state and result buffers plus deallocations. -/
def heapOk (selfA : BitVec 64) (s0 : State) (log : RunLog Unit) (resBufs : List Buf) : Bool :=
  sameBufs (stateBufs selfA s0.mem ++ log.allocs)
    (stateBufs selfA log.sf.mem ++ resBufs ++ log.deallocs)

inductive Outcome where
  | ret (r : Except SignalProtocolError MessageKeyGenerator) (st : RatchetState)
  | panicked
  | bad (why : String)

instance : BEq (Except SignalProtocolError MessageKeyGenerator) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def Outcome.beq : Outcome → Outcome → Bool
  | .ret r st, .ret r' st' => r == r' && st == st'
  | .panicked, .panicked => true
  | _, _ => false

def Outcome.show : Outcome → String
  | .ret (.ok k) st => s!"ok counter={k.counter.toNat} seed={k.seed.length}B chains={st.receiverChains.length}"
  | .ret (.error e) _ => s!"error {repr e}"
  | .panicked => "panicked (SIGABRT)"
  | .bad w => s!"bad: {w}"

def modelCmk (st : RatchetState) (their : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (t : MessageType) : Outcome :=
  match (RatchetState.consumeMessageKey sha256Compress their ck counter t).exec st with
  | (.error .panic, _) => .panicked
  | (r, st') => .ret r st'

/-- Index of the receiver chain modified on `Ok`, or `none` on `Err` (`ConsumeMessageKeyGhost.touched`). -/
def touchedIdx (st : RatchetState) (their : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (t : MessageType) : Option ℕ :=
  match (RatchetState.consumeMessageKey sha256Compress their ck counter t).exec st with
  | (.ok _, _) => st.findReceiverChainIndex their
  | (.error _, _) => none

/-- Argument scratch addresses inside `scratchLo` (`[0x13000000, 0x13010000)`). -/
def theirA : BitVec 64 := 0x13000000#64
def ckA    : BitVec 64 := 0x13000100#64
def addrA  : BitVec 64 := 0x13000200#64
def sretA  : BitVec 64 := 0x13000300#64

/-- Executes compiled `RatchetState::consume_message_key` under `Program.pureMem` and decodes its
`sret`, post-state, and heap balance. -/
def binCmk (ctx : ElfCtx) (cmkE : BitVec 64) (P : Placement) (pstIn : PagedState) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (t : MessageType) : Outcome × PagedState × Bool :=
  let pstArgs := ((pstIn.writeBytes theirA their.bytes.toList).writeBytes ckA
    (keyToBytes32 ck.key ++ le32 ck.index)).writeBytes addrA (le 4 0x41414141)
  let p0 := prepPagedCall ctx pstArgs cmkE
    [(.x0, P.selfA), (.x1, theirA), (.x2, ckA), (.x3, counter.zeroExtend 64),
     (.x4, (msgTypeByte t).zeroExtend 64), (.x5, addrA), (.x6, 4), (.x8, sretA)]
  let log := fastRunPaged ctx 300000 retAddr p0
  let sf := log.sf
  if sf.status == .Signaled 6#7 then (.panicked, log.pst, true)
  else if !framed p0.st sf then
    (.bad s!"did not return: pc={sf.pc.toHex} status={repr sf.status}", log.pst, false)
  else match decResult sf.mem sretA t, decState P.selfA sf.mem with
    | some (r, rb), some st => (.ret r st, log.pst, heapOk P.selfA p0.st log rb)
    | none, _ => (.bad "result not decodable", log.pst, false)
    | _, none => (.bad "final state not decodable", log.pst, false)

def pk (b : ℕ) : PublicKey := ⟨vec32 (List.replicate 32 (BitVec.ofNat 8 b))⟩

/-- Chain key `seed` of libsignal's `test_chain_key_derivation` (`ratchet/keys.rs:231-277`), from
`LibsignalTestVectors.ChainKeyDerivation` (`third_party/libsignal/test-vectors/`). -/
def ck0Bytes : List (BitVec 8) :=
  hex 32 LibsignalTestVectors.ChainKeyDerivation.seed

def mk (i : ℕ) (c : ℕ) : MessageKeyGenerator := ⟨bs (List.replicate 32 i), BitVec.ofNat 32 c⟩

/-- Two-chain test state targeting the second receiver chain so the chain-lookup loop executes. -/
def st0 (ckB : Option ChainKey) (keysB : List MessageKeyGenerator) (mfj : ℕ := 25000) : RatchetState :=
  { rootKey := bytesToKey32 (bs (List.range' 100 32))
    senderChain := some ⟨⟨pk 7, ⟨vec32 (bs (List.range' 200 32))⟩⟩,
      ⟨bytesToKey32 (bs (List.range' 50 32)), 41⟩⟩
    receiverChains := [⟨pk 1, some ⟨bytesToKey32 (bs (List.replicate 32 9)), 3⟩, [mk 1 0]⟩,
                       ⟨pk 2, ckB, keysB⟩]
    previousCounter := 17
    maxForwardJumps := mfj }

def ckAt (i : ℕ) : ChainKey := ⟨bytesToKey32 ck0Bytes, BitVec.ofNat 32 i⟩

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let ctx ← loadCtx
  let logFilterAddr ← ctx.sym! logFilterSym
  check "ELF image WellFormed, booted to main under Program.pureMem, and log::MAX_LOG_LEVEL_FILTER = 0 (Off)"
    (ctx.elf.WellFormed && logFilterAddr.toNat % 8 == 0 &&
      ctx.bootState.mem.read64 logFilterAddr == 0#64)
  let nextCkE ← ctx.sym! nextChainKeySym
  let msgKeysE ← ctx.sym! messageKeysSym
  let cmkE ← ctx.sym! consumeMessageKeySym
  let findCkE ← ctx.sym! findReceiverChainKeySym
  let p0Next := prepPagedCall ctx (ctx.bootPaged.writeBytes ckA (ck0Bytes ++ le32 5))
    nextCkE [(.x0, ckA), (.x8, sretA)]
  let sfNext := (fastRunPaged ctx 200000 retAddr p0Next).sf
  check "next_chain_key returns cleanly" (framed p0Next.st sfNext)
  check "next_chain_key = libsignal's test_chain_key_derivation next_chain_key and the model"
    (sfNext.mem.readBytes sretA 32 ==
        hex 32 LibsignalTestVectors.ChainKeyDerivation.nextChainKey &&
      ChainKey.nextChainKey sha256Compress (ckAt 5) ==
        .ok ⟨bytesToKey32 (sfNext.mem.readBytes sretA 32), sfNext.mem.read32 (sretA + 32)⟩)
  let p0Panic := prepPagedCall ctx (ctx.bootPaged.writeBytes ckA (ck0Bytes ++ le32 0xffffffff))
    nextCkE [(.x0, ckA), (.x8, sretA)]
  let sfPanic := (fastRunPaged ctx 200000 retAddr p0Panic).sf
  check "next_chain_key aborts (SIGABRT) at index u32::MAX (model: .error .panic)"
    (sfPanic.status == .Signaled 6#7 &&
      ChainKey.nextChainKey sha256Compress (ckAt 0xffffffff) == .error .panic)
  let p0Mk := prepPagedCall ctx (ctx.bootPaged.writeBytes ckA (ck0Bytes ++ le32 5))
    msgKeysE [(.x0, ckA), (.x8, sretA)]
  let sfMk := (fastRunPaged ctx 200000 retAddr p0Mk).sf
  check "message_keys returns Seed(HMAC(ck, 0x01) = fae95235…, index) = model"
    (framed p0Mk.st sfMk && sfMk.mem.read32 sretA == 1 &&
      readVecU8 sfMk.mem (sretA + 8) ==
        hex 32 0xfae95235beda3d2e00b41cf2e655dada2405b4388cae0d251a51bcd2ebdd2e40 &&
      ChainKey.messageKeys sha256Compress (ckAt 5) ==
        ⟨readVecU8 sfMk.mem (sretA + 8), sfMk.mem.read32 (sretA + 32)⟩)
  IO.println s!"chain-key checks done in {(← IO.monoMsNow) - t0} ms"
  let cases : List (String × Placement × RatchetState × PublicKey × ChainKey × ℕ × MessageType) :=
    [ ("in order (counter = index, no skip)", {}, st0 (some (ckAt 3)) [], pk 2, ckAt 3, 3, .whisper),
      ("skip 2 keys, grow_one from cap 0 (alloc)", {}, st0 (some (ckAt 3)) [], pk 2, ckAt 3, 5, .whisper),
      ("skip 3 keys, grow_one from cap 1 (realloc)", {}, st0 (some (ckAt 3)) [mk 5 2], pk 2, ckAt 3, 6, .preKey),
      ("skip 1 key, spare capacity (no grow), trailing srk bytes",
        { capSlack := 2, srkExtra := bs [0xaa, 0xbb] }, st0 (some (ckAt 3)) [mk 5 2], pk 2, ckAt 3, 4, .whisper),
      ("past counter, stored key taken (remove at 1 of 3)", { capSlack := 1 },
        st0 (some (ckAt 9)) [mk 6 8, mk 5 4, mk 4 2], pk 2, ckAt 9, 4, .whisper),
      ("past counter, not stored: DuplicatedMessage", {}, st0 (some (ckAt 9)) [mk 6 8], pk 2, ckAt 9, 5, .whisper),
      ("past counter, no chain for key: DuplicatedMessage", {}, st0 (some (ckAt 9)) [], pk 3, ckAt 9, 5, .preKey),
      ("jump = max_forward_jumps is allowed", {}, st0 (some (ckAt 3)) [] 2, pk 2, ckAt 3, 5, .whisper),
      ("jump > max_forward_jumps: InvalidMessage(too far)", {}, st0 (some (ckAt 3)) [] 2, pk 2, ckAt 3, 6, .preKey),
      ("no chain for key, skip: panic (store_skipped_key expect)", {}, st0 (some (ckAt 3)) [], pk 3, ckAt 3, 5, .whisper),
      ("no chain for key, no skip: panic (set_receiver_chain_key expect)", {}, st0 (some (ckAt 3)) [], pk 3, ckAt 3, 3, .whisper),
      ("chain key index u32::MAX: panic (u32 overflow)", {}, st0 (some (ckAt 0xffffffff)) [], pk 2,
        ckAt 0xffffffff, 0xffffffff, .whisper),
      ("chain key None in state (set overwrites the niche)", {}, st0 none [], pk 2, ckAt 3, 4, .whisper) ]
  for (name, P, st, their, ck, counter, t) in cases do
    let t1 ← IO.monoMsNow
    let pstEnc := encode ctx P st ctx.bootPaged
    check s!"[{name}] encoding decodes back to the model state" (decState P.selfA pstEnc.st.mem == some st)
    let (ob, pf, heap) := binCmk ctx cmkE P pstEnc their ck (BitVec.ofNat 32 counter) t
    let sf := pf.st
    let om := modelCmk st their ck (BitVec.ofNat 32 counter) t
    IO.println s!"     binary: {ob.show}; model: {om.show}"
    check s!"[{name}] binary = model" (ob.beq om)
    check s!"[{name}] heap discipline" heap
    if sf.pc == retAddr && sf.status == .Running then
      check s!"[{name}] sender chain, root key, counters byte-identical"
        (sf.mem.readBytes (P.selfA + 24) 104 == pstEnc.st.mem.readBytes (P.selfA + 24) 104 &&
          sf.mem.readBytes (P.selfA + 128) 48 == pstEnc.st.mem.readBytes (P.selfA + 128) 48)
      let tk := touchedIdx st their ck (BitVec.ofNat 32 counter) t
      check s!"[{name}] ghost pins outside touched chain {tk} identical (untouched chains exact)"
        (ghostBytes P.selfA sf.mem tk == ghostBytes P.selfA pstEnc.st.mem tk)
    IO.println s!"     ({(← IO.monoMsNow) - t1} ms)"
  -- `sret` layout: tag `0` = `Ok(None)`, `1` = `Ok(Some)` (key `+4..+36`, index `+36`), `2` = `Err`.
  let missingStr : List (BitVec 8) :=
    "missing receiver chain key".toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
  let findReceiverChainKeyCases : List (String × RatchetState × PublicKey) :=
    [ ("chain found, key present: Ok(Some)", st0 (some (ckAt 3)) [], pk 2),
      ("chain found, key None (niche word): Err(missing receiver chain key)", st0 none [], pk 2),
      ("no chain for key: Ok(None)", st0 (some (ckAt 3)) [], pk 3) ]
  for (name, st, their) in findReceiverChainKeyCases do
    let P : Placement := {}
    let pstEnc := encode ctx P st ctx.bootPaged
    let p0Find := prepPagedCall ctx (pstEnc.writeBytes theirA their.bytes.toList)
      findCkE [(.x0, P.selfA), (.x1, theirA), (.x8, sretA)]
    let sf := (fastRunPaged ctx 100000 retAddr p0Find).sf
    let tag := (sf.mem.read32 sretA).toNat
    let ok := match st.findReceiverChainKey their with
      | .ok none => tag == 0
      | .ok (some ck) => tag == 1 &&
          bytesToKey32 (sf.mem.readBytes (sretA + 4) 32) == ck.key &&
          sf.mem.read32 (sretA + 36) == ck.index
      | .error (.invalidSessionStructure .missingReceiverChainKey) => tag == 2 &&
          (sf.mem.read64 (sretA + 16)).toNat == missingStr.length &&
          sf.mem.readBytes (sf.mem.read64 (sretA + 8)) missingStr.length == missingStr
      | .error _ => false
    check s!"[findReceiverChainKey: {name}] binary = model" (framed p0Find.st sf && ok)
  let P : Placement := {}
  let st := st0 (some (ckAt 3)) []
  let pstEnc1 := encode ctx P st ctx.bootPaged
  let (o1, pf1, h1) := binCmk ctx cmkE P pstEnc1 (pk 2) (ckAt 3) 5 .whisper
  let (st1, ck1) := match (RatchetState.consumeMessageKey sha256Compress (pk 2) (ckAt 3) 5 .whisper).exec st with
    | (_, s) => (s, (s.receiverChains[1]?.bind (·.chainKey)).getD (ckAt 0))
  check "[sequence] call 1 (skip 2) = model" (o1.beq (modelCmk st (pk 2) (ckAt 3) 5 .whisper) && h1)
  let (o2, pf2, h2) := binCmk ctx cmkE P pf1 (pk 2) ck1 4 .whisper
  check "[sequence] call 2 (take stored key 4) = model on the model's state" (o2.beq (modelCmk st1 (pk 2) ck1 4 .whisper) && h2)
  let tk1 := touchedIdx st (pk 2) (ckAt 3) 5 .whisper
  let tk2 := touchedIdx st1 (pk 2) ck1 4 .whisper
  check "[sequence] both calls touch chain 1; ghost pins outside it identical across both calls"
    (tk1 == some 1 && tk2 == some 1 &&
      ghostBytes P.selfA pf1.st.mem tk1 == ghostBytes P.selfA pstEnc1.st.mem tk1 &&
      ghostBytes P.selfA pf2.st.mem tk2 == ghostBytes P.selfA pf1.st.mem tk2 &&
      ghostBytes P.selfA pf2.st.mem tk2 == ghostBytes P.selfA pstEnc1.st.mem tk2)
  IO.println s!"all checks done in {(← IO.monoMsNow) - t0} ms"

end CryptoVerification.SessionBin.RunTest
