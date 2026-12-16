/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Tests.Binary.ElfRunner
public meta import Computational.Tests.Binary.ElfRunner -- shake: keep
public import LibsignalBinary.UntrustedSpecs.Wire.ProstVarintDefs
public meta import LibsignalBinary.UntrustedSpecs.Wire.ProstVarintDefs -- shake: keep
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public meta import LibsignalBinary.Specifications.LibsignalSignalMessage -- shake: keep
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public meta import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession -- shake: keep

/-!
# Binary Known-Answer Tests for `SignalMessage::try_from` (`Program.pureMem`)

Executes the compiled `<SignalMessage as TryFrom<&[u8]>>::try_from`, `DecodeError::from`,
`DecodeError::push`, `drop_glue::<DecodeError>`, and `decode_varint_slow::<&mut &[u8]>` in the
zero-stub static `libsignal-cli.elf` binary under hook-free `Program.pureMem`,
checking that:
1. `<SignalMessage as TryFrom<&[u8]>>::try_from`'s `sret` output matches
   `SignalMessage.tryFrom protoSignalCodec` across all 61 canonical, duplicate/unknown-field,
   nested-group, fast/slow varint, length/version, and `PublicKey` test vectors;
2. Multiset heap balance holds on every call (`allocs = deallocs + result-owned buffers`) against
   the real compiled `mallocng` allocator;
3. Compaction does not change architectural state (`fastRun compactEvery = fastRun 0 = execUntilPCPureMem`);
4. Compiled `DecodeError::from`, `DecodeError::push`, and `drop_glue::<DecodeError>` match the
   72-byte `Box<Inner>` layout and free every owned block cleanly; and
5. Compiled `decode_varint_slow::<&mut &[u8]>` matches `LibsignalTripleRatchet.varintSlow` across
   all 35 boundary inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.ProtoCodecKat

open Arm64 CryptoGames CryptoGames.LibsignalSession CryptoVerification.ElfRunner

def tryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

def dropDecodeErrorSym : String :=
  "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocol"

def decodeErrorFromSym : String :=
  "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"

def decodeErrorPushSym : String :=
  "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"

def decodeVarintSlowSym : String :=
  "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"

def logFilterSym : String :=
  "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER"

def le (n : ℕ) (v : ℕ) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

def le64 (v : BitVec 64) : List (BitVec 8) := le 8 v.toNat

def hexStr (l : List (BitVec 8)) : String :=
  String.join (l.map fun b =>
    let d (n : ℕ) : Char := "0123456789abcdef".toList[n]!
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

def inputA : BitVec 64 := 0x13000000#64
def sretA  : BitVec 64 := 0x13002000#64
def kindA  : BitVec 64 := 0x13003000#64
def slotA  : BitVec 64 := 0x13003100#64
def sliceA : BitVec 64 := 0x13003200#64
def strA   : BitVec 64 := 0x13003300#64

structure Msg where
  version : BitVec 8
  key : List (BitVec 8)
  counter : BitVec 32
  previousCounter : BitVec 32
  ciphertext : List (BitVec 8)
  pqRatchet : List (BitVec 8)
  addresses : Option (List (BitVec 8))
  serialized : List (BitVec 8)
  deriving DecidableEq, Repr

def Msg.ofModel (m : SignalMessage) : Msg :=
  { version := m.messageVersion, key := m.senderRatchetKey.bytes.toList, counter := m.counter,
    previousCounter := m.previousCounter, ciphertext := m.ciphertext, pqRatchet := m.pqRatchet,
    addresses := m.addresses, serialized := m.serialized }

inductive Out where
  | ok (m : Msg)
  | err (e : SignalProtocolError)
  | aborted
  | bad (why : String)
  deriving DecidableEq, Repr

def Out.show : Out → String
  | .ok m => s!"ok v={m.version.toNat} counter={m.counter.toNat} prev={m.previousCounter.toNat} " ++
      s!"key={hexStr (m.key.take 4)}.. ct={m.ciphertext.length}B pq={m.pqRatchet.length}B " ++
      s!"addr={(m.addresses.map List.length)} ser={m.serialized.length}B"
  | .err e => s!"error {repr e}"
  | .aborted => "aborted (SIGABRT)"
  | .bad w => s!"bad: {w}"

/-- Decodes the 120-byte `Result<SignalMessage, SignalProtocolError>` `sret` at `r` and collects
its owned heap buffers. -/
def decResult (m : Memory) (r : BitVec 64) : Out × List Buf :=
  let w0 := m.read64 r
  if w0 = 0xffffffffffffffff#64 then
    let k := m.read64 (r + 8)
    let p := m.read64 (r + 16)
    let e : Option SignalProtocolError :=
      if k = 0x8000000000000002#64 then some .invalidProtobufEncoding
      else if k = 0x8000000000000003#64 then some (.ciphertextMessageTooShort p.toNat)
      else if k = 0x8000000000000004#64 then some (.legacyCiphertextVersion (p.setWidth 8))
      else if k = 0x8000000000000005#64 then some (.unrecognizedCiphertextVersion (p.setWidth 8))
      else if k = 0x8000000000000007#64 then some .noKeyTypeIdentifier
      else if k = 0x8000000000000008#64 then some (.badKeyType (p.setWidth 8))
      else if k = 0x8000000000000009#64 then some (.badKeyLength p.toNat)
      else none
    match e with
    | some e => (.err e, [])
    | none => (.bad s!"unknown error word {k.toHex}", [])
  else
    let pqCap := w0.toNat
    let pqPtr := m.read64 (r + 8)
    let pqLen := (m.read64 (r + 16)).toNat
    let ctPtr := m.read64 (r + 24)
    let ctLen := (m.read64 (r + 32)).toNat
    let serPtr := m.read64 (r + 40)
    let serLen := (m.read64 (r + 48)).toNat
    let adPtr := m.read64 (r + 88)
    let adLen := (m.read64 (r + 96)).toNat
    let msg : Msg :=
      { version := m.read8 (r + 112), key := m.readBytes (r + 56) 32,
        counter := m.read32 (r + 104), previousCounter := m.read32 (r + 108),
        ciphertext := m.readBytes ctPtr ctLen, pqRatchet := m.readBytes pqPtr pqLen,
        addresses := if adPtr = 0 then none else some (m.readBytes adPtr adLen),
        serialized := m.readBytes serPtr serLen }
    let bufs : List Buf :=
      (if pqCap = 0 then [] else [(pqPtr, pqCap, 1)]) ++
      (if ctLen = 0 then [] else [(ctPtr, ctLen, 1)]) ++
      (if serLen = 0 then [] else [(serPtr, serLen, 1)]) ++
      (if adPtr = 0 ∨ adLen = 0 then [] else [(adPtr, adLen, 1)])
    (.ok msg, bufs)

/-- Multiset heap balance: `allocs = deallocs + resBufs`. -/
def heapOk (log : RunLog Unit) (resBufs : List Buf) : Bool :=
  sameBufs log.allocs (resBufs ++ log.deallocs)

def model (bytes : List (BitVec 8)) : Out :=
  match SignalMessage.tryFrom LibsignalProtoCodec.protoSignalCodec bytes with
  | .ok m => .ok (Msg.ofModel m)
  | .error e => .err e

def Out.cls : Out → String
  | .ok _ => "ok"
  | .err .invalidProtobufEncoding => "proto"
  | .err (.ciphertextMessageTooShort _) => "short"
  | .err (.legacyCiphertextVersion _) => "legacy"
  | .err (.unrecognizedCiphertextVersion _) => "unrec"
  | .err .noKeyTypeIdentifier => "nokeytype"
  | .err (.badKeyType _) => "badkeytype"
  | .err (.badKeyLength _) => "badkeylen"
  | _ => "other"

def bs (l : List ℕ) : List (BitVec 8) := l.map (BitVec.ofNat 8)

/-- Unsigned LEB128 encoding with fuel `f`. -/
def viAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, v => if v < 128 then [v] else (v % 128 + 128) :: viAux f (v / 128)

def vi (v : ℕ) : List ℕ := viAux 20 v
def key (t w : ℕ) : List ℕ := vi (8 * t + w)
def fv (t v : ℕ) : List ℕ := key t 0 ++ vi v
def fb (t : ℕ) (b : List ℕ) : List ℕ := key t 2 ++ vi b.length ++ b
def f64 (t : ℕ) : List ℕ := key t 1 ++ [1, 2, 3, 4, 5, 6, 7, 8]
def f32 (t : ℕ) : List ℕ := key t 5 ++ [9, 10, 11, 12]
def grp (t : ℕ) (body : List ℕ) : List ℕ := key t 3 ++ body ++ key t 4

def nest (t : ℕ) : ℕ → List ℕ → List ℕ
  | 0, b => b
  | d + 1, b => grp t (nest t d b)

def macB : List ℕ := [0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7]
def wire (v : ℕ) (body : List ℕ) (mac : List ℕ := macB) : List (BitVec 8) := bs (v :: body ++ mac)

def k33 : List ℕ := 5 :: List.range' 0x40 32
def ct16 : List ℕ := List.range' 0xc0 16
def base4 : List ℕ := fb 1 k33 ++ fv 2 7 ++ fv 3 6 ++ fb 4 ct16

def modelBuilt : List (BitVec 8) :=
  let pk : PublicKey := ⟨⟨bs (List.range' 0x11 32), by simp [bs]⟩⟩
  serializeContent LibsignalProtoCodec.protoSignalCodec 4 pk 0x12345678 0xfffffffe
    (bs (List.range 40)) (bs [1, 2, 3]) (some (bs [0x0a, 0x00])) ++ bs macB

def cases : List (String × String × List (BitVec 8)) :=
  [ -- canonical
    ("canonical v4", "ok", wire 0x44 base4),
    ("canonical v3 + pq_ratchet + addresses", "ok",
      wire 0x33 (base4 ++ fb 5 [0xee, 0xef, 0xf0] ++ fb 6 [0x0a, 0x02, 0x41, 0x42])),
    ("serializeContent (model encoder) + MAC", "ok", modelBuilt),
    ("previous_counter absent: 0", "ok", wire 0x44 (fb 1 k33 ++ fv 2 7 ++ fb 4 ct16)),
    ("empty ciphertext, empty pq_ratchet / addresses present", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 0 ++ fb 4 [] ++ fb 5 [] ++ fb 6 [])),
    ("long ciphertext (2-byte length)", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 1 ++ fb 4 ((List.range 300).map (· % 256)))),
    -- duplicates and order
    ("reverse order, duplicates (last wins), shrinking duplicate", "ok",
      wire 0x44 (fb 4 (List.range 40) ++ fv 3 1 ++ fv 2 2 ++ fb 1 [6] ++ fb 6 [1, 2, 3, 4, 5] ++
        fb 5 [9, 9] ++ fb 4 [7, 7, 7] ++ fv 2 3 ++ fb 1 k33 ++ fv 3 4 ++ fb 6 [8])),
    -- unknown fields
    ("unknown fields of every wire type, nested groups", "ok",
      wire 0x44 (fv 7 300 ++ f64 8 ++ base4 ++ f32 9 ++ fb 10 [1, 2, 3] ++
        grp 11 (fv 2 99 ++ grp 12 (f32 13 ++ fb 2 [5]) ++ f64 14) ++ fv 536870911 1)),
    -- varints
    ("multi-byte varints, u32::MAX", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 0xffffffff ++ fv 3 0x80000000 ++ fb 4 ct16)),
    ("u32 field truncated (2^32 + 5, 2^64 - 1)", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 (2 ^ 32 + 5) ++ fv 3 (2 ^ 64 - 1) ++ fb 4 ct16)),
    ("non-minimal varints (key and value)", "ok",
      wire 0x44 (fb 1 k33 ++ [0x90, 0x80, 0x00] ++ [0x87, 0x80, 0x80, 0x00] ++ fb 4 ct16)),
    ("slow path: int32::merge value", "ok",
      wire 0x44 (fb 1 k33 ++ fb 4 [1] ++ key 2 0 ++ [0xac, 0x02] ++ fb 10 [0xff])),
    ("slow path: field key", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 5 ++ fb 4 [1] ++ [0xc8, 0x80, 0x80, 0x00, 0x05] ++ fb 10 [0xff])),
    ("slow path: skip_field length", "ok",
      wire 0x44 (base4 ++ key 11 2 ++ [0x81, 0x80, 0x00] ++ [0xff])),
    ("slow path: bytes::merge length", "ok",
      wire 0x44 (fb 1 k33 ++ fv 2 5 ++ key 4 2 ++ [0x81, 0x80, 0x00] ++ [0xff])),
    ("slow path: InvalidVarint (truncated counter)", "proto",
      wire 0x44 (fb 1 k33 ++ fb 4 [1] ++ key 2 0 ++ [0xff, 0xff, 0xff])),
    ("slow path: truncated key", "proto", wire 0x44 (base4 ++ [0x80, 0x80])),
    ("10-byte varint overflow in skip_field", "proto",
      wire 0x44 (fb 1 k33 ++ fb 4 [1] ++ key 7 0 ++ List.replicate 9 0xff ++ [0x02] ++ fv 7 0 ++ [0xff])),
    ("fast path: 11-byte varint (InvalidVarint)", "proto",
      wire 0x44 (base4 ++ key 2 0 ++ List.replicate 10 0xff ++ [0x01])),
    ("fast path: 10-byte varint overflow", "proto",
      wire 0x44 (base4 ++ key 2 0 ++ List.replicate 9 0xff ++ [0x02])),
    ("fast path: 10-byte varint 2^64 - 1 (u32 truncation)", "ok",
      wire 0x44 (base4 ++ key 2 0 ++ List.replicate 9 0xff ++ [0x01])),
    -- lengths
    ("ciphertext length > remaining", "proto", wire 0x44 (fb 1 k33 ++ fv 2 1 ++ key 4 2 ++ [5, 1, 2])),
    ("ciphertext length 2^63", "proto", wire 0x44 (fb 1 k33 ++ fv 2 1 ++ key 4 2 ++ vi (2 ^ 63))),
    ("unknown field length > remaining", "proto", wire 0x44 (base4 ++ key 9 2 ++ [3, 1])),
    ("ciphertext length runs into the MAC", "proto",
      wire 0x44 (fb 1 k33 ++ fv 2 1 ++ key 4 2 ++ [4, 1, 2])),
    -- wire types and tags
    ("counter with wire type 2", "proto", wire 0x44 (fb 1 k33 ++ fb 2 [1] ++ fb 4 ct16)),
    ("ratchet_key with wire type 0", "proto", wire 0x44 (fv 1 5 ++ fv 2 1 ++ fb 4 ct16)),
    ("ciphertext with wire type 3 (StartGroup)", "proto", wire 0x44 (fb 1 k33 ++ fv 2 1 ++ grp 4 [])),
    ("addresses with wire type 5", "proto", wire 0x44 (base4 ++ f32 6)),
    ("previous_counter with wire type 1", "proto", wire 0x44 (base4 ++ f64 3)),
    ("tag 0", "proto", wire 0x44 (base4 ++ [0x00, 0x00])),
    ("wire type 6", "proto", wire 0x44 (base4 ++ key 9 6)),
    ("wire type 7", "proto", wire 0x44 (base4 ++ key 9 7)),
    ("key > u32::MAX", "proto", wire 0x44 (base4 ++ vi (2 ^ 32) ++ [0])),
    ("key = u32::MAX (tag 2^29 - 1, wire type 7)", "proto", wire 0x44 (base4 ++ vi (2 ^ 32 - 1))),
    -- groups
    ("top-level EndGroup", "proto", wire 0x44 (base4 ++ key 9 4)),
    ("group end tag mismatch", "proto", wire 0x44 (base4 ++ key 9 3 ++ key 10 4)),
    ("unterminated group", "proto", wire 0x44 (base4 ++ key 9 3 ++ fv 1 1)),
    ("group nesting depth 100", "ok", wire 0x44 (base4 ++ nest 9 100 [])),
    ("group nesting depth 101", "proto", wire 0x44 (base4 ++ nest 9 101 [])),
    ("group depth 100 with a field inside", "proto", wire 0x44 (base4 ++ nest 9 100 (fv 2 1))),
    ("group depth 99 with a field inside", "ok", wire 0x44 (base4 ++ nest 9 99 (fv 2 1))),
    -- length and version
    ("length 0", "short", []),
    ("length 8", "short", bs [0x44, 1, 2, 3, 4, 5, 6, 7]),
    ("length 9 (empty protobuf: no ratchet_key)", "proto", wire 0x44 []),
    ("version byte 0x2f (legacy)", "legacy", wire 0x2f base4),
    ("version byte 0x00 (legacy)", "legacy", wire 0x00 base4),
    ("version byte 0x30 (v3)", "ok", wire 0x30 base4),
    ("version byte 0x4f (v4)", "ok", wire 0x4f base4),
    ("version byte 0x50 (unrecognized)", "unrec", wire 0x50 base4),
    ("version byte 0xff (unrecognized)", "unrec", wire 0xff base4),
    ("MAC bytes 0xff are not parsed", "ok", wire 0x44 base4 (List.replicate 8 0xff)),
    -- missing fields
    ("missing ratchet_key", "proto", wire 0x44 (fv 2 7 ++ fb 4 ct16)),
    ("missing counter", "proto", wire 0x44 (fb 1 k33 ++ fv 3 1 ++ fb 4 ct16)),
    ("missing ciphertext", "proto", wire 0x44 (fb 1 k33 ++ fv 2 7 ++ fb 5 [1])),
    -- PublicKey::deserialize
    ("key type 0x06", "badkeytype", wire 0x44 (fb 1 (6 :: List.range 32) ++ fv 2 1 ++ fb 4 ct16)),
    ("empty key", "nokeytype", wire 0x44 (fb 1 [] ++ fv 2 1 ++ fb 4 ct16)),
    ("key = type byte only", "badkeylen", wire 0x44 (fb 1 [5] ++ fv 2 1 ++ fb 4 ct16)),
    ("key 31 bytes", "badkeylen", wire 0x44 (fb 1 (5 :: List.range 31) ++ fv 2 1 ++ fb 4 ct16)),
    ("key with 3 trailing bytes (accepted)", "ok",
      wire 0x44 (fb 1 (k33 ++ [0xd1, 0xd2, 0xd3]) ++ fv 2 1 ++ fb 4 ct16)),
    -- error order
    ("protobuf error before key error", "proto", wire 0x44 (fb 1 [6] ++ fv 2 1 ++ fb 4 ct16 ++ [0])),
    ("key error before missing counter", "badkeytype", wire 0x44 (fb 1 [6] ++ fb 4 ct16)),
    ("key error before missing ciphertext", "badkeylen", wire 0x44 (fb 1 [5, 1] ++ fv 2 1)) ]

/-- Expected heap blocks of a `DecodeError` box at `e` (72-byte header plus stack buffer when `cap ≠ 0`). -/
def errBlocks (m : Memory) (e : BitVec 64) : List Buf :=
  let cap := (m.read64 e).toNat
  (e, 72, 8) :: (if cap = 0 then [] else [(m.read64 (e + 8), cap * 32, 8)])

def kindBytes (w : BitVec 64) : List (BitVec 8) :=
  le64 w ++ (List.range 40).map fun i => BitVec.ofNat 8 (0xc0 + i)

def strBytes (s : String) : List (BitVec 8) := s.toList.map fun c => BitVec.ofNat 8 c.toNat

def varintInputs : List (List ℕ) :=
  [[0x00], [0x05, 0xff], [0x7f], [0x80, 0x00], [0xac, 0x02, 0x01], [0xff, 0x7f],
    [0x80, 0x80, 0x80, 0x80, 0x01], List.replicate 9 0x80 ++ [0x01],
    List.replicate 10 0x80 ++ [0x00], List.replicate 12 0xff] ++
  ([0x00, 0x01, 0x02, 0x7f, 0x80, 0xff].map fun b => List.replicate 9 0xff ++ [b, 0x33]) ++
  ((List.range 10).map fun k => List.replicate k 0xff) ++
  ((List.range 9).map fun k => List.replicate (k + 1) 0xff ++ [0x7f, 0x55])

def invalidVarintWord : BitVec 64 := 0x8000000000000001#64

def decodeErrorKindWords : List (BitVec 64) :=
  (List.range 8).map fun i => 0x8000000000000000#64 + BitVec.ofNat 64 i

def runFuel : ℕ := 500000

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let ctx ← loadCtx
  let failures ← IO.mkRef ([] : List String)
  let check (name : String) (b : Bool) : IO Unit := do
    let line := s!"{if b then "ok  " else "FAIL"} {name}"
    IO.println line
    unless b do failures.modify (· ++ [name])
  let logFilterAddr ← ctx.sym! logFilterSym
  check "ELF image WellFormed, booted to main under Program.pureMem, and log filter is Off (0)"
    (ctx.elf.WellFormed && ctx.bootState.mem.read64 logFilterAddr == 0#64)
  let entry ← ctx.sym! tryFromSym
  let dropE ← ctx.sym! dropDecodeErrorSym
  let fromE ← ctx.sym! decodeErrorFromSym
  let pushE ← ctx.sym! decodeErrorPushSym
  let vsE   ← ctx.sym! decodeVarintSlowSym
  let setup (input : List (BitVec 8)) : PagedState :=
    let pst := ctx.bootPaged.writeBytes inputA input
    prepPagedCall ctx pst entry
      [(.x0, inputA), (.x1, BitVec.ofNat 64 input.length), (.x8, sretA)]
  let outcome (s0 : State) (log : RunLog Unit) : Out × Bool :=
    if log.sf.status == .Signaled 6#7 then (.aborted, true)
    else if !framed s0 log.sf then
      (.bad s!"did not return cleanly: pc={log.sf.pc.toHex} status={repr log.sf.status}", false)
    else
      let (o, bufs) := decResult log.sf.mem sretA
      (o, heapOk log bufs)
  let mut seen : List String := []
  let mut maxSteps := 0
  for (name, cls, input) in cases do
    let t1 ← IO.monoMsNow
    let p0 := setup input
    let log := fastRunPaged ctx runFuel retAddr p0
    let (ob, heap) := outcome p0.st log
    let om := model input
    maxSteps := max maxSteps log.steps
    seen := seen ++ log.tags
    let line := s!"     [{name}] {log.steps} steps, {(← IO.monoMsNow) - t1} ms; binary: {ob.show}; " ++
      s!"model: {om.show}; pushes {log.pushes}"
    IO.println line
    check s!"[{name}] model class = {cls}" (om.cls == cls)
    check s!"[{name}] binary = model" (ob == om)
    check s!"[{name}] heap discipline" heap
    if cls == "ok" then
      check s!"[{name}] serialized = input" (match ob with | .ok m => m.serialized == input | _ => false)
  for t in ["varint_slow", "decode_error", "push", "alloc", "dealloc"] do
    check s!"compiled code path `{t}` exercised" (seen.contains t)
  -- Cross-check `fastRunPaged` against uncompacted reference `execUntilPCPureMem`.
  let obs (sf : State) : String :=
    s!"{sf.pc.toHex} {repr sf.status} {sf.sp.toHex} {(sf.readReg64 .x0).toHex} " ++
    s!"{(sf.readReg64 .x19).toHex} {hexStr (sf.mem.readBytes sretA 120)}"
  for name in ["canonical v4", "slow path: InvalidVarint (truncated counter)"] do
    match cases.find? (·.1 == name) with
    | none => check s!"[cross-check {name}] case exists" false
    | some (_, _, input) =>
      let t1 ← IO.monoMsNow
      let p0 := setup input
      let a := fastRunPaged ctx runFuel retAddr p0
      let b := execUntilPCPureMem runFuel retAddr p0.st
      check s!"[cross-check {name}] fastRunPaged = execUntilPCPureMem ({(← IO.monoMsNow) - t1} ms)"
        (obs a.sf == obs b)
  -- Execute real compiled `DecodeError::from`, `DecodeError::push`, and `drop_glue::<DecodeError>`
  let msg := strBytes "SignalMessage"
  let fld := strBytes "counter"
  let pstStr := (ctx.bootPaged.writeBytes strA msg).writeBytes (strA + 0x100) fld
  for w in decodeErrorKindWords do
    let pFrom := prepPagedCall ctx (pstStr.writeBytes kindA (kindBytes w)) fromE [(.x0, kindA)]
    let l1 := fastRunPaged ctx 50000 retAddr pFrom
    let s1 := l1.sf
    let e := s1.readReg64 .x0
    check s!"[from {w.toHex}] returns (sp, callee-saved kept), x0 = e ≠ 0, 8-aligned, header (0, 8, 0), kind word at e+24, outstanding = [(e, 72, 8)]"
      (framed pFrom.st s1 && e != 0 && e.toNat % 8 == 0 && s1.mem.read64 e == 0 &&
        s1.mem.read64 (e + 8) == 8 && s1.mem.read64 (e + 16) == 0 && s1.mem.read64 (e + 24) == w &&
        sameBufs l1.allocs ([(e, 72, 8)] ++ l1.deallocs))
    let mut totAllocs : List Buf := l1.allocs
    let mut totDeallocs : List Buf := l1.deallocs
    let mut states : List PagedState := [l1.pst]
    let mut caps : List ℕ := []
    let mut okPush := true
    let mut curPst := l1.pst
    for n in [0:5] do
      let p0 := prepPagedCall ctx (curPst.write64 slotA e) pushE
        [(.x0, slotA), (.x1, strA), (.x2, BitVec.ofNat 64 msg.length),
         (.x3, strA + 0x100), (.x4, BitVec.ofNat 64 fld.length)]
      let pl := fastRunPaged ctx 50000 retAddr p0
      let p1 := pl.sf
      totAllocs := totAllocs ++ pl.allocs
      totDeallocs := totDeallocs ++ pl.deallocs
      let cap := (p1.mem.read64 e).toNat
      caps := caps ++ [cap]
      okPush := okPush && framed p0.st p1 && p1.mem.read64 slotA == e &&
        p1.mem.read64 (e + 16) == BitVec.ofNat 64 (n + 1) && decide (n + 1 ≤ cap) &&
        p1.mem.read64 (e + 24) == w && sameBufs totAllocs (errBlocks p1.mem e ++ totDeallocs)
      states := states ++ [pl.pst]
      curPst := pl.pst
    check s!"[from {w.toHex}] 5 pushes: each returns (frame kept), slot = e, len = n + 1 ≤ cap, kind kept, outstanding = box + buffer; caps {caps}"
      (okPush && caps == [4, 4, 4, 4, 8])
    for n in [0, 1, 4, 5] do
      let pn := (states[n]?).getD l1.pst
      let blocks := errBlocks pn.st.mem e
      let d0 := prepPagedCall ctx pn dropE [(.x0, e)]
      let dl := fastRunPaged ctx 50000 retAddr d0
      check s!"[from {w.toHex}, {n} pushes] compiled drop_glue frees exactly the {blocks.length} outstanding blocks"
        (framed d0.st dl.sf && sameBufs dl.deallocs blocks && dl.allocs.isEmpty)
  -- Differentially test compiled `decode_varint_slow::<&mut &[u8]>` against `varintSlow`
  let mut nDiff := 0
  let mut nOk := 0
  for l in varintInputs do
    let input := bs l
    let pstIn := (((pstStr.writeBytes inputA input).write64 sliceA inputA).write64 (sliceA + 8)
      (BitVec.ofNat 64 input.length)).write64 slotA sliceA
    let a0 := prepPagedCall ctx pstIn vsE [(.x0, slotA)]
    let al := fastRunPaged ctx 50000 retAddr a0
    let a1 := al.sf
    let advanced (k : ℕ) : Bool :=
      a1.mem.read64 sliceA == inputA + BitVec.ofNat 64 k &&
        a1.mem.read64 (sliceA + 8) == BitVec.ofNat 64 (input.length - k)
    let modelOk : Bool :=
      match LibsignalTripleRatchet.varintSlow input with
      | some (v, k) =>
        a1.readReg64 .x0 == 0 && a1.readReg64 .x1 == v && advanced k &&
          al.allocs.isEmpty && al.deallocs.isEmpty
      | none =>
        let e := a1.readReg64 .x1
        a1.readReg64 .x0 == 1 && a1.mem.read64 (e + 24) == invalidVarintWord &&
          advanced (min 10 input.length) && sameBufs al.allocs ([(e, 72, 8)] ++ al.deallocs)
    if a1.readReg64 .x0 == 0 then nOk := nOk + 1
    unless framed a0.st a1 && modelOk do
      nDiff := nDiff + 1
      IO.println s!"     [varint {hexStr input}] status={repr a1.status} x0={(a1.readReg64 .x0).toHex} x1={(a1.readReg64 .x1).toHex} modelOk={modelOk}"
  check s!"compiled decode_varint_slow::<&mut &[u8]> = varintSlow on {varintInputs.length} inputs ({nOk} Ok, {varintInputs.length - nOk} Err)"
    (nDiff == 0)
  IO.println s!"{cases.length} cases, max {maxSteps} steps, all checks done in {(← IO.monoMsNow) - t0} ms"
  let fs ← failures.get
  unless fs.isEmpty do throw (IO.userError s!"{fs.length} FAILED: {fs}")

end CryptoVerification.ProtoCodecKat
