/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import LibsignalBinary.UntrustedSpecs.SpqrV1.GF16Field
public import LibsignalBinary.Specifications.LibsignalAesCbc
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly

/-!
# SPQR V1 Synchronization: Erasure, Braid, Codec, and Coin Definitions

**Checked by Lean.** Pure specification definitions extracted from
`LibsignalBinary.Proofs.SpqrV1Sync.{ErasureDefs, InSyncCalib, InSyncEpoch, InSyncParty,
Codec.Msg, Codec.StatesPb, CoinBridge, RunTight}`:
* Polynomial erasure-code invariants (`Erasure.EncInv`, `Erasure.DecInv`, `msgPoly`, `chunkData`)
* Phase-1 and full-epoch braid synchronization invariants (`InSync.InSync1`, `Braid.InSyncE`,
  `Braid.InSync`, `Braid.Coins`, `Braid.Party`, `Braid.CoinStep`, `Braid.nextCoins`, `Braid.RunT`)
* Uniform coin bijections (`Braid.coinEquiv`, `Braid.encRandOf`)
* Wire-message and protobuf-conversion predicates (`Codec.payloadBytes`, `Codec.UcOk.*`,
  `Codec.ChOk.*`).
-/

public section

set_option autoImplicit false

/-! ## Erasure Code Definitions (`Erasure`) -/

namespace CryptoVerification.SpqrV1Sync.Erasure

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.GF16Field
open Polynomial

/-- Evaluates a coefficient list as a polynomial `∑ k, C cs[k] * X ^ k` over `GF16`. -/
@[expose] noncomputable def polyOf (cs : List GF16) : GF16[X] :=
  ∑ k ∈ Finset.range cs.length, C (cs.getD k GF16.ZERO) * X ^ k

/-- Evaluation node `k` of the erasure code: `GF16.new (BitVec.ofNat 16 k)`. -/
@[expose] def idxPt (k : Nat) : GF16 :=
  GF16.new (BitVec.ofNat 16 k)

/-- The `i`-th big-endian `u16` word of `msg` as an element of `GF16`. -/
@[expose] def msgVal (msg : List (BitVec 8)) (i : Nat) : GF16 :=
  GF16.new (((msg.getD (2 * i) 0#8).zeroExtend 16 <<< 8) + (msg.getD (2 * i + 1) 0#8).zeroExtend 16)

/-- Number of interpolation points required for lane `j` on an `len`-byte message. -/
@[expose] def needed (len j : Nat) : Nat :=
  if j < len / 2 % 16 then len / 2 / 16 + 1 else len / 2 / 16

/-- Lane `j` polynomial: Lagrange interpolant through `(idxPt k, msgVal msg (16 * k + j))` for
`k < needed msg.length j`. -/
@[expose] noncomputable def msgPoly (msg : List (BitVec 8)) (j : Nat) : GF16[X] :=
  Lagrange.interpolate (Finset.range (needed msg.length j)) idxPt (fun k => msgVal msg (16 * k + j))

/-- Evaluation of lane `j` polynomial at chunk index `idx`. -/
@[expose] noncomputable def chunkVal (msg : List (BitVec 8)) (idx : BitVec 16) (j : Nat) : GF16 :=
  (msgPoly msg j).eval (idxPt idx.toNat)

/-- The 32 big-endian payload bytes of honest chunk `idx`. -/
@[expose] noncomputable def chunkData (msg : List (BitVec 8)) (idx : BitVec 16) : List.Vector (BitVec 8) 32 :=
  List.Vector.ofFn fun b : Fin 32 =>
    let v := (chunkVal msg idx (b.val / 2)).value
    if b.val % 2 = 0 then (v >>> 8).setWidth 8 else v.setWidth 8

/-- Initial `Points` layout of `PolyEncoder` striped across the 16 lanes. -/
@[expose] def msgPoints (msg : List (BitVec 8)) : List Point :=
  (List.range 16).map fun j =>
    ⟨(List.range (needed msg.length j)).map fun k => msgVal msg (16 * k + j)⟩

/-- Reachable encoder invariant for `msg`: either the initial `Points` layout or the 16
interpolated polynomials. -/
@[expose] def EncInv (msg : List (BitVec 8)) (e : PolyEncoder) : Prop :=
  e.s = .points (msgPoints msg) ∨
  ∃ polys : List Poly, e.s = .polys polys ∧ polys.length = 16 ∧
    ∀ j (h : j < polys.length), polys[j].coefficients.length = needed msg.length j ∧
      polyOf polys[j].coefficients = msgPoly msg j

/-- Reachable decoder invariant after adding honest chunks of `msg` with index set `S`: 16
strictly `x`-sorted point sets lying on `msgPoly msg j` at nodes in `S`, each of cardinality at
least `min S.card (needed msg.length j)`. -/
structure DecInv (msg : List (BitVec 8)) (S : Finset Nat) (dec : PolyDecoder) : Prop where
  ptsNeeded : dec.ptsNeeded = msg.length / 2
  notComplete : dec.isComplete = false
  len : dec.pts.length = 16
  sorted : ∀ j (h : j < dec.pts.length),
    (dec.pts[j].vec.map fun pt => pt.x.value.toNat).Pairwise (· < ·)
  onPoly : ∀ j (h : j < dec.pts.length), ∀ pt ∈ dec.pts[j].vec, pt.y = (msgPoly msg j).eval pt.x
  atNode : ∀ j (h : j < dec.pts.length), ∀ pt ∈ dec.pts[j].vec,
    ∃ c ∈ S, c < 2 ^ 16 ∧ pt.x = idxPt c
  enough : ∀ j (h : j < dec.pts.length), min S.card (needed msg.length j) ≤ dec.pts[j].vec.length

end CryptoVerification.SpqrV1Sync.Erasure

/-! ## Phase-1 Braid Definitions (`InSync`) -/

namespace CryptoVerification.SpqrV1Sync.InSync

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.Erasure
open CryptoGames.LibsignalSession (ShaCompress)

/-- Decoded braid state of `spqrV1`. -/
abbrev St (F : ShaCompress) := States spqrPolyApi (spqrAuthApi F)

/-- Decoded wire message of `spqrV1`. -/
abbrev Msg := Message spqrPolyApi

/-- 64-byte ML-KEM key-generation seed drawn by the EK side in `.keysUnsampled`. -/
abbrev Seed := List.Vector (BitVec 8) 64

/-- ML-KEM public header derived from `s`. -/
@[expose] def hdrOf (K : MlKem) (s : Seed) : Bytes := (K.fromSeed s).1.toList

/-- ML-KEM encapsulation key derived from `s`. -/
@[expose] def ekOf (K : MlKem) (s : Seed) : Bytes := (K.fromSeed s).2.1.toList

/-- ML-KEM decapsulation key derived from `s`. -/
@[expose] def dkOf (K : MlKem) (s : Seed) : Bytes := (K.fromSeed s).2.2.toList

/-- 96-byte authenticated header payload `hdrOf K s ++ auth.macHdrUnchecked F e (hdrOf K s)`. -/
@[expose] def hdrMsg (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed) : Bytes :=
  hdrOf K s ++ auth.macHdrUnchecked F e (hdrOf K s)

/-- Well-formedness of an `Authenticator` (32-byte MAC key). -/
@[expose] def AuthWf (auth : Authenticator) : Prop := auth.macKey.length = 32

/-- Initial `PolyDecoder` state returned by `PolyDecoder.new len` for even `len`. -/
@[expose] def freshDec (len : Nat) : PolyDecoder :=
  { ptsNeeded := len / 2, pts := List.replicate 16 SortedSetPt.new, isComplete := false }

/-- Honest `.hdr` chunk `idx` of `hdrMsg` at epoch `e`. -/
@[expose] noncomputable def hdrChunkMsg (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (s : Seed) (idx : BitVec 16) : Msg where
  epoch := e
  payload := .hdr (spqrPolyApi.mkChunk idx (Erasure.chunkData (hdrMsg F K e auth s) idx))

/-- EK-side state invariant in phase 1 (`none` = `.keysUnsampled`, `some s` = `.keysSampled`). -/
@[expose] def XShape (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) :
    Option Seed → St F → Prop
  | none, x => x = .keysUnsampled { uc := { epoch := e, auth := auth } }
  | some s, x => ∃ enc : PolyEncoder, EncInv (hdrMsg F K e auth s) enc ∧
      x = .keysSampled { uc := { epoch := e, auth := auth, ek := ekOf K s, dk := dkOf K s },
                         sending_hdr := enc }

/-- CT-side state invariant in phase 1 (`3 = needed 96 0` distinct chunks decode `hdrMsg`). -/
@[expose] def YShape (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) :
    Option Seed → St F → Prop
  | none, y =>
      y = .noHeaderReceived { uc := { epoch := e, auth := auth }, receiving_hdr := freshDec 96 }
  | some s, y =>
      (∃ (S : Finset Nat) (dec : PolyDecoder), DecInv (hdrMsg F K e auth s) S dec ∧ S.card < 3 ∧
        y = .noHeaderReceived { uc := { epoch := e, auth := auth }, receiving_hdr := dec }) ∨
      y = .headerReceived { uc := { epoch := e, auth := auth, hdr := hdrOf K s },
                            receiving_ek := freshDec 1152 }

/-- Valid phase-1 messages in flight toward `Y_e`: earlier-epoch messages or honest `.hdr` chunks. -/
@[expose] def ToYOk (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (seed? : Option Seed)
    (m : Msg) : Prop :=
  m.epoch < e ∨
  ∃ s, seed? = some s ∧ ∃ idx : BitVec 16, m = hdrChunkMsg F K e auth s idx

/-- Valid phase-1 messages in flight toward `X_e`: earlier-epoch messages or `.none` at epoch `e`. -/
@[expose] def ToXOk (e : Epoch) (m : Msg) : Prop :=
  m.epoch < e ∨ m = { epoch := e, payload := .none }

/-- Phase-1 synchronization invariant at epoch `e` with shared `auth` and optional seed `seed?`. -/
structure InSync1 (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (seed? : Option Seed) (x y : St F) (toY toX : List Msg) : Prop where
  hauth : AuthWf auth
  hx : XShape F K e auth seed? x
  hy : YShape F K e auth seed? y
  htoY : ∀ m ∈ toY, ToYOk F K e auth seed? m
  htoX : ∀ m ∈ toX, ToXOk e m

end CryptoVerification.SpqrV1Sync.InSync

/-! ## Full-Epoch Braid, Party, Coin, and Run Definitions (`Braid`) -/

namespace CryptoVerification.SpqrV1Sync.Braid

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.Erasure
open CryptoVerification.SpqrV1Sync.InSync
open CryptoGames.LibsignalSession (ShaCompress)

/-- 32-byte encapsulation randomness drawn by `Y_e` when sending from `.headerReceived`. -/
abbrev EncRand := List.Vector (BitVec 8) 32

/-- Ghost coins drawn so far in epoch `e`: none, `X_e`'s seed `s`, or both `s` and `Y_e`'s `r`. -/
inductive Coins where
  | init
  | seed (s : Seed)
  | both (s : Seed) (r : EncRand)

@[expose] def Coins.seed? : Coins → Option Seed
  | .init => none
  | .seed s => some s
  | .both s _ => some s

/-- Raw `K.encaps1` result on `hdrOf K s` and `r`. -/
@[expose] def encOf (K : MlKem) (s : Seed) (r : EncRand) :
    Option (List.Vector (BitVec 8) 960 × List.Vector (BitVec 8) 2080 × List.Vector (BitVec 8) 32) :=
  K.encaps1 (hdrOf K s) r

/-- First ciphertext `ct1` (960 bytes when `encaps1` succeeds). -/
@[expose] def ct1Of (K : MlKem) (s : Seed) (r : EncRand) : Bytes :=
  ((encOf K s r).map fun t => t.1.toList).getD []

/-- Encapsulation state `es` (2080 bytes when `encaps1` succeeds). -/
@[expose] def esOf (K : MlKem) (s : Seed) (r : EncRand) : Bytes :=
  ((encOf K s r).map fun t => t.2.1.toList).getD []

/-- Raw 32-byte ML-KEM shared secret output by `encaps1`. -/
@[expose] def ss0Of (K : MlKem) (s : Seed) (r : EncRand) : Bytes :=
  ((encOf K s r).map fun t => t.2.2.toList).getD []

/-- Second ciphertext `ct2` produced by `encaps2` on `ekOf K s` and `esOf K s r`. -/
@[expose] def ct2Of (K : MlKem) (s : Seed) (r : EncRand) : Bytes :=
  match encaps2 K (ekOf K s) (esOf K s r) with
  | .ok ct2 => ct2
  | .error _ => []

/-- 8-byte big-endian encoding of a 64-bit integer. -/
@[expose] def be64 (v : BitVec 64) : Bytes :=
  [ v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
    v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb'  8 8, v.extractLsb'  0 8 ]

/-- 32-byte HKDF epoch secret derived from `ss0Of K s r` at epoch `e`. -/
@[expose] def secOf (F : ShaCompress) (K : MlKem) (e : Epoch) (s : Seed) (r : EncRand) : Bytes :=
  hkdfToVecUnchecked F (List.replicate 32 0#8) (ss0Of K s r) (sckaKeyInfoPrefix ++ be64 e) 32

/-- Updated authenticator `auth.update F e (secOf F K e s r)` after epoch `e`. -/
@[expose] def authNext (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) : Authenticator :=
  auth.update F e (secOf F K e s r)

/-- 160-byte authenticated `ct2` payload `ct2Of K s r ++ auth'.macCtUnchecked F e (ct1 ‖ ct2)`. -/
@[expose] def c2Msg (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) : Bytes :=
  ct2Of K s r ++ (authNext F K e auth s r).macCtUnchecked F e (ct1Of K s r ++ ct2Of K s r)

/-- Honest chunk `idx` of `msg` at epoch `e` wrapped in payload constructor `pl`. -/
@[expose] noncomputable def chunkMsg (pl : spqrPolyApi.Chunk → MessagePayload spqrPolyApi) (e : Epoch)
    (msg : Bytes) (idx : BitVec 16) : Msg where
  epoch := e
  payload := pl (spqrPolyApi.mkChunk idx (Erasure.chunkData msg idx))

@[expose] def noneMsg (e : Epoch) : Msg := { epoch := e, payload := .none }

/-- `Ct1Ack true` message at epoch `e`. -/
@[expose] def ackMsg (e : Epoch) : Msg := { epoch := e, payload := .ct1Ack true }

/-- `encaps2` succeeds on `(ekOf K s, esOf K s r)` and `decaps` recovers `ss0Of K s r`. -/
@[expose] def DecapsRecovers (K : MlKem) (s : Seed) (r : EncRand) : Prop :=
  ∃ ct2, encaps2 K (ekOf K s) (esOf K s r) = .ok ct2 ∧
    decaps K (dkOf K s) (ct1Of K s r) ct2 = .ok (ss0Of K s r)

/-- Per-epoch ML-KEM correctness predicates for keygen seed `s` and encapsulation randomness `r`. -/
structure KemOk (K : MlKem) (s : Seed) (r : EncRand) : Prop where
  /-- `encaps1` succeeds on `(hdrOf K s, r)`. -/
  encaps1_ok : encOf K s r ≠ none
  /-- `ekOf K s` passes `ek_matches_header` against `hdrOf K s`. -/
  ek_matches : ek_matches_header K (ekOf K s) (hdrOf K s) = true
  /-- `encaps2` succeeds and `decaps` recovers `ss0Of K s r`. -/
  decaps_ok : DecapsRecovers K s r

/-- `X_e` in `.headerSent`: sending `ek` chunks and decoding `ct1`. -/
@[expose] def XHS (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (x : St F) : Prop :=
  ∃ (enc : PolyEncoder) (S : Finset Nat) (dec : PolyDecoder),
    EncInv (ekOf K s) enc ∧ DecInv (ct1Of K s r) S dec ∧ S.card < 30 ∧
    x = .headerSent { uc := { epoch := e, auth := auth, dk := dkOf K s },
                      sending_ek := enc, receiving_ct1 := dec }

/-- `X_e` in `.ct1Received`: `ct1` decoded, sending `ek` chunks as `.ekCt1Ack`. -/
@[expose] def XC1R (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (x : St F) : Prop :=
  ∃ enc : PolyEncoder, EncInv (ekOf K s) enc ∧
    x = .ct1Received { uc := { epoch := e, auth := auth, dk := dkOf K s, ct1 := ct1Of K s r },
                       sending_ek := enc }

/-- `X_e` in `.ekSentCt1Received`: decoding the 160-byte `c2Msg` (`5 = needed 160 0`). -/
@[expose] def XESCR (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (x : St F) : Prop :=
  ∃ (S : Finset Nat) (dec : PolyDecoder), DecInv (c2Msg F K e auth s r) S dec ∧ S.card < 5 ∧
    x = .ekSentCt1Received { uc := { epoch := e, auth := auth, dk := dkOf K s,
                                     ct1 := ct1Of K s r },
                             receiving_ct2 := dec }

/-- `X_e` already advanced to `.noHeaderReceived` at `e + 1` with `authNext`. -/
@[expose] def XLag (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (x : St F) : Prop :=
  x = .noHeaderReceived { uc := { epoch := e + 1#64, auth := authNext F K e auth s r },
                          receiving_hdr := freshDec 96 }

/-- Reachable EK-side state shape indexed by `Coins`. -/
@[expose] def XShapeE (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) :
    Coins → St F → Prop
  | .init, x => XShape F K e auth none x
  | .seed s, x => XShape F K e auth (some s) x
  | .both s r, x => XShape F K e auth (some s) x ∨ XHS F K e auth s r x ∨
      XC1R F K e auth s r x ∨ XESCR F K e auth s r x ∨ XLag F K e auth s r x

/-- `Y_e` in `.ct1Sampled`: sending `ct1` and decoding `ek` (`36 = needed 1152 0`). -/
@[expose] def YC1S (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (y : St F) : Prop :=
  ∃ (enc : PolyEncoder) (S : Finset Nat) (dec : PolyDecoder),
    EncInv (ct1Of K s r) enc ∧ DecInv (ekOf K s) S dec ∧ S.card < 36 ∧
    y = .ct1Sampled { uc := { epoch := e, auth := authNext F K e auth s r, hdr := hdrOf K s,
                              es := esOf K s r, ct1 := ct1Of K s r },
                      sending_ct1 := enc, receiving_ek := dec }

/-- `Y_e` in `.ekReceivedCt1Sampled`: `ek` decoded, `ct1` unacknowledged. -/
@[expose] def YEkR (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (y : St F) : Prop :=
  ∃ enc : PolyEncoder, EncInv (ct1Of K s r) enc ∧
    y = .ekReceivedCt1Sampled { uc := { epoch := e, auth := authNext F K e auth s r,
                                        es := esOf K s r, ek := ekOf K s, ct1 := ct1Of K s r },
                                sending_ct1 := enc }

/-- `Y_e` in `.ct1Acknowledged`: `ct1` acknowledged, decoding `ek`. -/
@[expose] def YC1A (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (y : St F) : Prop :=
  ∃ (S : Finset Nat) (dec : PolyDecoder), DecInv (ekOf K s) S dec ∧ S.card < 36 ∧
    y = .ct1Acknowledged { uc := { epoch := e, auth := authNext F K e auth s r,
                                   hdr := hdrOf K s, es := esOf K s r, ct1 := ct1Of K s r },
                           receiving_ek := dec }

/-- `Y_e` in `.ct2Sampled`: sending `c2Msg` chunks until an epoch-`(e + 1)` message arrives. -/
@[expose] def YC2S (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed)
    (r : EncRand) (y : St F) : Prop :=
  ∃ enc : PolyEncoder, EncInv (c2Msg F K e auth s r) enc ∧
    y = .ct2Sampled { uc := { epoch := e, auth := authNext F K e auth s r },
                      sending_ct2 := enc }

/-- Reachable CT-side state shape indexed by `Coins`. -/
@[expose] def YShapeE (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) :
    Coins → St F → Prop
  | .init, y => YShape F K e auth none y
  | .seed s, y => YShape F K e auth (some s) y
  | .both s r, y => YC1S F K e auth s r y ∨ YEkR F K e auth s r y ∨ YC1A F K e auth s r y ∨
      YC2S F K e auth s r y

/-- Honest messages in flight toward `Y_e` under ghost coins `c`. -/
@[expose] def ToYOkE (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (c : Coins)
    (m : Msg) : Prop :=
  m.epoch < e ∨
  (∃ s, c.seed? = some s ∧ ∃ idx, m = hdrChunkMsg F K e auth s idx) ∨
  (∃ s r, c = .both s r ∧
    ((∃ idx, m = chunkMsg .ek e (ekOf K s) idx) ∨
     (∃ idx, m = chunkMsg .ekCt1Ack e (ekOf K s) idx) ∨ m = ackMsg e)) ∨
  m = noneMsg (e + 1#64)

/-- Honest messages in flight toward `X_e` under ghost coins `c`. -/
@[expose] def ToXOkE (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (c : Coins)
    (m : Msg) : Prop :=
  m.epoch < e ∨ m = noneMsg e ∨
  ∃ s r, c = .both s r ∧
    ((∃ idx, m = chunkMsg .ct1 e (ct1Of K s r) idx) ∨
     (∃ idx, m = chunkMsg .ct2 e (c2Msg F K e auth s r) idx))

/-- Full-epoch synchronization invariant at epoch `e` with `X` on the EK side and `Y` on the
CT side. -/
structure InSyncE (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (c : Coins)
    (x y : St F) (toY toX : List Msg) : Prop where
  /-- Epoch non-overflow bound (`recv_ct2` and `recv_next_epoch` guard `e ≠ allOnes`). -/
  hepoch : e.toNat + 1 < 2 ^ 64
  hauth : AuthWf auth
  hx : XShapeE F K e auth c x
  hy : YShapeE F K e auth c y
  /-- Drawn coins satisfy `KemOk`. -/
  hkem : ∀ s r, c = .both s r → KemOk K s r
  /-- Causality: `X` reaches `XESCR`/`XLag` or sees a `.ct2` chunk only after `Y` reaches `YC2S`. -/
  hcausal : ∀ s r, c = .both s r →
    (XESCR F K e auth s r x ∨ XLag F K e auth s r x ∨
      ∃ idx, chunkMsg .ct2 e (c2Msg F K e auth s r) idx ∈ toX) →
    YC2S F K e auth s r y
  /-- `noneMsg (e + 1)` is in flight toward `Y` only after `X` reaches `XLag`. -/
  hlag : noneMsg (e + 1#64) ∈ toY → ∃ s r, c = .both s r ∧ XLag F K e auth s r x
  htoY : ∀ m ∈ toY, ToYOkE F K e auth c m
  htoX : ∀ m ∈ toX, ToXOkE F K e auth c m

/-- Identifier for the two protocol parties. -/
inductive Party where
  | a
  | b
  deriving DecidableEq

/-- Designates the EK side at epoch `e` (`Party.a` at odd epochs, `Party.b` at even epochs). -/
@[expose] def ekSide (e : Epoch) : Party := if e.toNat % 2 = 1 then .a else .b

/-- Two-party synchronization invariant orienting `(stA, stB)` into `(X, Y)` via `ekSide e`. -/
@[expose] def InSync (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (c : Coins)
    (stA stB : St F) (toA toB : List Msg) : Prop :=
  match ekSide e with
  | .a => InSyncE F K e auth c stA stB toB toA
  | .b => InSyncE F K e auth c stB stA toA toB

/-- Relational coin transition and optional `EpochSecret` output of a single braid send. -/
@[expose] def CoinStep (F : ShaCompress) (K : MlKem) (e : Epoch) (tape : Bytes) (c c' : Coins)
    (key : Option EpochSecret) : Prop :=
  (c' = c ∧ key = none) ∨
  (c = .init ∧ key = none ∧ ∃ s : Seed, s.toList = tape.take 64 ∧ c' = .seed s) ∨
  (∃ s r, c = .seed s ∧ r.toList = tape.take 32 ∧ c' = .both s r ∧
    key = some { epoch := e, secret := secOf F K e s r })

/-- Possible key outputs of a braid receive at epoch `e`: `none` or `some (e, secOf F K e s r)`. -/
@[expose] def RecvKey (F : ShaCompress) (K : MlKem) (e : Epoch) (c : Coins) (key : Option EpochSecret) :
    Prop :=
  key = none ∨ ∃ s r, c = .both s r ∧ key = some { epoch := e, secret := secOf F K e s r }

/-- Deterministic ghost-coin transition of a braid send from state `st` on `tape`. -/
@[expose] def nextCoins (F : ShaCompress) (c : Coins) (st : St F) (tape : Bytes) : Coins :=
  match c, st with
  | .init, .keysUnsampled _ =>
    if h : (tape.take 64).length = 64 then .seed ⟨tape.take 64, h⟩ else .init
  | .seed s, .headerReceived _ =>
    if h : (tape.take 32).length = 32 then .both s ⟨tape.take 32, h⟩ else .seed s
  | c, _ => c

/-- Predicate characterizing the unique send step that draws encapsulation coins: `c = .seed s`
and `st` is `.headerReceived`. -/
@[expose] def DrawsEnc (F : ShaCompress) (c : Coins) (st : St F) (s : Seed) : Prop :=
  c = .seed s ∧ ∃ hr, st = .headerReceived hr

/-- Honest two-party braid runs requiring `KemOk` only at `DrawsEnc` steps. -/
inductive RunT (F : ShaCompress) (K : MlKem) (authKey : Bytes) :
    Epoch → Authenticator → Coins → St F → St F → List Msg → List Msg → Prop
  | init (stA stB : St F)
      (hA : States.init_a spqrPolyApi (spqrAuthApi F) authKey = .ok stA)
      (hB : States.init_b spqrPolyApi (spqrAuthApi F) authKey = .ok stB) :
      RunT F K authKey 1#64 (Authenticator.new F authKey 1#64) .init stA stB [] []
  | sendA {e : Epoch} {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
      (hr : RunT F K authKey e auth c stA stB toA toB) (tape : Bytes) (htape : 64 ≤ tape.length)
      (hkem : ekSide e = .b → ∀ (s : Seed) (r : EncRand), DrawsEnc F c stA s →
        r.toList = tape.take 32 → KemOk K s r)
      (m : Msg) (key : Option EpochSecret) (stA' : St F) (tape' : Bytes)
      (hsend : stA.send K tape = .ok ({ msg := m, key := key, state := stA' }, tape')) :
      RunT F K authKey e auth (nextCoins F c stA tape) stA' stB toA (toB ++ [m])
  | sendB {e : Epoch} {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
      (hr : RunT F K authKey e auth c stA stB toA toB) (tape : Bytes) (htape : 64 ≤ tape.length)
      (hkem : ekSide e = .a → ∀ (s : Seed) (r : EncRand), DrawsEnc F c stB s →
        r.toList = tape.take 32 → KemOk K s r)
      (m : Msg) (key : Option EpochSecret) (stB' : St F) (tape' : Bytes)
      (hsend : stB.send K tape = .ok ({ msg := m, key := key, state := stB' }, tape')) :
      RunT F K authKey e auth (nextCoins F c stB tape) stA stB' (toA ++ [m]) toB
  | recvA {e : Epoch} {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
      (hr : RunT F K authKey e auth c stA stB toA toB) (m : Msg) (hm : m ∈ toA)
      (hne : m ≠ noneMsg (e + 1#64)) (key : Option EpochSecret) (stA' : St F)
      (hrecv : stA.recv K m = .ok { key := key, state := stA' }) :
      RunT F K authKey e auth c stA' stB toA toB
  | recvB {e : Epoch} {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
      (hr : RunT F K authKey e auth c stA stB toA toB) (m : Msg) (hm : m ∈ toB)
      (hne : m ≠ noneMsg (e + 1#64)) (key : Option EpochSecret) (stB' : St F)
      (hrecv : stB.recv K m = .ok { key := key, state := stB' }) :
      RunT F K authKey e auth c stA stB' toA toB
  | advanceA {e : Epoch} {auth : Authenticator} {s : Seed} {r : EncRand} {stA stB : St F}
      {toA toB : List Msg} (hr : RunT F K authKey e auth (.both s r) stA stB toA toB)
      (hm : noneMsg (e + 1#64) ∈ toA) (hnext : e.toNat + 2 < 2 ^ 64) (stA' : St F)
      (hrecv : stA.recv K (noneMsg (e + 1#64)) = .ok { key := none, state := stA' }) :
      RunT F K authKey (e + 1#64) (authNext F K e auth s r) .init stA' stB toA toB
  | advanceB {e : Epoch} {auth : Authenticator} {s : Seed} {r : EncRand} {stA stB : St F}
      {toA toB : List Msg} (hr : RunT F K authKey e auth (.both s r) stA stB toA toB)
      (hm : noneMsg (e + 1#64) ∈ toB) (hnext : e.toNat + 2 < 2 ^ 64) (stB' : St F)
      (hrecv : stB.recv K (noneMsg (e + 1#64)) = .ok { key := none, state := stB' }) :
      RunT F K authKey (e + 1#64) (authNext F K e auth s r) .init stA stB' toA toB

/-! ### Uniform Coin Bijection Definitions (`coinEquiv`, `encRandOf`) -/

@[expose] def fromLEList : (bs : List (BitVec 8)) → BitVec (8 * bs.length)
  | [] => 0#0
  | b :: bs => ((fromLEList bs ++ b).cast (by simp; omega))

@[expose] def coinVec (r : BitVec 512) : Seed := ⟨coinBytes r, coinBytes_length r⟩

@[expose] def coinVecInv (v : Seed) : BitVec 512 :=
  (fromLEList v.toList).cast (by simp)

private theorem toLEBytes_injective_aux (n : ℕ) :
    Function.Injective (fun x : BitVec (8 * n) => LibsignalAesCbc.toLEBytes n x) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hb : i % 8 < 8 := by omega
  have hget := congrArg (fun l : List (BitVec 8) => l[i / 8]?) h
  simp only [LibsignalAesCbc.toLEBytes, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at hget
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hget
  simpa [BitVec.getLsbD_extractLsb', hb, Nat.div_add_mod i 8] using hbit

private theorem getLsbD_fromLEList_aux (bs : List (BitVec 8)) (i : ℕ) (hi : i < 8 * bs.length) :
    (fromLEList bs).getLsbD i =
      (bs[i / 8]'(by omega)).getLsbD (i % 8) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [fromLEList, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · have hdiv : i / 8 = 0 := by omega
      have hmod : i % 8 = i := Nat.mod_eq_of_lt h8
      simp [h8, hdiv, hmod]
    · have hk : i - 8 < 8 * bs.length := by simp at hi; omega
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : i % 8 = (i - 8) % 8 := by omega
      simp [h8, ih (i - 8) hk, hdiv, hmod]

private theorem toLEBytes_fromLEList_aux (bs : List (BitVec 8)) :
    LibsignalAesCbc.toLEBytes bs.length (fromLEList bs) = bs := by
  apply List.ext_getElem
  · simp [LibsignalAesCbc.toLEBytes]
  · intro j hj1 hj2
    simp only [LibsignalAesCbc.toLEBytes, List.getElem_ofFn]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : 8 * j + i < 8 * bs.length := by omega
    have hdiv : (8 * j + i) / 8 = j := by omega
    have hmod : (8 * j + i) % 8 = i := by omega
    rw [BitVec.getLsbD_extractLsb', getLsbD_fromLEList_aux bs (8 * j + i) hlt]
    simp [hi, hdiv, hmod]

private theorem coinVec_coinVecInv_aux (v : Seed) : coinVec (coinVecInv v) = v := by
  rcases v with ⟨bs, hbs⟩
  apply List.Vector.eq
  change LibsignalAesCbc.toLEBytes 64 ((fromLEList bs).cast _) = bs
  have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hw : 8 * n₁ = 8 * n₂) (z : BitVec (8 * n₁)),
      LibsignalAesCbc.toLEBytes n₂ (z.cast hw) = LibsignalAesCbc.toLEBytes n₁ z := by
    intro n₁ n₂ hn _ z; subst hn; rfl
  exact (hcast hbs _ (fromLEList bs)).trans (toLEBytes_fromLEList_aux bs)

private theorem coinVecInv_coinVec_aux (r : BitVec 512) : coinVecInv (coinVec r) = r :=
  toLEBytes_injective_aux 64 (congrArg List.Vector.toList (coinVec_coinVecInv_aux (coinVec r)))

/-- Bijection `BitVec 512 ≃ Seed` via 64 little-endian bytes (`coinBytes`). -/
@[expose] def coinEquiv : BitVec 512 ≃ Seed where
  toFun := coinVec
  invFun := coinVecInv
  left_inv := by exact coinVecInv_coinVec_aux
  right_inv := by exact coinVec_coinVecInv_aux

/-- Encapsulation randomness drawn from the first 32 bytes of `coinBytes r`. -/
@[expose] def encRandOf (r : BitVec 512) : EncRand :=
  ⟨(coinBytes r).take 32, by simp [coinBytes_length]⟩

end CryptoVerification.SpqrV1Sync.Braid

/-! ## Wire-Message and Protobuf Conversion Predicates (`Codec`) -/

namespace CryptoVerification.SpqrV1Sync.Codec

open CryptoVerification.LibsignalSpqrV1 hiding WireType DecodeErr decodeVarint encodeVarint

/-- Trailing chunk bytes written after the message-type tag by `Message.serialize`. -/
@[expose] def payloadBytes {P : PolyApi} : MessagePayload P → Bytes
  | .hdr c | .ek c | .ekCt1Ack c | .ct1 c | .ct2 c => encode_chunk c
  | .none | .ct1Ack _ => []

/-- `Authenticator::from_pb ∘ into_pb = id`. -/
@[expose] def AuOk (Au : AuthApi) : Prop := ∀ a, Au.from_pb (Au.into_pb a) = a

/-- `PolyEncoder::from_pb ∘ into_pb = Ok`. -/
@[expose] def EncOk (P : PolyApi) (e : P.PolyEncoder) : Prop :=
  P.encoder_from_pb (P.encoder_into_pb e) = .ok (.ok e)

/-- `PolyDecoder::from_pb ∘ into_pb = Ok`, and `into_pb` writes `pts_needed = n`. -/
@[expose] def DecOk (P : PolyApi) (n : Nat) (d : P.PolyDecoder) : Prop :=
  P.decoder_from_pb (P.decoder_into_pb d) = .ok (.ok d) ∧
    (P.decoder_into_pb d).ptsNeeded = BitVec.ofNat 32 n

@[expose] def UcOk.ekHeaderSent {Au : AuthApi} (s : Unchunked.SendEk.HeaderSent Au) : Prop :=
  s.dk.length = DECAPSULATION_KEY_SIZE ∧ s.ek.length = ENCAPSULATION_KEY_SIZE

@[expose] def UcOk.ekEkSent {Au : AuthApi} (s : Unchunked.SendEk.EkSent Au) : Prop :=
  s.dk.length = DECAPSULATION_KEY_SIZE

@[expose] def UcOk.ekEkSentCt1Received {Au : AuthApi} (s : Unchunked.SendEk.EkSentCt1Received Au) : Prop :=
  s.dk.length = DECAPSULATION_KEY_SIZE ∧ s.ct1.length = CIPHERTEXT1_SIZE

@[expose] def UcOk.ctHeaderReceived {Au : AuthApi} (s : Unchunked.SendCt.HeaderReceived Au) : Prop :=
  s.hdr.length = HEADER_SIZE

@[expose] def UcOk.ctCt1Sent {Au : AuthApi} (s : Unchunked.SendCt.Ct1Sent Au) : Prop :=
  s.hdr.length = HEADER_SIZE ∧
    s.es.length = ENCAPSULATION_STATE_SIZE ∧
    s.ct1.length = CIPHERTEXT1_SIZE

@[expose] def UcOk.ctCt1SentEkReceived {Au : AuthApi} (s : Unchunked.SendCt.Ct1SentEkReceived Au) : Prop :=
  s.es.length = ENCAPSULATION_STATE_SIZE ∧
    s.ct1.length = CIPHERTEXT1_SIZE ∧
    s.ek.length = ENCAPSULATION_KEY_SIZE

@[expose] def ChOk.keysSampled {P : PolyApi} {Au : AuthApi} (s : Chunked.SendEk.KeysSampled P Au) : Prop :=
  UcOk.ekHeaderSent s.uc ∧ EncOk P s.sending_hdr

@[expose] def ChOk.headerSent {P : PolyApi} {Au : AuthApi} (s : Chunked.SendEk.HeaderSent P Au) : Prop :=
  UcOk.ekEkSent s.uc ∧ EncOk P s.sending_ek ∧ DecOk P 480 s.receiving_ct1

@[expose] def ChOk.ct1Received {P : PolyApi} {Au : AuthApi} (s : Chunked.SendEk.Ct1Received P Au) : Prop :=
  UcOk.ekEkSentCt1Received s.uc ∧ EncOk P s.sending_ek

@[expose] def ChOk.ekSentCt1Received {P : PolyApi} {Au : AuthApi}
    (s : Chunked.SendEk.EkSentCt1Received P Au) : Prop :=
  UcOk.ekEkSentCt1Received s.uc ∧ DecOk P 80 s.receiving_ct2

@[expose] def ChOk.noHeaderReceived {P : PolyApi} {Au : AuthApi}
    (s : Chunked.SendCt.NoHeaderReceived P Au) : Prop :=
  DecOk P 48 s.receiving_hdr

@[expose] def ChOk.headerReceived {P : PolyApi} {Au : AuthApi}
    (s : Chunked.SendCt.HeaderReceived P Au) : Prop :=
  UcOk.ctHeaderReceived s.uc ∧ DecOk P 576 s.receiving_ek

@[expose] def ChOk.ct1Sampled {P : PolyApi} {Au : AuthApi} (s : Chunked.SendCt.Ct1Sampled P Au) : Prop :=
  UcOk.ctCt1Sent s.uc ∧ EncOk P s.sending_ct1 ∧ DecOk P 576 s.receiving_ek

@[expose] def ChOk.ekReceivedCt1Sampled {P : PolyApi} {Au : AuthApi}
    (s : Chunked.SendCt.EkReceivedCt1Sampled P Au) : Prop :=
  UcOk.ctCt1SentEkReceived s.uc ∧ EncOk P s.sending_ct1

@[expose] def ChOk.ct1Acknowledged {P : PolyApi} {Au : AuthApi}
    (s : Chunked.SendCt.Ct1Acknowledged P Au) : Prop :=
  UcOk.ctCt1Sent s.uc ∧ DecOk P 576 s.receiving_ek

@[expose] def ChOk.ct2Sampled {P : PolyApi} {Au : AuthApi} (s : Chunked.SendCt.Ct2Sampled P Au) : Prop :=
  EncOk P s.sending_ct2

end CryptoVerification.SpqrV1Sync.Codec
