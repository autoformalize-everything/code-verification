/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States

/-!
# SPQR V1: Proto Wire Size Measures and Valid-State Definitions

**Checked by Lean.** Pure size measures (`optRaw`, `rawEpochDir`, `rawChainEpoch`, `rawChain`,
`rawAuth`, `rawPolyEnc`, `rawPolyDec`, `rawV1State`, `rawVN`, `rawPqInner`, `rawPqState`,
`pointRaw`, `linkWireLen`, `chainWireCore`) and validity predicates (`StatesPtsNeededBound`,
`ValidChainParams`, `ValidPqState`, `ValidState`) for SPQR V1 serialized state growth proofs.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SpqrV1.Top.StateSize

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1

/-- Lift a `Nat`-valued size measure to `Option α` (`0` on `none`). -/
@[expose] def optRaw {α : Type} (f : α → Nat) : Option α → Nat
  | none => 0
  | some x => f x

@[expose] def rawEpochDir (ed : EpochDirectionPB) : Nat := ed.next.length + ed.prev.length

@[expose] def rawChainEpoch (ep : ChainEpochPB) : Nat := optRaw rawEpochDir ep.send + optRaw rawEpochDir ep.recv

@[expose] def rawChain (ch : ChainPB) : Nat :=
  (ch.links.map (fun ep => rawChainEpoch ep + 200)).sum + ch.nextRoot.length

@[expose] def rawAuth (a : ProtoAuthenticator) : Nat := a.rootKey.length + a.macKey.length

@[expose] def rawPolyEnc (pe : PolynomialEncoder) : Nat :=
  (pe.pts.map (fun b => b.length + 22)).sum + (pe.polys.map (fun b => b.length + 22)).sum

@[expose] def rawPolyDec (pd : PolynomialDecoder) : Nat := (pd.pts.map (fun b => b.length + 22)).sum

@[expose] def rawUcKeysUnsampled (m : V1State.Unchunked.KeysUnsampled) : Nat := optRaw rawAuth m.auth

@[expose] def rawUcHeaderSent (m : V1State.Unchunked.HeaderSent) : Nat :=
  optRaw rawAuth m.auth + m.ek.length + m.dk.length

@[expose] def rawUcEkSent (m : V1State.Unchunked.EkSent) : Nat := optRaw rawAuth m.auth + m.dk.length

@[expose] def rawUcEkSentCt1Received (m : V1State.Unchunked.EkSentCt1Received) : Nat :=
  optRaw rawAuth m.auth + m.dk.length + m.ct1.length

@[expose] def rawUcNoHeaderReceived (m : V1State.Unchunked.NoHeaderReceived) : Nat := optRaw rawAuth m.auth

@[expose] def rawUcHeaderReceived (m : V1State.Unchunked.HeaderReceived) : Nat :=
  optRaw rawAuth m.auth + m.hdr.length

@[expose] def rawUcCt1Sent (m : V1State.Unchunked.Ct1Sent) : Nat :=
  optRaw rawAuth m.auth + m.hdr.length + m.es.length + m.ct1.length

@[expose] def rawUcCt1SentEkReceived (m : V1State.Unchunked.Ct1SentEkReceived) : Nat :=
  optRaw rawAuth m.auth + m.es.length + m.ek.length + m.ct1.length

@[expose] def rawUcCt2Sent (m : V1State.Unchunked.Ct2Sent) : Nat := optRaw rawAuth m.auth

@[expose] def rawChKeysUnsampled (m : V1State.Chunked.KeysUnsampled) : Nat := optRaw rawUcKeysUnsampled m.uc

@[expose] def rawChKeysSampled (m : V1State.Chunked.KeysSampled) : Nat :=
  optRaw rawUcHeaderSent m.uc + optRaw rawPolyEnc m.sendingHdr

@[expose] def rawChHeaderSent (m : V1State.Chunked.HeaderSent) : Nat :=
  optRaw rawUcEkSent m.uc + optRaw rawPolyEnc m.sendingEk + optRaw rawPolyDec m.receivingCt1

@[expose] def rawChCt1Received (m : V1State.Chunked.Ct1Received) : Nat :=
  optRaw rawUcEkSentCt1Received m.uc + optRaw rawPolyEnc m.sendingEk

@[expose] def rawChEkSentCt1Received (m : V1State.Chunked.EkSentCt1Received) : Nat :=
  optRaw rawUcEkSentCt1Received m.uc + optRaw rawPolyDec m.receivingCt2

@[expose] def rawChNoHeaderReceived (m : V1State.Chunked.NoHeaderReceived) : Nat :=
  optRaw rawUcNoHeaderReceived m.uc + optRaw rawPolyDec m.receivingHdr

@[expose] def rawChHeaderReceived (m : V1State.Chunked.HeaderReceived) : Nat :=
  optRaw rawUcHeaderReceived m.uc + optRaw rawPolyDec m.receivingEk

@[expose] def rawChCt1Sampled (m : V1State.Chunked.Ct1Sampled) : Nat :=
  optRaw rawUcCt1Sent m.uc + optRaw rawPolyEnc m.sendingCt1 + optRaw rawPolyDec m.receivingEk

@[expose] def rawChEkReceivedCt1Sampled (m : V1State.Chunked.EkReceivedCt1Sampled) : Nat :=
  optRaw rawUcCt1SentEkReceived m.uc + optRaw rawPolyEnc m.sendingCt1

@[expose] def rawChCt1Acknowledged (m : V1State.Chunked.Ct1Acknowledged) : Nat :=
  optRaw rawUcCt1Sent m.uc + optRaw rawPolyDec m.receivingEk

@[expose] def rawChCt2Sampled (m : V1State.Chunked.Ct2Sampled) : Nat :=
  optRaw rawUcCt2Sent m.uc + optRaw rawPolyEnc m.sendingCt2

@[expose] def rawInnerState : V1State.InnerState → Nat
  | .keysUnsampled v        => rawChKeysUnsampled v
  | .keysSampled v          => rawChKeysSampled v
  | .headerSent v           => rawChHeaderSent v
  | .ct1Received v          => rawChCt1Received v
  | .ekSentCt1Received v    => rawChEkSentCt1Received v
  | .noHeaderReceived v     => rawChNoHeaderReceived v
  | .headerReceived v       => rawChHeaderReceived v
  | .ct1Sampled v           => rawChCt1Sampled v
  | .ekReceivedCt1Sampled v => rawChEkReceivedCt1Sampled v
  | .ct1Acknowledged v      => rawChCt1Acknowledged v
  | .ct2Sampled v           => rawChCt2Sampled v

@[expose] def rawV1State (m : V1State) : Nat := optRaw rawInnerState m.innerState

@[expose] def rawVN (m : VersionNegotiationPB) : Nat := m.authKey.length

@[expose] def rawPqInner : PqRatchetState.Inner → Nat | .v1 v => rawV1State v

@[expose] def rawPqState (m : PqRatchetState) : Nat :=
  optRaw rawVN m.versionNegotiation + optRaw rawChain m.chain + optRaw rawPqInner m.inner

/-- Well-formedness bound on `receiving_ct1.ptsNeeded` in `States.headerSent`. -/
@[expose] def StatesPtsNeededBound {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → Prop
  | .headerSent s => s.receiving_ct1.ptsNeeded ≤ 480
  | _ => True

/-- A `ChainParamsPB` has valid out-of-order key limit (`≤ 2000`, matching `ChainParams.default`). -/
@[expose] def ValidChainParams (p : ChainParamsPB) : Prop :=
  p.maxOooKeysOrDefault.toNat ≤ 2000

/-- A `PqRatchetState` is valid when any `ChainParamsPB` present in `versionNegotiation` or `chain`
satisfies `ValidChainParams`. -/
@[expose] def ValidPqState (st : PqRatchetState) : Prop :=
  (∀ vn, st.versionNegotiation = some vn → ∀ p, vn.chainParams = some p → ValidChainParams p) ∧
  (∀ ch, st.chain = some ch → ∀ p, ch.params = some p → ValidChainParams p)

/-- A serialized SPQR state `s : Bytes` is valid if it is either the V0 empty state `[]` or the
canonical protobuf encoding `Proto.encodeState st` of a `ValidPqState st`.
Note that `ValidState` is a pure format predicate independent of `F` and `K`. -/
@[expose] def ValidState (s : Bytes) : Prop :=
  s = [] ∨ ∃ st : PqRatchetState, s = Proto.encodeState st ∧ ValidPqState st

/-- Wire byte length of a single encoded `ChainEpochPB` link (`Proto.encodeMessage ChainEpochPB.encodeRaw 3#32`). -/
@[expose] def linkWireLen (ep : ChainEpochPB) : Nat :=
  (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 ep).length

/-- Core wire payload of a `ChainPB` (`links` wire bytes + `nextRoot` bytes), avoiding the `200 * links.length`
slack of `rawChain`. -/
@[expose] def chainWireCore (pb : ChainPB) : Nat :=
  (pb.links.map linkWireLen).sum + pb.nextRoot.length

@[expose] def pointRaw (pt : Point) : Nat := 2 * pt.value.length + 22

end CryptoVerification.SpqrV1.Top.StateSize
