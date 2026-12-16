/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit

/-!
# Clean Ghost `gClean`, `StateBytesAgree`, and Concrete Alice Call-4 Keys (`Calls0to4Prefix/Gamma.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open scoped DY.Libsignal.Composed
open DY (Bytes)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState trHonestWireMsg)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost gamma trWireBytes slice)
open DY.Libsignal.Composed.Refinement.Cli (serializeAddresses aliceUuid bobUuid)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSig)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (stA0)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (rcprI0)

attribute [local irreducible] ev

abbrev pqAddrBytes : HwBytes :=
  serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩

def gClean (r : ProtocolSetup) (cls : Nat → Nat) : Ghost where
  σ ts n :=
    if ts < 22 then r.fresh ts n
    else if ts = 22 then slice (ev 0).coins 0 32
    else if ts = 23 then ev0KyberEnt
    else if ts = 24 then slice (ev 0).coins 160 32
    else if ts = 31 then (ev 1).input
    else if ts = 32 then (ev 1).coins.take n
    else if ts = 38 then (ev 2).coins.take 32
    else if ts = 47 then (ev 3).input
    else if ts = 48 then (ev 3).coins.take n
    else if ts = 54 then (ev 4).coins.take 32
    else r.fresh ts n
  addr t :=
    if t == (encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean).wire then
      pqAddrBytes
    else []

theorem gClean_sigma_lt22 (r : ProtocolSetup) (cls : Nat → Nat) {ts n : Nat} (h : ts < 22) :
    (gClean r cls).σ ts n = r.fresh ts n := by simp [gClean, h]
theorem gClean_sigma_22 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 22 n = slice (ev 0).coins 0 32 := rfl
theorem gClean_sigma_23 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 23 n = ev0KyberEnt := rfl
theorem gClean_sigma_24 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 24 n = slice (ev 0).coins 160 32 := rfl
theorem gClean_sigma_31 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 31 n = (ev 1).input := rfl
theorem gClean_sigma_32 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 32 n = (ev 1).coins.take n := rfl
theorem gClean_sigma_38 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 38 n = (ev 2).coins.take 32 := rfl
theorem gClean_sigma_47 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 47 n = (ev 3).input := rfl
theorem gClean_sigma_48 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 48 n = (ev 3).coins.take n := rfl
theorem gClean_sigma_54 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 54 n = (ev 4).coins.take 32 := rfl

abbrev trHonestWireMsg_rk_inj := @PeelAgreeKit.trHonestWireMsg_rk_inj
abbrev dhPk_rnd_inj := @PeelAgreeKit.dhPk_rnd_inj
abbrev gamma_KemPk := @PeelAgreeKit.gamma_KemPk
abbrev gamma_Sign := @PeelAgreeKit.gamma_Sign

theorem gClean_addr_m0 (r : ProtocolSetup) (cls : Nat → Nat) :
    (gClean r cls).addr (encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean).wire =
      pqAddrBytes := by unfold gClean; simp

theorem gClean_addr_whisper (r : ProtocolSetup) (cls : Nat → Nat)
    {stSend : TRState} {coins pqKey pt : Bytes} {tsSend : Nat}
    (hdhs : stSend.dhs = rnd tsSend 32) (hne : tsSend ≠ 24) :
    (gClean r cls).addr (encSig stSend coins pqKey pt).wire = [] := by
  have hne1 : (encSig stSend coins pqKey pt).wire ≠
      (encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean).wire := fun heq => by
    have hrk := trHonestWireMsg_rk_inj heq; rw [hdhs] at hrk; exact hne (dhPk_rnd_inj hrk)
  unfold gClean; simp [hne1]

theorem gClean_addr_m1 (r : ProtocolSetup) (cls : Nat → Nat) :
    (gClean r cls).addr (encSig (stB2Clean cls) (coins1Clean cls) (key1Clean cls) pt1Clean).wire =
      [] := gClean_addr_whisper r cls rfl (by decide)

theorem gamma_trHonestWireMsgE (S : OpaqueSymbolSemantics) (g : Ghost)
    (rk : Bytes) (ns pn : UInt32) (ct pq : Bytes) :
    let w := trHonestWireMsg rk ns pn ct pq
    gamma rcprI0 S g w =
      trWireBytes (g.addr w) canonicalVariation
        { version := 4, ratchetKey := gamma rcprI0 S g rk,
          counter := ns.toNat, previousCounter := pn.toNat,
          ciphertext := gamma rcprI0 S g ct }
        (gamma rcprI0 S g pq) :=
  EncMsgRepKit.gamma_trHonestWireMsgE rcprI0 S g rk ns pn ct pq

abbrev SpqrStateAgree := PeelAgreeKit.SpqrStateAgree rcprI0

structure StateBytesAgree (S : OpaqueSymbolSemantics) (g g' : Ghost)
    (st st' : TRState) : Prop where
  myIk_eq : gamma rcprI0 S g st.myIk = gamma rcprI0 S g' st'.myIk
  peerIk_eq : gamma rcprI0 S g st.peerIk = gamma rcprI0 S g' st'.peerIk
  rk_eq : gamma rcprI0 S g st.rk = gamma rcprI0 S g' st'.rk
  cks_eq : gamma rcprI0 S g st.cks = gamma rcprI0 S g' st'.cks
  dhs_eq : gamma rcprI0 S g st.dhs = gamma rcprI0 S g' st'.dhs
  spqr_agree : SpqrStateAgree S g g' st.spqr st'.spqr
  ns_eq : st.ns = st'.ns
  pn_eq : st.pn = st'.pn
  recvRk_eq : st.recv.map (fun c => gamma rcprI0 S g c.ratchetKey) =
              st'.recv.map (fun c => gamma rcprI0 S g' c.ratchetKey)
  recvCk_eq : st.recv.map (fun c => gamma rcprI0 S g c.chainKey) =
              st'.recv.map (fun c => gamma rcprI0 S g' c.chainKey)

def rcprAliceRk4 : HwBytes :=
  [0x58, 0xa4, 0x84, 0xe4, 0x2f, 0xd8, 0xb2, 0x67, 0x88, 0x2c, 0xa1, 0x48, 0x2e, 0xc3, 0xac, 0xca,
   0x27, 0x98, 0x6b, 0x25, 0xd8, 0xfb, 0x4c, 0x32, 0x4c, 0xfa, 0xe7, 0x01, 0x4e, 0x49, 0x89, 0x8d]

def rcprAliceDhs4 : HwBytes :=
  [0x12, 0x96, 0x71, 0x5b, 0x07, 0xf2, 0x29, 0x5c, 0xb6, 0x20, 0x53, 0xe3, 0xbf, 0x6d, 0xee, 0x62,
   0x7f, 0x02, 0x17, 0x9e, 0xe7, 0xf0, 0x0e, 0x5c, 0x99, 0xfd, 0xfd, 0x96, 0x02, 0xe6, 0x62, 0x7f]

def rcprAliceCks4 : HwBytes :=
  [0x79, 0xa3, 0xeb, 0xeb, 0xea, 0x0d, 0x53, 0x88, 0xac, 0x72, 0xb8, 0xa2, 0x61, 0x2b, 0x1e, 0x7d,
   0xdf, 0xe7, 0x5c, 0xf5, 0x6e, 0x21, 0xa1, 0xe0, 0x8b, 0x67, 0x01, 0x03, 0x99, 0x06, 0x45, 0xbc]

def rcprAliceCk0 : HwBytes :=
  [0xf6, 0xf8, 0x98, 0x23, 0xc7, 0xf7, 0x3c, 0x10, 0xf8, 0x2b, 0x80, 0x53, 0xad, 0x26, 0x16, 0x6b,
   0x0a, 0xa3, 0xf0, 0xfc, 0x30, 0x8e, 0x34, 0xe8, 0x7b, 0x34, 0x54, 0x3c, 0xe6, 0x2f, 0xb2, 0x05]

def rcprAliceCk1 : HwBytes :=
  [0xd3, 0x5e, 0x29, 0x16, 0x13, 0xc0, 0x8d, 0x49, 0x77, 0x34, 0xa2, 0xc1, 0x9f, 0xe0, 0x0b, 0x34,
   0xda, 0xe1, 0x4d, 0x28, 0x0c, 0x19, 0xc7, 0x0c, 0x6c, 0x40, 0xf8, 0x0b, 0x14, 0xfe, 0x45, 0x02]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

end
