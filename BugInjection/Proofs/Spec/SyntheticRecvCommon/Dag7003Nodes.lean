/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Data
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Pure Protocol Terms & `gClean7003` Ghost for Seed 7003 (`Dag7003Nodes.lean`)

Defines the zero-fuel `isAliceWire` predicate, unified `gClean7003` ghost, and pure symbolic
protocol terms (`o1Pure`, `stA0Pure`, `stA1Pure`, `stB1Pure`, `stB2Pure`, etc.) together with
structural equalities connecting them to `HonestSession`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes

open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (AliceHandshakeOut aliceAgreement)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain kdfCk createChain spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement (Ghost)
open Symbolic.BugInjection (fillFresh)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (aliceOut aliceSt encMsg encSig encSt bobSt0 ratchetState recvSt)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4_length)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd tCat tTrW)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (pt1M1Bytes pt1M2Bytes pt3M2Bytes coins1Bytes coins3M2Bytes addr1Bytes ev4Variation)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
  (bytesOf ikAId ikBId spkBId pqskBId r22Id r23Id dhsAId dhsBId)

/-! ## 1. Zero-Fuel `isAliceWire` & Unified `gClean7003` -/

def isAliceWire (tw : DY.Bytes) : Bool :=
  match tw.view? DY.TrWire.TrWireMsg.SubF with
  | some f =>
    match f.senderRatchetKey.view? DY.DiffieHellman.DhPk.SubF with
    | some k =>
      match k.sk.view? DY.Random.Random with
      | some r => r.timestamp == 24
      | none => false
    | none => false
  | none => false

theorem isAliceWire_tTrW_dhPk_rnd (ver : UInt8) (ts sz : Nat) (cnt prev : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    isAliceWire (tTrW ver (dhPk (tRnd ts sz)) cnt prev ct pq ev) = (ts == 24) := by
  simp only [isAliceWire, tTrW, dhPk, DY.DiffieHellman.CanDH.dhPk, tRnd, DY.BytesView.view_pack]

def gClean7003 (mode : Bool) (cl₁ cl₃ : Nat) : Ghost where
  σ ts sz :=
    if ts == 0 && sz == 32 then bytesOf ikAId
    else if ts == 5 && sz == 32 then bytesOf ikBId
    else if ts == 10 && sz == 32 then bytesOf spkBId
    else if ts == 11 && sz == 64 then fillFresh 11 64
    else if ts == 16 && sz == 64 then bytesOf pqskBId
    else if ts == 17 && sz == 64 then fillFresh 17 64
    else if ts == 22 && sz == 32 then bytesOf r22Id
    else if ts == 23 && sz == 32 then bytesOf r23Id
    else if ts == 24 && sz == 32 then bytesOf dhsAId
    else if ts == 31 && sz == 32 then (if mode then pt1M2Bytes else pt1M1Bytes)
    else if ts == 32 && sz == cl₁ && decide (0 < cl₁ ∧ cl₁ ≤ 64) then coins1Bytes.take cl₁
    else if ts == 38 && sz == 32 then bytesOf dhsBId
    else if ts == 47 && sz == 32 then pt3M2Bytes
    else if ts == 48 && sz == cl₃ && decide (0 < cl₃ ∧ cl₃ ≤ 64) then coins3M2Bytes.take cl₃
    else List.replicate sz 0#8
  addr tw := if isAliceWire tw then addr1Bytes else []

private theorem ite_len {c : Bool} {a b : HwBytes} {sz : Nat}
    (ha : c = true → a.length = sz) (hb : b.length = sz) :
    (if c then a else b).length = sz := by
  cases c <;> simp_all

theorem gClean7003_σ_length {mode : Bool} {cl₁ cl₃ ts sz : Nat}
    (h31 : ts ≠ 31) (h47 : ts ≠ 47) :
    ((gClean7003 mode cl₁ cl₃).σ ts sz).length = sz := by
  have hc1 : coins1Bytes.length = 64 := by decide
  have hc3 : coins3M2Bytes.length = 64 := by decide
  unfold gClean7003; dsimp only
  have h31b : (ts == 31 && sz == 32) = false := by simp [beq_eq_false_iff_ne.mpr h31]
  have h47b : (ts == 47 && sz == 32) = false := by simp [beq_eq_false_iff_ne.mpr h47]
  rw [h31b, h47b]
  refine ite_len ?_ (ite_len ?_ (ite_len ?_ (ite_len ?_ (ite_len ?_ (ite_len ?_
    (ite_len ?_ (ite_len ?_ (ite_len ?_ (ite_len (fun h => nomatch h)
    (ite_len ?_ (ite_len ?_ (ite_len (fun h => nomatch h)
    (ite_len ?_ List.length_replicate)))))))))))))
  all_goals (
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    try obtain ⟨⟨_, rfl⟩, _, _⟩ := h
    try obtain ⟨_, rfl⟩ := h
    first
      | rfl
      | decide
      | (rw [List.length_take, hc1]; omega)
      | (rw [List.length_take, hc3]; omega))

/-! ## 2. Pure Protocol Terms & Equalities to `HonestSession` -/

def o1Pure : AliceHandshakeOut :=
  let ikA := tRnd 0 32
  let ek := tRnd 22 32
  let e := tRnd 23 32
  let ikBPk := dhPk (tRnd 5 32)
  let spkPk := dhPk (tRnd 10 32)
  let pqPk := DY.PQKem.kemPk (tRnd 16 64)
  { ikA := dhPk ikA, ikB := ikBPk, spk := spkPk, pqpk := pqPk, opk := none, ek := dhPk ek,
    ct := (aliceAgreement ikA ek ikBPk spkPk pqPk none e).1,
    keys := (aliceAgreement ikA ek ikBPk spkPk pqPk none e).2 }

theorem o1_eq_pure : HonestSession.o1 = o1Pure := by
  unfold HonestSession.o1 aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt
  rw [t4_length]; rfl

def stA0Pure : TRState := aliceSt "bob" o1Pure (tRnd 24 32)

theorem stA0_eq_pure : HonestSession.stA0 = stA0Pure := by
  unfold HonestSession.stA0 stA0Pure; rw [o1_eq_pure]; rfl

def key0Pure : DY.Bytes :=
  DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)

theorem spqrSend_stA0_key (cl₁ : Nat) :
    (DY.Spqr.spqrSend stA0Pure.spqr (tRnd 32 cl₁)).2.1 = key0Pure := by
  dsimp only [stA0Pure, aliceSt, DY.Spqr.spqrSend, DY.Spqr.spqrInit]
  rw [DY.BytesView.view_pack]; rfl

def pqMsg1Pure (cl₁ : Nat) : DY.Bytes := (DY.Spqr.spqrSend stA0Pure.spqr (tRnd 32 cl₁)).2.2
def stA1Pure (cl₁ : Nat) : TRState := encSt stA0Pure (tRnd 32 cl₁)
def encMsg1Pure (cl₁ : Nat) : DY.Bytes := encMsg stA0Pure (tRnd 32 cl₁) key0Pure (tRnd 31 32)
def encSig1Pure (cl₁ : Nat) : TRState × TRSignalMsg :=
  (stA1Pure cl₁, encSig stA0Pure (tRnd 32 cl₁) key0Pure (tRnd 31 32))

abbrev dhsBPure : DY.Bytes := tRnd 38 32

def stB00Pure (cl₁ : Nat) : TRState :=
  bobSt0 "alice" (tRnd 5 32) (tRnd 10 32) (dhPk (tRnd 0 32)) o1Pure.keys
    (encSig stA0Pure (tRnd 32 cl₁) key0Pure (tRnd 31 32))

def stB0'Pure (cl₁ : Nat) : TRState :=
  (ratchetState (stB00Pure cl₁) (dhPk (tRnd 24 32)) dhsBPure).1

def cBPure (cl₁ : Nat) : RecvChain :=
  (ratchetState (stB00Pure cl₁) (dhPk (tRnd 24 32)) dhsBPure).2

def cB'Pure (cl₁ : Nat) : RecvChain :=
  { cBPure cl₁ with chainKey := (kdfCk (cBPure cl₁).chainKey).1, index := 1 }

def stB1Pure (cl₁ : Nat) : TRState :=
  { stB0'Pure cl₁ with
      recv := [cB'Pure cl₁]
      spqr := recvSt (DY.Spqr.spqrInit o1Pure.keys.pqr spqrB2A) (pqMsg1Pure cl₁) }

def key3Pure (cl₁ cl₃ : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (stB1Pure cl₁).spqr (tRnd 48 cl₃)).2.1

def pqMsg3Pure (cl₁ cl₃ : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (stB1Pure cl₁).spqr (tRnd 48 cl₃)).2.2

def stB2Pure (cl₁ cl₃ : Nat) : TRState := encSt (stB1Pure cl₁) (tRnd 48 cl₃)

def encMsg3Pure (cl₁ cl₃ : Nat) : DY.Bytes :=
  encMsg (stB1Pure cl₁) (tRnd 48 cl₃) (key3Pure cl₁ cl₃) (tRnd 47 32)

def encSig3Pure (cl₁ cl₃ : Nat) : TRSignalMsg :=
  encSig (stB1Pure cl₁) (tRnd 48 cl₃) (key3Pure cl₁ cl₃) (tRnd 47 32)

def wire4MutPure (cl₁ cl₃ : Nat) : DY.Bytes :=
  tTrW 4 (dhPk dhsBPure) 0 0 (encSig3Pure cl₁ cl₃).ciphertext (pqMsg3Pure cl₁ cl₃) ev4Variation

def tMut4M2Pure (cl₁ cl₃ : Nat) : DY.Bytes :=
  tCat (wire4MutPure cl₁ cl₃) (encSig3Pure cl₁ cl₃).mac

/-! ## 3. Structural Key-Schedule & Normalization Equalities -/

theorem norm_dhPk_eq (sk : DY.Bytes) :
    DY.X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
  dsimp only [DY.X25519.normalizeX25519Key, dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

theorem key3Pure_eq (cl₁ cl₃ : Nat) :
    key3Pure cl₁ cl₃ =
      ({ st := (stB1Pure cl₁).spqr, coins := tRnd 48 cl₃ } : DY.Spqr.SendKey.SubF DY.Bytes).pack := by
  dsimp only [key3Pure, stB1Pure, DY.Spqr.spqrSend]
  rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.notInit_recv]

theorem cBPure_chainKey_eq (cl₁ : Nat) : (cBPure cl₁).chainKey = stA0Pure.cks := by
  dsimp only [cBPure, stB00Pure, bobSt0, stA0Pure, aliceSt, o1Pure, ratchetState, encSig]
  rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]

theorem cB'Pure_chainKey_eq (cl₁ : Nat) : (cB'Pure cl₁).chainKey = (stA1Pure cl₁).cks := by
  dsimp only [cB'Pure, stA1Pure, encSt]; rw [cBPure_chainKey_eq]

theorem stA0Pure_rk_comm :
    (createChain o1Pure.keys.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).1 = stA0Pure.rk := by
  dsimp only [stA0Pure, aliceSt]
  exact congrArg Prod.fst
    (Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm
      o1Pure.keys.rk (tRnd 24 32) (tRnd 10 32))

theorem stB1Pure_rk_eq (cl₁ : Nat) :
    (stB1Pure cl₁).rk = (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).1 := by
  dsimp only [stB1Pure, stB0'Pure, stB00Pure, bobSt0, ratchetState]
  rw [stA0Pure_rk_comm]

theorem stB1Pure_cks_eq (cl₁ : Nat) :
    (stB1Pure cl₁).cks = (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).2 := by
  dsimp only [stB1Pure, stB0'Pure, stB00Pure, bobSt0, ratchetState]
  rw [stA0Pure_rk_comm]

theorem stB1Pure_sid_eq (cl₁ : Nat) : (stB1Pure cl₁).sid = stA0Pure.sid := by
  dsimp only [stB1Pure, stB0'Pure, stB00Pure, bobSt0, stA0Pure, aliceSt, ratchetState, encSig]
  rw [norm_dhPk_eq]

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
