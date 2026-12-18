/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Link.NativeRelocCap
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import specHonest, restrictHonest
import Computational.Proofs.WordRAM.Session.AutoSessRestRam

/-!
# Standalone Native Word-RAM Compiler for `RefuseB0.refuseCorrB0` (`RefuseCorrB0Compile`)

**Not trusted** (`0` `ReductionDsl` imports). Compiles the early-Bob-corruption refusal wrapper
`RefuseB0.refuseCorrB0` (`ComposedNative.lean`) directly to a macro-free (`RAMMacros.none`)
`OracleRAMTransducer` on `advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()` (parametric in any
primitive oracle `Prim : OracleSpec ιP`):

* Why standalone native compilation is required: in `SessLay`, `aFrame .ghostSt = none`
  (`GhostState Bytes` is not DSL-heap-deserializable), while `refuseCorrB0` never inspects the
  `GhostState Bytes` payload of `.corr` answers — it either refuses `.corr .B` locally (`[false]`,
  `0` queries) when `epoch .B = 0 ∨ epoch .A < 10`, or forwards `.corr P` untouched.
* Tracks `(epoch .A, epoch .B, idx .A, idx .B)` in persistent registers and `trans` as an
  append-only table of `≤ q` records `(alive, sender, ep, idx, cBitLen, cWordPtr)` with packed
  canonical `BitCodec.encode c` blobs (`LawfulBitCodec Bytes`), implementing `onSend` (prepend),
  `onDeliver` (`find?` via reverse scan), and `onAccept` (`filter` via `alive := 0`) with zero
  list shifting and unconditional fault-freedom along all `ShortAnsAt` paths.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.SM (MakesAtMostQueries Pos RecvResult challQuery corrQuery deliverQuery
  injectQuery transmitQuery)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator
  PrivateKey PublicKey ReceiverChain SenderChain SessionState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RefuseB0 (RefuseState refuseChall refuseCorr refuseCorrB0
  refuseCorrB0Impl refuseDeliver refuseInject refuseTransmit)
open CryptoVerification.E2E.RAM (SessG advWire gameOf)
open MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TransducerWireSpec WireCodec ansBudgetSum bitsToNat eqOnAnsAt evalRAMPhase natFieldBits
  natToBits nativeGameCodec nativeGameCodecR nativeWire packBits ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLoad ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt runRAMHandleLoop specAnsAt stepFuel supportAnsAt unifBridge
  unpackWords wordBits wordsFor writeWords)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_natToBits
  lawfulBitCodec_addOracleSigma lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_singleOracleSigma
  lawfulBitCodec_sum lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow
  natToBits_length_le ramExec ramExec_det_halt ramExec_det_next ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec ramRunWithin_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt StreamAppendRegs
  and_two_pow_div bitsToNat_append_single exec_bin exec_branch_eq_false exec_branch_eq_true
  exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump exec_load exec_store
  fA linkRegs packBits_getElem packBits_length packBits_mem_lt packBits_nil
  ramRunHaltsAt_of_supportAnsAt regALen regAOut regAPtr regBank regBankSz regCap0 regCap1
  regCap2 regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero streamAppendCode streamAppendCode_exec
  streamAppendCode_length supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA tailBits
  tailBits_length tailBits_nil tail_word_lt tail_word_writeWords unpackWords_congr
  unpackWords_getElem unpackWords_length unpackWords_zero wordsFor_gt_div_of_lt wordsFor_le_self
  wordsFor_mono writeWords_cons writeWords_in writeWords_nil writeWords_out
  writeWords_packBits_snoc)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (narrowHonest restrictHonest
  simulateQ_narrowHonest specHonest supportHonest unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.AutoSessRestRam (blkNoMem blkNoStore blkWritesReg
  instrIsStore instrTouchesMem instrWritesReg ramExec_runSeg ramExec_runSeg_at ramExec_straight_at
  runSeg runSegSafe runSeg_mem_of_no_store runSeg_regs_of_not_written runSeg_touched_of_no_mem
  runStraightData runStraightSafe runStraightTouched stepData stepSafe stepTouched traceStepPC
  traceStepSafe)

namespace Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile

/-! ## §1. Pure `BitCodec`, `Party.sendsIn`, and `RefuseState` table representation lemmas -/

section PureLemmas

theorem lawful_bytes : LawfulBitCodec Bytes :=
  lawfulBitCodec_list (lawfulBitCodec_bitVec 8)

theorem encode_bytes_inj {c₁ c₂ : Bytes} :
    BitCodec.encode c₁ = BitCodec.encode c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h => ?_, congrArg BitCodec.encode⟩
  have h1 := lawful_bytes c₁ []
  have h2 := lawful_bytes c₂ []
  rw [List.append_nil] at h1 h2
  rw [h, h2] at h1
  exact Prod.mk.inj (Option.some.inj h1) |>.1.symm

theorem packBits_eq_iff {w : ℕ} (hw : 0 < w) {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) :
    packBits w bs₁ = packBits w bs₂ ↔ bs₁ = bs₂ := by
  refine ⟨fun hp => ?_, congrArg (packBits w)⟩
  have u1 := unpackWords_writeWords_packBits hw (fun _ => 0) 0 bs₁
  have u2 := unpackWords_writeWords_packBits hw (fun _ => 0) 0 bs₂
  rw [hp, hlen, u2] at u1
  exact u1.symm

/-- Unified parity formula for `P.sendsIn (ep + 1)`: `A` (`pBit = 0`) sends when `ep % 2 = 0`,
`B` (`pBit = 1`) sends when `ep % 2 = 1`. -/
@[expose] def partyBit : Party → ℕ
  | .A => 0
  | .B => 1

@[expose] def partyOfBit (b : ℕ) : Party :=
  if b = 0 then .A else .B

@[simp] theorem partyOfBit_partyBit (P : Party) : partyOfBit (partyBit P) = P := by
  cases P <;> rfl

theorem partyBit_lt_two (P : Party) : partyBit P < 2 := by
  cases P <;> decide

theorem partyBit_other (P : Party) : partyBit P.other = 1 - partyBit P := by
  cases P <;> rfl

theorem sendsIn_succ_eq (P : Party) (ep : ℕ) :
    P.sendsIn (ep + 1) = decide (ep % 2 = partyBit P) := by
  cases P <;> simp only [Party.sendsIn, partyBit]
  · by_cases h : ep % 2 = 0 <;> simp [h] <;> omega
  · by_cases h : ep % 2 = 1
    · have h2 : (ep + 1) % 2 = 0 := by omega
      simp [h, h2]
    · have h2 : (ep + 1) % 2 = 1 := by omega
      simp [h, h2]

theorem encode_party_eq (P : Party) : BitCodec.encode P = [P == .B] := by
  cases P <;> rfl

theorem encode_sess_corr {ℓ : ℕ} (P : Party) :
    BitCodec.encode (Sum.inr P : (SessG ℓ).Domain) = [true, P == .B] := by
  cases P <;> rfl

theorem encode_sess_inject {ℓ : ℕ} (P : Party) (c : Bytes) :
    BitCodec.encode (Sum.inl (.inr (P, c)) : (SessG ℓ).Domain) =
      [false, true, P == .B] ++ BitCodec.encode c := by
  cases P <;> rfl

theorem encode_sess_deliver {ℓ : ℕ} (P : Party) (c : Bytes) :
    BitCodec.encode (Sum.inl (.inl (.inr (P, c))) : (SessG ℓ).Domain) =
      [false, false, true, P == .B] ++ BitCodec.encode c := by
  cases P <;> rfl

theorem encode_sess_chall {ℓ : ℕ} (P : Party) (m₀ m₁ : Plain ℓ) (r : Option (BitVec 512)) :
    BitCodec.encode (Sum.inl (.inl (.inl (.inr (P, m₀, m₁, r)))) : (SessG ℓ).Domain) =
      [false, false, false, true, P == .B] ++ BitCodec.encode (m₀, m₁, r) := by
  cases P <;> rfl

theorem encode_sess_transmit {ℓ : ℕ} (P : Party) (m : Plain ℓ) (r : Option (BitVec 512)) :
    BitCodec.encode (Sum.inl (.inl (.inl (.inl (P, m, r)))) : (SessG ℓ).Domain) =
      [false, false, false, false, P == .B] ++ BitCodec.encode (m, r) := by
  cases P <;> rfl

/-- Logical append-only table entry `(alive, pos, c)` mirroring `RefuseState.trans`. -/
structure TransRec where
  alive : Bool
  pos : Pos
  ct : Bytes

/-- Convert append-only table `es` (oldest first, newest at end) into `RefuseState.trans`
(newest first). -/
@[expose] def recsToTrans : List TransRec → List (Pos × Bytes)
  | [] => []
  | e :: rest => recsToTrans rest ++ if e.alive then [(e.pos, e.ct)] else []

theorem recsToTrans_append_live (es : List TransRec) (pos : Pos) (c : Bytes) :
    recsToTrans (es ++ [⟨true, pos, c⟩]) = (pos, c) :: recsToTrans es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.cons_append, recsToTrans, ih, List.cons_append]

theorem recsToTrans_killPos (es : List TransRec) (pos : Pos) :
    recsToTrans (es.map fun e => { e with alive := e.alive && (e.pos != pos) }) =
      (recsToTrans es).filter (fun pc => pc.1 != pos) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.map_cons, recsToTrans, ih, List.filter_append]
      cases e.alive <;> by_cases hp : (e.pos != pos) = true <;> simp [hp]

/-- Reverse-scan lookup on `es` (from index `es.length - 1` down to `0`) matches `List.find?` on
`recsToTrans es`. -/
@[expose] def revFindPos (P : Party) (cBits : List Bool) : List TransRec → Option Pos
  | [] => none
  | e :: rest =>
      match revFindPos P cBits rest with
      | some pos => some pos
      | none =>
          if e.alive && (e.pos.sender == P.other) && decide (BitCodec.encode e.ct = cBits) then
            some e.pos
          else none

theorem revFindPos_eq_find (P : Party) (c : Bytes) (es : List TransRec) :
    revFindPos P (BitCodec.encode c) es =
      ((recsToTrans es).find? (fun pc => pc.1.sender == P.other && decide (pc.2 = c))).map
        Prod.fst := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [revFindPos, recsToTrans, List.find?_append]
      rcases hR : (recsToTrans rest).find?
          (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) with _ | ⟨pos, ct⟩
      · rw [hR] at ih ⊢
        simp only [Option.map_none, Option.none_or] at ih ⊢
        rw [ih]
        cases hA : e.alive
        · simp
        · simp only [Bool.true_and, ↓reduceIte, List.find?_singleton]
          by_cases hS : (e.pos.sender == P.other) = true
          · simp only [hS, Bool.true_and]
            by_cases hC : e.ct = c
            · subst hC; simp
            · have hNe : BitCodec.encode e.ct ≠ BitCodec.encode c :=
                mt encode_bytes_inj.mp hC
              simp [hC, hNe]
          · simp [hS]
      · rw [hR] at ih ⊢
        simp only [Option.map_some, Option.some_or] at ih ⊢
        rw [ih]

/-- Observable-answer side condition on `SessG ℓ`:
1. any `.transmit` or `.chall` `some c` has `(BitCodec.encode c).length ≤ ctCap`, and
2. any `.inject` `some (.accepted t' i' _)` carries `t', i' < 2 ^ w`.
Satisfied on all honest and intermediate-simulated Session games (`ctCap = 128 * ℓ + 2 ^ 24`,
`Repr_valFitsW`, `NatLeavesLt (2 ^ 60)`). -/
@[expose] def SessHonestAns {ℓ : ℕ} (ctCap w : ℕ) :
    (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop
  | .inl (.inl (.inl (.inl _))), some c => (BitCodec.encode c).length ≤ ctCap
  | .inl (.inl (.inl (.inr _))), some c => (BitCodec.encode c).length ≤ ctCap
  | .inl (.inr _), some (.accepted t' i' _) => t' < 2 ^ (w - 2) ∧ i' < 2 ^ w
  | _, _ => True

private theorem lawful_via_eq {α β : Type} [BitCodec α] [iβ : BitCodec β]
    {f : β → α} {g : α → β} (hEq : iβ = BitCodec.via f g)
    (hα : LawfulBitCodec α) (hfg : ∀ x, g (f x) = x) :
    LawfulBitCodec β := by
  subst hEq
  intro x rest
  change (BitCodec.decode (α := α) (BitCodec.encode (f x) ++ rest)).map
    (fun p => (g p.1, p.2)) = some (x, rest)
  rw [hα (f x) rest]
  simp [hfg x]

theorem lawful_party : LawfulBitCodec Party := by
  intro p rest; cases p <;> rfl

theorem lawful_ghostState_bytes : LawfulBitCodec (GhostState Bytes) := by
  have hPK : LawfulBitCodec PublicKey :=
    lawful_via_eq (f := PublicKey.bytes) (g := PublicKey.mk) rfl
      (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)) (fun k => by cases k; rfl)
  have hIK : LawfulBitCodec IdentityKey :=
    lawful_via_eq (f := IdentityKey.publicKey) (g := IdentityKey.mk) rfl hPK
      (fun k => by cases k; rfl)
  have hSK : LawfulBitCodec PrivateKey :=
    lawful_via_eq (f := PrivateKey.bytes) (g := PrivateKey.mk) rfl
      (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)) (fun k => by cases k; rfl)
  have hKP : LawfulBitCodec KeyPair :=
    lawful_via_eq (f := fun k => (k.publicKey, k.privateKey)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod hPK hSK) (fun k => by cases k; rfl)
  have hCK : LawfulBitCodec ChainKey :=
    lawful_via_eq (f := fun c => (c.key, c.index)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32))
      (fun c => by cases c; rfl)
  have hMKG : LawfulBitCodec MessageKeyGenerator :=
    lawful_via_eq (f := fun m => (m.seed, m.counter)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_bitVec 32))
      (fun m => by cases m; rfl)
  have hSC : LawfulBitCodec SenderChain :=
    lawful_via_eq (f := fun c => (c.ratchetKey, c.chainKey)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod hKP hCK) (fun c => by cases c; rfl)
  have hRC : LawfulBitCodec ReceiverChain :=
    lawful_via_eq (f := fun c => (c.senderRatchetKey, c.chainKey, c.messageKeys))
      (g := fun p => ⟨p.1, p.2.1, p.2.2⟩) rfl
      (lawfulBitCodec_prod hPK
        (lawfulBitCodec_prod (lawfulBitCodec_option hCK) (lawfulBitCodec_list hMKG)))
      (fun c => by cases c; rfl)
  have hSS : LawfulBitCodec (SessionState Bytes) :=
    lawful_via_eq
      (f := fun s => (s.sessionVersion, s.localIdentity, s.remoteIdentity, s.rootKey,
        s.previousCounter, s.senderChain, s.receiverChains, s.pendingPreKey, s.pqRatchetState))
      (g := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
        p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩) rfl
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
        (lawfulBitCodec_prod hIK (lawfulBitCodec_prod (lawfulBitCodec_option hIK)
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
        (lawfulBitCodec_prod (lawfulBitCodec_option hSC)
        (lawfulBitCodec_prod (lawfulBitCodec_list hRC)
        (lawfulBitCodec_prod lawfulBitCodec_bool lawful_bytes))))))))
      (fun s => by cases s; rfl)
  exact lawful_via_eq (f := fun g => (g.party, g.session, g.epoch, g.chainEpochs))
    (g := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) rfl
    (lawfulBitCodec_prod lawful_party
      (lawfulBitCodec_prod hSS (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_list lawfulBitCodec_nat))))
    (fun g => by cases g; rfl)

theorem lawful_recvResult_plain {ℓ : ℕ} : LawfulBitCodec (RecvResult (Plain ℓ)) := by
  have hOpt := lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat
    (lawfulBitCodec_prod lawfulBitCodec_nat
      (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))
  intro r rest
  cases r with
  | rejected => exact congrArg (Option.map _) (hOpt none rest)
  | accepted t i m => exact (congrArg (Option.map _) (hOpt (some (t, i, m)) rest)).trans rfl

theorem lawful_sessG_domain {ℓ : ℕ} : LawfulBitCodec (SessG ℓ).Domain := by
  have hPlain := lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  have hCoins := lawfulBitCodec_option (lawfulBitCodec_bitVec 512)
  exact lawfulBitCodec_sum
    (lawfulBitCodec_sum
      (lawfulBitCodec_sum
        (lawfulBitCodec_sum
          (lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hPlain hCoins))
          (lawfulBitCodec_prod lawful_party
            (lawfulBitCodec_prod hPlain (lawfulBitCodec_prod hPlain hCoins))))
        (lawfulBitCodec_prod lawful_party lawful_bytes))
      (lawfulBitCodec_prod lawful_party lawful_bytes))
    lawful_party

theorem lawful_sessG_range {ℓ : ℕ} (gq : (SessG ℓ).Domain) :
    @LawfulBitCodec ((SessG ℓ).Range gq) (OracleRangeCodec.codec (G := SessG ℓ) gq) := by
  rcases gq with (((_ | _) | _) | _) | _
  · exact lawfulBitCodec_option lawful_bytes
  · exact lawfulBitCodec_option lawful_bytes
  · exact lawfulBitCodec_option lawful_recvResult_plain
  · exact lawfulBitCodec_option lawful_recvResult_plain
  · exact lawfulBitCodec_option lawful_ghostState_bytes

theorem encode_sessG_sigma {ℓ : ℕ} (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨gq, ans⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans := by
  rcases gq with (((_ | _) | _) | _) | _ <;> rfl

theorem encode_prim_sessG_inr {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ}
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q') =
      (true :: BitCodec.encode gq) ++
        @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans := by
  change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (SessG ℓ).Range q') = _
  rw [encode_sessG_sigma, List.cons_append]

theorem partyBit_inj {a b : Party} : partyBit a = partyBit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem revFindPos_append_singleton (P : Party) (cBits : List Bool)
    (xs : List TransRec) (e : TransRec) :
    revFindPos P cBits (xs ++ [e]) =
      if e.alive && (e.pos.sender == P.other) && decide (BitCodec.encode e.ct = cBits) then
        some e.pos
      else revFindPos P cBits xs := by
  induction xs with
  | nil =>
      simp only [List.nil_append, revFindPos]
  | cons x rest ih =>
      simp only [List.cons_append, revFindPos, ih]
      by_cases hE : (e.alive && (e.pos.sender == P.other) &&
          decide (BitCodec.encode e.ct = cBits)) = true
      · simp [hE]
      · simp [hE]

theorem revFindPos_take_succ (P : Party) (cBits : List Bool) (es : List TransRec)
    {j : ℕ} (hj : j < es.length) :
    revFindPos P cBits (es.take (j + 1)) =
      if es[j].alive && (es[j].pos.sender == P.other) &&
          decide (BitCodec.encode es[j].ct = cBits) then
        some es[j].pos
      else revFindPos P cBits (es.take j) := by
  rw [List.take_succ_eq_append_getElem hj, revFindPos_append_singleton]

theorem encode_opt_recv_none {ℓ : ℕ} :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ none = [false] := rfl

theorem encode_opt_recv_rejected {ℓ : ℕ} :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ (some .rejected) = [true, false] := rfl

theorem encode_opt_recv_accepted {ℓ : ℕ} (t' i' : ℕ) (m : Option (Plain ℓ)) :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ (some (.accepted t' i' m)) =
      true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode m)) := rfl

theorem encode_opt_bytes_none :
    @BitCodec.encode (Option Bytes) _ none = [false] := rfl

theorem encode_opt_bytes_some (c : Bytes) :
    @BitCodec.encode (Option Bytes) _ (some c) = true :: BitCodec.encode c := rfl

end PureLemmas

/-! ## §2. Bit-stream, framed-`ℕ`, and word-equality RAM gadgets -/

section Gadgets

theorem progAt_append_left {r : ℕ} {p a b : RAMProgram r} {pc : ℕ}
    (h : ProgAt p pc (a ++ b)) : ProgAt p pc a :=
  fun k hk => by
    rw [h k (by simp [List.length_append]; omega), List.getElem_append_left hk]

theorem progAt_append_right {r : ℕ} {p a b : RAMProgram r} {pc : ℕ}
    (h : ProgAt p pc (a ++ b)) : ProgAt p (pc + a.length) b :=
  fun k hk => by
    have hk' : a.length + k < (a ++ b).length := by simp [List.length_append]; omega
    have h0 := h (a.length + k) hk'
    rw [show pc + (a.length + k) = pc + a.length + k by omega] at h0
    rw [h0, List.getElem_append_right (Nat.le_add_right _ _)]
    simp

/-- Distinctness contract for `rdBitCode` (`8` instructions). -/
structure RdBitRegs {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) : Prop where
  mut_nodup : [rCur, rDst, rS1, rS2].Nodup
  ro_disj : ∀ x ∈ [rBase, rOne, rW], x ∉ [rCur, rDst, rS1, rS2]

/-- Read bit `regs rCur` of packed words at `regs rBase` into `rDst ∈ {0, 1}` and increment `rCur`
(`8` instructions, `8` steps). -/
@[expose] def rdBitCode {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) : RAMProgram r :=
  [ .bin .mod rDst rCur rW,
    .bin .shiftLeft rDst rOne rDst,
    .bin .div rS1 rCur rW,
    .bin .add rS1 rS1 rBase,
    .load rS2 rS1,
    .bin .and rS2 rS2 rDst,
    .bin .div rDst rS2 rDst,
    .bin .add rCur rCur rOne ]

@[simp] theorem rdBitCode_length {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) :
    (rdBitCode rBase rCur rDst rS1 rS2 rOne rW).length = 8 := rfl

theorem rdBitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rDst rS1 rS2 rOne rW : Fin r} {basePC totalBits : ℕ}
    (hw : 0 < w)
    (hR : RdBitRegs rBase rCur rDst rS1 rS2 rOne rW)
    (hProg : ProgAt p basePC (rdBitCode rBase rCur rDst rS1 rS2 rOne rW))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hOne : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hLt : c.data.regs rCur < totalBits)
    (hFitCur1 : Fits w (c.data.regs rCur + 1))
    (hFitAddr : Fits w (c.data.regs rBase + c.data.regs rCur / w))
    (hTime : c.time + 8 ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rBase) totalBits
    let b := bs[c.data.regs rCur]'(by rw [unpackWords_length hw]; exact hLt)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 8 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs rDst = (if b then 1 else 0) ∧
      c'.data.regs rCur = c.data.regs rCur + 1 ∧
      c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs rBase + c.data.regs rCur / w) c.touched ∧
      c'.time = c.time + 8 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rDst, rS1, rS2] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCD, hCS1, hCS2⟩, ⟨hDS1, hDS2⟩, hS1S2, -⟩ := hnd
  have hBN := hR.ro_disj rBase (by simp)
  have hON := hR.ro_disj rOne (by simp)
  have hWN := hR.ro_disj rW (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hBN hON hWN
  let cur := c.data.regs rCur
  let base := c.data.regs rBase
  let rem := cur % w
  let q := cur / w
  let sh := 1 <<< rem
  let addr := base + q
  let wv := c.data.mem addr
  let masked := wv &&& sh
  let bitVal := masked / sh
  have hRemLt : rem < w := Nat.mod_lt cur hw
  have hShEq : sh = 2 ^ rem := by simp [sh, Nat.shiftLeft_eq]
  have hFitRem : Fits w rem := lt_trans hRemLt Nat.lt_two_pow_self
  have hFitSh : Fits w sh := by rw [hShEq]; exact Nat.pow_lt_pow_right (by omega) hRemLt
  have hFitQ : Fits w q := by have := Nat.div_le_self cur w; unfold Fits at hFitCur1 ⊢; omega
  have hFitMask : Fits w masked := by have : masked ≤ sh := Nat.and_le_right; unfold Fits at hFitSh ⊢; omega
  have hBitEq : bitVal = if wv.testBit rem then 1 else 0 := by dsimp [bitVal, masked]; rw [hShEq, and_two_pow_div]
  have hFitBit : Fits w bitVal := by
    rw [hBitEq]; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w]
  have hAddComm : q + base = addr := Nat.add_comm q base
  have hExec := ramExec_straight_at (spec := spec) (w := w) (maxTime := maxTime)
    (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c hpc hProg
    (by seg_simp [rdBitCode, hOne, hW, hCD, hCS1, hCS2, hDS1, hDS2, hS1S2,
          (Ne.symm hCD), (Ne.symm hCS1), (Ne.symm hCS2), (Ne.symm hDS1), (Ne.symm hDS2), (Ne.symm hS1S2),
          hBN.1, hBN.2.1, hBN.2.2.1, hBN.2.2.2, hON.1, hON.2.1, hON.2.2.1, hON.2.2.2,
          hWN.1, hWN.2.1, hWN.2.2.1, hWN.2.2.2, show c.data.regs rCur = cur from rfl,
          show c.data.regs rBase = base from rfl, show cur % w = rem from rfl,
          show 1 <<< rem = sh from rfl, show cur / w = q from rfl, hAddComm,
          show c.data.mem addr = wv from rfl, show wv &&& sh = masked from rfl,
          show masked / sh = bitVal from rfl, hFitRem, hFitSh, hFitQ, show Fits w addr from hFitAddr, hFitMask, hFitBit, show Fits w (cur + 1) from hFitCur1])
    (by rw [rdBitCode_length]; exact hTime)
  have hUnpBit : (unpackWords w c.data.mem base totalBits)[cur]'(by
      rw [unpackWords_length hw]; exact hLt) = wv.testBit rem :=
    unpackWords_getElem hw c.data.mem base totalBits cur hLt
  refine ⟨_, hExec, rfl, by seg_simp [rdBitCode], ?_, ?_, rfl, ?_, rfl, ?_⟩
  · dsimp only; rw [hUnpBit, ← hBitEq]
    seg_simp [rdBitCode, hOne, hW, hCD, hCS1, hCS2, hDS1, hDS2, hS1S2,
      (Ne.symm hCD), (Ne.symm hCS1), (Ne.symm hCS2), (Ne.symm hDS1), (Ne.symm hDS2), (Ne.symm hS1S2),
      hBN.1, hBN.2.1, hBN.2.2.1, hBN.2.2.2, hON.1, hON.2.1, hON.2.2.1, hON.2.2.2,
      hWN.1, hWN.2.1, hWN.2.2.1, hWN.2.2.2, show c.data.regs rCur = cur from rfl,
      show c.data.regs rBase = base from rfl, show cur % w = rem from rfl,
      show 1 <<< rem = sh from rfl, show cur / w = q from rfl, hAddComm,
      show c.data.mem addr = wv from rfl, show wv &&& sh = masked from rfl,
      show masked / sh = bitVal from rfl]
  · seg_simp [rdBitCode, hOne, hW, hCD, hCS1, hCS2, hDS1, hDS2, hS1S2,
      (Ne.symm hCD), (Ne.symm hCS1), (Ne.symm hCS2), (Ne.symm hDS1), (Ne.symm hDS2), (Ne.symm hS1S2),
      hON.1, hON.2.1, hON.2.2.1, hON.2.2.2]
  · seg_simp [rdBitCode, hW, hCD, hBN.2.1, hBN.2.2.1, hWN.2.1]; rw [Nat.add_comm]
  · intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    seg_simp [rdBitCode, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2]

/-- Distinctness contract for `bitSlicePackCode` (`23` instructions). -/
structure BitSliceRegs {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r) : Prop where
  mut_nodup : [rDstLen, rIdx, rT1, rT2, rT3].Nodup
  ro_disj : ∀ x ∈ [rSrcBase, rSrcOff, rLen, rDstBase, rZero, rOne, rW],
    x ∉ [rDstLen, rIdx, rT1, rT2, rT3]

/-- Extract `regs rLen` bits starting at bit offset `regs rSrcOff` of `regs rSrcBase` into
`writeWords mem (regs rDstBase) (packBits w slice)` (`23` instructions, `≤ 22 * len + 3` steps). -/
@[expose] def bitSlicePackCode {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r)
    (basePC : ℕ) : RAMProgram r :=
  let o := basePC + 2
  [ .const rDstLen 0,
    .const rIdx 0,
    .branch (.eq rIdx rLen) (o + 22),
    .bin .add rT3 rSrcOff rIdx,
    .bin .div rT1 rT3 rW,
    .bin .add rT1 rSrcBase rT1,
    .load rT2 rT1,
    .bin .mod rT1 rT3 rW,
    .bin .shiftLeft rT1 rOne rT1,
    .bin .and rT2 rT2 rT1,
    .bin .div rT1 rT2 rT1,
    .bin .mod rT2 rDstLen rW,
    .bin .div rT3 rDstLen rW,
    .bin .add rT3 rDstBase rT3,
    .branch (.eq rT2 rZero) (o + 14),
    .jump (o + 15),
    .store rT3 rZero,
    .bin .shiftLeft rT1 rT1 rT2,
    .load rT2 rT3,
    .bin .or rT2 rT2 rT1,
    .store rT3 rT2,
    .bin .add rDstLen rDstLen rOne,
    .bin .add rIdx rIdx rOne,
    .jump o ]

@[simp] theorem bitSlicePackCode_length {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r)
    (basePC : ℕ) :
    (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
      rZero rOne rW rIdx rT1 rT2 rT3 basePC).length = 24 := rfl

private theorem bitSlicePackCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : BitSliceRegs rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3)
    (hProg : ProgAt p basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
      rZero rOne rW rIdx rT1 rT2 rT3 basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hDisj : r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen) ≤ r0 rDstBase ∨
      r0 rDstBase + wordsFor w (r0 rLen) ≤ r0 rSrcBase)
    (hFitEnd : Fits w (r0 rSrcOff + r0 rLen))
    (hFitSAddr : Fits w (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)))
    (hFitLen : Fits w (r0 rLen))
    (hFitDAddr : Fits w (r0 rDstBase + wordsFor w (r0 rLen))) :
    ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rLen →
      c.pc = basePC + 2 →
      c.data.regs rIdx = k →
      c.data.regs rDstLen = k →
      c.data.mem = writeWords m0 (r0 rDstBase)
        (packBits w (((unpackWords w m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen)).drop
          (r0 rSrcOff)).take k)) →
      (∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪
        Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)) ∪
        Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (r0 rLen)) →
      c.time + (22 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 24 ∧
        c'.data.regs rDstLen = r0 rLen ∧
        c'.data.mem = writeWords m0 (r0 rDstBase)
          (packBits w ((unpackWords w m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen)).drop
            (r0 rSrcOff))) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪
          Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)) ∪
          Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (r0 rLen)) ∧
        c'.time ≤ c.time + (22 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c'.data.regs rg = r0 rg
  | 0, k, c, hkrem, hpc, hIdx, hDL, hMem, hFr, hTc, hTime => by
      have hk : k = r0 rLen := by omega
      subst hk
      have hLenC : c.data.regs rLen = r0 rLen := hFr rLen (hR.ro_disj rLen (by simp))
      have hExec := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 1 c hpc
        (by seg_simp [bitSlicePackCode, hIdx, hLenC]) (by omega)
      have hDropLen : ((unpackWords w m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen)).drop
          (r0 rSrcOff)).length = r0 rLen := by
        rw [List.length_drop, unpackWords_length hw]; omega
      rw [List.take_of_length_le (le_of_eq hDropLen)] at hMem
      exact ⟨_, hExec, by seg_simp [bitSlicePackCode, hIdx, hLenC],
        by seg_simp [bitSlicePackCode, hIdx, hLenC, hDL],
        by seg_simp [bitSlicePackCode, hIdx, hLenC, hMem], rfl,
        by seg_simp [bitSlicePackCode, hIdx, hLenC]; exact hTc, by dsimp; omega,
        fun rg hrg => by seg_simp [bitSlicePackCode, hIdx, hLenC]; exact hFr rg hrg⟩
  | rem + 1, k, c, hkrem, hpc, hIdx, hDL, hMem, hFr, hTc, hTime => by
      have hkLt : k < r0 rLen := by omega
      have hnd := hR.mut_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hDL_I, hDL_1, hDL_2, hDL_3⟩, ⟨hI_1, hI_2, hI_3⟩, ⟨h1_2, h1_3⟩, h2_3, -⟩ := hnd
      have nSO := hR.ro_disj rSrcOff (by simp); have nSB := hR.ro_disj rSrcBase (by simp)
      have nDB := hR.ro_disj rDstBase (by simp); have nLn := hR.ro_disj rLen (by simp)
      have nZ := hR.ro_disj rZero (by simp); have nO := hR.ro_disj rOne (by simp); have nW := hR.ro_disj rW (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nSO nSB nDB nLn nZ nO nW
      have hSB_C := hFr rSrcBase (hR.ro_disj rSrcBase (by simp))
      have hSO_C := hFr rSrcOff (hR.ro_disj rSrcOff (by simp))
      have hLn_C := hFr rLen (hR.ro_disj rLen (by simp))
      have hDB_C := hFr rDstBase (hR.ro_disj rDstBase (by simp))
      have hZ_C := (hFr rZero (hR.ro_disj rZero (by simp))).trans hZ
      have hO_C := (hFr rOne (hR.ro_disj rOne (by simp))).trans hO
      have hW_C := (hFr rW (hR.ro_disj rW (by simp))).trans hW
      let slice := (unpackWords w m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen)).drop (r0 rSrcOff)
      let curAcc := slice.take k
      have hSliceLen : slice.length = r0 rLen := by simp [slice, List.length_drop, unpackWords_length hw]
      have hAccLen : curAcc.length = k := by simp [curAcc, List.length_take, hSliceLen, Nat.min_eq_left (le_of_lt hkLt)]
      let pos := r0 rSrcOff + k
      have hPosLt : pos < r0 rSrcOff + r0 rLen := by omega
      let b := slice[k]'(by rw [hSliceLen]; exact hkLt)
      have hb_eq : b = (m0 (r0 rSrcBase + pos / w)).testBit (pos % w) := by
        dsimp [b, slice]; rw [List.getElem_drop]
        exact unpackWords_getElem hw m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen) pos hPosLt
      have hSrcQ : pos / w < wordsFor w (r0 rSrcOff + r0 rLen) := wordsFor_gt_div_of_lt hw hPosLt
      have hDstQ : k / w < wordsFor w (r0 rLen) := wordsFor_gt_div_of_lt hw hkLt
      have hReadSrc : c.data.mem (r0 rSrcBase + pos / w) = m0 (r0 rSrcBase + pos / w) := by
        rw [hMem]; apply writeWords_out; rw [packBits_length hw, hAccLen]
        have hkw := wordsFor_mono w (le_of_lt hkLt); have := Nat.zero_le (pos / w)
        rcases hDisj with hd | hd <;> [left; right] <;> omega
      have hFitPos : Fits w pos := by unfold Fits at hFitEnd ⊢; omega
      have hFitPQ : Fits w (pos / w) := by have := Nat.div_le_self pos w; unfold Fits at hFitPos ⊢; omega
      have hFitSA : Fits w (r0 rSrcBase + pos / w) := by unfold Fits at hFitSAddr ⊢; omega
      have hPRemLt : pos % w < w := Nat.mod_lt pos hw
      have hFitPRem : Fits w (pos % w) := lt_trans hPRemLt Nat.lt_two_pow_self
      let shS := 1 <<< (pos % w)
      have hShSEq : shS = 2 ^ (pos % w) := by simp [shS, Nat.shiftLeft_eq]
      have hFitShS : Fits w shS := by rw [hShSEq]; exact Nat.pow_lt_pow_right (by omega) hPRemLt
      let wvS := m0 (r0 rSrcBase + pos / w)
      let mskS := wvS &&& shS
      have hFitMskS : Fits w mskS := by have : mskS ≤ shS := Nat.and_le_right; unfold Fits at hFitShS ⊢; omega
      let bitN := if b then 1 else 0
      have hDivS : mskS / shS = bitN := by dsimp [mskS, bitN]; rw [hShSEq, and_two_pow_div, hb_eq]
      have hFitBitN : Fits w bitN := by dsimp [bitN]; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w]
      have hKRemLt : k % w < w := Nat.mod_lt k hw
      have hFitKRem : Fits w (k % w) := lt_trans hKRemLt Nat.lt_two_pow_self
      have hFitKQ : Fits w (k / w) := by have := Nat.div_le_self k w; unfold Fits at hFitLen ⊢; omega
      have hFitDA : Fits w (r0 rDstBase + k / w) := by unfold Fits at hFitDAddr ⊢; omega
      have hFitK1 : Fits w (k + 1) := by unfold Fits at hFitLen ⊢; omega
      let shD := bitN <<< (k % w)
      have hFitShD : Fits w shD := by
        dsimp [shD, bitN]; split
        · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hKRemLt
        · simp; exact Nat.two_pow_pos w
      let newW := bitsToNat (tailBits w curAcc ++ [b])
      have hNewWLt : Fits w newW := tail_word_lt hw curAcc b
      have hkNe : k ≠ r0 rLen := by omega
      have hSeg12 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 12 c hpc
        (by seg_simp [bitSlicePackCode, hIdx, hDL, hLn_C, hSO_C, hSB_C, hDB_C, hO_C, hW_C, hkNe,
              hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
              (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
              (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3),
              nSO.2.2.1, nSO.2.2.2.1, nSO.2.2.2.2, nSB.2.2.1, nSB.2.2.2.1, nSB.2.2.2.2,
              nDB.2.2.1, nDB.2.2.2.1, nDB.2.2.2.2, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2,
              nW.2.2.1, nW.2.2.2.1, nW.2.2.2.2, hReadSrc, show r0 rSrcOff + k = pos from rfl,
              show m0 (r0 rSrcBase + pos / w) = wvS from rfl, show 1 <<< (pos % w) = shS from rfl,
              show wvS &&& shS = mskS from rfl, hDivS,
              hFitPos, hFitPQ, hFitSA, hFitPRem, hFitShS, hFitMskS, hFitBitN, hFitKRem, hFitKQ, hFitDA])
        (by omega)
      set res12 := runSeg basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
        rZero rOne rW rIdx rT1 rT2 rT3 basePC) 12 (basePC + 2) c.data c.touched
      let c₁₂ : RAMCfg r := { c with pc := res12.1, data := res12.2.1, time := c.time + 12, touched := res12.2.2 }
      have hRes12 : c₁₂.pc = basePC + 14 ∧ c₁₂.data.mem = c.data.mem ∧
          c₁₂.touched = insert (r0 rSrcBase + pos / w) c.touched ∧
          c₁₂.data.regs rT1 = bitN ∧ c₁₂.data.regs rT2 = k % w ∧
          c₁₂.data.regs rT3 = r0 rDstBase + k / w ∧
          c₁₂.data.regs rDstLen = k ∧ c₁₂.data.regs rIdx = k ∧
          c₁₂.data.regs rZero = 0 ∧ c₁₂.data.regs rOne = 1 := by
        dsimp [c₁₂, res12]
        seg_simp [bitSlicePackCode, hIdx, hDL, hLn_C, hSO_C, hSB_C, hDB_C, hZ_C, hO_C, hW_C, hkNe,
          hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
          (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
          (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3),
          nSO.2.2.1, nSO.2.2.2.1, nSO.2.2.2.2, nSB.2.2.1, nSB.2.2.2.1, nSB.2.2.2.2,
          nDB.2.2.1, nDB.2.2.2.1, nDB.2.2.2.2, nZ.2.2.1, nZ.2.2.2.1, nZ.2.2.2.2,
          nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2, nW.2.2.1, nW.2.2.2.1, nW.2.2.2.2,
          hReadSrc, show r0 rSrcOff + k = pos from rfl,
          show m0 (r0 rSrcBase + pos / w) = wvS from rfl, show 1 <<< (pos % w) = shS from rfl,
          show wvS &&& shS = mskS from rfl, hDivS]
      obtain ⟨hPc12, hMem12, hTch12, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12⟩ := hRes12
      have hFr12 : ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c₁₂.data.regs rg = r0 rg := by
        intro rg hrg; have hrg0 := hFr rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [c₁₂, res12]
        seg_simp [bitSlicePackCode, hIdx, hLn_C, hkNe, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2, hrg0]
      have hTakeSucc : slice.take (k + 1) = curAcc ++ [b] := by
        dsimp [curAcc, b]; exact List.take_succ_eq_append_getElem (by rw [hSliceLen]; exact hkLt)
      have hFinish : ∀ (c₂₂ : RAMCfg r),
          ramExec (spec := spec) w p maxTime c₁₂ = ramExec (spec := spec) w p maxTime c₂₂ →
          c₂₂.pc = basePC + 2 → c₂₂.data.regs rIdx = k + 1 → c₂₂.data.regs rDstLen = k + 1 →
          c₂₂.data.mem = writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) →
          c₂₂.queries = c.queries → c₂₂.time ≤ c.time + 21 →
          c₂₂.touched ⊆ insert (r0 rDstBase + k / w) (insert (r0 rSrcBase + pos / w) c.touched) →
          (∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c₂₂.data.regs rg = r0 rg) →
          ∃ c' : RAMCfg r,
            ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            c'.pc = basePC + 24 ∧ c'.data.regs rDstLen = r0 rLen ∧
            c'.data.mem = writeWords m0 (r0 rDstBase)
              (packBits w ((unpackWords w m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen)).drop (r0 rSrcOff))) ∧
            c'.queries = c.queries ∧
            c'.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)) ∪
              Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (r0 rLen)) ∧
            c'.time ≤ c.time + (22 * (rem + 1) + 1) ∧
            ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
        intro c₂₂ hs9 hpc22 hidx22 hdl22 hmem22 hq22 ht22 htc22 hfr22
        have hTc22 : c₂₂.touched ⊆ t0 ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)) ∪
            Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (r0 rLen)) := fun x hx => by
          rcases Finset.mem_insert.1 (htc22 hx) with rfl | hx1
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hDstQ _⟩)
          · rcases Finset.mem_insert.1 hx1 with rfl | hx2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hSrcQ _⟩))
            · exact hTc hx2
        obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
          bitSlicePackCode_loop (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0 hZ hO hW
            hDisj hFitEnd hFitSAddr hFitLen hFitDAddr rem (k + 1) c₂₂ (by omega) hpc22 hidx22 hdl22
            (by rw [hTakeSucc]; exact hmem22) hfr22 hTc22 (by omega)
        have hsTo12 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁₂ := by
          simpa [c₁₂, res12] using hSeg12
        exact ⟨c', hsTo12.trans (hs9.trans hc'), hpc', hdl', hmem',
          hq'.trans hq22, htc', by omega, hrg'⟩
      by_cases hmod0 : k % w = 0
      · have hOr0 : 0 ||| bitN = newW := by
          have hmodAcc : curAcc.length % w = 0 := by rw [hAccLen]; exact hmod0
          rw [Nat.zero_or, show newW = bitsToNat (tailBits w curAcc ++ [b]) from rfl, tailBits_nil hmodAcc]
          dsimp [bitN]; cases b <;> simp [bitsToNat]
        have hUpd0 : Function.update (Function.update c₁₂.data.mem (r0 rDstBase + k / w) 0)
            (r0 rDstBase + k / w) newW = writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
          rw [Function.update_idem, hMem12, hMem, writeWords_packBits_snoc hw, hAccLen]
        have hExec9 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 9 c₁₂ hPc12
          (by seg_simp [bitSlicePackCode, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12, hmod0,
                hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
                (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
                (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3), nO.1, nO.2.1, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2,
                Nat.shiftLeft_zero, hOr0, hFitBitN, hNewWLt, hFitK1])
          (by dsimp [c₁₂]; omega)
        set res9 := runSeg basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
          rZero rOne rW rIdx rT1 rT2 rT3 basePC) 9 (basePC + 14) c₁₂.data c₁₂.touched
        have hRes9 : res9.1 = basePC + 2 ∧ res9.2.1.regs rIdx = k + 1 ∧ res9.2.1.regs rDstLen = k + 1 ∧
            res9.2.1.mem = Function.update (Function.update c₁₂.data.mem (r0 rDstBase + k / w) 0) (r0 rDstBase + k / w) newW ∧
            res9.2.2 = insert (r0 rDstBase + k / w) (insert (r0 rDstBase + k / w) (insert (r0 rDstBase + k / w) c₁₂.touched)) := by
          dsimp [res9]
          seg_simp [bitSlicePackCode, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12, hmod0,
            hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
            (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
            (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3), nO.1, nO.2.1, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2,
            Nat.shiftLeft_zero, hOr0]
        refine hFinish { c₁₂ with pc := res9.1, data := res9.2.1, time := c₁₂.time + 9, touched := res9.2.2 }
          (by simpa [res9] using hExec9) hRes9.1 hRes9.2.1 hRes9.2.2.1 (hRes9.2.2.2.1.trans hUpd0) rfl
          (by dsimp [c₁₂]; omega)
          (fun x hx => by dsimp at hx; rw [hRes9.2.2.2.2, hTch12] at hx; simpa [Finset.insert_idem] using hx)
          (fun rg hrg => by
            have hrg12 := hFr12 rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            dsimp [res9]; seg_simp [bitSlicePackCode, hT2_12, hZ12, hmod0, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg12])
      · have hOr1 : c₁₂.data.mem (r0 rDstBase + k / w) ||| shD = newW := by
          have hmodAcc : curAcc.length % w ≠ 0 := by rw [hAccLen]; exact hmod0
          dsimp [newW]; rw [hMem12, ← hAccLen, hMem, tail_word_writeWords hw m0 (r0 rDstBase) curAcc hmodAcc,
            bitsToNat_append_single, tailBits_length, hAccLen]
        have hUpd1 : Function.update c₁₂.data.mem (r0 rDstBase + k / w) newW =
            writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
          rw [hMem12, hMem, writeWords_packBits_snoc hw, hAccLen]
        have hExec9 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 9 c₁₂ hPc12
          (by seg_simp [bitSlicePackCode, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12, hmod0,
                hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
                (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
                (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3), nO.1, nO.2.1, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2,
                show bitN <<< (k % w) = shD from rfl, hOr1, hFitShD, hNewWLt, hFitK1])
          (by dsimp [c₁₂]; omega)
        set res9 := runSeg basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
          rZero rOne rW rIdx rT1 rT2 rT3 basePC) 9 (basePC + 14) c₁₂.data c₁₂.touched
        have hRes9 : res9.1 = basePC + 2 ∧ res9.2.1.regs rIdx = k + 1 ∧ res9.2.1.regs rDstLen = k + 1 ∧
            res9.2.1.mem = Function.update c₁₂.data.mem (r0 rDstBase + k / w) newW ∧
            res9.2.2 = insert (r0 rDstBase + k / w) (insert (r0 rDstBase + k / w) c₁₂.touched) := by
          dsimp [res9]
          seg_simp [bitSlicePackCode, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12, hmod0,
            hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
            (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1), (Ne.symm hI_2), (Ne.symm hI_3),
            (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3), nO.1, nO.2.1, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2,
            show bitN <<< (k % w) = shD from rfl, hOr1]
        refine hFinish { c₁₂ with pc := res9.1, data := res9.2.1, time := c₁₂.time + 9, touched := res9.2.2 }
          (by simpa [res9] using hExec9) hRes9.1 hRes9.2.1 hRes9.2.2.1 (hRes9.2.2.2.1.trans hUpd1) rfl
          (by dsimp [c₁₂]; omega)
          (fun x hx => by dsimp at hx; rw [hRes9.2.2.2.2, hTch12] at hx; simpa [Finset.insert_idem] using hx)
          (fun rg hrg => by
            have hrg12 := hFr12 rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            dsimp [res9]; seg_simp [bitSlicePackCode, hT2_12, hZ12, hmod0, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg12])

theorem bitSlicePackCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : BitSliceRegs rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3)
    (hProg : ProgAt p basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
      rZero rOne rW rIdx rT1 rT2 rT3 basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDisj : c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcOff + c.data.regs rLen) ≤
        c.data.regs rDstBase ∨
      c.data.regs rDstBase + wordsFor w (c.data.regs rLen) ≤ c.data.regs rSrcBase)
    (hFitEnd : Fits w (c.data.regs rSrcOff + c.data.regs rLen))
    (hFitSAddr : Fits w (c.data.regs rSrcBase +
      wordsFor w (c.data.regs rSrcOff + c.data.regs rLen)))
    (hFitLen : Fits w (c.data.regs rLen))
    (hFitDAddr : Fits w (c.data.regs rDstBase + wordsFor w (c.data.regs rLen)))
    (hTime : c.time + (22 * c.data.regs rLen + 3) ≤ maxTime) :
    let slice := (unpackWords w c.data.mem (c.data.regs rSrcBase)
      (c.data.regs rSrcOff + c.data.regs rLen)).drop (c.data.regs rSrcOff)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧
      c'.data.regs rDstLen = c.data.regs rLen ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs rDstBase) (packBits w slice) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrcBase)
          (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcOff + c.data.regs rLen)) ∪
        Finset.Ico (c.data.regs rDstBase)
          (c.data.regs rDstBase + wordsFor w (c.data.regs rLen)) ∧
      c'.time ≤ c.time + (22 * c.data.regs rLen + 3) ∧
      ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c hpc
    (by seg_simp [bitSlicePackCode, hFit0]) (by omega)
  set res2 := runSeg basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
    rZero rOne rW rIdx rT1 rT2 rT3 basePC) 2 basePC c.data c.touched
  let c₂ : RAMCfg r := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hRes2 : c₂.pc = basePC + 2 ∧ c₂.data.regs rIdx = 0 ∧ c₂.data.regs rDstLen = 0 ∧
      c₂.data.mem = c.data.mem ∧ c₂.touched = c.touched := by
    dsimp [c₂, res2]; seg_simp [bitSlicePackCode, hnd.1.1]
  obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
    bitSlicePackCode_loop (spec := spec) (maxTime := maxTime) hw hR hProg c.data.mem c.data.regs
      c.touched hZ hO hW hDisj hFitEnd hFitSAddr hFitLen hFitDAddr (c.data.regs rLen) 0 c₂
      (Nat.zero_add _) hRes2.1 hRes2.2.1 hRes2.2.2.1
      (by rw [hRes2.2.2.2.1]; simp [packBits_nil, writeWords_nil])
      (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; dsimp [c₂, res2]; seg_simp [bitSlicePackCode, hrg.1, hrg.2.1])
      (by rw [hRes2.2.2.2.2]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      (by dsimp [c₂]; omega)
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, res2] using hExec2
  exact ⟨c', hs0.trans hc', hpc', hdl', hmem', hq', htc', by dsimp [c₂] at ht'; omega, hrg'⟩

/-- Distinctness contract for `rdBoundedNatCode` (`28` instructions). -/
structure RdNatRegs {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) : Prop where
  mut_nodup : [rCur, rAcc, rCnt, rT1, rT2, rT3].Nodup
  ro_disj : ∀ x ∈ [rBase, rEnd, rZero, rOne, rW], x ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3]

theorem RdNatRegs.rdBit {r : ℕ}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r}
    (h : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW) :
    RdBitRegs rBase rCur rT1 rT2 rT3 rOne rW := by
  have hnd := h.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨by simp [List.nodup_cons, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2,
    hnd.2.2.2.1.1, hnd.2.2.2.1.2, hnd.2.2.2.2], ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have h0 : x ∈ [rBase, rEnd, rZero, rOne, rW] := by rcases hx with rfl | rfl | rfl <;> simp
  have hd := h.ro_disj x h0
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd ⊢
  exact ⟨hd.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

/-- Read a framed `BitCodec.encode (v : ℕ)` starting at bit `rCur` of `(rBase, rEnd)` (`28`
instructions, clamping bit accumulation past `w` bits so `Fits w` holds on arbitrary bitstrings,
and recovering exact `v` whenever `v < 2 ^ w`). -/
@[expose] def rdBoundedNatCode {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) (basePC : ℕ) :
    RAMProgram r :=
  let o := basePC + 2
  [ .const rAcc 0,
    .const rCnt 0,
    .bin .add rT1 rCur rOne,
    .branch (.lt rT1 rEnd) (o + 3),
    .jump (basePC + 28) ] ++
  rdBitCode rBase rCur rT1 rT2 rT3 rOne rW ++
  [ .branch (.eq rT1 rZero) (o + 25) ] ++
  rdBitCode rBase rCur rT1 rT2 rT3 rOne rW ++
  [ .branch (.eq rCnt rW) o,
    .bin .shiftLeft rT2 rT1 rCnt,
    .bin .or rAcc rAcc rT2,
    .bin .add rCnt rCnt rOne,
    .jump o,
    .bin .add rCur rCur rOne ]

@[simp] theorem rdBoundedNatCode_length {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) (basePC : ℕ) :
    (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC).length = 28 :=
  rfl

private theorem rdBoundedNatCode_progAt {r : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3
      rZero rOne rW basePC)) :
    let o := basePC + 2
    ProgAt p (o + 3) (rdBitCode rBase rCur rT1 rT2 rT3 rOne rW) ∧
    ProgAt p (o + 12) (rdBitCode rBase rCur rT1 rT2 rT3 rOne rW) := by
  have h1 := progAt_append_left hProg; have h2 := progAt_append_left h1; have h3 := progAt_append_left h2
  exact ⟨by simpa [Nat.add_assoc] using progAt_append_right h3,
    by simpa [List.length_append, rdBitCode_length, show basePC + (5 + 8 + 1) = basePC + 2 + 12 by omega] using progAt_append_right h1⟩

private theorem rdBoundedNatCode_step_short {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (hO : r0 rOne = 1) (hFitEnd1 : Fits w (r0 rEnd + 1))
    (c : RAMCfg r) (hCurLe : c.data.regs rCur ≤ r0 rEnd) (hGe : ¬ (c.data.regs rCur + 1 < r0 rEnd))
    (hpc : c.pc = basePC + 2) (hMem : c.data.mem = m0)
    (hFr : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg)
    (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = m0 ∧
      c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rCur = c.data.regs rCur ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.time = c.time + 3 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
  have hnd := hR.mut_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hC1, _⟩, ⟨_, hA1, _⟩, _⟩ := hnd
  have nE := hR.ro_disj rEnd (by simp); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nE
  have hE_C := hFr rEnd (hR.ro_disj rEnd (by simp)); have hO_C := (hFr rOne (hR.ro_disj rOne (by simp))).trans hO
  have hFitCur1 : Fits w (c.data.regs rCur + 1) := by unfold Fits at hFitEnd1 ⊢; omega
  have hExec := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 3 c hpc
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hO_C, hE_C, nE.2.2.2.1, hGe, hFitCur1]) (by omega)
  set res := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC) 3 (basePC + 2) c.data c.touched
  have hEv : res.1 = basePC + 28 ∧ res.2.1.mem = m0 ∧ res.2.1.regs rAcc = c.data.regs rAcc ∧
      res.2.1.regs rCur = c.data.regs rCur ∧ res.2.2 = c.touched ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → res.2.1.regs rg = r0 rg := by
    dsimp [res]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hO_C, hE_C, nE.2.2.2.1, hGe, hMem, hA1, hC1]
    intro rg hrg; have hrg0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [hrg.2.2.2.1, hrg0]
  exact ⟨_, hExec, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, rfl, hEv.2.2.2.2.1, rfl, hEv.2.2.2.2.2⟩

private theorem rdBoundedNatCode_step_rd1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hFitEnd1 : Fits w (r0 rEnd + 1)) (hFitAddr : Fits w (r0 rBase + wordsFor w (r0 rEnd)))
    (c : RAMCfg r) (hLt2 : c.data.regs rCur + 1 < r0 rEnd)
    (hpc : c.pc = basePC + 2) (hMem : c.data.mem = m0)
    (hFr : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg)
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)))
    (hTime : c.time + 10 ≤ maxTime) :
    let bs := unpackWords w m0 (r0 rBase) (r0 rEnd)
    let bTag := bs[c.data.regs rCur]'(by rw [unpackWords_length hw]; omega)
    ∃ c₃ : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ ∧
      c₃.pc = basePC + 13 ∧ c₃.data.mem = m0 ∧
      c₃.data.regs rT1 = (if bTag then 1 else 0) ∧
      c₃.data.regs rCur = c.data.regs rCur + 1 ∧
      c₃.data.regs rAcc = c.data.regs rAcc ∧ c₃.data.regs rCnt = c.data.regs rCnt ∧
      c₃.queries = c.queries ∧
      c₃.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) ∧
      c₃.time = c.time + 10 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c₃.data.regs rg = r0 rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, hCCn, hC1, _⟩, ⟨_, hA1, hA2, hA3⟩, ⟨hCn1, hCn2, hCn3⟩, _⟩ := hnd
  have nB := hR.ro_disj rBase (by simp); have nE := hR.ro_disj rEnd (by simp)
  have nO := hR.ro_disj rOne (by simp); have nW := hR.ro_disj rW (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nB nE nO nW
  have hB_C := hFr rBase (hR.ro_disj rBase (by simp))
  have hE_C := hFr rEnd (hR.ro_disj rEnd (by simp))
  have hO_C := (hFr rOne (hR.ro_disj rOne (by simp))).trans hO
  have hW_C := (hFr rW (hR.ro_disj rW (by simp))).trans hW
  have hFitCur1 : Fits w (c.data.regs rCur + 1) := by unfold Fits at hFitEnd1 ⊢; omega
  have hQ1 : c.data.regs rCur / w < wordsFor w (r0 rEnd) := wordsFor_gt_div_of_lt hw (by omega)
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c hpc
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
          hO_C, hE_C, nE.2.2.2.1, hLt2, hFitCur1]) (by omega)
  set res2 := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
    2 (basePC + 2) c.data c.touched
  let c₂ : RAMCfg r := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hRes2 : c₂.pc = basePC + 2 + 3 ∧ c₂.data.mem = m0 ∧ c₂.touched = c.touched ∧
      c₂.data.regs rCur = c.data.regs rCur ∧ c₂.data.regs rAcc = c.data.regs rAcc ∧
      c₂.data.regs rCnt = c.data.regs rCnt ∧ c₂.data.regs rBase = r0 rBase ∧
      c₂.data.regs rOne = 1 ∧ c₂.data.regs rW = w := by
    dsimp [c₂, res2]
    seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
      hO_C, hE_C, hB_C, hW_C, hMem, hLt2, hC1, hA1, hCn1, nE.2.2.2.1, nB.2.2.2.1, nO.2.2.2.1, nW.2.2.2.1]
  obtain ⟨hPc2, hMem2, hTch2, hCur2, hAcc2, hCnt2, hB2, hO2, hW2⟩ := hRes2
  obtain ⟨hRd1, _⟩ := rdBoundedNatCode_progAt hProg
  obtain ⟨c₃, hsRd1, hpc3, hmem3, hd3, hcur3, hq3, htc3, ht3, hfr3⟩ :=
    rdBitCode_exec (spec := spec) (maxTime := maxTime) (totalBits := r0 rEnd) hw hR.rdBit hRd1 c₂ hPc2
      hO2 hW2 (by rw [hCur2]; omega) (by rw [hCur2]; exact hFitCur1)
      (by rw [hB2, hCur2]; unfold Fits at hFitAddr ⊢; omega) (by dsimp [c₂]; omega)
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, res2] using hExec2
  refine ⟨c₃, hs0.trans hsRd1, by omega, hmem3.trans hMem2,
    by rw [hd3]; simp only [hMem2, hB2, hCur2], hcur3.trans (congrArg (· + 1) hCur2),
    (hfr3 rAcc (by simp [Ne.symm hCA, hA1, hA2, hA3])).trans hAcc2,
    (hfr3 rCnt (by simp [Ne.symm hCCn, hCn1, hCn2, hCn3])).trans hCnt2, hq3,
    fun x hx => by
      rw [htc3, hB2, hCur2, hTch2] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hQ1 _⟩)
      · exact hTc hx',
    by dsimp [c₂] at ht3; omega,
    fun rg hrg => by
      have hrg0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [hfr3 rg (by simp [hrg.1, hrg.2.2.2.1, hrg.2.2.2.2])]
      dsimp [c₂, res2]
      seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
        hO_C, hE_C, nE.2.2.2.1, hLt2, hrg.2.2.2.1, hrg0]⟩

private theorem rdBoundedNatCode_step_stop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hFitEnd1 : Fits w (r0 rEnd + 1)) (hFitAddr : Fits w (r0 rBase + wordsFor w (r0 rEnd)))
    (c : RAMCfg r) (hLt2 : c.data.regs rCur + 1 < r0 rEnd)
    (hTag0 : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur]'(by rw [unpackWords_length hw]; omega) = false)
    (hpc : c.pc = basePC + 2) (hMem : c.data.mem = m0)
    (hFr : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg)
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)))
    (hTime : c.time + 12 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = m0 ∧
      c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rCur = c.data.regs rCur + 2 ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) ∧
      c'.time = c.time + 12 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, _⟩, _⟩ := hnd
  obtain ⟨c₃, hs1, hpc3, hmem3, hd3, hcur3, hacc3, _, hq3, htc3, ht3, hfr3⟩ :=
    rdBoundedNatCode_step_rd1 (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0 hO hW
      hFitEnd1 hFitAddr c hLt2 hpc hMem hFr hTc (by omega)
  have hd3' : c₃.data.regs rT1 = 0 := by simpa [hTag0] using hd3
  have hZ3 : c₃.data.regs rZero = 0 := (hfr3 rZero (hR.ro_disj rZero (by simp))).trans hZ
  have hO3 : c₃.data.regs rOne = 1 := (hfr3 rOne (hR.ro_disj rOne (by simp))).trans hO
  have hFitCur2 : Fits w (c.data.regs rCur + 2) := by unfold Fits at hFitEnd1 ⊢; omega
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c₃ hpc3
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hd3', hZ3, hO3, hcur3, hFitCur2]) (by omega)
  set res := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC) 2 (basePC + 13) c₃.data c₃.touched
  have hEv : res.1 = basePC + 28 ∧ res.2.1.mem = m0 ∧ res.2.1.regs rAcc = c.data.regs rAcc ∧
      res.2.1.regs rCur = c.data.regs rCur + 2 ∧ res.2.2 = c₃.touched ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → res.2.1.regs rg = r0 rg := by
    dsimp [res]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hd3', hZ3, hO3, hmem3, (Ne.symm hCA), hacc3, hcur3]
    intro rg hrg; have hrg3 := hfr3 rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [hrg.1, hrg3]
  exact ⟨_, hs1.trans hExec2, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, hq3, hEv.2.2.2.2.1 ▸ htc3, by dsimp; omega, hEv.2.2.2.2.2⟩

private theorem rdBoundedNatCode_step_cont {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hFitEnd1 : Fits w (r0 rEnd + 1)) (hFitAddr : Fits w (r0 rBase + wordsFor w (r0 rEnd)))
    (c : RAMCfg r) (hLt2 : c.data.regs rCur + 1 < r0 rEnd)
    (hTag1 : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur]'(by rw [unpackWords_length hw]; omega) = true)
    (hpc : c.pc = basePC + 2) (hMem : c.data.mem = m0)
    (hAccLt : c.data.regs rAcc < 2 ^ w) (hCntLe : c.data.regs rCnt ≤ w)
    (hFr : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg)
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)))
    (hTime : c.time + 24 ≤ maxTime) :
    let bVal := (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur + 1]'(by rw [unpackWords_length hw]; exact hLt2)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 2 ∧ c'.data.mem = m0 ∧
      c'.data.regs rCur = c.data.regs rCur + 2 ∧
      c'.data.regs rAcc = (if c.data.regs rCnt = w then c.data.regs rAcc
        else c.data.regs rAcc ||| ((if bVal then 1 else 0) <<< c.data.regs rCnt)) ∧
      c'.data.regs rCnt = (if c.data.regs rCnt = w then w else c.data.regs rCnt + 1) ∧
      c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCnt ≤ w ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) ∧
      c'.time ≤ c.time + 24 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, hCCn, _, hC2, _⟩, ⟨hACn, hA1, hA2, hA3⟩, ⟨hCn1, hCn2, hCn3⟩, _⟩ := hnd
  have nO := hR.ro_disj rOne (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nO
  obtain ⟨c₃, hs1, hpc3, hmem3, hd3, hcur3, hacc3, hcnt3, hq3, htc3, ht3, hfr3⟩ :=
    rdBoundedNatCode_step_rd1 (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0 hO hW
      hFitEnd1 hFitAddr c hLt2 hpc hMem hFr hTc (by omega)
  have hd3' : c₃.data.regs rT1 = 1 := by simpa [hTag1] using hd3
  have hZ3 : c₃.data.regs rZero = 0 := (hfr3 rZero (hR.ro_disj rZero (by simp))).trans hZ
  have hNe10 : (1 : ℕ) ≠ 0 := by decide
  have hExecBr := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 1 c₃ hpc3
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hd3', hZ3, hNe10])
    (by omega)
  set res4 := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
    1 (basePC + 13) c₃.data c₃.touched
  let c₄ : RAMCfg r := { c₃ with pc := res4.1, data := res4.2.1, time := c₃.time + 1, touched := res4.2.2 }
  have hRes4 : c₄.pc = basePC + 2 + 12 ∧ c₄.data = c₃.data ∧ c₄.touched = c₃.touched := by
    dsimp [c₄, res4]
    seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hd3', hZ3, hNe10]
  obtain ⟨hPc4, hData4, hTch4⟩ := hRes4
  obtain ⟨_, hRd2⟩ := rdBoundedNatCode_progAt hProg
  have hQ2 : (c.data.regs rCur + 1) / w < wordsFor w (r0 rEnd) := wordsFor_gt_div_of_lt hw hLt2
  have hFitCur2 : Fits w (c.data.regs rCur + 2) := by unfold Fits at hFitEnd1 ⊢; omega
  obtain ⟨c₅, hsRd2, hpc5, hmem5, hd5, hcur5, hq5, htc5, ht5, hfr5⟩ :=
    rdBitCode_exec (spec := spec) (maxTime := maxTime) (totalBits := r0 rEnd) hw hR.rdBit hRd2 c₄ hPc4
      (by rw [hData4]; exact (hfr3 rOne (hR.ro_disj rOne (by simp))).trans hO)
      (by rw [hData4]; exact (hfr3 rW (hR.ro_disj rW (by simp))).trans hW)
      (by rw [hData4, hcur3]; exact hLt2) (by rw [hData4, hcur3]; exact hFitCur2)
      (by rw [hData4, hcur3, hfr3 rBase (hR.ro_disj rBase (by simp))]; unfold Fits at hFitAddr ⊢; omega)
      (by dsimp [c₄]; omega)
  have hsBr : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ := by simpa [c₄, res4] using hExecBr
  have hTo5 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₅ :=
    hs1.trans (hsBr.trans hsRd2)
  have hMem5 : c₅.data.mem = m0 := hmem5.trans (by rw [hData4]; exact hmem3)
  have hCur5 : c₅.data.regs rCur = c.data.regs rCur + 2 := hcur5.trans (by rw [hData4, hcur3])
  have hAcc5 : c₅.data.regs rAcc = c.data.regs rAcc :=
    (hfr5 rAcc (by simp [Ne.symm hCA, hA1, hA2, hA3])).trans (by rw [hData4]; exact hacc3)
  have hCnt5 : c₅.data.regs rCnt = c.data.regs rCnt :=
    (hfr5 rCnt (by simp [Ne.symm hCCn, hCn1, hCn2, hCn3])).trans (by rw [hData4]; exact hcnt3)
  have hFr5 : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c₅.data.regs rg = r0 rg := by
    intro rg hrg; have hrg3 := hfr3 rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hfr5 rg (by simp [hrg.1, hrg.2.2.2.1, hrg.2.2.2.2]), hData4]; exact hrg3
  have hW5 : c₅.data.regs rW = w := (hFr5 rW (hR.ro_disj rW (by simp))).trans hW
  have hO5 : c₅.data.regs rOne = 1 := (hFr5 rOne (hR.ro_disj rOne (by simp))).trans hO
  have hTc5 : c₅.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) := fun x hx => by
    rw [htc5, hData4, hTch4, hfr3 rBase (hR.ro_disj rBase (by simp)), hcur3] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hQ2 _⟩)
    · exact htc3 hx'
  have hPc5 : c₅.pc = basePC + 22 := by omega
  have hD5 : c₅.data.regs rT1 = (if (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur + 1]'(by rw [unpackWords_length hw]; exact hLt2) then 1 else 0) := by
    rw [hd5]; simp only [hData4, hmem3, hfr3 rBase (hR.ro_disj rBase (by simp)), hcur3]
  by_cases hCntEq : c.data.regs rCnt = w
  · have hExecEnd := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 1 c₅ hPc5
      (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hCnt5, hW5, hCntEq])
      (by dsimp [c₄] at ht5; omega)
    set resE := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
      1 (basePC + 22) c₅.data c₅.touched
    have hResE : resE.1 = basePC + 2 ∧ resE.2.1 = c₅.data ∧ resE.2.2 = c₅.touched := by
      dsimp [resE]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hCnt5, hW5, hCntEq]
    refine ⟨{ c₅ with pc := resE.1, data := resE.2.1, time := c₅.time + 1, touched := resE.2.2 },
      hTo5.trans (by simpa [resE] using hExecEnd), hResE.1, hResE.2.1.symm ▸ hMem5,
      hResE.2.1.symm ▸ hCur5, by simp only [hCntEq, ↓reduceIte]; exact hResE.2.1.symm ▸ hAcc5,
      by simp only [hCntEq, ↓reduceIte]; exact (hResE.2.1.symm ▸ hCnt5).trans hCntEq,
      hResE.2.1.symm ▸ hAcc5.symm ▸ hAccLt, hResE.2.1.symm ▸ hCnt5.symm ▸ hCntLe,
      hq5.trans hq3, hResE.2.2.symm ▸ hTc5, by dsimp [c₄] at ht5 ⊢; omega,
      fun rg hrg => hResE.2.1.symm ▸ hFr5 rg hrg⟩
  · have hCntLt : c.data.regs rCnt < w := by omega
    let bVal := (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur + 1]'(by rw [unpackWords_length hw]; exact hLt2)
    have hFitSh : Fits w ((if bVal then 1 else 0) <<< c.data.regs rCnt) := by
      cases bVal <;> simp [Nat.shiftLeft_eq]
      · exact Nat.two_pow_pos w
      · exact Nat.pow_lt_pow_right (by omega) hCntLt
    have hFitAcc : Fits w (c.data.regs rAcc ||| ((if bVal then 1 else 0) <<< c.data.regs rCnt)) :=
      Nat.or_lt_two_pow hAccLt hFitSh
    have hFitCnt1 : Fits w (c.data.regs rCnt + 1) := lt_of_le_of_lt (by omega : c.data.regs rCnt + 1 ≤ w) Nat.lt_two_pow_self
    have hExec5 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 5 c₅ hPc5
      (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
            hCnt5, hW5, hO5, hAcc5, hD5, hCntEq, hA2, (Ne.symm hACn), hCn2, nO.2.1, nO.2.2.2.2.1,
            bVal, hFitSh, hFitAcc, hFitCnt1])
      (by dsimp [c₄] at ht5; omega)
    set res5 := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
      5 (basePC + 22) c₅.data c₅.touched
    have hRes5 : res5.1 = basePC + 2 ∧ res5.2.1.mem = m0 ∧ res5.2.1.regs rCur = c.data.regs rCur + 2 ∧
        res5.2.1.regs rAcc = (c.data.regs rAcc ||| ((if bVal then 1 else 0) <<< c.data.regs rCnt)) ∧
        res5.2.1.regs rCnt = c.data.regs rCnt + 1 ∧ res5.2.2 = c₅.touched := by
      dsimp [res5]
      seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, bVal,
        hCnt5, hW5, hO5, hAcc5, hD5, hMem5, hCur5, hCntEq, hCA, hCCn, hC2, hA2, hACn, (Ne.symm hACn), hCn2, nO.2.1, nO.2.2.2.2.1]
    refine ⟨{ c₅ with pc := res5.1, data := res5.2.1, time := c₅.time + 5, touched := res5.2.2 },
      hTo5.trans (by simpa [res5] using hExec5), hRes5.1, hRes5.2.1, hRes5.2.2.1,
      by simp only [hCntEq, ↓reduceIte]; exact hRes5.2.2.2.1,
      by simp only [hCntEq, ↓reduceIte]; exact hRes5.2.2.2.2.1,
      hRes5.2.2.2.1.symm ▸ hFitAcc, by rw [hRes5.2.2.2.2.1]; omega,
      hq5.trans hq3, hRes5.2.2.2.2.2.symm ▸ hTc5, by dsimp [c₄] at ht5 ⊢; omega,
      fun rg hrg => by
        have hrg5 := hFr5 rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [res5]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
          hCnt5, hW5, hCntEq, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.1, hrg5]⟩

private theorem rdBoundedNatCode_loop_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hFitEnd1 : Fits w (r0 rEnd + 1)) (hFitAddr : Fits w (r0 rBase + wordsFor w (r0 rEnd))) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      r0 rEnd - c.data.regs rCur ≤ fuel → c.data.regs rCur ≤ r0 rEnd →
      c.pc = basePC + 2 → c.data.mem = m0 → c.data.regs rAcc < 2 ^ w → c.data.regs rCnt ≤ w →
      (∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) →
      c.time + (12 * fuel + 3) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 28 ∧ c'.data.mem = m0 ∧ c'.data.regs rAcc < 2 ^ w ∧
        c'.data.regs rCur ≤ r0 rEnd ∧ c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) ∧
        c'.time ≤ c.time + (12 * fuel + 3) ∧
        ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro c hFuel hCurLe hpc hMem hAccLt hCntLe hFr hTc hTime
      by_cases hLt2 : c.data.regs rCur + 1 < r0 rEnd
      · cases hTag : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur]'(by rw [unpackWords_length hw]; omega)
        · obtain ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
            rdBoundedNatCode_step_stop (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0
              hZ hO hW hFitEnd1 hFitAddr c hLt2 hTag hpc hMem hFr hTc (by omega)
          exact ⟨c', hs, hpc', hmem', hacc' ▸ hAccLt, by omega, hq', htc', by omega, hfr'⟩
        · obtain ⟨c1, hs1, hpc1, hmem1, hcur1, _, _, hacc1, hcnt1, hq1, htc1, ht1, hfr1⟩ :=
            rdBoundedNatCode_step_cont (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0
              hZ hO hW hFitEnd1 hFitAddr c hLt2 hTag hpc hMem hAccLt hCntLe hFr hTc (by omega)
          obtain ⟨c', hs', hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
            ih (fuel - 2) (by omega) c1 (by omega) (by omega) hpc1 hmem1 hacc1 hcnt1 hfr1 htc1 (by omega)
          exact ⟨c', hs1.trans hs', hpc', hmem', hacc', hcur', hq'.trans hq1, htc', by omega, hfr'⟩
      · obtain ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
          rdBoundedNatCode_step_short (spec := spec) (maxTime := maxTime) hR hProg m0 r0 hO hFitEnd1
            c hCurLe hLt2 hpc hMem hFr (by omega)
        exact ⟨c', hs, hpc', hmem', hacc' ▸ hAccLt, hcur' ▸ hCurLe, hq', htc' ▸ hTc, by omega, hfr'⟩

/-- Worst-case fault-free halting of `rdBoundedNatCode` on any bitstream `(rBase, rEnd)`. -/
theorem rdBoundedNatCode_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hCurLe : c.data.regs rCur ≤ c.data.regs rEnd)
    (hFitEnd1 : Fits w (c.data.regs rEnd + 1))
    (hFitAddr : Fits w (c.data.regs rBase + wordsFor w (c.data.regs rEnd)))
    (hTime : c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCur ≤ c.data.regs rEnd ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico (c.data.regs rBase) (c.data.regs rBase + wordsFor w (c.data.regs rEnd)) ∧
      c'.time ≤ c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, hCCn, _⟩, ⟨hACn, _⟩, _⟩ := hnd
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c hpc
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hFit0]) (by omega)
  set res2 := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
    2 basePC c.data c.touched
  let c₂ : RAMCfg r := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hRes2 : c₂.pc = basePC + 2 ∧ c₂.data.mem = c.data.mem ∧ c₂.touched = c.touched ∧
      c₂.data.regs rCur = c.data.regs rCur ∧ c₂.data.regs rAcc = 0 ∧ c₂.data.regs rCnt = 0 := by
    dsimp [c₂, res2]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hCA, hCCn, hACn]
  obtain ⟨c', hc', hpc', hmem', hacc', hcur', hq', htc', ht', hrg'⟩ :=
    rdBoundedNatCode_loop_halts (spec := spec) (maxTime := maxTime) hw hR hProg
      c.data.mem c.data.regs c.touched hZ hO hW hFitEnd1 hFitAddr
      (c.data.regs rEnd - c.data.regs rCur) c₂
      (by rw [hRes2.2.2.2.1]) (by rw [hRes2.2.2.2.1]; exact hCurLe)
      hRes2.1 hRes2.2.1 (by rw [hRes2.2.2.2.2.1]; exact hFit0) (by rw [hRes2.2.2.2.2.2]; omega)
      (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; dsimp [c₂, res2]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hrg.2.1, hrg.2.2.1])
      (by rw [hRes2.2.2.1]; exact Finset.subset_union_left) (by dsimp [c₂]; omega)
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, res2] using hExec2
  exact ⟨c', hs0.trans hc', hpc', hmem', hacc', hcur', hq', htc', by dsimp [c₂] at ht'; omega, hrg'⟩

private theorem rdBoundedNatCode_loop_encode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1) (hW : r0 rW = w)
    (hFitEnd1 : Fits w (r0 rEnd + 1)) (hFitAddr : Fits w (r0 rBase + wordsFor w (r0 rEnd)))
    (tail : List Bool) :
    ∀ (rem : List Bool) (acc : List Bool) (c : RAMCfg r),
      acc.length + rem.length ≤ w →
      (unpackWords w m0 (r0 rBase) (r0 rEnd)).drop (c.data.regs rCur) =
        ((rem.flatMap fun b => [true, b]) ++ [false, false]) ++ tail →
      c.pc = basePC + 2 → c.data.mem = m0 →
      c.data.regs rAcc = bitsToNat acc → c.data.regs rCnt = acc.length →
      (∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) →
      c.time + (12 * (r0 rEnd - c.data.regs rCur) + 3) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 28 ∧ c'.data.mem = m0 ∧
        c'.data.regs rAcc = bitsToNat (acc ++ rem) ∧
        c'.data.regs rCur = c.data.regs rCur + (2 * rem.length + 2) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd)) ∧
        c'.time ≤ c.time + (12 * (r0 rEnd - c.data.regs rCur) + 3) ∧
        ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = r0 rg := by
  have hBitsLt : ∀ xs : List Bool, bitsToNat xs < 2 ^ xs.length := fun xs => by
    induction xs with
    | nil => simp [bitsToNat]
    | cons x xs ih => simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases x <;> dsimp <;> omega
  intro rem
  induction rem with
  | nil =>
      intro acc c _ hDrop hpc hMem hAcc _ hFr hTc hTime
      have hbsLen : (unpackWords w m0 (r0 rBase) (r0 rEnd)).length = r0 rEnd := unpackWords_length hw m0 _ _
      have hDropLen : ((unpackWords w m0 (r0 rBase) (r0 rEnd)).drop (c.data.regs rCur)).length ≥ 2 := by rw [hDrop]; simp
      rw [List.length_drop, hbsLen] at hDropLen
      have hLt2 : c.data.regs rCur + 1 < r0 rEnd := by omega
      have hTag0 : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur]'(by rw [hbsLen]; omega) = false := by
        have hg := congrArg (fun l => l[0]?) hDrop
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by rw [hbsLen]; omega)] at hg; simpa using hg
      obtain ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
        rdBoundedNatCode_step_stop (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0
          hZ hO hW hFitEnd1 hFitAddr c hLt2 hTag0 hpc hMem hFr hTc (by omega)
      exact ⟨c', hs, hpc', hmem', by rw [hacc', hAcc, List.append_nil], hcur', hq', htc', by omega, hfr'⟩
  | cons b rest ih =>
      intro acc c hLenW hDrop hpc hMem hAcc hCnt hFr hTc hTime
      have hbsLen : (unpackWords w m0 (r0 rBase) (r0 rEnd)).length = r0 rEnd := unpackWords_length hw m0 _ _
      have hDropLen : ((unpackWords w m0 (r0 rBase) (r0 rEnd)).drop (c.data.regs rCur)).length ≥ 4 := by
        rw [hDrop]; simp [List.flatMap_cons]; omega
      rw [List.length_drop, hbsLen] at hDropLen
      have hLt2 : c.data.regs rCur + 1 < r0 rEnd := by omega
      have hTag1 : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur]'(by rw [hbsLen]; omega) = true := by
        have hg := congrArg (fun l => l[0]?) hDrop
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by rw [hbsLen]; omega)] at hg
        simpa [List.flatMap_cons] using hg
      have hValB : (unpackWords w m0 (r0 rBase) (r0 rEnd))[c.data.regs rCur + 1]'(by rw [hbsLen]; exact hLt2) = b := by
        have hg := congrArg (fun l => l[1]?) hDrop
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [hbsLen]; exact hLt2)] at hg
        simpa [List.flatMap_cons] using hg
      have hAccLt : c.data.regs rAcc < 2 ^ w := by
        rw [hAcc]; exact lt_of_lt_of_le (hBitsLt acc) (Nat.pow_le_pow_right (by omega) (by simp at hLenW; omega))
      have hLenNe : acc.length ≠ w := by simp at hLenW; omega
      obtain ⟨c1, hs1, hpc1, hmem1, hcur1, hacc1, hcnt1, _, _, hq1, htc1, ht1, hfr1⟩ :=
        rdBoundedNatCode_step_cont (spec := spec) (maxTime := maxTime) hw hR hProg m0 r0 t0
          hZ hO hW hFitEnd1 hFitAddr c hLt2 hTag1 hpc hMem hAccLt (by rw [hCnt]; simp at hLenW; omega)
          hFr hTc (by omega)
      rw [hCnt, hAcc, hValB] at hacc1; rw [hCnt] at hcnt1; simp only [hLenNe, ↓reduceIte] at hacc1 hcnt1
      have hDrop1 : (unpackWords w m0 (r0 rBase) (r0 rEnd)).drop (c1.data.regs rCur) =
          ((rest.flatMap fun b => [true, b]) ++ [false, false]) ++ tail := by
        rw [hcur1, ← List.drop_drop, hDrop]; simp [List.flatMap_cons]
      obtain ⟨c', hs', hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
        ih (acc ++ [b]) c1 (by simp at hLenW ⊢; omega) hDrop1 hpc1 hmem1
          (hacc1.trans (bitsToNat_append_single acc b).symm) (by rw [hcnt1, List.length_append]; rfl)
          hfr1 htc1 (by omega)
      exact ⟨c', hs1.trans hs', hpc', hmem', by rw [hacc', List.append_assoc]; rfl,
        by rw [hcur', hcur1]; simp; omega, hq'.trans hq1, htc', by omega, hfr'⟩

/-- Exact decoding of `BitCodec.encode v` (`v < 2 ^ w`) by `rdBoundedNatCode`. -/
theorem rdBoundedNatCode_encode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC v : ℕ} (tail : List Bool)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDrop : (unpackWords w c.data.mem (c.data.regs rBase) (c.data.regs rEnd)).drop
      (c.data.regs rCur) = BitCodec.encode v ++ tail)
    (hFitEnd1 : Fits w (c.data.regs rEnd + 1))
    (hFitAddr : Fits w (c.data.regs rBase + wordsFor w (c.data.regs rEnd)))
    (hTime : c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs rAcc = v ∧ c'.data.regs rCur = c.data.regs rCur + (BitCodec.encode v).length ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico (c.data.regs rBase) (c.data.regs rBase + wordsFor w (c.data.regs rEnd)) ∧
      c'.time ≤ c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, hCCn, _⟩, ⟨hACn, _⟩, _⟩ := hnd
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c hpc
    (by seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hFit0]) (by omega)
  set res2 := runSeg basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC)
    2 basePC c.data c.touched
  let c₂ : RAMCfg r := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hRes2 : c₂.pc = basePC + 2 ∧ c₂.data.mem = c.data.mem ∧ c₂.touched = c.touched ∧
      c₂.data.regs rCur = c.data.regs rCur ∧ c₂.data.regs rAcc = 0 ∧ c₂.data.regs rCnt = 0 := by
    dsimp [c₂, res2]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hCA, hCCn, hACn]
  have hEncV : BitCodec.encode v = ((natToBits v).flatMap fun b => [true, b]) ++ [false, false] := rfl
  have hEncLen : (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
    rw [hEncV, List.length_append]
    have hfl : ∀ xs : List Bool, (xs.flatMap fun b => [true, b]).length = 2 * xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    rw [hfl]; rfl
  obtain ⟨c', hc', hpc', hmem', hacc', hcur', hq', htc', ht', hrg'⟩ :=
    rdBoundedNatCode_loop_encode (spec := spec) (maxTime := maxTime) hw hR hProg
      c.data.mem c.data.regs c.touched hZ hO hW hFitEnd1 hFitAddr tail (natToBits v) [] c₂
      (by simp [natToBits_length_le w v hv]) (by rw [hRes2.2.2.2.1, hDrop, hEncV])
      hRes2.1 hRes2.2.1 (by rw [hRes2.2.2.2.2.1]; rfl) hRes2.2.2.2.2.2
      (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; dsimp [c₂, res2]; seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append, hrg.2.1, hrg.2.2.1])
      (by rw [hRes2.2.2.1]; exact Finset.subset_union_left)
      (by dsimp [c₂]; rw [hRes2.2.2.2.1]; omega)
  rw [List.nil_append, bitsToNat_natToBits] at hacc'
  rw [hRes2.2.2.2.1, ← hEncLen] at hcur'
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, res2] using hExec2
  exact ⟨c', hs0.trans hc', hpc', hmem', hacc', hcur', hq', htc', by dsimp [c₂] at ht'; rw [hRes2.2.2.2.1] at ht'; omega, hrg'⟩

/-- Distinctness contract for `wordsEqCode` (`12` instructions). -/
structure WordsEqRegs {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) : Prop where
  mut_nodup : [rRes, rIdx, rT1, rT2].Nodup
  ro_disj : ∀ x ∈ [rPtr1, rPtr2, rWords, rZero, rOne], x ∉ [rRes, rIdx, rT1, rT2]

/-- Compare `rWords` consecutive memory words starting at `rPtr1` and `rPtr2`, setting `rRes := 1`
if equal and `0` otherwise (`12` instructions, `≤ 8 * rWords + 3` steps). -/
@[expose] def wordsEqCode {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) (basePC : ℕ) : RAMProgram r :=
  [ .copy rRes rOne,
    .const rIdx 0,
    .branch (.eq rIdx rWords) (basePC + 12),
    .bin .add rT1 rPtr1 rIdx,
    .load rT1 rT1,
    .bin .add rT2 rPtr2 rIdx,
    .load rT2 rT2,
    .branch (.eq rT1 rT2) (basePC + 10),
    .copy rRes rZero,
    .jump (basePC + 12),
    .bin .add rIdx rIdx rOne,
    .jump (basePC + 2) ]

@[simp] theorem wordsEqCode_length {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) (basePC : ℕ) :
    (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC).length = 12 := rfl

private theorem wordsEqCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r}
    {basePC : ℕ}
    (hR : WordsEqRegs rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne)
    (hProg : ProgAt p basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC))
    (m0 : ℕ → ℕ) (r0 : Fin r → ℕ) (t0 : Finset ℕ)
    (hZ : r0 rZero = 0) (hO : r0 rOne = 1)
    (hFitW : Fits w (r0 rWords))
    (hFit1 : Fits w (r0 rPtr1 + r0 rWords))
    (hFit2 : Fits w (r0 rPtr2 + r0 rWords)) :
    ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rWords →
      c.pc = basePC + 2 →
      c.data.mem = m0 →
      c.data.regs rRes = 1 →
      c.data.regs rIdx = k →
      (∀ i < k, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i)) →
      (∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico (r0 rPtr1) (r0 rPtr1 + r0 rWords) ∪
        Finset.Ico (r0 rPtr2) (r0 rPtr2 + r0 rWords) →
      c.time + (8 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 12 ∧
        c'.data.mem = m0 ∧
        c'.data.regs rRes =
          (if ∀ i < r0 rWords, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i) then 1 else 0) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico (r0 rPtr1) (r0 rPtr1 + r0 rWords) ∪
          Finset.Ico (r0 rPtr2) (r0 rPtr2 + r0 rWords) ∧
        c'.time ≤ c.time + (8 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c'.data.regs rg = r0 rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hRI, hR1, hR2⟩, ⟨hI1, hI2⟩, h12, -⟩ := hnd
  have nP1 := hR.ro_disj rPtr1 (by simp); have nP2 := hR.ro_disj rPtr2 (by simp)
  have nWd := hR.ro_disj rWords (by simp); have nZ := hR.ro_disj rZero (by simp); have nO := hR.ro_disj rOne (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nP1 nP2 nWd nZ nO
  intro rem
  induction rem with
  | zero =>
      intro k c hsum hpc hMem hRes hIdx hEqPre hFr hTc hTime
      have hk : k = r0 rWords := by omega
      subst hk
      have hWd_C := hFr rWords (hR.ro_disj rWords (by simp))
      have hExec := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 1 c hpc
        (by seg_simp [wordsEqCode, hIdx, hWd_C]) (by omega)
      refine ⟨_, hExec, by seg_simp [wordsEqCode, hIdx, hWd_C],
        by seg_simp [wordsEqCode, hIdx, hWd_C, hMem],
        by split_ifs; seg_simp [wordsEqCode, hIdx, hWd_C, hRes], rfl,
        by seg_simp [wordsEqCode, hIdx, hWd_C]; exact hTc, by dsimp; omega,
        fun rg hrg => by seg_simp [wordsEqCode, hIdx, hWd_C]; exact hFr rg hrg⟩
  | succ rem' ih =>
      intro k c hsum hpc hMem hRes hIdx hEqPre hFr hTc hTime
      have hkLt : k < r0 rWords := by omega
      have hkNe : k ≠ r0 rWords := by omega
      have hP1_C := hFr rPtr1 (hR.ro_disj rPtr1 (by simp))
      have hP2_C := hFr rPtr2 (hR.ro_disj rPtr2 (by simp))
      have hWd_C := hFr rWords (hR.ro_disj rWords (by simp))
      have hZ_C := (hFr rZero (hR.ro_disj rZero (by simp))).trans hZ
      have hO_C := (hFr rOne (hR.ro_disj rOne (by simp))).trans hO
      have hFitA1 : Fits w (r0 rPtr1 + k) := by unfold Fits at hFit1 ⊢; omega
      have hFitA2 : Fits w (r0 rPtr2 + k) := by unfold Fits at hFit2 ⊢; omega
      have hFitK1 : Fits w (k + 1) := by unfold Fits at hFitW ⊢; omega
      by_cases hEqK : m0 (r0 rPtr1 + k) = m0 (r0 rPtr2 + k)
      · have hExec := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 8 c hpc
          (by seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C, hO_C, hMem, hkNe, hEqK,
                hI1, hI2, h12, (Ne.symm hI1), (Ne.symm hI2), (Ne.symm h12), nP2.2.2.1, nO.2.2.1, nO.2.2.2,
                hFitA1, hFitA2, hFitK1]) (by omega)
        set res8 := runSeg basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC) 8 (basePC + 2) c.data c.touched
        let c₈ : RAMCfg r := { c with pc := res8.1, data := res8.2.1, time := c.time + 8, touched := res8.2.2 }
        have hRes8 : c₈.pc = basePC + 2 ∧ c₈.data.mem = m0 ∧ c₈.data.regs rRes = 1 ∧ c₈.data.regs rIdx = k + 1 ∧
            c₈.touched = insert (r0 rPtr2 + k) (insert (r0 rPtr1 + k) c.touched) := by
          dsimp [c₈, res8]
          seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C, hO_C, hMem, hkNe, hEqK,
            hRI, hR1, hR2, hI1, hI2, h12, nP2.2.2.1, nO.2.2.1, nO.2.2.2, hRes]
        obtain ⟨c', hc', hpc', hmem', hres', hq', htc', ht', hrg'⟩ :=
          ih k.succ c₈ (by omega) hRes8.1 hRes8.2.1 hRes8.2.2.1 hRes8.2.2.2.1
            (fun i hi => by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl; exact hEqPre i hlt; exact hEqK)
            (fun rg hrg => by
              have hrg0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              dsimp [c₈, res8]; seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C, hO_C, hMem, hkNe, hEqK,
                hI1, h12, nP2.2.2.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2, hrg0])
            (fun x hx => by
              rw [hRes8.2.2.2.2] at hx
              rcases Finset.mem_insert.1 hx with rfl | hx1
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkLt _⟩)
              · rcases Finset.mem_insert.1 hx1 with rfl | hx2
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkLt _⟩))
                · exact hTc hx2)
            (by dsimp [c₈]; omega)
        have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₈ := by simpa [c₈, res8] using hExec
        exact ⟨c', hs0.trans hc', hpc', hmem', hres', hq', htc', by dsimp [c₈] at ht'; omega, hrg'⟩
      · have hExec := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 8 c hpc
          (by seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C, hZ_C, hMem, hkNe, hEqK,
                hI1, h12, nP2.2.2.1, hFitA1, hFitA2]) (by omega)
        have hNotAll : ¬ ∀ i < r0 rWords, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i) := fun hAll => hEqK (hAll k hkLt)
        set res := runSeg basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC) 8 (basePC + 2) c.data c.touched
        have hEv : res.1 = basePC + 12 ∧ res.2.1.mem = m0 ∧ res.2.1.regs rRes = 0 ∧
            res.2.2 = insert (r0 rPtr2 + k) (insert (r0 rPtr1 + k) c.touched) ∧
            ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → res.2.1.regs rg = r0 rg := by
          dsimp [res]; seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C, hZ_C, hMem, hkNe, hEqK, hI1, h12, nP2.2.2.1, nZ.2.2.1, nZ.2.2.2]
          intro rg hrg; have hrg0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [hrg.1, hrg.2.2.1, hrg.2.2.2, hrg0]
        refine ⟨_, hExec, hEv.1, hEv.2.1, by simp [hNotAll, hEv.2.2.1], rfl, fun x hx => ?_, by dsimp; omega, hEv.2.2.2.2⟩
        rw [hEv.2.2.2.1] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx1
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkLt _⟩)
        · rcases Finset.mem_insert.1 hx1 with rfl | hx2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkLt _⟩))
          · exact hTc hx2

theorem wordsEqCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r}
    {basePC : ℕ}
    (hR : WordsEqRegs rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne)
    (hProg : ProgAt p basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1)
    (hFitW : Fits w (c.data.regs rWords))
    (hFit1 : Fits w (c.data.regs rPtr1 + c.data.regs rWords))
    (hFit2 : Fits w (c.data.regs rPtr2 + c.data.regs rWords))
    (hTime : c.time + (8 * c.data.regs rWords + 3) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 12 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs rRes = (if ∀ i < c.data.regs rWords,
        c.data.mem (c.data.regs rPtr1 + i) = c.data.mem (c.data.regs rPtr2 + i) then 1 else 0) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rPtr1) (c.data.regs rPtr1 + c.data.regs rWords) ∪
        Finset.Ico (c.data.regs rPtr2) (c.data.regs rPtr2 + c.data.regs rWords) ∧
      c'.time ≤ c.time + (8 * c.data.regs rWords + 3) ∧
      ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hExec2 := ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg 2 c hpc
    (by seg_simp [wordsEqCode, hFit0]) (by omega)
  set res2 := runSeg basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC) 2 basePC c.data c.touched
  let c₂ : RAMCfg r := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hRes2 : c₂.pc = basePC + 2 ∧ c₂.data.mem = c.data.mem ∧ c₂.data.regs rRes = 1 ∧
      c₂.data.regs rIdx = 0 ∧ c₂.touched = c.touched := by
    dsimp [c₂, res2]; seg_simp [wordsEqCode, hnd.1.1, hO]
  obtain ⟨c', hc', hpc', hmem', hres', hq', htc', ht', hrg'⟩ :=
    wordsEqCode_loop (spec := spec) (maxTime := maxTime) hR hProg
      c.data.mem c.data.regs c.touched hZ hO hFitW hFit1 hFit2 (c.data.regs rWords) 0 c₂
      (Nat.zero_add _) hRes2.1 hRes2.2.1 hRes2.2.2.1 hRes2.2.2.2.1
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; dsimp [c₂, res2]; seg_simp [wordsEqCode, hrg.1, hrg.2.1])
      (by rw [hRes2.2.2.2.2]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      (by dsimp [c₂]; omega)
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, res2] using hExec2
  exact ⟨c', hs0.trans hc', hpc', hmem', hres', hq', htc', by dsimp [c₂] at ht'; omega, hrg'⟩

theorem exec_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ptr len : Fin r} (c : RAMCfg r)
    (hp : p[c.pc]? = some (.halt ptr len))
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hTime : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      pure (some (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len),
        { c with
          time := c.time + 1 + wordsFor w (c.data.regs len)
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
            (c.data.regs ptr + wordsFor w (c.data.regs len)) })) :=
  ramExec_det_halt hp (by simp [ramInstrPreCost]; omega)
    (by unfold ramStep; simp [hp, hFit]) (by omega)

theorem exec_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ptr len out outLen : Fin r}
    {q : spec.Domain} {rem : List Bool} (c : RAMCfg r)
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime)
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c = (do
      let ans ← (query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q))
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      let o := c.data.regs out
      let nw := wordsFor w (c.data.regs len)
      if (Fits w bits.length ∧ Fits w (o + ws.length)) ∧ c.time + 1 + nw + ws.length ≤ maxTime then
        ramExec (spec := spec) w p maxTime
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem o ws⟩
            time := c.time + 1 + nw + ws.length
            queries := c.queries + 1
            touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
              Finset.Ico o (o + ws.length) }
      else pure none) := by
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  have hPreI : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen)
      c.data.regs ≤ maxTime := by
    dsimp [ramInstrPreCost]; omega
  simp only [hp, hPreI, ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length ∧
      Fits w (c.data.regs out +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length ≤ maxTime
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem wordsFor_pos_eq {w L : ℕ} (hw : 0 < w) (hL : 0 < L) :
    wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor
  split_ifs with h0
  · omega
  · rw [show L + w - 1 = (L - 1) + w by omega, Nat.add_div_right _ hw]

theorem wordsFor_le_div_succ (w L : ℕ) : wordsFor w L ≤ L / w + 1 := by
  by_cases hw : w = 0
  · subst hw; unfold wordsFor; split_ifs <;> simp
  · by_cases hL : L = 0
    · subst hL; simp only [wordsFor, hw, ↓reduceIte, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega)]; simp
    · rw [wordsFor_pos_eq (Nat.pos_of_ne_zero hw) (Nat.pos_of_ne_zero hL)]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem div_add_one_le_wordsFor_add_one {w L cap : ℕ} (hw : 0 < w) (h : L ≤ cap) :
    L / w + 1 ≤ wordsFor w cap + 1 := by
  by_cases hL : L = 0
  · subst hL; simp
  · have hCapPos : 0 < cap := by omega
    rw [wordsFor_pos_eq hw hCapPos]
    have hLe : L ≤ (cap - 1) + w := by omega
    have hDiv := Nat.div_le_div_right (c := w) hLe
    rw [Nat.add_div_right _ hw] at hDiv
    omega

theorem mem_base_testBit_eq {w a k : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (bs : List Bool)
    (hkLen : k < bs.length) (hkW : k < w) :
    (writeWords m a (packBits w bs) a).testBit k = bs[k] := by
  have h1 := unpackWords_getElem hw (writeWords m a (packBits w bs)) a bs.length k hkLen
  rw [Nat.div_eq_of_lt hkW, Nat.add_zero, Nat.mod_eq_of_lt hkW] at h1
  have h0 := congrArg (·[k]?) (unpackWords_writeWords_packBits hw m a bs)
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; exact hkLen),
    List.getElem?_eq_getElem hkLen] at h0
  exact h1.symm.trans (Option.some.inj h0)

theorem and_one_eq_testBit_zero (v : ℕ) : v &&& 1 = if v.testBit 0 then 1 else 0 := by
  simpa using and_two_pow_div v 0

theorem and_three_eq_three_iff (v : ℕ) :
    v &&& 3 = 3 ↔ (v.testBit 0 = true ∧ v.testBit 1 = true) := by
  have h3 : v &&& 3 = v % 4 := by
    change v &&& (2 ^ 2 - 1) = v % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod v 2
  have hb0 : v.testBit 0 = decide (v % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
  have hb1 : v.testBit 1 = decide ((v / 2) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (v / 2) with h | h <;> simp [h]
  rw [h3, hb0, hb1, decide_eq_true_eq, decide_eq_true_eq]
  omega

end Gadgets

/-! ## §3. Registers, Memory Layout, State Invariants, and Sub-Blocks of `refuseCorrB0Transducer` -/

section TransducerSubblocks

/-- Fixed register count (`22`) for `refuseCorrB0Transducer`. -/
abbrev rRefuse : ℕ := 22

@[expose] def regZ     : Fin rRefuse := ⟨0,  by decide⟩
@[expose] def regO     : Fin rRefuse := ⟨1,  by decide⟩
@[expose] def regWidth : Fin rRefuse := ⟨2,  by decide⟩
@[expose] def regEpA   : Fin rRefuse := ⟨3,  by decide⟩
@[expose] def regEpB   : Fin rRefuse := ⟨4,  by decide⟩
@[expose] def regIdxA  : Fin rRefuse := ⟨5,  by decide⟩
@[expose] def regIdxB  : Fin rRefuse := ⟨6,  by decide⟩
@[expose] def regCnt   : Fin rRefuse := ⟨7,  by decide⟩
@[expose] def regHeap  : Fin rRefuse := ⟨8,  by decide⟩
@[expose] def regQLen  : Fin rRefuse := ⟨9,  by decide⟩
@[expose] def regTag   : Fin rRefuse := ⟨10, by decide⟩
@[expose] def regParty : Fin rRefuse := ⟨11, by decide⟩
@[expose] def regOutB  : Fin rRefuse := ⟨12, by decide⟩
@[expose] def regAnsL  : Fin rRefuse := ⟨13, by decide⟩
@[expose] def regCurB  : Fin rRefuse := ⟨14, by decide⟩
@[expose] def regP1    : Fin rRefuse := ⟨15, by decide⟩
@[expose] def regP2    : Fin rRefuse := ⟨16, by decide⟩
@[expose] def regL1    : Fin rRefuse := ⟨17, by decide⟩
@[expose] def regLoop  : Fin rRefuse := ⟨18, by decide⟩
@[expose] def regS1    : Fin rRefuse := ⟨19, by decide⟩
@[expose] def regS2    : Fin rRefuse := ⟨20, by decide⟩
@[expose] def regS3    : Fin rRefuse := ⟨21, by decide⟩

/-- Wire specification for `refuseCorrB0Transducer`, parametric in any primitive oracle `Prim`
(`rfl`-equal to `advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()` when `Prim = sessPrimSpec ℓ Pt`). -/
@[expose] def refuseWire {ιP : Type} (Prim : OracleSpec ιP) (ℓ : ℕ) :
    TransducerWireSpec (SessG ℓ) (Prim + SessG ℓ) (unifSpec + (Prim + SessG ℓ))
      Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := gameOf (SessG ℓ)
  bridge := unifBridge (Prim + SessG ℓ)

/-- Static buffer and budget parameters for `refuseCorrB0Transducer`. -/
structure RefuseParams where
  ctCap : ℕ
  w : ℕ
  n : ℕ
  nAns : ℕ
  q : ℕ

namespace RefuseParams

@[expose] def inEnd (M : RefuseParams) : ℕ := 1 + wordsFor M.w M.n + 2
@[expose] def qBufBase (M : RefuseParams) : ℕ := M.inEnd
@[expose] def pairBufBase (M : RefuseParams) : ℕ := M.qBufBase + wordsFor M.w (1 + M.n) + 2
@[expose] def outBufBase (M : RefuseParams) : ℕ :=
  M.pairBufBase + wordsFor M.w (1 + M.n + M.nAns) + 2
@[expose] def scratchCBase (M : RefuseParams) : ℕ := M.outBufBase + wordsFor M.w M.nAns + 2
@[expose] def transBase (M : RefuseParams) : ℕ := M.scratchCBase + wordsFor M.w M.ctCap + 2
@[expose] def arenaBase (M : RefuseParams) : ℕ := M.transBase + 6 * M.q + 2
@[expose] def memTop (M : RefuseParams) : ℕ :=
  M.arenaBase + M.q * (wordsFor M.w M.ctCap + 1) + 2

/-- Step budget per `handleP` invocation (`tStep`). -/
@[expose] def stepBudget (M : RefuseParams) : ℕ :=
  64 * (M.n + M.nAns) + 32 * M.ctCap + M.q * (64 + 8 * wordsFor M.w M.ctCap) + 512

/-- Addressability and width side conditions on `M` relative to `bankSize`. -/
structure BoundsOK (M : RefuseParams) (bankSize : ℕ) : Prop where
  w_ge : 64 ≤ M.w
  w_le : M.w ≤ 192
  nAns_pos : 1 ≤ M.nAns
  mem_le : M.memTop ≤ bankSize
  bank_le : bankSize ≤ 2 ^ (M.w - 4)
  bits_fit : 1 + M.n + M.nAns + M.ctCap + 16 < 2 ^ M.w

theorem BoundsOK.hw_pos {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) : 0 < M.w := by
  have := h.w_ge; omega

theorem BoundsOK.bank_lt_pow {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    bankSize < 2 ^ M.w := by
  have hw := h.w_ge
  have hb := h.bank_le
  have hlt : 2 ^ (M.w - 4) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem BoundsOK.memTop_fits {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    Fits M.w M.memTop := by
  have := h.mem_le; have := h.bank_lt_pow; unfold Fits; omega

theorem BoundsOK.fit_const {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v ≤ 16) : Fits M.w v :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (by decide : 16 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) h.w_ge))

theorem BoundsOK.fit_le_top {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v ≤ M.memTop) : Fits M.w v :=
  lt_of_le_of_lt hv h.memTop_fits

theorem BoundsOK.lt_bank {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v < M.memTop) : v < bankSize :=
  lt_of_lt_of_le hv h.mem_le

theorem BoundsOK.bases_lt {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    M.inEnd < M.memTop ∧ M.qBufBase < M.memTop ∧ M.pairBufBase < M.memTop ∧
    M.outBufBase + wordsFor M.w M.nAns < M.scratchCBase ∧ M.outBufBase + 1 < M.memTop ∧
    M.scratchCBase < M.memTop ∧ M.transBase + 6 * M.q < M.arenaBase ∧
    M.arenaBase ≤ M.memTop := by
  have _ := h.mem_le
  unfold memTop arenaBase transBase scratchCBase outBufBase pairBufBase qBufBase inEnd; omega

end RefuseParams

private theorem packBits_singleton_bool {w : ℕ} (hw : 0 < w) (b : Bool) :
    packBits w [b] = [if b then 1 else 0] := by
  have hLen1 : (packBits w [b]).length = 1 := by
    rw [packBits_length hw, wordsFor_pos_eq hw (by simp)]; simp [Nat.div_eq_of_lt hw]
  have h0 := packBits_getElem (w := w) [b] 0 (by rw [hLen1]; omega)
  rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by simp; omega)] at h0
  rcases hpk : packBits w [b] with _ | ⟨v, _ | _⟩
  · simp [hpk] at hLen1
  · simp only [hpk, List.getElem_cons_zero] at h0
    exact congrArg (· :: []) (by cases b <;> simpa [bitsToNat] using h0)
  · simp [hpk] at hLen1

private theorem wordsFor_zero_eq {w : ℕ} (hw : 0 < w) : wordsFor w 0 = 0 := by
  unfold wordsFor; split_ifs with h0; omega; exact Nat.div_eq_of_lt (by omega)

private theorem wordsFor_one_eq {w : ℕ} (hw : 0 < w) : wordsFor w 1 = 1 := by
  rw [wordsFor_pos_eq hw (by decide)]; simp [Nat.div_eq_of_lt hw]

private theorem writeWords_outBuf_memHi {M : RefuseParams} {bankSize : ℕ} (hB : M.BoundsOK bankSize)
    {outBits : List Bool} (hoLen : outBits.length ≤ M.nAns) {m_mid m_snap : ℕ → ℕ}
    (hMid : ∀ a, M.transBase ≤ a → m_mid a = m_snap a) (a : ℕ) (ha : M.transBase ≤ a) :
    writeWords m_mid M.outBufBase (packBits M.w outBits) a = m_snap a := by
  refine (writeWords_out _ _ _ _ (Or.inr ?_)).trans (hMid a ha)
  rw [packBits_length hB.hw_pos]
  have := wordsFor_mono M.w hoLen
  dsimp [RefuseParams.transBase, RefuseParams.scratchCBase] at ha; omega

/-- Worst-case snapshot invariant for `refuseCorrB0Transducer` with `qRem` queries remaining. -/
structure LoopInv (M : RefuseParams) (bankSize qRem : ℕ) (snap : RAMSnapshot rRefuse) : Prop where
  z_eq : snap.data.regs regZ = 0
  o_eq : snap.data.regs regO = 1
  w_eq : snap.data.regs regWidth = M.w
  epA_lt : snap.data.regs regEpA < 2 ^ M.w
  epB_lt : snap.data.regs regEpB < 2 ^ M.w
  idxA_le : snap.data.regs regIdxA + qRem ≤ M.q
  idxB_le : snap.data.regs regIdxB + qRem ≤ M.q
  cnt_le : snap.data.regs regCnt + qRem ≤ M.q
  heap_ge : M.arenaBase ≤ snap.data.regs regHeap
  heap_le : snap.data.regs regHeap ≤
    M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1)
  touched_lt : ∀ a ∈ snap.touched, a < bankSize
  live_valid : ∀ j < snap.data.regs regCnt,
    snap.data.mem (M.transBase + 6 * j) = 1 →
      snap.data.mem (M.transBase + 6 * j + 2) < 2 ^ M.w ∧
      snap.data.mem (M.transBase + 6 * j + 4) ≤ M.ctCap ∧
      M.arenaBase ≤ snap.data.mem (M.transBase + 6 * j + 5) ∧
      snap.data.mem (M.transBase + 6 * j + 5) +
        wordsFor M.w (snap.data.mem (M.transBase + 6 * j + 4)) ≤ snap.data.regs regHeap

/-- Honest observational snapshot invariant tying `snap` to `(es, rs)`. -/
structure HonestInv (M : RefuseParams) (bankSize qRem : ℕ)
    (es : List TransRec) (rs : RefuseState Bytes) (snap : RAMSnapshot rRefuse) : Prop extends
    LoopInv M bankSize qRem snap where
  epA_eq : snap.data.regs regEpA = rs.epoch .A
  epB_eq : snap.data.regs regEpB = rs.epoch .B
  epA_half : rs.epoch .A + qRem < 2 ^ (M.w - 1)
  epB_half : rs.epoch .B + qRem < 2 ^ (M.w - 1)
  idxA_eq : snap.data.regs regIdxA = rs.idx .A
  idxB_eq : snap.data.regs regIdxB = rs.idx .B
  cnt_eq : snap.data.regs regCnt = es.length
  trans_eq : recsToTrans es = rs.trans
  table_eq : ∀ j (hj : j < es.length),
    let e := es[j]
    let addr := M.transBase + 6 * j
    e.pos.epoch + qRem < 2 ^ (M.w - 1) ∧
    snap.data.mem addr = (if e.alive then 1 else 0) ∧
    snap.data.mem (addr + 1) = partyBit e.pos.sender ∧
    snap.data.mem (addr + 2) = e.pos.epoch ∧
    snap.data.mem (addr + 3) = e.pos.idx ∧
    (e.alive = true →
      (BitCodec.encode e.ct).length ≤ M.ctCap ∧
      snap.data.mem (addr + 4) = (BitCodec.encode e.ct).length ∧
      M.arenaBase ≤ snap.data.mem (addr + 5) ∧
      snap.data.mem (addr + 5) + wordsFor M.w (BitCodec.encode e.ct).length ≤
        snap.data.regs regHeap ∧
      ∀ (hw : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode e.ct).length),
        snap.data.mem (snap.data.mem (addr + 5) + i) =
          (packBits M.w (BitCodec.encode e.ct))[i]'(by
            rw [packBits_length hw]; exact hi))

/-- `initP` (`10` instructions, `10` steps, `0` queries). -/
@[expose] def initProg (M : RefuseParams) : RAMProgram rRefuse :=
  [ .const regZ 0,
    .const regO 1,
    .const regWidth M.w,
    .const regEpA 0,
    .const regEpB 0,
    .const regIdxA 0,
    .const regIdxB 0,
    .const regCnt 0,
    .const regHeap M.arenaBase,
    .halt regZ regZ ]

@[simp] theorem initProg_length (M : RefuseParams) : (initProg M).length = 10 := rfl

theorem initProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hTime : 11 ≤ maxTime) :
    ∃ (c₀ c' : RAMCfg rRefuse),
      ramLoad M.w (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = some c₀ ∧
      ramExec (spec := spec) M.w (initProg M) maxTime c₀ = pure (some ([], c')) ∧
      c'.time ≤ 11 ∧
      c'.queries = 0 ∧
      HonestInv M bankSize M.q [] {} ⟨c'.data, c'.touched⟩ := by
  have hBts := hB.bases_lt
  have hArenaFit : Fits M.w M.arenaBase := hB.fit_le_top hBts.2.2.2.2.2.2.2
  have hWFit : Fits M.w M.w := Nat.lt_two_pow_self
  have h0Fit : Fits M.w 0 := hB.fit_const (by decide)
  have h1Fit : Fits M.w 1 := hB.fit_const (by decide)
  have hw0 : wordsFor M.w 0 = 0 := wordsFor_zero_eq hB.hw_pos
  let c₀ : RAMCfg rRefuse :=
    { pc := 0, data := ⟨(RAMData.zero rRefuse).regs, writeWords (RAMData.zero rRefuse).mem 0 [0]⟩
      time := 0, queries := 0, touched := ∅ ∪ Finset.range 1 }
  have hLoad : ramLoad M.w (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = some c₀ := by
    have hEnc : BitCodec.encode () = [] := rfl
    unfold ramLoad; rw [hEnc, packBits_nil]; simp [c₀, h0Fit, h1Fit, RAMSnapshot.empty]
  have hProg0 : ProgAt (initProg M) 0 (initProg M) := fun i hi => by simp [List.getElem?_eq_getElem hi]
  have hSeg := ramExec_runSeg (spec := spec) (w := M.w) (maxTime := maxTime) hProg0 9 c₀
    (by seg_simp [c₀, initProg, regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt,
      regHeap, h0Fit, h1Fit, hWFit, hArenaFit]) (by dsimp [c₀]; omega)
  set res := runSeg 0 (initProg M) 9 c₀.pc c₀.data c₀.touched
  let c₉ : RAMCfg rRefuse := { c₀ with pc := res.1, data := res.2.1, time := c₀.time + 9, touched := res.2.2 }
  have hEv : c₉.pc = 9 ∧ c₉.touched = c₀.touched ∧ c₉.data.regs regZ = 0 ∧ c₉.data.regs regO = 1 ∧
      c₉.data.regs regWidth = M.w ∧ c₉.data.regs regEpA = 0 ∧ c₉.data.regs regEpB = 0 ∧
      c₉.data.regs regIdxA = 0 ∧ c₉.data.regs regIdxB = 0 ∧ c₉.data.regs regCnt = 0 ∧
      c₉.data.regs regHeap = M.arenaBase := by
    dsimp [c₉, res]
    seg_simp [c₀, initProg, regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap]
  obtain ⟨hPc9, hTch9, hZ9, hO9, hW9, hEpA9, hEpB9, hIdxA9, hIdxB9, hCnt9, hHeap9⟩ := hEv
  have hs9 := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := initProg M)
    (ptr := regZ) (len := regZ) c₉ (by rw [hPc9]; rfl) (by rw [hZ9, hw0]; exact h0Fit)
    (by rw [hZ9, hw0]; dsimp [c₉, c₀]; omega)
  rw [hZ9, unpackWords_zero] at hs9
  let c' : RAMCfg rRefuse :=
    { c₉ with time := c₉.time + 1 + wordsFor M.w 0, touched := c₉.touched ∪ Finset.Ico 0 (0 + wordsFor M.w 0) }
  have hQHalf : M.q < 2 ^ (M.w - 1) := by
    have hm := hB.mem_le; have hb := hB.bank_le; have hw := hB.w_ge
    have hlt : 2 ^ (M.w - 4) < 2 ^ (M.w - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine ⟨c₀, c', hLoad, hSeg.trans hs9, by dsimp [c', c₉, c₀]; rw [hw0]; omega, rfl,
    { z_eq := hZ9, o_eq := hO9, w_eq := hW9
      epA_lt := by rw [show c'.data.regs regEpA = 0 from hEpA9]; exact h0Fit
      epB_lt := by rw [show c'.data.regs regEpB = 0 from hEpB9]; exact h0Fit
      idxA_le := by rw [show c'.data.regs regIdxA = 0 from hIdxA9]; omega
      idxB_le := by rw [show c'.data.regs regIdxB = 0 from hIdxB9]; omega
      cnt_le := by rw [show c'.data.regs regCnt = 0 from hCnt9]; omega
      heap_ge := by rw [show c'.data.regs regHeap = M.arenaBase from hHeap9]
      heap_le := by rw [show c'.data.regs regHeap = M.arenaBase from hHeap9]; omega
      touched_lt := fun a ha => by
        simp only [c', hTch9, c₀, hw0, Nat.add_zero, Finset.Ico_self, Finset.union_empty,
          Finset.empty_union, Finset.mem_range] at ha
        exact hB.lt_bank (by unfold RefuseParams.inEnd at hBts; omega)
      live_valid := fun _ hj => by rw [show c'.data.regs regCnt = 0 from hCnt9] at hj; omega
      epA_eq := hEpA9, epB_eq := hEpB9, epA_half := by simpa using hQHalf
      epB_half := by simpa using hQHalf, idxA_eq := hIdxA9, idxB_eq := hIdxB9
      cnt_eq := hCnt9, trans_eq := rfl, table_eq := fun _ hj => absurd hj (Nat.not_lt_zero _) }⟩

/-- `finishP` (`6` instructions, `7` steps, `0` queries). -/
@[expose] def finProg (M : RefuseParams) : RAMProgram rRefuse :=
  [ .const regP1 1,
    .load regS1 regP1,
    .bin .and regS1 regS1 regO,
    .const regOutB M.outBufBase,
    .store regOutB regS1,
    .halt regOutB regO ]

@[simp] theorem finProg_length (M : RefuseParams) : (finProg M).length = 6 := rfl

theorem finProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hInv : LoopInv M bankSize qRem snap)
    (b : Bool) (hTime : 8 ≤ maxTime) :
    ∃ (c₀ c' : RAMCfg rRefuse),
      ramLoad M.w snap (BitCodec.encode b) = some c₀ ∧
      ramExec (spec := spec) M.w (finProg M) maxTime c₀ = pure (some ([b], c')) ∧
      c'.time ≤ 8 ∧
      c'.queries = 0 ∧
      (∀ a ∈ c'.touched, a < bankSize) := by
  have hBts := hB.bases_lt
  have h1Fit : Fits M.w 1 := hB.fit_const (by decide)
  have h2Fit : Fits M.w 2 := hB.fit_const (by decide)
  have hOutFit1 : Fits M.w (M.outBufBase + 1) := hB.fit_le_top (le_of_lt hBts.2.2.2.2.1)
  have hOutFit : Fits M.w M.outBufBase := hB.fit_le_top (by omega)
  let bNat := if b then 1 else 0
  have hPackB : packBits M.w [b] = [bNat] := packBits_singleton_bool hB.hw_pos b
  let c₀ : RAMCfg rRefuse :=
    { pc := 0, data := ⟨snap.data.regs, writeWords snap.data.mem 0 [1, bNat]⟩
      time := 0, queries := 0, touched := snap.touched ∪ Finset.range 2 }
  have hLoad : ramLoad M.w snap (BitCodec.encode b) = some c₀ := by
    have hEnc : BitCodec.encode b = [b] := rfl
    unfold ramLoad; rw [hEnc, hPackB]; simp [c₀, h1Fit, h2Fit]
  have hMem1 : c₀.data.mem 1 = bNat := by
    dsimp [c₀]; rw [writeWords_cons, writeWords_cons, writeWords_nil]; simp [Function.update]
  have hAndB : bNat &&& 1 = bNat := by cases b <;> simp [bNat]
  have hFitBNat : Fits M.w bNat := hB.fit_const (by dsimp [bNat]; split <;> decide)
  have hO0 : c₀.data.regs regO = 1 := hInv.o_eq
  dsimp only [c₀, regO] at hMem1 hO0
  have hProg0 : ProgAt (finProg M) 0 (finProg M) := fun i hi => by simp [List.getElem?_eq_getElem hi]
  have hSeg := ramExec_runSeg (spec := spec) (w := M.w) (maxTime := maxTime) hProg0 5 c₀
    (by seg_simp [c₀, finProg, regP1, regS1, regO, regOutB, h1Fit, hOutFit, hMem1, hO0, hAndB, hFitBNat])
    (by dsimp [c₀]; omega)
  set res := runSeg 0 (finProg M) 5 c₀.pc c₀.data c₀.touched
  let c₅ : RAMCfg rRefuse := { c₀ with pc := res.1, data := res.2.1, time := c₀.time + 5, touched := res.2.2 }
  have hEv : c₅.pc = 5 ∧ c₅.data.regs regOutB = M.outBufBase ∧ c₅.data.regs regO = 1 ∧
      c₅.data.mem = Function.update c₀.data.mem M.outBufBase bNat ∧
      c₅.touched = insert M.outBufBase (insert 1 c₀.touched) := by
    dsimp [c₅, res]; seg_simp [c₀, finProg, regP1, regS1, regO, regOutB, hMem1, hO0, hAndB]
  obtain ⟨hPc5, hOB5, hO5, hMem5, hTch5⟩ := hEv
  have hWF1 : wordsFor M.w 1 = 1 := wordsFor_one_eq hB.hw_pos
  have hs5 := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := finProg M)
    (ptr := regOutB) (len := regO) c₅ (by rw [hPc5]; rfl) (by rw [hOB5, hO5, hWF1]; exact hOutFit1)
    (by rw [hO5, hWF1]; dsimp [c₅, c₀]; omega)
  have hUnp5 : unpackWords M.w c₅.data.mem (c₅.data.regs regOutB) (c₅.data.regs regO) = [b] := by
    have hW : Function.update c₀.data.mem M.outBufBase bNat = writeWords c₀.data.mem M.outBufBase [bNat] := by
      rw [writeWords_cons, writeWords_nil]
    rw [hOB5, hO5, hMem5, hW, ← hPackB]
    exact unpackWords_writeWords_packBits hB.hw_pos c₀.data.mem M.outBufBase [b]
  rw [hUnp5] at hs5
  refine ⟨c₀, _, hLoad, hSeg.trans hs5, by rw [hO5, hWF1]; dsimp [c₅, c₀]; omega, rfl, fun a ha => ?_⟩
  rw [hOB5, hO5, hWF1, hTch5] at ha
  simp only [c₀, Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico] at ha
  rcases ha with ((rfl | rfl | (ha0 | haR)) | haI)
  · exact hB.lt_bank (by omega)
  · exact hB.lt_bank (by unfold RefuseParams.inEnd at hBts; omega)
  · exact hInv.touched_lt a ha0
  · exact hB.lt_bank (by unfold RefuseParams.inEnd at hBts; omega)
  · exact hB.lt_bank (by omega)

/-- Numeric tag classifier for `(SessG ℓ).Domain`:
`3 = corr`, `2 = inject`, `1 = deliver`, `0 = transmit | chall`. -/
@[expose] def sessQueryTag {ℓ : ℕ} : (SessG ℓ).Domain → ℕ
  | .inr _ => 3
  | .inl (.inr _) => 2
  | .inl (.inl (.inr _)) => 1
  | .inl (.inl (.inl _)) => 0

/-- Party projection on `(SessG ℓ).Domain`. -/
@[expose] def sessQueryParty {ℓ : ℕ} : (SessG ℓ).Domain → Party
  | .inr P => P
  | .inl (.inr (P, _)) => P
  | .inl (.inl (.inr (P, _))) => P
  | .inl (.inl (.inl (.inr (P, _, _, _)))) => P
  | .inl (.inl (.inl (.inl (P, _, _)))) => P

/-- Sub-block 1 (`29` instructions): parse `(regQLen, regTag, regParty)` from `mem[0]` and
`mem[1]` (`≤ 16` steps, `0` queries). -/
@[expose] def parseTagCode (basePC : ℕ) : RAMProgram rRefuse :=
  [ .load regQLen regZ,
    .load regL1 regO,
    .bin .and regS1 regL1 regO,
    .branch (.eq regS1 regZ) (basePC + 9),
    .const regTag 3,
    .const regS2 2,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regS2 2,
    .bin .and regS1 regL1 regS2,
    .branch (.eq regS1 regZ) (basePC + 17),
    .const regTag 2,
    .const regS2 4,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regS2 4,
    .bin .and regS1 regL1 regS2,
    .branch (.eq regS1 regZ) (basePC + 25),
    .const regTag 1,
    .const regS2 8,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regTag 0,
    .const regS2 16,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2 ]

@[simp] theorem parseTagCode_length (basePC : ℕ) : (parseTagCode basePC).length = 29 := rfl

theorem parseTagCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ w maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (hw : 64 ≤ w)
    (hProg : ProgAt p basePC (parseTagCode basePC))
    (m0 : ℕ → ℕ) (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hMem : c.data.mem = writeWords m0 0
      ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)))
    (hTime : c.time + 16 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 29 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs regQLen = (BitCodec.encode gq).length ∧
      c'.data.regs regTag = sessQueryTag gq ∧
      c'.data.regs regParty = partyBit (sessQueryParty gq) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ {0, 1} ∧
      c'.time ≤ c.time + 16 ∧
      ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
        c'.data.regs rg = c.data.regs rg := by
  have hFitConst : ∀ v ≤ 16, Fits w v := fun v hv =>
    lt_of_le_of_lt hv (lt_of_lt_of_le (by decide : 16 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw))
  have hFitPB : ∀ P : Party, Fits w (partyBit P) := fun P =>
    hFitConst _ (le_of_lt (lt_trans (partyBit_lt_two P) (by decide)))
  have hMem0 : c.data.mem 0 = (BitCodec.encode gq).length := by
    rw [hMem, writeWords_cons, writeWords_out _ _ _ _ (Or.inl (by decide))]; simp
  let w1 := c.data.mem 1
  let m1 := Function.update m0 0 (BitCodec.encode gq).length
  have hMem1Eq : w1 = writeWords m1 1 (packBits w (BitCodec.encode gq)) 1 := by
    dsimp [w1, m1]; rw [hMem, writeWords_cons]
  have hBitAt : ∀ k (hk : k < (BitCodec.encode gq).length), k < 5 →
      ((w1 &&& (2 ^ k)) / (2 ^ k) = if (BitCodec.encode gq)[k] then 1 else 0) ∧
      (w1 &&& (2 ^ k) = 0 ↔ (BitCodec.encode gq)[k] = false) := by
    intro k hk _
    have htb : w1.testBit k = (BitCodec.encode gq)[k] := by
      rw [hMem1Eq]; exact mem_base_testBit_eq (by omega) m1 (BitCodec.encode gq) hk (by omega)
    have hdiv := and_two_pow_div w1 k
    rw [htb] at hdiv
    refine ⟨hdiv, ?_⟩
    cases hbk : (BitCodec.encode gq)[k]
    · refine ⟨fun _ => rfl, fun _ => Nat.eq_of_testBit_eq fun j => by
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hjk : j = k
        · subst hjk; rw [htb, hbk]; rfl
        · rw [Nat.testBit_two_pow_of_ne (Ne.symm hjk), Bool.and_false]⟩
    · rw [hbk] at hdiv; simp only [↓reduceIte] at hdiv
      exact ⟨fun h0 => by rw [h0, Nat.zero_div] at hdiv; exact absurd hdiv (by decide),
        fun hf => by cases hf⟩
  have hPBVal : ∀ P : Party, (if P = .B then 1 else 0) = partyBit P := fun P => by cases P <;> rfl
  have hNoStore : blkNoStore (parseTagCode basePC) = true := by
    simp [blkNoStore, parseTagCode, instrIsStore]
  have hNoWr : ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
      blkWritesReg rg (parseTagCode basePC) = false := fun rg hrg => by
    simp only [blkWritesReg, parseTagCode, instrWritesReg, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    revert rg hrg; decide
  dsimp only [regZ, regO] at hZ hO
  have finish : ∀ (n : ℕ), n ≤ 16 →
      runSegSafe w basePC (parseTagCode basePC) n basePC c.data →
      let res := runSeg basePC (parseTagCode basePC) n basePC c.data c.touched
      res.1 = basePC + 29 →
      res.2.1.regs regQLen = (BitCodec.encode gq).length →
      res.2.1.regs regTag = sessQueryTag gq →
      res.2.1.regs regParty = partyBit (sessQueryParty gq) →
      res.2.2 ⊆ c.touched ∪ {0, 1} →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 29 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regQLen = (BitCodec.encode gq).length ∧
        c'.data.regs regTag = sessQueryTag gq ∧
        c'.data.regs regParty = partyBit (sessQueryParty gq) ∧
        c'.queries = c.queries ∧ c'.touched ⊆ c.touched ∪ {0, 1} ∧
        c'.time ≤ c.time + 16 ∧
        ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
          c'.data.regs rg = c.data.regs rg := by
    intro n hn hSafe res hpc' hql htg hpt htch
    have hExec := ramExec_runSeg (spec := spec) (w := w) (maxTime := maxTime) hProg n c
      (hpc ▸ hSafe) (by omega)
    let c' : RAMCfg rRefuse :=
      { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 }
    refine ⟨c', by simpa [c', res, hpc] using hExec, hpc',
      runSeg_mem_of_no_store basePC (parseTagCode basePC) hNoStore n basePC c.data c.touched,
      hql, htg, hpt, rfl, htch, by dsimp [c']; omega,
      fun rg hrg => runSeg_regs_of_not_written basePC (parseTagCode basePC) rg (hNoWr rg hrg)
        n basePC c.data c.touched⟩
  have hAndFits : ∀ k ≤ 16, Fits w (w1 &&& k) := fun k hk =>
    hFitConst _ (le_trans Nat.and_le_right hk)
  have hTch01 : ∀ s : Finset ℕ, s ⊆ insert 1 (insert 0 c.touched) → s ⊆ c.touched ∪ {0, 1} :=
    fun _ hs x hx => by
      have := hs hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at this ⊢; tauto
  have hSendBranch : ∀ (P : Party), w1 &&& 1 = 0 → w1 &&& 2 = 0 → w1 &&& 4 = 0 →
      (w1 &&& 16) / 16 = partyBit P → sessQueryTag gq = 0 → sessQueryParty gq = P →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 29 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regQLen = (BitCodec.encode gq).length ∧
        c'.data.regs regTag = sessQueryTag gq ∧ c'.data.regs regParty = partyBit (sessQueryParty gq) ∧
        c'.queries = c.queries ∧ c'.touched ⊆ c.touched ∪ {0, 1} ∧ c'.time ≤ c.time + 16 ∧
        ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
          c'.data.regs rg = c.data.regs rg := fun P hb0 hb1 hb2 hb4 hT0 hP0 => by
    refine finish 14 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals seg_simp [parseTagCode, regZ, regO, regQLen, regL1, regTag, regParty, regS1, regS2,
      hZ, hO, hMem0, show c.data.mem 1 = w1 from rfl, hb0, hb1, hb2, hb4, hT0, hP0]
    · exact ⟨hFitConst 0 (by decide), hFitConst 2 (by decide), hFitConst 0 (by decide),
        hFitConst 4 (by decide), hFitConst 0 (by decide), hFitConst 0 (by decide),
        hFitConst 16 (by decide), hAndFits 16 (by decide), hFitPB P⟩
    · exact hTch01 _ le_rfl
  rcases gq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, ct⟩) | ⟨P, ct⟩) | P
  · have hEnc := encode_sess_transmit P m r
    exact hSendBranch P
      (by simpa using (hBitAt 0 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa using (hBitAt 1 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa using (hBitAt 2 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa [hEnc, hPBVal P] using (hBitAt 4 (by rw [hEnc]; simp) (by decide)).1) rfl rfl
  · have hEnc := encode_sess_chall P m₀ m₁ r
    exact hSendBranch P
      (by simpa using (hBitAt 0 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa using (hBitAt 1 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa using (hBitAt 2 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc]))
      (by simpa [hEnc, hPBVal P] using (hBitAt 4 (by rw [hEnc]; simp) (by decide)).1) rfl rfl
  · have hEnc := encode_sess_deliver (ℓ := ℓ) P ct
    have hb0 : w1 &&& 1 = 0 := by simpa using (hBitAt 0 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc])
    have hb1 : w1 &&& 2 = 0 := by simpa using (hBitAt 1 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc])
    have hb2 : w1 &&& 4 ≠ 0 := fun h => by have := (hBitAt 2 (by rw [hEnc]; simp) (by decide)).2.1 h; simp [hEnc] at this
    have hb3 : (w1 &&& 8) / 8 = partyBit P := by simpa [hEnc, hPBVal P] using (hBitAt 3 (by rw [hEnc]; simp) (by decide)).1
    refine finish 15 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals seg_simp [parseTagCode, regZ, regO, regQLen, regL1, regTag, regParty, regS1, regS2,
      hZ, hO, hMem0, show c.data.mem 1 = w1 from rfl, hb0, hb1, hb2, hb3, sessQueryTag, sessQueryParty]
    · exact ⟨hFitConst 0 (by decide), hFitConst 2 (by decide), hFitConst 0 (by decide),
        hFitConst 4 (by decide), hAndFits 4 (by decide), hFitConst 1 (by decide),
        hFitConst 8 (by decide), hAndFits 8 (by decide), hFitPB P⟩
    · exact hTch01 _ le_rfl
  · have hEnc := encode_sess_inject (ℓ := ℓ) P ct
    have hb0 : w1 &&& 1 = 0 := by simpa using (hBitAt 0 (by rw [hEnc]; simp) (by decide)).2.2 (by simp [hEnc])
    have hb1 : w1 &&& 2 ≠ 0 := fun h => by have := (hBitAt 1 (by rw [hEnc]; simp) (by decide)).2.1 h; simp [hEnc] at this
    have hb2 : (w1 &&& 4) / 4 = partyBit P := by simpa [hEnc, hPBVal P] using (hBitAt 2 (by rw [hEnc]; simp) (by decide)).1
    refine finish 12 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals seg_simp [parseTagCode, regZ, regO, regQLen, regL1, regTag, regParty, regS1, regS2,
      hZ, hO, hMem0, show c.data.mem 1 = w1 from rfl, hb0, hb1, hb2, sessQueryTag, sessQueryParty]
    · exact ⟨hFitConst 0 (by decide), hFitConst 2 (by decide), hAndFits 2 (by decide),
        hFitConst 2 (by decide), hFitConst 4 (by decide), hAndFits 4 (by decide), hFitPB P⟩
    · exact hTch01 _ le_rfl
  · have hEnc := encode_sess_corr (ℓ := ℓ) P
    have hb0 : w1 &&& 1 ≠ 0 := fun h => by have := (hBitAt 0 (by rw [hEnc]; simp) (by decide)).2.1 h; simp [hEnc] at this
    have hb1 : (w1 &&& 2) / 2 = partyBit P := by simpa [hEnc, hPBVal P] using (hBitAt 1 (by rw [hEnc]; simp) (by decide)).1
    refine finish 9 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals seg_simp [parseTagCode, regZ, regO, regQLen, regL1, regTag, regParty, regS1, regS2,
      hZ, hO, hMem0, show c.data.mem 1 = w1 from rfl, hb0, hb1, sessQueryTag, sessQueryParty]
    · exact ⟨hAndFits 1 (by decide), hFitConst 3 (by decide), hFitConst 2 (by decide),
        hAndFits 2 (by decide), hFitPB P⟩
    · exact hTch01 _ le_rfl

/-- Pure early-Bob-corruption refusal predicate matching `RefuseB0.refuseCorr`. -/
@[expose] def shouldRefuseCorr {ℓ : ℕ} (epA epB : ℕ) : (SessG ℓ).Domain → Bool
  | .inr .B => (epB == 0) || decide (epA < 10)
  | _ => false

/-- Sub-block 2 (`12` instructions): check if `gq = .inr .B` with `epB = 0 ∨ epA < 10`; if so,
write `[false]` (`1` bit `0`) to `M.outBufBase` and jump directly to `exitPC`; otherwise fall
through to `basePC + 12` (`≤ 10` steps, `0` queries). -/
@[expose] def corrCheckCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 3,
    .branch (.eq regTag regS2) (basePC + 3),
    .jump (basePC + 12),
    .branch (.eq regParty regZ) (basePC + 12),
    .branch (.eq regEpB regZ) (basePC + 8),
    .const regS2 10,
    .branch (.lt regEpA regS2) (basePC + 8),
    .jump (basePC + 12),
    .const regOutB M.outBufBase,
    .store regOutB regZ,
    .copy regAnsL regO,
    .jump exitPC ]

@[simp] theorem corrCheckCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (corrCheckCode M basePC exitPC).length = 12 := rfl

theorem corrCheckCode_refuse {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (corrCheckCode M basePC exitPC))
    (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hTag : c.data.regs regTag = sessQueryTag gq)
    (hPty : c.data.regs regParty = partyBit (sessQueryParty gq))
    (hRef : shouldRefuseCorr (c.data.regs regEpA) (c.data.regs regEpB) gq = true)
    (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = 1 ∧
      c'.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w [false]) ∧
      c'.queries = c.queries ∧
      c'.touched = insert M.outBufBase c.touched ∧
      c'.time ≤ c.time + 10 ∧
      ∀ rg : Fin rRefuse, rg ∉ [regS2, regOutB, regAnsL] → c'.data.regs rg = c.data.regs rg := by
  have hBts := hB.bases_lt
  have hFit3 : Fits M.w 3 := hB.fit_const (by decide)
  have hFit10 : Fits M.w 10 := hB.fit_const (by decide)
  have hOutFit : Fits M.w M.outBufBase := hB.fit_le_top (by omega)
  have hPackFalse : packBits M.w [false] = [0] := packBits_singleton_bool hB.hw_pos false
  have hNoWr : ∀ rg : Fin rRefuse, rg ∉ [regS2, regOutB, regAnsL] →
      blkWritesReg rg (corrCheckCode M basePC exitPC) = false := fun rg hrg => by
    simp only [blkWritesReg, corrCheckCode, instrWritesReg, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    revert rg hrg; decide
  have finish : ∀ (n : ℕ), n ≤ 10 →
      (runSegSafe M.w basePC (corrCheckCode M basePC exitPC) n basePC c.data ∧
       let res := runSeg basePC (corrCheckCode M basePC exitPC) n basePC c.data c.touched
       res.1 = exitPC ∧ res.2.1.regs regOutB = M.outBufBase ∧ res.2.1.regs regAnsL = 1 ∧
       res.2.1.mem = Function.update c.data.mem M.outBufBase 0 ∧
       res.2.2 = insert M.outBufBase c.touched) →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = exitPC ∧ c'.data.regs regOutB = M.outBufBase ∧ c'.data.regs regAnsL = 1 ∧
        c'.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w [false]) ∧
        c'.queries = c.queries ∧ c'.touched = insert M.outBufBase c.touched ∧
        c'.time ≤ c.time + 10 ∧
        ∀ rg : Fin rRefuse, rg ∉ [regS2, regOutB, regAnsL] → c'.data.regs rg = c.data.regs rg := by
    intro n hn ⟨hSafe, hpc', hob, hal, hmem, htch⟩
    have hExec := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg n c hpc hSafe (by omega)
    exact ⟨_, hExec, hpc', hob, hal,
      by rw [hPackFalse, writeWords_cons, writeWords_nil]; exact hmem, rfl, htch, by dsimp; omega,
      fun rg hrg => runSeg_regs_of_not_written basePC (corrCheckCode M basePC exitPC) rg
        (hNoWr rg hrg) n basePC c.data c.touched⟩
  rcases gq with (((_ | _) | _) | _) | P
  · simp [shouldRefuseCorr] at hRef
  · simp [shouldRefuseCorr] at hRef
  · simp [shouldRefuseCorr] at hRef
  · simp [shouldRefuseCorr] at hRef
  · cases P with
    | A => simp [shouldRefuseCorr] at hRef
    | B =>
        simp only [shouldRefuseCorr, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hRef
        have hTag3 : c.data.regs regTag = 3 := by simpa [sessQueryTag] using hTag
        have hPty1 : c.data.regs regParty = 1 := by simpa [sessQueryParty, partyBit] using hPty
        dsimp only [regZ, regO, regTag, regParty] at hZ hO hTag3 hPty1
        by_cases hB0 : c.data.regs regEpB = 0
        · dsimp only [regEpB] at hB0
          exact finish 8 (by decide) (by
            seg_simp [corrCheckCode, regZ, regO, regTag, regParty, regEpA, regEpB, regS2,
              regOutB, regAnsL, hZ, hO, hTag3, hPty1, hB0, hFit3, hOutFit])
        · have hA10 : c.data.regs regEpA < 10 := hRef.resolve_left hB0
          dsimp only [regEpB] at hB0; dsimp only [regEpA] at hA10
          exact finish 10 (by decide) (by
            seg_simp [corrCheckCode, regZ, regO, regTag, regParty, regEpA, regEpB, regS2,
              regOutB, regAnsL, hZ, hO, hTag3, hPty1, hB0, hA10, hFit3, hFit10, hOutFit])

theorem corrCheckCode_pass {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (corrCheckCode M basePC exitPC))
    (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0)
    (hTag : c.data.regs regTag = sessQueryTag gq)
    (hPty : c.data.regs regParty = partyBit (sessQueryParty gq))
    (hPass : shouldRefuseCorr (c.data.regs regEpA) (c.data.regs regEpB) gq = false)
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 12 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : Fin rRefuse, rg ≠ regS2 → c'.data.regs rg = c.data.regs rg := by
  have hFit3 : Fits M.w 3 := hB.fit_const (by decide)
  have hFit10 : Fits M.w 10 := hB.fit_const (by decide)
  have finish : ∀ (n : ℕ), n ≤ 8 →
      (runSegSafe M.w basePC (corrCheckCode M basePC exitPC) n basePC c.data ∧
       let res := runSeg basePC (corrCheckCode M basePC exitPC) n basePC c.data c.touched
       res.1 = basePC + 12 ∧ res.2.1.mem = c.data.mem ∧ res.2.2 = c.touched ∧
       (∀ rg : Fin rRefuse, rg ≠ regS2 → res.2.1.regs rg = c.data.regs rg)) →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = basePC + 12 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched = c.touched ∧ c'.time ≤ c.time + 8 ∧
        ∀ rg : Fin rRefuse, rg ≠ regS2 → c'.data.regs rg = c.data.regs rg := by
    intro n hn ⟨hSafe, hpc', hmem, htch, hrg⟩
    have hExec := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg n c hpc hSafe (by omega)
    exact ⟨_, hExec, hpc', hmem, rfl, htch, by dsimp; omega, hrg⟩
  by_cases hT3 : sessQueryTag gq = 3
  · rcases gq with (((_ | _) | _) | _) | P <;> simp [sessQueryTag] at hT3
    have hTag3 : c.data.regs regTag = 3 := by simpa [sessQueryTag] using hTag
    cases P with
    | A =>
        have hPty0 : c.data.regs regParty = 0 := by simpa [sessQueryParty, partyBit] using hPty
        dsimp only [regZ, regTag, regParty] at hZ hTag3 hPty0
        exact finish 3 (by decide) (by
          seg_simp [corrCheckCode, regZ, regTag, regParty, regS2, hZ, hTag3, hPty0, hFit3]
          intro rg hne; exact Function.update_of_ne hne 3 c.data.regs)
    | B =>
        simp only [shouldRefuseCorr, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not] at hPass
        obtain ⟨hBNe0, hANotLt10⟩ := hPass
        have hPty1 : c.data.regs regParty = 1 := by simpa [sessQueryParty, partyBit] using hPty
        dsimp only [regZ, regTag, regParty, regEpA, regEpB] at hZ hTag3 hPty1 hBNe0 hANotLt10
        exact finish 7 (by decide) (by
          seg_simp [corrCheckCode, regZ, regTag, regParty, regEpA, regEpB, regS2,
            hZ, hTag3, hPty1, hBNe0, hANotLt10, hFit3, hFit10]
          intro rg hne; exact (Function.update_of_ne hne 10 _).trans (Function.update_of_ne hne 3 _))
  · dsimp only [regTag] at hTag
    exact finish 3 (by decide) (by
      seg_simp [corrCheckCode, regTag, regS2, hTag, hT3, hFit3]
      intro rg hne; exact Function.update_of_ne hne 3 c.data.regs)

/-- Sub-block 3 (`53` instructions): prepend `[true]` onto `BitCodec.encode gq` at `M.qBufBase`,
issue `.query` (`.inr gq : (Prim + SessG ℓ).Domain`) into `M.pairBufBase`, and extract the raw
answer bit-slice into `(M.outBufBase, regAnsL)` (`≤ 22 * M.n + 23 * M.nAns + 64` steps, `1` query). -/
@[expose] def forwardAndExtractCode (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  [ .const regP1 M.qBufBase,
    .store regP1 regO,
    .copy regL1 regO ] ++
  streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3
    (basePC + 3) ++
  [ .const regP2 M.pairBufBase,
    .query regP1 regL1 regP2 regS3,
    .bin .sub regCurB regS3 regL1,
    .const regOutB M.outBufBase ] ++
  bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop regS1 regS2 regS3
    (basePC + 29)

@[simp] theorem forwardAndExtractCode_length (M : RefuseParams) (basePC : ℕ) :
    (forwardAndExtractCode M basePC).length = 53 := rfl

private theorem forwardAndExtractCode_subprogs {p : RAMProgram rRefuse} {M : RefuseParams}
    {basePC : ℕ} (hProg : ProgAt p basePC (forwardAndExtractCode M basePC)) :
    ProgAt p (basePC + 3)
      (streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3
        (basePC + 3)) ∧
    p[basePC + 25]? = some (.const regP2 M.pairBufBase) ∧
    p[basePC + 26]? = some (.query regP1 regL1 regP2 regS3) ∧
    p[basePC + 27]? = some (.bin .sub regCurB regS3 regL1) ∧
    p[basePC + 28]? = some (.const regOutB M.outBufBase) ∧
    ProgAt p (basePC + 29)
      (bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 29)) := by
  have hPre29 := progAt_append_left hProg; have hPre25 := progAt_append_left hPre29
  exact ⟨by simpa using progAt_append_right hPre25,
    (hProg 25 (by simp)).trans rfl, (hProg 26 (by simp)).trans rfl,
    (hProg 27 (by simp)).trans rfl, (hProg 28 (by simp)).trans rfl,
    by simpa [List.length_append, streamAppendCode_length, show basePC + (3 + 22 + 4) = basePC + 29 by omega] using progAt_append_right hProg⟩

theorem forwardAndExtract_pre {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ∀ k < 26, p[basePC + k]? = (forwardAndExtractCode M basePC)[k]?)
    (m0 : ℕ → ℕ) (gq : (SessG ℓ).Domain)
    (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1) (hW : c.data.regs regWidth = M.w)
    (hQL : c.data.regs regQLen = (BitCodec.encode gq).length)
    (hMemIn : c.data.mem = writeWords m0 0
      ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)))
    (hTime : c.time + (21 * M.n + 30) ≤ maxTime) :
    ∃ c_q : RAMCfg rRefuse,
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c =
        ramExec (spec := Prim + SessG ℓ) M.w p maxTime c_q ∧
      c_q.pc = basePC + 26 ∧
      c_q.data.regs regP1 = M.qBufBase ∧
      c_q.data.regs regL1 = 1 + (BitCodec.encode gq).length ∧
      c_q.data.regs regP2 = M.pairBufBase ∧
      c_q.queries = c.queries ∧
      c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) ≤ c.time + (21 * M.n + 30) +
        wordsFor M.w (1 + M.n) ∧
      c_q.time ≤ c.time + (21 * M.n + 27) ∧
      Fits M.w (c_q.data.regs regP1 + wordsFor M.w (c_q.data.regs regL1)) ∧
      unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1) =
        BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain) ∧
      BitCodec.decode (α := (Prim + SessG ℓ).Domain)
        (unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1)) =
        some (.inr gq, []) ∧
      (∀ a, a < M.qBufBase ∨ M.pairBufBase ≤ a → c_q.data.mem a = c.data.mem a) ∧
      c_q.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪
        Finset.Ico M.qBufBase M.pairBufBase ∧
      ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regL1, regLoop, regS1, regS2, regS3] →
        c_q.data.regs rg = c.data.regs rg := by
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  have hBitsFit := hB.bits_fit
  have hSubApp : ProgAt p (basePC + 3)
      (streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3
        (basePC + 3)) := by
    intro k hk
    rw [streamAppendCode_length] at hk
    have h := hProg (3 + k) (by omega)
    rw [show basePC + (3 + k) = basePC + 3 + k by omega] at h
    rw [h]; dsimp [forwardAndExtractCode]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | k
    all_goals first | rfl | omega
  have hp25 : p[basePC + 25]? = some (.const regP2 M.pairBufBase) :=
    (hProg 25 (by omega)).trans rfl
  have hQBFit : Fits M.w M.qBufBase := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hPBFit : Fits M.w M.pairBufBase := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hPackTrue : packBits M.w [true] = [1] := packBits_singleton_bool hB.hw_pos true
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regP1 M.qBufBase) (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (basePC + 2)
    ⟨c₁.data.regs, Function.update c.data.mem M.qBufBase 1⟩
    (c₁.time + 1) c₁.queries (insert M.qBufBase c₁.touched)
  let c₃ := RAMCfg.mk (basePC + 3) (c₂.data.set regL1 1) (c₂.time + 1) c₂.queries c₂.touched
  have hs0 : ramExec (spec := Prim + SessG ℓ) M.w p maxTime c =
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := Prim + SessG ℓ) c
      (by rw [hpc]; exact (hProg 0 (by omega)).trans rfl) hQBFit (by omega)
  have hs1 : ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₁ =
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₂ :=
    exec_store c₁ ((hProg 1 (by omega)).trans rfl) (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set, Function.update_of_ne (by decide : regO ≠ regP1), hO])
      (by dsimp [c₁]; omega)
  have hs2 : ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₂ =
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₃ :=
    exec_copy c₂ ((hProg 2 (by omega)).trans rfl)
      (by simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regO ≠ regP1), hO])
      (by dsimp [c₂, c₁]; omega)
  have hMem3 : c₃.data.mem = writeWords c.data.mem M.qBufBase (packBits M.w [true]) := by
    rw [hPackTrue, writeWords_cons, writeWords_nil]; rfl
  have hSR : StreamAppendRegs regO regQLen regP1 regL1 regZ regO regWidth
      regLoop regS1 regS2 regS3 := ⟨by decide, by decide⟩
  have hWFMono1 : wordsFor M.w (BitCodec.encode gq).length ≤ wordsFor M.w M.n :=
    wordsFor_mono M.w hqFit
  have hWFMono2 : wordsFor M.w (1 + (BitCodec.encode gq).length) ≤ wordsFor M.w (1 + M.n) :=
    wordsFor_mono M.w (by omega)
  have hP1_3 : c₃.data.regs regP1 = M.qBufBase := by
    simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regP1 ≠ regL1)]
  have hO_3 : c₃.data.regs regO = 1 := by
    simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regO ≠ regL1),
      Function.update_of_ne (by decide : regO ≠ regP1), hO]
  have hQL_3 : c₃.data.regs regQLen = (BitCodec.encode gq).length := by
    simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regQLen ≠ regL1),
      Function.update_of_ne (by decide : regQLen ≠ regP1), hQL]
  obtain ⟨c₄, hsApp, hpc4, hL1_4, hMem4, hq4, htc4, ht4, hfr4⟩ :=
    streamAppendCode_exec (spec := Prim + SessG ℓ) (maxTime := maxTime)
      (by omega : 0 < M.w) hSR hSubApp c.data.mem [true] c₃ rfl
      (by simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regZ ≠ regL1),
        Function.update_of_ne (by decide : regZ ≠ regP1), hZ])
      hO_3
      (by simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regWidth ≠ regL1),
        Function.update_of_ne (by decide : regWidth ≠ regP1), hW])
      (by simp [c₃, RAMData.set])
      (by rw [hP1_3]; exact hMem3)
      (Or.inl (by
        rw [hO_3, hQL_3, hP1_3]
        dsimp [RefuseParams.qBufBase, RefuseParams.inEnd]
        omega))
      (by rw [hQL_3]; unfold Fits; omega)
      (by rw [hO_3, hQL_3]; unfold Fits at hQBFit ⊢
          dsimp [RefuseParams.qBufBase, RefuseParams.inEnd] at hQBFit; omega)
      (by rw [hQL_3]; simp only [List.length_singleton]; unfold Fits; omega)
      (by rw [hP1_3, hQL_3]; simp only [List.length_singleton]
          unfold Fits at hPBFit ⊢
          dsimp [RefuseParams.pairBufBase] at hPBFit; omega)
      (by rw [hQL_3]; dsimp [c₃, c₂, c₁]; omega)
  have hUnpSrc : unpackWords M.w c₃.data.mem (c₃.data.regs regO) (c₃.data.regs regQLen) =
      BitCodec.encode gq := by
    rw [hO_3, hQL_3]
    have hCon : unpackWords M.w c₃.data.mem 1 (BitCodec.encode gq).length =
        unpackWords M.w (writeWords (Function.update m0 0 (BitCodec.encode gq).length) 1
          (packBits M.w (BitCodec.encode gq))) 1 (BitCodec.encode gq).length := by
      refine unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => ?_
      have hOut : c₃.data.mem (1 + i) = c.data.mem (1 + i) := by
        rw [hMem3]; apply writeWords_out; left
        dsimp [RefuseParams.qBufBase, RefuseParams.inEnd]; omega
      rw [hOut, hMemIn, writeWords_cons]
    rw [hCon, unpackWords_writeWords_packBits (by omega)]
  rw [hUnpSrc, hP1_3] at hMem4
  rw [hQL_3] at hL1_4
  let c_q := RAMCfg.mk (basePC + 26) (c₄.data.set regP2 M.pairBufBase)
    (c₄.time + 1) c₄.queries c₄.touched
  have hs25 : ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₄ =
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c_q := by
    simpa [c_q, hpc4] using exec_const (spec := Prim + SessG ℓ) c₄
      (by rw [hpc4]; exact hp25) hPBFit
      (by rw [hQL_3] at ht4; dsimp [c₃, c₂, c₁] at ht4; omega)
  have hP1_q : c_q.data.regs regP1 = M.qBufBase := by
    simp only [c_q, RAMData.set, Function.update_of_ne (by decide : regP1 ≠ regP2)]
    rw [hfr4 regP1 (by decide), hP1_3]
  have hL1_q : c_q.data.regs regL1 = 1 + (BitCodec.encode gq).length := by
    simp only [c_q, RAMData.set, Function.update_of_ne (by decide : regL1 ≠ regP2)]
    simpa using hL1_4
  have hUnpQ : unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1) =
      BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain) := by
    rw [hP1_q, hL1_q]
    have hLenQ : ([true] ++ BitCodec.encode gq).length = 1 + (BitCodec.encode gq).length := by
      simp [Nat.add_comm]
    change unpackWords M.w c₄.data.mem M.qBufBase (1 + (BitCodec.encode gq).length) =
      true :: BitCodec.encode gq
    rw [hMem4, ← hLenQ, unpackWords_writeWords_packBits (by omega), List.singleton_append]
  have hDecQ : BitCodec.decode (α := (Prim + SessG ℓ).Domain)
      (unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1)) =
      some (.inr gq, []) := by
    rw [hUnpQ]
    change (BitCodec.decode (α := (SessG ℓ).Domain) (BitCodec.encode gq)).map
      (fun qr => (Sum.inr qr.1, qr.2)) = some (.inr gq, [])
    rw [← List.append_nil (BitCodec.encode gq), lawful_sessG_domain gq []]; rfl
  refine ⟨c_q, hs0.trans (hs1.trans (hs2.trans (hsApp.trans hs25))), rfl,
    hP1_q, hL1_q, by simp [c_q, RAMData.set], hq4,
    by rw [hL1_q]; rw [hQL_3] at ht4; dsimp [c_q, c₃, c₂, c₁] at ht4 ⊢; omega,
    by rw [hQL_3] at ht4; dsimp [c_q, c₃, c₂, c₁] at ht4 ⊢; omega,
    by rw [hP1_q, hL1_q]; unfold Fits at hPBFit ⊢; dsimp [RefuseParams.pairBufBase] at hPBFit; omega,
    hUnpQ, hDecQ,
    fun a ha => by
      change c₄.data.mem a = c.data.mem a
      rw [hMem4]
      apply writeWords_out
      rw [packBits_length (by omega), List.length_append, List.length_singleton]
      dsimp [RefuseParams.pairBufBase] at ha
      rcases ha with ha | ha
      · left; omega
      · right; omega,
    fun x hx => by
      dsimp [c_q] at hx
      have hx4 := htc4 hx
      rw [hO_3, hQL_3, hP1_3] at hx4
      simp only [c₃, c₂, c₁, List.length_singleton, Finset.mem_union, Finset.mem_insert,
        Finset.mem_Ico] at hx4 ⊢
      dsimp [RefuseParams.pairBufBase]
      rcases hx4 with ((rfl | hx0) | hx1) | hx2
      · right; dsimp [RefuseParams.qBufBase, RefuseParams.inEnd]; omega
      · left; left; exact hx0
      · left; right; omega
      · right; omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp only [c_q, RAMData.set, Function.update_of_ne hrg.2.1]
      rw [hfr4 rg (by simp [hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2])]
      simp [c₃, c₂, c₁, RAMData.set, Function.update_of_ne hrg.2.2.1, Function.update_of_ne hrg.1]⟩

theorem forwardAndExtract_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (forwardAndExtractCode M basePC))
    (m_pre : ℕ → ℕ) (qBits outBits : List Bool)
    (hqLen : qBits.length ≤ 1 + M.n)
    (hoLen : outBits.length ≤ M.nAns)
    (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC + 27)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1) (hW : c.data.regs regWidth = M.w)
    (hP2 : c.data.regs regP2 = M.pairBufBase)
    (hL1 : c.data.regs regL1 = qBits.length)
    (hS3 : c.data.regs regS3 = (qBits ++ outBits).length)
    (hMem : c.data.mem = writeWords m_pre M.pairBufBase (packBits M.w (qBits ++ outBits)))
    (hTime : c.time + (22 * M.nAns + 6) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 53 ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      c'.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w outBits) ∧
      (∀ a, a < M.pairBufBase ∨ M.scratchCBase ≤ a → c'.data.mem a = m_pre a) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.pairBufBase M.scratchCBase ∧
      c'.time ≤ c.time + (22 * M.nAns + 6) ∧
      ∀ rg : Fin rRefuse, rg ∉ [regCurB, regOutB, regAnsL, regLoop, regS1, regS2, regS3] →
        c'.data.regs rg = c.data.regs rg := by
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  have hBitsFit := hB.bits_fit
  obtain ⟨_, _, _, hp27, hp28, hSubSl⟩ := forwardAndExtractCode_subprogs hProg
  have hOBFit : Fits M.w M.outBufBase := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hSCFit : Fits M.w M.scratchCBase := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hFitOLen : Fits M.w outBits.length := by unfold Fits; omega
  let c₁ := RAMCfg.mk (basePC + 28) (c.data.set regCurB outBits.length)
    (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (basePC + 29) (c₁.data.set regOutB M.outBufBase)
    (c₁.time + 1) c₁.queries c₁.touched
  have hs27 : ramExec (spec := spec) M.w p maxTime c =
      ramExec (spec := spec) M.w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_bin (spec := spec) c (by rw [hpc]; exact hp27)
      (by simp [RAMBinOp.eval, hS3, hL1]) hFitOLen (by omega)
  have hs28 : ramExec (spec := spec) M.w p maxTime c₁ =
      ramExec (spec := spec) M.w p maxTime c₂ :=
    exec_const c₁ hp28 hOBFit (by dsimp [c₁]; omega)
  have hBR : BitSliceRegs regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth
      regLoop regS1 regS2 regS3 := ⟨by decide, by decide⟩
  have hP2_2 : c₂.data.regs regP2 = M.pairBufBase := by
    simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regP2 ≠ regOutB),
      Function.update_of_ne (by decide : regP2 ≠ regCurB), hP2]
  have hL1_2 : c₂.data.regs regL1 = qBits.length := by
    simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regL1 ≠ regOutB),
      Function.update_of_ne (by decide : regL1 ≠ regCurB), hL1]
  have hCB_2 : c₂.data.regs regCurB = outBits.length := by
    simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regCurB ≠ regOutB)]
  have hOB_2 : c₂.data.regs regOutB = M.outBufBase := by simp [c₂, RAMData.set]
  have hWFM1 : wordsFor M.w (qBits.length + outBits.length) ≤ wordsFor M.w (1 + M.n + M.nAns) :=
    wordsFor_mono M.w (by omega)
  have hWFM2 : wordsFor M.w outBits.length ≤ wordsFor M.w M.nAns :=
    wordsFor_mono M.w hoLen
  obtain ⟨c₃, hsSl, hpc3, hAL3, hMem3, hq3, htc3, ht3, hfr3⟩ :=
    bitSlicePackCode_exec (spec := spec) (maxTime := maxTime)
      (by omega : 0 < M.w) hBR hSubSl c₂ rfl
      (by simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regZ ≠ regOutB),
        Function.update_of_ne (by decide : regZ ≠ regCurB), hZ])
      (by simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regO ≠ regOutB),
        Function.update_of_ne (by decide : regO ≠ regCurB), hO])
      (by simp [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regWidth ≠ regOutB),
        Function.update_of_ne (by decide : regWidth ≠ regCurB), hW])
      (Or.inl (by rw [hP2_2, hL1_2, hCB_2, hOB_2]; dsimp [RefuseParams.outBufBase]; omega))
      (by rw [hL1_2, hCB_2]; unfold Fits; omega)
      (by rw [hP2_2, hL1_2, hCB_2]; unfold Fits at hOBFit ⊢
          dsimp [RefuseParams.outBufBase] at hOBFit; omega)
      (by rw [hCB_2]; exact hFitOLen)
      (by rw [hOB_2, hCB_2]; unfold Fits at hSCFit ⊢
          dsimp [RefuseParams.scratchCBase] at hSCFit; omega)
      (by rw [hCB_2]; dsimp [c₂, c₁]; omega)
  have hSliceEq : (unpackWords M.w c₂.data.mem (c₂.data.regs regP2)
      (c₂.data.regs regL1 + c₂.data.regs regCurB)).drop (c₂.data.regs regL1) = outBits := by
    rw [hP2_2, hL1_2, hCB_2]
    change (unpackWords M.w c.data.mem M.pairBufBase (qBits.length + outBits.length)).drop
      qBits.length = outBits
    rw [hMem, ← List.length_append, unpackWords_writeWords_packBits (by omega),
      List.drop_left]
  rw [hSliceEq, hOB_2] at hMem3
  have hMem3' : c₃.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w outBits) := hMem3
  rw [hCB_2] at hAL3 ht3
  refine ⟨c₃, hs27.trans (hs28.trans hsSl), hpc3,
    by rw [hfr3 regOutB (by decide), hOB_2],
    hAL3, hMem3',
    fun a ha => by
      rw [hMem3']
      have hOut1 : writeWords c.data.mem M.outBufBase (packBits M.w outBits) a = c.data.mem a := by
        apply writeWords_out
        rw [packBits_length (by omega)]
        dsimp [RefuseParams.outBufBase, RefuseParams.scratchCBase] at ha ⊢
        rcases ha with ha | ha
        · left; omega
        · right; omega
      rw [hOut1, hMem]
      apply writeWords_out
      rw [packBits_length (by omega), List.length_append]
      dsimp [RefuseParams.scratchCBase, RefuseParams.outBufBase] at ha
      rcases ha with ha | ha
      · left; omega
      · right; omega,
    hq3,
    fun x hx => by
      have hx3 := htc3 hx
      rw [hP2_2, hL1_2, hCB_2, hOB_2] at hx3
      simp only [c₂, c₁, Finset.mem_union, Finset.mem_Ico] at hx3 ⊢
      dsimp [RefuseParams.scratchCBase, RefuseParams.outBufBase] at hx3 ⊢
      rcases hx3 with (hx0 | hx1) | hx2
      · left; exact hx0
      · right; omega
      · right; omega,
    by dsimp [c₂, c₁] at ht3; omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [hfr3 rg (by simp [hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2])]
      simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]⟩

/-- Sub-block 4 (`29` instructions): shared `RefuseState.onAccept rs P ⟨sender, ep, idx⟩` state
update (`regParty = partyBit P`, `regS1 = partyBit sender`, `regP1 = ep`, `regP2 = idx`), updating
`epoch P := max (epoch P) ep` and setting `alive := 0` on every table entry with matching
`(sender, ep, idx)` while preserving `regOutB` and `regAnsL` (`≤ 19 * regCnt + 10` steps). -/
@[expose] def onAcceptSubCode (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  let o := basePC + 10
  [ .branch (.eq regParty regZ) (basePC + 5),
    .branch (.lt regEpB regP1) (basePC + 3),
    .jump (basePC + 8),
    .copy regEpB regP1,
    .jump (basePC + 8),
    .branch (.lt regEpA regP1) (basePC + 7),
    .jump (basePC + 8),
    .copy regEpA regP1,
    .const regLoop 0,
    .const regCurB M.transBase,
    .branch (.eq regLoop regCnt) (basePC + 29),
    .const regS3 1,
    .bin .add regS3 regCurB regS3,
    .load regS2 regS3,
    .branch (.eq regS2 regS1) (o + 6),
    .jump (o + 15),
    .bin .add regS3 regS3 regO,
    .load regS2 regS3,
    .branch (.eq regS2 regP1) (o + 10),
    .jump (o + 15),
    .bin .add regS3 regS3 regO,
    .load regS2 regS3,
    .branch (.eq regS2 regP2) (o + 14),
    .jump (o + 15),
    .store regCurB regZ,
    .const regS3 6,
    .bin .add regCurB regCurB regS3,
    .bin .add regLoop regLoop regO,
    .jump o ]

@[simp] theorem onAcceptSubCode_length (M : RefuseParams) (basePC : ℕ) :
    (onAcceptSubCode M basePC).length = 29 := rfl

/-- Functional memory effect of `onAcceptSubCode`'s table scan on indices `[0, k)`. -/
@[expose] def killMatching (M : RefuseParams) (sBit ep ix : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, m => m
  | k + 1, m =>
      let m' := killMatching M sBit ep ix k m
      if m (M.transBase + 6 * k + 1) = sBit ∧
         m (M.transBase + 6 * k + 2) = ep ∧
         m (M.transBase + 6 * k + 3) = ix then
        Function.update m' (M.transBase + 6 * k) 0
      else m'

private theorem killMatching_preserve_nonFlag (M : RefuseParams) (sBit ep ix : ℕ) :
    ∀ (k : ℕ) (m : ℕ → ℕ) (a : ℕ),
      (∀ j < k, a ≠ M.transBase + 6 * j) →
      killMatching M sBit ep ix k m a = m a
  | 0, _, _, _ => rfl
  | k + 1, m, a, hne => by
      unfold killMatching
      have ih := killMatching_preserve_nonFlag M sBit ep ix k m a (fun j hj => hne j (by omega))
      split_ifs
      · rw [Function.update_of_ne (hne k (Nat.lt_succ_self k)), ih]
      · exact ih

theorem killMatching_flag_at (M : RefuseParams) (sBit ep ix : ℕ) :
    ∀ (k : ℕ) (m : ℕ → ℕ) (j : ℕ), j < k →
      killMatching M sBit ep ix k m (M.transBase + 6 * j) =
        if m (M.transBase + 6 * j + 1) = sBit ∧
           m (M.transBase + 6 * j + 2) = ep ∧
           m (M.transBase + 6 * j + 3) = ix then 0
        else m (M.transBase + 6 * j)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, j, hj => by
      by_cases hjk : j = k
      · subst hjk
        unfold killMatching
        split_ifs with hCond
        · simp
        · exact killMatching_preserve_nonFlag M sBit ep ix j m (M.transBase + 6 * j)
            (fun i hi hEq => by omega)
      · have hLt : j < k := by omega
        have ih := killMatching_flag_at M sBit ep ix k m j hLt
        by_cases hCondK : m (M.transBase + 6 * k + 1) = sBit ∧
            m (M.transBase + 6 * k + 2) = ep ∧ m (M.transBase + 6 * k + 3) = ix
        · unfold killMatching
          simp only [hCondK, and_self, ↓reduceIte,
            Function.update_of_ne (by omega : M.transBase + 6 * j ≠ M.transBase + 6 * k)]
          exact ih
        · unfold killMatching
          simp only [hCondK, ↓reduceIte]
          exact ih

private theorem onAcceptSubCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (onAcceptSubCode M basePC))
    (m0 : ℕ → ℕ) (r0 : Fin rRefuse → ℕ) (t0 : Finset ℕ)
    (hZ : r0 regZ = 0) (hO : r0 regO = 1)
    (hCntLe : r0 regCnt ≤ M.q) :
    ∀ (rem k : ℕ) (c : RAMCfg rRefuse),
      k + rem = r0 regCnt →
      c.pc = basePC + 10 →
      c.data.regs regLoop = k →
      c.data.regs regCurB = M.transBase + 6 * k →
      c.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) k m0 →
      (∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → c.data.regs rg = r0 rg) →
      c.touched ⊆ t0 ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) →
      c.time + (19 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = basePC + 29 ∧
        c'.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (r0 regCnt) m0 ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) ∧
        c'.time ≤ c.time + (19 * rem + 1) ∧
        ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → c'.data.regs rg = r0 rg
  | 0, k, c, hsum, hpc, hLp, _, hMem, hFr, hTc, hTime => by
      have hk : k = r0 regCnt := by omega
      subst hk; have hCntC := hFr regCnt (by decide)
      have hSeg := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg 1 c hpc
        (by seg_simp [onAcceptSubCode]) (by omega)
      have hEv : (runSeg basePC (onAcceptSubCode M basePC) 1 (basePC + 10) c.data c.touched).1 = basePC + 29 ∧
          (runSeg basePC (onAcceptSubCode M basePC) 1 (basePC + 10) c.data c.touched).2.1 = c.data ∧
          (runSeg basePC (onAcceptSubCode M basePC) 1 (basePC + 10) c.data c.touched).2.2 = c.touched := by
        seg_simp [onAcceptSubCode, regLoop, regCnt, hLp, hCntC]
      exact ⟨_, hSeg, hEv.1, by simp [hEv.2.1, hMem], rfl, by simp [hEv.2.2, hTc], by dsimp; omega,
        fun rg hrg => by simp [hEv.2.1, hFr rg hrg]⟩
  | rem + 1, k, c, hsum, hpc, hLp, hCB, hMem, hFr, hTc, hTime => by
      have hkLt : k < r0 regCnt := by omega
      have hBts := hB.bases_lt
      have hFit6 : Fits M.w 6 := hB.fit_const (by decide)
      have hFit1 : Fits M.w 1 := hB.fit_const (by decide)
      let addr := M.transBase + 6 * k
      have hFitAddr6 : Fits M.w (addr + 6) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr1 : Fits M.w (addr + 1) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr2 : Fits M.w (addr + 2) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr3 : Fits M.w (addr + 3) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitK1 : Fits M.w (k + 1) := hB.fit_le_top (by omega)
      have hNeCnt : k ≠ r0 regCnt := by omega
      have hCnt_C := hFr regCnt (by decide)
      have hZ_C := (hFr regZ (by decide)).trans hZ
      have hO_C := (hFr regO (by decide)).trans hO
      have hS1_C := hFr regS1 (by decide); have hP1_C := hFr regP1 (by decide); have hP2_C := hFr regP2 (by decide)
      have hReadField : ∀ d ∈ ([1, 2, 3] : List ℕ), c.data.mem (addr + d) = m0 (addr + d) := fun d hd => by
        rw [hMem]; apply killMatching_preserve_nonFlag; intro j _ haj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        dsimp [addr] at haj; rcases hd with rfl | rfl | rfl <;> omega
      have hF1 := hReadField 1 (by simp); have hF2 := hReadField 2 (by simp); have hF3 := hReadField 3 (by simp)
      have hTcAddr : ∀ d < 6, addr + d ∈ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) :=
        fun d hd => Finset.mem_Ico.2 ⟨by dsimp [addr]; omega, by dsimp [addr]; omega⟩
      have hMemNoMatch : (¬ (m0 (addr + 1) = r0 regS1 ∧ m0 (addr + 2) = r0 regP1 ∧
          m0 (addr + 3) = r0 regP2)) →
          c.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (k + 1) m0 := fun hNot => by
        unfold killMatching; simp only [show ¬ (m0 (M.transBase + 6 * k + 1) = r0 regS1 ∧
          m0 (M.transBase + 6 * k + 2) = r0 regP1 ∧ m0 (M.transBase + 6 * k + 3) = r0 regP2) from hNot,
          ↓reduceIte, ← hMem]
      have finishIter : ∀ (n : ℕ), n ≤ 19 →
          (runSegSafe M.w basePC (onAcceptSubCode M basePC) n (basePC + 10) c.data ∧
           let res := runSeg basePC (onAcceptSubCode M basePC) n (basePC + 10) c.data c.touched
           res.1 = basePC + 10 ∧ res.2.1.regs regLoop = k + 1 ∧ res.2.1.regs regCurB = addr + 6 ∧
           res.2.1.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (k + 1) m0 ∧
           res.2.2 ⊆ t0 ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) ∧
           (∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → res.2.1.regs rg = r0 rg)) →
          ∃ c' : RAMCfg rRefuse,
            ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
            c'.pc = basePC + 29 ∧
            c'.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (r0 regCnt) m0 ∧
            c'.queries = c.queries ∧
            c'.touched ⊆ t0 ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) ∧
            c'.time ≤ c.time + (19 * (rem + 1) + 1) ∧
            ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → c'.data.regs rg = r0 rg := by
        intro n hn ⟨hSafe, h1, h2, h3, h4, h5, h6⟩
        let res := runSeg basePC (onAcceptSubCode M basePC) n (basePC + 10) c.data c.touched
        let cMid : RAMCfg rRefuse := { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 }
        have hExec : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime cMid :=
          ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg n c hpc hSafe (by omega)
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
          onAcceptSubCode_loop (spec := spec) (maxTime := maxTime) M hB hProg m0 r0 t0 hZ hO hCntLe
            rem (k + 1) cMid (by omega) h1 h2 (by dsimp [cMid]; rw [h3]; dsimp [addr]; omega) h4 h6 h5 (by dsimp [cMid]; omega)
        exact ⟨c', hExec.trans hc', hpc', hmem', hq', htc', by dsimp [cMid] at ht'; omega, hrg'⟩
      have hCBa : c.data.regs regCurB = addr := hCB
      by_cases hM1 : m0 (addr + 1) = r0 regS1
      · by_cases hM2 : m0 (addr + 2) = r0 regP1
        · by_cases hM3 : m0 (addr + 3) = r0 regP2
          · refine finishIter 16 (by decide) ?_
            seg_simp [onAcceptSubCode, regLoop, regCnt, regCurB, regZ, regO, regS1, regP1, regP2,
              regS2, regS3, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C, hS1_C, hP1_C, hP2_C,
              hF1, hF2, hF3, hM1, hM2, hM3, hFit1, hFit6, hFitAddr1, hFitAddr2, hFitAddr3, hFitAddr6, hFitK1]
            refine ⟨?_, fun x hx => ?_, fun rg hrg => ?_⟩
            · change Function.update c.data.mem (M.transBase + 6 * k) 0 = _
              unfold killMatching; dsimp only; split_ifs with hC
              · exact congrArg (fun m => Function.update m _ 0) hMem
              · exact absurd ⟨hM1, hM2, hM3⟩ hC
            · simp only [Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | rfl | hx0
              · exact Finset.mem_union_right _ (by have h0 := hTcAddr 0 (by decide); rwa [Nat.add_zero] at h0)
              · exact Finset.mem_union_right _ (hTcAddr 3 (by decide))
              · exact Finset.mem_union_right _ (hTcAddr 2 (by decide))
              · exact Finset.mem_union_right _ (hTcAddr 1 (by decide))
              · exact hTc hx0
            · have h0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              simp [hrg, h0]
          · refine finishIter 16 (by decide) ?_
            seg_simp [onAcceptSubCode, regLoop, regCnt, regCurB, regZ, regO, regS1, regP1, regP2,
              regS2, regS3, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C, hS1_C, hP1_C, hP2_C,
              hF1, hF2, hF3, hM1, hM2, hM3, hFit1, hFit6, hFitAddr1, hFitAddr2, hFitAddr3, hFitAddr6, hFitK1]
            refine ⟨hMemNoMatch (fun h => hM3 h.2.2), fun x hx => ?_, fun rg hrg => ?_⟩
            · simp only [Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | hx0
              · exact Finset.mem_union_right _ (hTcAddr 3 (by decide))
              · exact Finset.mem_union_right _ (hTcAddr 2 (by decide))
              · exact Finset.mem_union_right _ (hTcAddr 1 (by decide))
              · exact hTc hx0
            · have h0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              simp [hrg, h0]
        · refine finishIter 13 (by decide) ?_
          seg_simp [onAcceptSubCode, regLoop, regCnt, regCurB, regZ, regO, regS1, regP1,
            regS2, regS3, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C, hS1_C, hP1_C,
            hF1, hF2, hM1, hM2, hFit1, hFit6, hFitAddr1, hFitAddr2, hFitAddr6, hFitK1]
          refine ⟨hMemNoMatch (fun h => hM2 h.2.1), fun x hx => ?_, fun rg hrg => ?_⟩
          · simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx0
            · exact Finset.mem_union_right _ (hTcAddr 2 (by decide))
            · exact Finset.mem_union_right _ (hTcAddr 1 (by decide))
            · exact hTc hx0
          · have h0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            simp [hrg, h0]
      · refine finishIter 10 (by decide) ?_
        seg_simp [onAcceptSubCode, regLoop, regCnt, regCurB, regZ, regO, regS1,
          regS2, regS3, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C, hS1_C, hF1, hM1,
          hFit1, hFit6, hFitAddr1, hFitAddr6, hFitK1]
        refine ⟨hMemNoMatch (fun h => hM1 h.1), fun x hx => ?_, fun rg hrg => ?_⟩
        · simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx0
          · exact Finset.mem_union_right _ (hTcAddr 1 (by decide))
          · exact hTc hx0
        · have h0 := hFr rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [hrg, h0]

theorem onAcceptSubCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (onAcceptSubCode M basePC))
    (P : Party) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hPty : c.data.regs regParty = partyBit P)
    (hCntLe : c.data.regs regCnt ≤ M.q)
    (hTime : c.time + (19 * c.data.regs regCnt + 9) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 29 ∧
      c'.data.regs regEpA =
        (if P = .A then max (c.data.regs regEpA) (c.data.regs regP1) else c.data.regs regEpA) ∧
      c'.data.regs regEpB =
        (if P = .B then max (c.data.regs regEpB) (c.data.regs regP1) else c.data.regs regEpB) ∧
      c'.data.mem = killMatching M (c.data.regs regS1) (c.data.regs regP1)
        (c.data.regs regP2) (c.data.regs regCnt) c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * c.data.regs regCnt) ∧
      c'.time ≤ c.time + (19 * c.data.regs regCnt + 9) ∧
      ∀ rg : Fin rRefuse, rg ∉ [regEpA, regEpB, regLoop, regCurB, regS2, regS3] →
        c'.data.regs rg = c.data.regs rg := by
  have hBts := hB.bases_lt
  have hTBFit : Fits M.w M.transBase := hB.fit_le_top (by omega)
  have h0Fit : Fits M.w 0 := hB.fit_const (by decide)
  have finishPre : ∀ (n : ℕ), n ≤ 6 →
      (runSegSafe M.w basePC (onAcceptSubCode M basePC) n basePC c.data ∧
       let res := runSeg basePC (onAcceptSubCode M basePC) n basePC c.data c.touched
       res.1 = basePC + 10 ∧ res.2.1.mem = c.data.mem ∧ res.2.2 = c.touched ∧
       res.2.1.regs regLoop = 0 ∧ res.2.1.regs regCurB = M.transBase ∧
       res.2.1.regs regEpA = (if P = .A then max (c.data.regs regEpA) (c.data.regs regP1) else c.data.regs regEpA) ∧
       res.2.1.regs regEpB = (if P = .B then max (c.data.regs regEpB) (c.data.regs regP1) else c.data.regs regEpB) ∧
       ∀ rg : Fin rRefuse, rg ∉ [regEpA, regEpB, regLoop, regCurB] → res.2.1.regs rg = c.data.regs rg) →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = basePC + 29 ∧
        c'.data.regs regEpA = (if P = .A then max (c.data.regs regEpA) (c.data.regs regP1) else c.data.regs regEpA) ∧
        c'.data.regs regEpB = (if P = .B then max (c.data.regs regEpB) (c.data.regs regP1) else c.data.regs regEpB) ∧
        c'.data.mem = killMatching M (c.data.regs regS1) (c.data.regs regP1)
          (c.data.regs regP2) (c.data.regs regCnt) c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * c.data.regs regCnt) ∧
        c'.time ≤ c.time + (19 * c.data.regs regCnt + 9) ∧
        ∀ rg : Fin rRefuse, rg ∉ [regEpA, regEpB, regLoop, regCurB, regS2, regS3] →
          c'.data.regs rg = c.data.regs rg := by
    intro n hn ⟨hSafe, h1, hmem, htc, hlp, hcb, hepA, hepB, hfr⟩
    let res := runSeg basePC (onAcceptSubCode M basePC) n basePC c.data c.touched
    let cMid : RAMCfg rRefuse := { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 }
    have hExec : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime cMid :=
      ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg n c hpc hSafe (by omega)
    let r8 := fun rg => if rg = regEpA then res.2.1.regs regEpA else if rg = regEpB then res.2.1.regs regEpB else c.data.regs rg
    have hr8 : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → res.2.1.regs rg = r8 rg := fun rg hrg => by
      dsimp only [r8]; split_ifs with ha hb
      · subst ha; rfl
      · subst hb; rfl
      · exact hfr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨ha, hb, hrg.1, hrg.2.1⟩)
    have hr8_id : ∀ rg : Fin rRefuse, rg ≠ regEpA → rg ≠ regEpB → r8 rg = c.data.regs rg :=
      fun rg ha hb => by dsimp only [r8]; simp [ha, hb]
    obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
      onAcceptSubCode_loop (spec := spec) (maxTime := maxTime) M hB hProg c.data.mem r8 c.touched
        (by rw [hr8_id regZ (by decide) (by decide), hZ]) (by rw [hr8_id regO (by decide) (by decide), hO])
        (by rw [hr8_id regCnt (by decide) (by decide)]; exact hCntLe) (c.data.regs regCnt) 0 cMid
        (by rw [hr8_id regCnt (by decide) (by decide)]; omega) h1 hlp hcb
        hmem hr8
        (by dsimp [cMid]; rw [htc]; exact Finset.subset_union_left) (by dsimp [cMid]; omega)
    rw [hr8_id regS1 (by decide) (by decide), hr8_id regP1 (by decide) (by decide),
      hr8_id regP2 (by decide) (by decide), hr8_id regCnt (by decide) (by decide)] at hmem'
    rw [hr8_id regCnt (by decide) (by decide)] at htc'
    exact ⟨c', hExec.trans hc', hpc',
      by rw [hrg' regEpA (by decide)]; dsimp only [r8, res]; simp [hepA],
      by rw [hrg' regEpB (by decide)]; dsimp only [r8, res]; simp [show regEpB ≠ regEpA by decide, hepB],
      hmem', hq', htc', by dsimp only [cMid] at ht'; omega,
      fun rg hrg => by rw [hrg' rg (by revert rg hrg; decide), hr8_id rg (by revert rg hrg; decide) (by revert rg hrg; decide)]⟩
  cases P with
  | A =>
      by_cases hLt : c.data.regs regEpA < c.data.regs regP1
      · refine finishPre 5 (by decide) ?_
        seg_simp [onAcceptSubCode, regParty, regZ, regEpA, regEpB, regP1, regLoop, regCurB,
          hPty, hZ, partyBit, hLt, h0Fit, hTBFit, Nat.max_eq_right (le_of_lt hLt)]
        intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
      · refine finishPre 5 (by decide) ?_
        seg_simp [onAcceptSubCode, regParty, regZ, regEpA, regEpB, regP1, regLoop, regCurB,
          hPty, hZ, partyBit, hLt, h0Fit, hTBFit, Nat.max_eq_left (Nat.le_of_not_lt hLt)]
        intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
  | B =>
      by_cases hLt : c.data.regs regEpB < c.data.regs regP1
      · refine finishPre 6 (by decide) ?_
        seg_simp [onAcceptSubCode, regParty, regZ, regEpA, regEpB, regP1, regLoop, regCurB,
          hPty, hZ, partyBit, hLt, h0Fit, hTBFit, Nat.max_eq_right (le_of_lt hLt)]
        intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
      · refine finishPre 5 (by decide) ?_
        seg_simp [onAcceptSubCode, regParty, regZ, regEpA, regEpB, regP1, regLoop, regCurB,
          hPty, hZ, partyBit, hLt, h0Fit, hTBFit, Nat.max_eq_left (Nat.le_of_not_lt hLt)]
        intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]

theorem loopInv_step_noop {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} (hInv : LoopInv M bankSize (qRem + 1) snap)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : ∀ a, M.transBase ≤ a → d.mem a = snap.data.mem a)
    (hTc : ∀ a ∈ t, a < bankSize) :
    LoopInv M bankSize qRem ⟨d, t⟩ := by
  have hZ := (hRegs regZ (by decide)).trans hInv.z_eq
  have hO := (hRegs regO (by decide)).trans hInv.o_eq
  have hW := (hRegs regWidth (by decide)).trans hInv.w_eq
  have hEA := hRegs regEpA (by decide)
  have hEB := hRegs regEpB (by decide)
  have hIA := hRegs regIdxA (by decide)
  have hIB := hRegs regIdxB (by decide)
  have hCn := hRegs regCnt (by decide)
  have hHp := hRegs regHeap (by decide)
  have hSubLe : (M.q - (qRem + 1)) * (wordsFor M.w M.ctCap + 1) ≤
      (M.q - qRem) * (wordsFor M.w M.ctCap + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact
    { z_eq := hZ
      o_eq := hO
      w_eq := hW
      epA_lt := by rw [hEA]; exact hInv.epA_lt
      epB_lt := by rw [hEB]; exact hInv.epB_lt
      idxA_le := by rw [hIA]; have := hInv.idxA_le; omega
      idxB_le := by rw [hIB]; have := hInv.idxB_le; omega
      cnt_le := by rw [hCn]; have := hInv.cnt_le; omega
      heap_ge := by rw [hHp]; exact hInv.heap_ge
      heap_le := by rw [hHp]; exact le_trans hInv.heap_le (Nat.add_le_add_left hSubLe _)
      touched_lt := hTc
      live_valid := fun j hj hAlive => by
        rw [hCn] at hj
        rw [hMem _ (by omega)] at hAlive
        have hLV := hInv.live_valid j hj hAlive
        rw [hMem (M.transBase + 6 * j + 2) (by omega),
            hMem (M.transBase + 6 * j + 4) (by omega),
            hMem (M.transBase + 6 * j + 5) (by omega), hHp]
        exact hLV }

theorem honestInv_step_noop {M : RefuseParams} {bankSize qRem : ℕ}
    {es : List TransRec} {rs : RefuseState Bytes} {snap : RAMSnapshot rRefuse}
    (hHon : HonestInv M bankSize (qRem + 1) es rs snap)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : ∀ a, M.transBase ≤ a → d.mem a = snap.data.mem a)
    (hTc : ∀ a ∈ t, a < bankSize) :
    HonestInv M bankSize qRem es rs ⟨d, t⟩ := by
  refine
    { toLoopInv := loopInv_step_noop hHon.toLoopInv d t hRegs hMem hTc
      epA_eq := (hRegs regEpA (by decide)).trans hHon.epA_eq
      epB_eq := (hRegs regEpB (by decide)).trans hHon.epB_eq
      epA_half := by have := hHon.epA_half; omega
      epB_half := by have := hHon.epB_half; omega
      idxA_eq := (hRegs regIdxA (by decide)).trans hHon.idxA_eq
      idxB_eq := (hRegs regIdxB (by decide)).trans hHon.idxB_eq
      cnt_eq := (hRegs regCnt (by decide)).trans hHon.cnt_eq
      trans_eq := hHon.trans_eq
      table_eq := fun j hj => by
        have hT := hHon.table_eq j hj
        dsimp only at hT ⊢
        have hBaseLe : M.transBase ≤ M.transBase + 6 * j := Nat.le_add_right _ _
        rw [hMem (M.transBase + 6 * j) hBaseLe,
            hMem (M.transBase + 6 * j + 1) (by omega),
            hMem (M.transBase + 6 * j + 2) (by omega),
            hMem (M.transBase + 6 * j + 3) (by omega),
            hMem (M.transBase + 6 * j + 4) (by omega),
            hMem (M.transBase + 6 * j + 5) (by omega),
            hRegs regHeap (by decide)]
        refine ⟨by omega, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun hA => ?_⟩
        obtain ⟨hCap, hL4, hAr, hEnd, hWords⟩ := hT.2.2.2.2.2 hA
        refine ⟨hCap, hL4, hAr, hEnd, fun hw i hi => ?_⟩
        have hA5 : M.transBase ≤ snap.data.mem (M.transBase + 6 * j + 5) + i := by
          unfold RefuseParams.arenaBase at hAr; omega
        rw [hMem _ hA5]
        exact hWords hw i hi }

theorem onAccept_preserves_loopInv {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} (hInv : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (sBit ep ix : ℕ) (hepLt : ep < 2 ^ M.w)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hEpA : d.regs regEpA =
      if P = .A then max (snap.data.regs regEpA) ep else snap.data.regs regEpA)
    (hEpB : d.regs regEpB =
      if P = .B then max (snap.data.regs regEpB) ep else snap.data.regs regEpB)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : d.mem = killMatching M sBit ep ix (snap.data.regs regCnt) m_mid)
    (hTc : ∀ a ∈ t, a < bankSize) :
    LoopInv M bankSize qRem ⟨d, t⟩ := by
  have hSubLe : (M.q - (qRem + 1)) * (wordsFor M.w M.ctCap + 1) ≤
      (M.q - qRem) * (wordsFor M.w M.ctCap + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hIA := hRegs regIdxA (by decide)
  have hIB := hRegs regIdxB (by decide)
  have hCn := hRegs regCnt (by decide)
  have hHp := hRegs regHeap (by decide)
  exact
    { z_eq := (hRegs regZ (by decide)).trans hInv.z_eq
      o_eq := (hRegs regO (by decide)).trans hInv.o_eq
      w_eq := (hRegs regWidth (by decide)).trans hInv.w_eq
      epA_lt := by
        rw [hEpA]; split_ifs
        · exact max_lt hInv.epA_lt hepLt
        · exact hInv.epA_lt
      epB_lt := by
        rw [hEpB]; split_ifs
        · exact max_lt hInv.epB_lt hepLt
        · exact hInv.epB_lt
      idxA_le := by rw [hIA]; have := hInv.idxA_le; omega
      idxB_le := by rw [hIB]; have := hInv.idxB_le; omega
      cnt_le := by rw [hCn]; have := hInv.cnt_le; omega
      heap_ge := by rw [hHp]; exact hInv.heap_ge
      heap_le := by rw [hHp]; exact le_trans hInv.heap_le (Nat.add_le_add_left hSubLe _)
      touched_lt := hTc
      live_valid := fun j hj hAlive => by
        rw [hCn] at hj
        rw [hMem, killMatching_flag_at M sBit ep ix _ m_mid j hj] at hAlive
        have hMid0 : m_mid (M.transBase + 6 * j) = 1 := by
          by_cases hC : m_mid (M.transBase + 6 * j + 1) = sBit ∧
              m_mid (M.transBase + 6 * j + 2) = ep ∧
              m_mid (M.transBase + 6 * j + 3) = ix
          · simp [hC] at hAlive
          · simpa [hC] using hAlive
        rw [hMid _ (by omega)] at hMid0
        have hLV := hInv.live_valid j hj hMid0
        have hKeep : ∀ k ∈ ([2, 4, 5] : List ℕ),
            d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := by
          intro k hk
          rw [hMem, killMatching_preserve_nonFlag M sBit ep ix _ m_mid _ (fun i _ hEq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl <;> omega),
            hMid _ (by omega)]
        rw [hKeep 2 (by simp), hKeep 4 (by simp), hKeep 5 (by simp), hHp]
        exact hLV }

theorem onAccept_preserves_honestInv {M : RefuseParams} {bankSize qRem : ℕ}
    {es : List TransRec} {rs : RefuseState Bytes} {snap : RAMSnapshot rRefuse}
    (hB : M.BoundsOK bankSize)
    (hHon : HonestInv M bankSize (qRem + 1) es rs snap)
    (P : Party) (pos : Pos) (hPosHalf : pos.epoch + qRem < 2 ^ (M.w - 1))
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hEpA : d.regs regEpA =
      if P = .A then max (snap.data.regs regEpA) pos.epoch else snap.data.regs regEpA)
    (hEpB : d.regs regEpB =
      if P = .B then max (snap.data.regs regEpB) pos.epoch else snap.data.regs regEpB)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : d.mem = killMatching M (partyBit pos.sender) pos.epoch pos.idx
      (snap.data.regs regCnt) m_mid)
    (hTc : ∀ a ∈ t, a < bankSize) :
    HonestInv M bankSize qRem
      (es.map fun e => { e with alive := e.alive && (e.pos != pos) })
      (rs.onAccept P pos) ⟨d, t⟩ := by
  have hw := hB.w_ge
  have hPosLt : pos.epoch < 2 ^ M.w := by
    have hlt : 2 ^ (M.w - 1) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine
    { toLoopInv := onAccept_preserves_loopInv hHon.toLoopInv P (partyBit pos.sender)
        pos.epoch pos.idx hPosLt m_mid hMid d t hEpA hEpB hRegs hMem hTc
      epA_eq := by
        rw [hEpA, hHon.epA_eq]
        cases P <;> simp [RefuseState.onAccept]
      epB_eq := by
        rw [hEpB, hHon.epB_eq]
        cases P <;> simp [RefuseState.onAccept]
      epA_half := by
        have h0 := hHon.epA_half
        cases P <;> simp only [RefuseState.onAccept, Function.update, ↓reduceDIte, reduceCtorEq]
        · by_cases h : rs.epoch .A ≤ pos.epoch
          · rw [max_eq_right h]; exact hPosHalf
          · rw [max_eq_left (by omega)]; omega
        · omega
      epB_half := by
        have h0 := hHon.epB_half
        cases P <;> simp only [RefuseState.onAccept, Function.update, ↓reduceDIte, reduceCtorEq]
        · omega
        · by_cases h : rs.epoch .B ≤ pos.epoch
          · rw [max_eq_right h]; exact hPosHalf
          · rw [max_eq_left (by omega)]; omega
      idxA_eq := (hRegs regIdxA (by decide)).trans hHon.idxA_eq
      idxB_eq := (hRegs regIdxB (by decide)).trans hHon.idxB_eq
      cnt_eq := by simp [(hRegs regCnt (by decide)).trans hHon.cnt_eq]
      trans_eq := by
        rw [recsToTrans_killPos, hHon.trans_eq]; rfl
      table_eq := fun j hj => by
        rw [List.length_map] at hj
        have hT := hHon.table_eq j hj
        dsimp only at hT ⊢
        simp only [List.getElem_map]
        have hKeepOff : ∀ k ∈ ([1, 2, 3, 4, 5] : List ℕ),
            d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := by
          intro k hk
          rw [hMem, hHon.cnt_eq, killMatching_preserve_nonFlag M _ _ _ es.length m_mid _
            (fun i _ hEq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega),
            hMid _ (by omega)]
        have hFlag : d.mem (M.transBase + 6 * j) =
            (if (es[j].alive && (es[j].pos != pos)) then 1 else 0) := by
          rw [hMem, hHon.cnt_eq, killMatching_flag_at M _ _ _ es.length m_mid j hj]
          rw [hMid (M.transBase + 6 * j + 1) (by omega),
              hMid (M.transBase + 6 * j + 2) (by omega),
              hMid (M.transBase + 6 * j + 3) (by omega),
              hMid (M.transBase + 6 * j) (by omega),
              hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.1]
          simp only [partyBit_inj]
          by_cases hPEq : es[j].pos = pos
          · simp [hPEq]
          · have hNeCond : ¬ (es[j].pos.sender = pos.sender ∧ es[j].pos.epoch = pos.epoch ∧
                es[j].pos.idx = pos.idx) := by
              rintro ⟨hs, he, hi⟩
              apply hPEq; cases h1 : es[j].pos; cases h2 : pos
              simp_all
            have hBne : (es[j].pos != pos) = true := bne_iff_ne.2 hPEq
            simp [hNeCond, hBne]
        refine ⟨by have := hT.1; omega, hFlag,
          (hKeepOff 1 (by simp)).trans hT.2.2.1,
          (hKeepOff 2 (by simp)).trans hT.2.2.2.1,
          (hKeepOff 3 (by simp)).trans hT.2.2.2.2.1,
          fun hAlive' => ?_⟩
        have hAlive : es[j].alive = true := by
          cases h : es[j].alive <;> simp_all
        obtain ⟨hCap, hL4, hAr, hEnd, hWords⟩ := hT.2.2.2.2.2 hAlive
        rw [hKeepOff 4 (by simp), hKeepOff 5 (by simp), hRegs regHeap (by decide)]
        refine ⟨hCap, hL4, hAr, hEnd, fun hw i hi => ?_⟩
        have hCntLe := hHon.cnt_le
        rw [hHon.cnt_eq] at hCntLe
        have hGeTrans : M.transBase + 6 * es.length <
            snap.data.mem (M.transBase + 6 * j + 5) + i := by
          unfold RefuseParams.arenaBase at hAr; omega
        rw [hMem, hHon.cnt_eq,
            killMatching_preserve_nonFlag M _ _ _ es.length m_mid _
              (fun k hk => by omega),
            hMid _ (by omega)]
        exact hWords hw i hi }

/-- Sub-block 5 (`95` instructions): parse `Option (RecvResult (Plain ℓ))` at `(M.outBufBase, regAnsL)`
on `.inject`, running `onAcceptSubCode` when `some (.accepted t' i' _)` (`≤ 24 * M.nAns + 19 * M.q + 30`
steps, `0` queries). -/
@[expose] def injectParseCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 2,
    .branch (.lt regAnsL regS2) exitPC,
    .load regS1 regOutB,
    .const regS2 3,
    .bin .and regS1 regS1 regS2,
    .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC,
    .const regCurB 2 ] ++
  rdBoundedNatCode regOutB regCurB regAnsL regP1 regL1 regLoop regS2 regS3
    regZ regO regWidth (basePC + 8) ++
  rdBoundedNatCode regOutB regCurB regAnsL regP2 regL1 regLoop regS2 regS3
    regZ regO regWidth (basePC + 36) ++
  [ .bin .sub regS1 regO regParty ] ++
  onAcceptSubCode M (basePC + 65) ++
  [ .jump exitPC ]

@[simp] theorem injectParseCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (injectParseCode M basePC exitPC).length = 95 := rfl

private abbrev recvTagCheck7 (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 2, .branch (.lt regAnsL regS2) exitPC, .load regS1 regOutB,
    .const regS2 3, .bin .and regS1 regS1 regS2, .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC ]

private theorem recvTagCheck7_exec_early {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (recvTagCheck7 basePC exitPC))
    (ans : Option (RecvResult (Plain ℓ))) (outBits : List Bool)
    (hEarly : ans = none ∨ ans = some .rejected)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (m_mid : ℕ → ℕ) (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hOB : c.data.regs regOutB = M.outBufBase) (hAL : c.data.regs regAnsL = outBits.length)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + 7 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched ⊆ insert M.outBufBase c.touched ∧ c'.time ≤ c.time + 7 ∧
      ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2] → c'.data.regs rg = c.data.regs rg := by
  have hNoStore : blkNoStore (recvTagCheck7 basePC exitPC) = true := by
    simp [blkNoStore, recvTagCheck7, instrIsStore]
  have hNoWr : ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2] →
      blkWritesReg rg (recvTagCheck7 basePC exitPC) = false := fun rg hrg => by
    simp only [blkWritesReg, recvTagCheck7, instrWritesReg, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    revert rg hrg; decide
  have hFit2 := hB.fit_const (by decide : 2 ≤ 16); have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
  rcases hEarly with rfl | rfl
  · have hOutEq : outBits = [false] := hOutAns.trans encode_opt_recv_none
    have hAL1 : c.data.regs regAnsL = 1 := by rw [hAL, hOutEq]; rfl
    have hSeg := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg 2 c hpc
      (by seg_simp [recvTagCheck7, regAnsL, regS2, hAL1, hFit2]) (by omega)
    have hEv : (runSeg basePC (recvTagCheck7 basePC exitPC) 2 basePC c.data c.touched).1 = exitPC ∧
        (runSeg basePC (recvTagCheck7 basePC exitPC) 2 basePC c.data c.touched).2.2 = c.touched := by
      seg_simp [recvTagCheck7, regAnsL, regS2, hAL1]
    exact ⟨_, hSeg, hEv.1, runSeg_mem_of_no_store basePC _ hNoStore 2 basePC c.data c.touched, rfl,
      by rw [hEv.2]; exact Finset.subset_insert _ _, by dsimp; omega,
      fun rg hrg => runSeg_regs_of_not_written basePC _ rg (hNoWr rg hrg) 2 basePC c.data c.touched⟩
  · have hOutEq : outBits = [true, false] := hOutAns.trans encode_opt_recv_rejected
    have hAL2 : c.data.regs regAnsL = 2 := by rw [hAL, hOutEq]; rfl
    let w0 := c.data.mem M.outBufBase
    have hw0_ne3 : w0 &&& 3 ≠ 3 := by
      rw [ne_eq, and_three_eq_three_iff]; intro ⟨_, hb1⟩
      have htb1 : w0.testBit 1 = outBits[1]'(by rw [hOutEq]; decide) := by
        dsimp [w0]; rw [hMem]
        exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by rw [hOutEq]; decide) (by have := hB.w_ge; omega)
      rw [htb1] at hb1; simp [hOutEq] at hb1
    have hFitAnd : Fits M.w (w0 &&& 3) := hB.fit_const (le_trans Nat.and_le_right (by decide))
    have hSeg := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hProg 7 c hpc
      (by seg_simp [recvTagCheck7, regAnsL, regOutB, regS1, regS2, hAL2, hOB,
        show c.data.mem M.outBufBase = w0 from rfl, hw0_ne3, hFit2, hFit3, hFitAnd]) (by omega)
    have hEv : (runSeg basePC (recvTagCheck7 basePC exitPC) 7 basePC c.data c.touched).1 = exitPC ∧
        (runSeg basePC (recvTagCheck7 basePC exitPC) 7 basePC c.data c.touched).2.2 = insert M.outBufBase c.touched := by
      seg_simp [recvTagCheck7, regAnsL, regOutB, regS1, regS2, hAL2, hOB,
        show c.data.mem M.outBufBase = w0 from rfl, hw0_ne3]
    exact ⟨_, hSeg, hEv.1, runSeg_mem_of_no_store basePC _ hNoStore 7 basePC c.data c.touched, rfl,
      by rw [hEv.2], by dsimp; omega,
      fun rg hrg => runSeg_regs_of_not_written basePC _ rg (hNoWr rg hrg) 7 basePC c.data c.touched⟩

private theorem injectParseCode_subprogs {p : RAMProgram rRefuse} {M : RefuseParams}
    {basePC exitPC : ℕ} (hProg : ProgAt p basePC (injectParseCode M basePC exitPC)) :
    ProgAt p basePC (recvTagCheck7 basePC exitPC ++ [ .const regCurB 2 ]) ∧
    ProgAt p (basePC + 8)
      (rdBoundedNatCode regOutB regCurB regAnsL regP1 regL1 regLoop regS2 regS3
        regZ regO regWidth (basePC + 8)) ∧
    ProgAt p (basePC + 36)
      (rdBoundedNatCode regOutB regCurB regAnsL regP2 regL1 regLoop regS2 regS3
        regZ regO regWidth (basePC + 36)) ∧
    p[basePC + 64]? = some (.bin .sub regS1 regO regParty) ∧
    ProgAt p (basePC + 65) (onAcceptSubCode M (basePC + 65)) ∧
    p[basePC + 94]? = some (.jump exitPC) := by
  have hPre65 := progAt_append_left hProg; have hPre64 := progAt_append_left hPre65
  have hPre64' := progAt_append_left hPre64; have hPre36 := progAt_append_left hPre64'
  refine ⟨progAt_append_left hPre36, progAt_append_right hPre36,
    by simpa [List.length_append, rdBoundedNatCode_length, show basePC + (8 + 28) = basePC + 36 by omega] using progAt_append_right hPre64',
    by simpa [List.length_append, rdBoundedNatCode_length, show basePC + (8 + 28 + 28) = basePC + 64 by omega] using (progAt_append_right hPre64) 0 (by simp),
    by simpa [List.length_append, rdBoundedNatCode_length, show basePC + (8 + 28 + 28 + 1) = basePC + 65 by omega] using progAt_append_right hPre65,
    by simpa [List.length_append, rdBoundedNatCode_length, onAcceptSubCode_length, show basePC + (8 + 28 + 28 + 1 + 29) = basePC + 94 by omega] using (progAt_append_right hProg) 0 (by simp)⟩

theorem injectParseCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (injectParseCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (ans : Option (RecvResult (Plain ℓ)))
    (outBits : List Bool)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (24 * M.nAns + 19 * M.q + 30) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
        Finset.Ico M.transBase M.arenaBase ∧
      c'.time ≤ c.time + (24 * M.nAns + 19 * M.q + 30) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        SessHonestAns M.ctCap M.w (Sum.inl (.inr (P, ct))) ans →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with
             | some (.accepted t' i' _) => rs.onAccept P ⟨P.other, t', i'⟩
             | _ => rs)
            ⟨c'.data, t_f⟩) := by
  have hw := hB.w_ge; have hBts := hB.bases_lt; have hBitsFit := hB.bits_fit
  obtain ⟨hPre8, hRd1, hRd2, hp64, hOnAcc, hp94⟩ := injectParseCode_subprogs hProg
  have hZ : c.data.regs regZ = 0 := (hRegs regZ (by decide)).trans hLoop.z_eq
  have hO : c.data.regs regO = 1 := (hRegs regO (by decide)).trans hLoop.o_eq
  have hW : c.data.regs regWidth = M.w := (hRegs regWidth (by decide)).trans hLoop.w_eq
  have hCntLe : snap.data.regs regCnt ≤ M.q := by have := hLoop.cnt_le; omega
  have hWF_o : wordsFor M.w outBits.length ≤ wordsFor M.w M.nAns := wordsFor_mono M.w hoLen
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits := by
    rw [hMem]; exact unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMid a ha
  have hEarlyCase : (ans = none ∨ ans = some .rejected) →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = exitPC ∧ c'.data.regs regOutB = M.outBufBase ∧ c'.data.regs regAnsL = outBits.length ∧
        unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧ c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪ Finset.Ico M.transBase M.arenaBase ∧
        c'.time ≤ c.time + (24 * M.nAns + 19 * M.q + 30) ∧
        (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w (Sum.inl (.inr (P, ct))) ans →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es'
              (match ans with | some (.accepted t' i' _) => rs.onAccept P ⟨P.other, t', i'⟩ | _ => rs)
              ⟨c'.data, t_f⟩) := fun hE => by
    obtain ⟨c', hs, hpc', hmem', hq', htc', ht', hfr'⟩ :=
      recvTagCheck7_exec_early (spec := spec) (maxTime := maxTime) M hB (progAt_append_left hPre8)
        ans outBits hE hOutAns m_mid c hpc hOB hAL hMem (by omega)
    have hKeep : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
        c'.data.regs rg = snap.data.regs rg := fun rg hrg => (hfr' rg (by revert rg hrg; decide)).trans (hRegs rg hrg)
    refine ⟨c', hs, hpc', (hfr' regOutB (by decide)).trans hOB, (hfr' regAnsL (by decide)).trans hAL,
      by rw [hmem']; exact hUnpC, hq', fun x hx => ?_, by omega,
      fun t_f htf => loopInv_step_noop hLoop _ t_f hKeep (fun a ha => (congrFun hmem' a).trans (hMemHiC a ha)) htf,
      fun es rs hHon _ t_f htf => ?_⟩
    · rcases Finset.mem_insert.1 (htc' hx) with rfl | hx0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [RefuseParams.scratchCBase]; omega⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0)
    · rcases hE with rfl | rfl <;>
        exact ⟨es, honestInv_step_noop hHon _ t_f hKeep (fun a ha => (congrFun hmem' a).trans (hMemHiC a ha)) htf⟩
  rcases ans with _ | ⟨_ | ⟨t', i', msg⟩⟩
  · exact hEarlyCase (Or.inl rfl)
  · exact hEarlyCase (Or.inr rfl)
  · have hOutEq : outBits =
        true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode msg)) :=
      hOutAns.trans (encode_opt_recv_accepted t' i' msg)
    have hGe2 : 2 ≤ outBits.length := by rw [hOutEq]; simp
    have hNotLt2 : ¬ (outBits.length < 2) := by omega
    have h24Le : 24 * outBits.length ≤ 24 * M.nAns := Nat.mul_le_mul_left 24 hoLen
    let pre8 := recvTagCheck7 basePC exitPC ++ [ .const regCurB 2 ]
    have hNoStore8 : blkNoStore pre8 = true := by simp [blkNoStore, pre8, instrIsStore]
    have hNoWr8 : ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regCurB] → blkWritesReg rg pre8 = false := fun rg hrg => by
      simp only [blkWritesReg, pre8, recvTagCheck7, instrWritesReg, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      revert rg hrg; decide
    let w0 := c.data.mem M.outBufBase
    have hw0_eq3 : w0 &&& 3 = 3 := by
      rw [and_three_eq_three_iff]
      have htb0 : w0.testBit 0 = outBits[0]'(by omega) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by omega) (by omega)
      have htb1 : w0.testBit 1 = outBits[1]'(by omega) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by omega) (by omega)
      rw [htb0, htb1]; simp [hOutEq]
    have hFit2 := hB.fit_const (by decide : 2 ≤ 16); have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
    have hSeg7 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPre8 7 c hpc
      (by seg_simp [pre8, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regS1, regS2, regCurB, hAL, hNotLt2, hOB,
        show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3, hFit2, hFit3]) (by omega)
    set res7 := runSeg basePC pre8 7 basePC c.data c.touched
    let c₇ : RAMCfg rRefuse := { c with pc := res7.1, data := res7.2.1, time := c.time + 7, touched := res7.2.2 }
    have hEv7 : c₇.pc = basePC + 8 ∧ c₇.touched = insert M.outBufBase c.touched ∧ c₇.data.regs regCurB = 2 := by
      dsimp [c₇, res7]; seg_simp [pre8, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regS1, regS2, regCurB, hAL, hNotLt2, hOB,
        show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3]
    obtain ⟨hpc7, hTch7, hCur7⟩ := hEv7
    have hMem7 : c₇.data.mem = c.data.mem := runSeg_mem_of_no_store basePC pre8 hNoStore8 7 basePC c.data c.touched
    have hFr7 : ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regCurB] → c₇.data.regs rg = c.data.regs rg :=
      fun rg hrg => runSeg_regs_of_not_written basePC pre8 rg (hNoWr8 rg hrg) 7 basePC c.data c.touched
    have hRN1 : RdNatRegs regOutB regCurB regAnsL regP1 regL1 regLoop regS2 regS3 regZ regO regWidth := ⟨by decide, by decide⟩
    have hRN2 : RdNatRegs regOutB regCurB regAnsL regP2 regL1 regLoop regS2 regS3 regZ regO regWidth := ⟨by decide, by decide⟩
    have hOB7 : c₇.data.regs regOutB = M.outBufBase := (hFr7 regOutB (by decide)).trans hOB
    have hAL7 : c₇.data.regs regAnsL = outBits.length := (hFr7 regAnsL (by decide)).trans hAL
    have hZ7 : c₇.data.regs regZ = 0 := (hFr7 regZ (by decide)).trans hZ
    have hO7 : c₇.data.regs regO = 1 := (hFr7 regO (by decide)).trans hO
    have hW7 : c₇.data.regs regWidth = M.w := (hFr7 regWidth (by decide)).trans hW
    have hFitAL1 : Fits M.w (outBits.length + 1) := by unfold Fits; omega
    have hFitOBW : Fits M.w (M.outBufBase + wordsFor M.w outBits.length) := hB.fit_le_top (by omega)
    have hPair89 : ∃ (c₈ c₉ : RAMCfg rRefuse),
        ramExec (spec := spec) M.w p maxTime c₇ = ramExec (spec := spec) M.w p maxTime c₈ ∧
        ramExec (spec := spec) M.w p maxTime c₈ = ramExec (spec := spec) M.w p maxTime c₉ ∧
        c₉.pc = basePC + 64 ∧ c₈.data.mem = c₇.data.mem ∧ c₉.data.mem = c₈.data.mem ∧
        c₈.data.regs regP1 < 2 ^ M.w ∧ c₉.data.regs regP2 < 2 ^ M.w ∧
        (t' < 2 ^ M.w ∧ i' < 2 ^ M.w → c₈.data.regs regP1 = t' ∧ c₉.data.regs regP2 = i') ∧
        c₈.queries = c₇.queries ∧ c₉.queries = c₈.queries ∧
        c₈.touched ⊆ c₇.touched ∪ Finset.Ico M.outBufBase (M.outBufBase + wordsFor M.w outBits.length) ∧
        c₉.touched ⊆ c₈.touched ∪ Finset.Ico M.outBufBase (M.outBufBase + wordsFor M.w outBits.length) ∧
        c₉.time ≤ c₇.time + (24 * outBits.length + 10) ∧
        (∀ rg : Fin rRefuse, rg ∉ [regCurB, regP1, regL1, regLoop, regS2, regS3] → c₈.data.regs rg = c₇.data.regs rg) ∧
        (∀ rg : Fin rRefuse, rg ∉ [regCurB, regP2, regL1, regLoop, regS2, regS3] → c₉.data.regs rg = c₈.data.regs rg) := by
      by_cases hTI : t' < 2 ^ M.w ∧ i' < 2 ^ M.w
      · have hDrop7 : (unpackWords M.w c₇.data.mem (c₇.data.regs regOutB) (c₇.data.regs regAnsL)).drop (c₇.data.regs regCurB) =
            BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode msg) := by
          rw [hMem7, hOB7, hAL7, hCur7, hUnpC, hOutEq]; rfl
        obtain ⟨c₈, hsR1, hpc8, hmem8, hp1Eq8, hcur8, hq8, htc8, ht8, hfr8⟩ :=
          rdBoundedNatCode_encode (spec := spec) (maxTime := maxTime) (BitCodec.encode i' ++ BitCodec.encode msg)
            hB.hw_pos hTI.1 hRN1 hRd1 c₇ hpc7 hZ7 hO7 hW7 hDrop7
            (by rw [hAL7]; exact hFitAL1) (by rw [hOB7, hAL7]; exact hFitOBW) (by rw [hAL7, hCur7]; dsimp [c₇]; omega)
        have hOB8 := (hfr8 regOutB (by decide)).trans hOB7; have hAL8 := (hfr8 regAnsL (by decide)).trans hAL7
        have hCur8Eq : c₈.data.regs regCurB = 2 + (BitCodec.encode t').length := by rw [hcur8, hCur7]
        have hDrop8 : (unpackWords M.w c₈.data.mem (c₈.data.regs regOutB) (c₈.data.regs regAnsL)).drop (c₈.data.regs regCurB) =
            BitCodec.encode i' ++ BitCodec.encode msg := by
          rw [hmem8, hMem7, hOB8, hAL8, hCur8Eq, hUnpC, hOutEq, ← List.drop_drop]; exact List.drop_left
        obtain ⟨c₉, hsR2, hpc9, hmem9, hp2Eq9, _, hq9, htc9, ht9, hfr9⟩ :=
          rdBoundedNatCode_encode (spec := spec) (maxTime := maxTime) (BitCodec.encode msg) hB.hw_pos hTI.2 hRN2 hRd2 c₈ hpc8
            ((hfr8 regZ (by decide)).trans hZ7) ((hfr8 regO (by decide)).trans hO7) ((hfr8 regWidth (by decide)).trans hW7)
            hDrop8 (by rw [hAL8]; exact hFitAL1) (by rw [hOB8, hAL8]; exact hFitOBW)
            (by rw [hAL8]; rw [hAL7, hCur7] at ht8; dsimp [c₇] at ht8; omega)
        rw [hOB7, hAL7] at htc8; rw [hAL7, hCur7] at ht8; rw [hOB8, hAL8] at htc9; rw [hAL8] at ht9
        exact ⟨c₈, c₉, hsR1, hsR2, hpc9, hmem8, hmem9, hp1Eq8 ▸ hTI.1, hp2Eq9 ▸ hTI.2, fun _ => ⟨hp1Eq8, hp2Eq9⟩,
          hq8, hq9, htc8, htc9, by omega, hfr8, hfr9⟩
      · obtain ⟨c₈, hsR1, hpc8, hmem8, hp1Lt8, hcurLe8, hq8, htc8, ht8, hfr8⟩ :=
          rdBoundedNatCode_halts (spec := spec) (maxTime := maxTime) hB.hw_pos hRN1 hRd1 c₇ hpc7 hZ7 hO7 hW7
            (by rw [hCur7, hAL7]; exact hGe2) (by rw [hAL7]; exact hFitAL1) (by rw [hOB7, hAL7]; exact hFitOBW)
            (by rw [hAL7, hCur7]; dsimp [c₇]; omega)
        have hOB8 := (hfr8 regOutB (by decide)).trans hOB7; have hAL8 := (hfr8 regAnsL (by decide)).trans hAL7
        rw [hAL7] at hcurLe8
        obtain ⟨c₉, hsR2, hpc9, hmem9, hp2Lt9, _, hq9, htc9, ht9, hfr9⟩ :=
          rdBoundedNatCode_halts (spec := spec) (maxTime := maxTime) hB.hw_pos hRN2 hRd2 c₈ hpc8
            ((hfr8 regZ (by decide)).trans hZ7) ((hfr8 regO (by decide)).trans hO7) ((hfr8 regWidth (by decide)).trans hW7)
            (by rw [hAL8]; exact hcurLe8) (by rw [hAL8]; exact hFitAL1) (by rw [hOB8, hAL8]; exact hFitOBW)
            (by rw [hAL8]; rw [hAL7, hCur7] at ht8; dsimp [c₇] at ht8; omega)
        rw [hOB7, hAL7] at htc8; rw [hAL7, hCur7] at ht8; rw [hOB8, hAL8] at htc9; rw [hAL8] at ht9
        exact ⟨c₈, c₉, hsR1, hsR2, hpc9, hmem8, hmem9, hp1Lt8, hp2Lt9, fun h => absurd h hTI,
          hq8, hq9, htc8, htc9, by omega, hfr8, hfr9⟩
    obtain ⟨c₈, c₉, hsR1, hsR2, hpc9, hmem8, hmem9, hp1Lt8, hp2Lt9, hExactTI,
      hq8, hq9, htc8, htc9, ht89, hfr8, hfr9⟩ := hPair89
    have hOB8 := (hfr8 regOutB (by decide)).trans hOB7; have hAL8 := (hfr8 regAnsL (by decide)).trans hAL7
    have hPty9 : c₉.data.regs regParty = partyBit P := by
      rw [hfr9 regParty (by decide), hfr8 regParty (by decide), hFr7 regParty (by decide), hPty]
    have hO9 : c₉.data.regs regO = 1 := (hfr9 regO (by decide)).trans ((hfr8 regO (by decide)).trans hO7)
    let c₁₀ := RAMCfg.mk (basePC + 65) (c₉.data.set regS1 (partyBit P.other)) (c₉.time + 1) c₉.queries c₉.touched
    have hs64 : ramExec (spec := spec) M.w p maxTime c₉ = ramExec (spec := spec) M.w p maxTime c₁₀ := by
      simpa [c₁₀, hpc9] using exec_bin (spec := spec) c₉ (by rw [hpc9]; exact hp64)
        (by simp [RAMBinOp.eval, hO9, hPty9, partyBit_other])
        (hB.fit_const (le_of_lt (lt_trans (partyBit_lt_two P.other) (by decide)))) (by dsimp [c₇] at ht89; omega)
    have hKeep10 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
        c₁₀.data.regs rg = snap.data.regs rg := fun rg hrg => by
      simp only [c₁₀, RAMData.set, Function.update_of_ne (by revert rg hrg; decide : rg ≠ regS1)]
      rw [hfr9 rg (by revert rg hrg; decide), hfr8 rg (by revert rg hrg; decide),
        hFr7 rg (by revert rg hrg; decide), hRegs rg hrg]
    have hCnt10 := hKeep10 regCnt (by decide)
    obtain ⟨c₁₁, hsOA, hpc11, hepA11, hepB11, hmem11, hq11, htc11, ht11, hfr11⟩ :=
      onAcceptSubCode_exec (spec := spec) (maxTime := maxTime) M hB hOnAcc P c₁₀ rfl
        (hKeep10 regZ (by decide) |>.trans hLoop.z_eq) (hKeep10 regO (by decide) |>.trans hLoop.o_eq)
        (by simp [c₁₀, RAMData.set, Function.update_of_ne (by decide : regParty ≠ regS1), hPty9])
        (by rw [hCnt10]; exact hCntLe) (by rw [hCnt10]; dsimp [c₁₀]; dsimp [c₇] at ht89; omega)
    let c₁₂ := RAMCfg.mk exitPC c₁₁.data (c₁₁.time + 1) c₁₁.queries c₁₁.touched
    have hs94 : ramExec (spec := spec) M.w p maxTime c₁₁ = ramExec (spec := spec) M.w p maxTime c₁₂ := by
      simpa [c₁₂, hpc11] using exec_jump (spec := spec) c₁₁ (by rw [hpc11]; exact hp94)
        (by rw [hCnt10] at ht11; dsimp [c₁₀] at ht11; dsimp [c₇] at ht89; omega)
    have hMem10Eq : c₁₀.data.mem = c.data.mem := by change c₉.data.mem = c.data.mem; rw [hmem9, hmem8, hMem7]
    have hP1_10 : c₁₀.data.regs regP1 = c₈.data.regs regP1 := by
      simp only [c₁₀, RAMData.set, Function.update_of_ne (by decide : regP1 ≠ regS1)]; exact hfr9 regP1 (by decide)
    have hP2_10 : c₁₀.data.regs regP2 = c₉.data.regs regP2 := by
      simp [c₁₀, RAMData.set, Function.update_of_ne (by decide : regP2 ≠ regS1)]
    have hS1_10 : c₁₀.data.regs regS1 = partyBit P.other := by simp [c₁₀, RAMData.set]
    have hKeep12 : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
        c₁₂.data.regs rg = snap.data.regs rg := fun rg hrg =>
      (hfr11 rg (by revert rg hrg; decide)).trans (hKeep10 rg (by revert rg hrg; decide))
    have hUnp12 : unpackWords M.w c₁₂.data.mem M.outBufBase outBits.length = outBits := by
      refine (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_).trans hUnpC
      change c₁₁.data.mem (M.outBufBase + i) = c.data.mem (M.outBufBase + i); rw [hmem11, hMem10Eq]
      exact killMatching_preserve_nonFlag M _ _ _ _ c.data.mem _ fun j _ hEq => by
        dsimp [RefuseParams.transBase, RefuseParams.scratchCBase] at hEq; omega
    rw [hKeep10 regEpA (by decide), hP1_10] at hepA11; rw [hKeep10 regEpB (by decide), hP1_10] at hepB11
    rw [hMem10Eq, hCnt10, hP1_10] at hmem11
    refine ⟨c₁₂, (by simpa [c₇, res7] using hSeg7 : ramExec (spec := spec) M.w p maxTime c = _).trans
      (hsR1.trans (hsR2.trans (hs64.trans (hsOA.trans hs94)))), rfl,
      (hfr11 regOutB (by decide)).trans (by simp only [c₁₀, RAMData.set, Function.update_of_ne (by decide : regOutB ≠ regS1)]; exact (hfr9 regOutB (by decide)).trans hOB8),
      (hfr11 regAnsL (by decide)).trans (by simp only [c₁₀, RAMData.set, Function.update_of_ne (by decide : regAnsL ≠ regS1)]; exact (hfr9 regAnsL (by decide)).trans hAL8),
      hUnp12, by simp [c₁₂, hq11, c₁₀, hq9, hq8, c₇],
      fun x hx => by
        dsimp [c₁₂] at hx; have hx11 := htc11 hx; rw [hCnt10] at hx11
        rcases Finset.mem_union.1 hx11 with hx10 | hxTr
        · dsimp [c₁₀] at hx10
          rcases Finset.mem_union.1 (htc9 hx10) with hx8 | hxOut2
          · rcases Finset.mem_union.1 (htc8 hx8) with hx0 | hxOut1
            · rw [hTch7] at hx0; rcases Finset.mem_insert.1 hx0 with rfl | hxIn
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [RefuseParams.scratchCBase]; omega⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxIn)
            · rw [Finset.mem_Ico] at hxOut1; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxOut1.1, by dsimp [RefuseParams.scratchCBase]; omega⟩))
          · rw [Finset.mem_Ico] at hxOut2; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxOut2.1, by dsimp [RefuseParams.scratchCBase]; omega⟩))
        · rw [Finset.mem_Ico] at hxTr; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxTr.1, by dsimp [RefuseParams.arenaBase]; omega⟩),
      by rw [hCnt10] at ht11; dsimp [c₁₂]; dsimp [c₁₀] at ht11; dsimp [c₇] at ht89; omega,
      fun t_f htf => onAccept_preserves_loopInv hLoop P (c₁₀.data.regs regS1) (c₈.data.regs regP1)
        (c₁₀.data.regs regP2) hp1Lt8 c.data.mem hMemHiC c₁₂.data t_f hepA11 hepB11 hKeep12 hmem11 htf,
      fun es rs hHon hSHA t_f htf => by
        obtain ⟨ht'Lt, hi'Lt⟩ : t' < 2 ^ (M.w - 2) ∧ i' < 2 ^ M.w := hSHA
        obtain ⟨hp1Eq, hp2Eq⟩ := hExactTI ⟨lt_trans ht'Lt (Nat.pow_lt_pow_right (by decide) (by omega)), hi'Lt⟩
        rw [hp1Eq] at hepA11 hepB11 hmem11; rw [hS1_10, hP2_10, hp2Eq] at hmem11
        have hQLeBank : qRem < 2 ^ (M.w - 4) := by
          have hc := hHon.cnt_le; have hm := hB.mem_le; have hb := hB.bank_le
          unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase at hm; omega
        have hPosHalf : t' + qRem < 2 ^ (M.w - 1) := by
          have h1 : 2 ^ (M.w - 4) ≤ 2 ^ (M.w - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 * 2 ^ (M.w - 2) = 2 ^ (M.w - 1) := by rw [← pow_succ', show M.w - 2 + 1 = M.w - 1 by omega]
          omega
        exact ⟨_, onAccept_preserves_honestInv hB hHon P ⟨P.other, t', i'⟩ hPosHalf
          c.data.mem hMemHiC c₁₂.data t_f hepA11 hepB11 hKeep12 hmem11 htf⟩⟩

abbrev onSendPreA (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regAnsL regZ) exitPC,
    .load regS1 regOutB,
    .bin .and regS1 regS1 regO,
    .branch (.eq regS1 regZ) exitPC,
    .branch (.eq regParty regZ) (basePC + 8),
    .copy regP1 regEpB,
    .copy regP2 regIdxB,
    .jump (basePC + 10),
    .copy regP1 regEpA,
    .copy regP2 regIdxA,
    .bin .and regS1 regP1 regO,
    .branch (.eq regS1 regParty) (basePC + 14),
    .bin .add regP2 regP2 regO,
    .jump (basePC + 20),
    .copy regP2 regO,
    .bin .sub regS2 regWidth regO,
    .bin .shiftLeft regS2 regO regS2,
    .branch (.lt regP1 regS2) (basePC + 19),
    .jump (basePC + 20),
    .bin .add regP1 regP1 regO,
    .branch (.eq regParty regZ) (basePC + 24),
    .copy regEpB regP1,
    .copy regIdxB regP2,
    .jump (basePC + 26),
    .copy regEpA regP1,
    .copy regIdxA regP2 ]

abbrev onSendPreB (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 6,
    .bin .mul regCurB regCnt regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .bin .add regS3 regCurB regO,
    .store regS3 regParty,
    .bin .add regS3 regS3 regO,
    .store regS3 regP1,
    .bin .add regS3 regS3 regO,
    .store regS3 regP2,
    .bin .sub regL1 regAnsL regO,
    .const regS2 M.ctCap,
    .branch (.lt regS2 regL1) (basePC + 72),
    .store regCurB regO,
    .bin .add regS3 regS3 regO,
    .store regS3 regL1,
    .bin .add regS3 regS3 regO,
    .store regS3 regHeap ]

abbrev onSendSuf (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .bin .div regS2 regL1 regWidth,
    .bin .add regS2 regS2 regO,
    .bin .add regHeap regHeap regS2,
    .jump (basePC + 73),
    .store regCurB regZ,
    .bin .add regCnt regCnt regO,
    .jump exitPC ]

/-- Sub-block 6 (`75` instructions): update `(epoch, idx)` and append a `TransRec` record on
`.transmit` / `.chall` returning `some ct` (`≤ 22 * M.ctCap + 50` steps, `0` queries). -/
@[expose] def onSendCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  onSendPreA basePC exitPC ++ onSendPreB M basePC ++
  bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
    regS1 regS2 regS3 (basePC + 44) ++
  onSendSuf basePC exitPC

@[simp] theorem onSendCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (onSendCode M basePC exitPC).length = 75 := rfl

private theorem onSendCode_subprogs {p : RAMProgram rRefuse} {M : RefuseParams}
    {basePC exitPC : ℕ} (hProg : ProgAt p basePC (onSendCode M basePC exitPC)) :
    ProgAt p basePC (onSendPreA basePC exitPC) ∧
    ProgAt p (basePC + 26) (onSendPreB M basePC) ∧
    ProgAt p (basePC + 44)
      (bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 44)) ∧
    ProgAt p (basePC + 68) (onSendSuf basePC exitPC) := by
  have hPre68 := progAt_append_left hProg
  have hPre44 := progAt_append_left hPre68
  have hPreA := progAt_append_left hPre44
  have hPreB : ProgAt p (basePC + 26) (onSendPreB M basePC) := by simpa using progAt_append_right hPre44
  have hSl : ProgAt p (basePC + 44)
      (bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 44)) := by
    simpa [List.length_append, show basePC + (26 + 18) = basePC + 44 by omega] using
      progAt_append_right hPre68
  have hSuf : ProgAt p (basePC + 68) (onSendSuf basePC exitPC) := by
    simpa [List.length_append, bitSlicePackCode_length,
      show basePC + (26 + 18 + 24) = basePC + 68 by omega] using progAt_append_right hProg
  exact ⟨hPreA, hPreB, hSl, hSuf⟩

private theorem onSendPreA_noStore (basePC exitPC : ℕ) :
    blkNoStore (onSendPreA basePC exitPC) = true := by
  simp [blkNoStore, onSendPreA, instrIsStore]

private theorem onSendPreA_noWr (basePC exitPC : ℕ) :
    ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB] →
      blkWritesReg rg (onSendPreA basePC exitPC) = false := fun rg hrg => by
  simp only [blkWritesReg, onSendPreA, instrWritesReg, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]; revert rg hrg; decide

private theorem onSendPreB_noWr (M : RefuseParams) (basePC : ℕ) :
    ∀ rg : Fin rRefuse, rg ∉ [regS2, regS3, regCurB, regL1] →
      blkWritesReg rg (onSendPreB M basePC) = false := fun rg hrg => by
  simp only [blkWritesReg, onSendPreB, instrWritesReg, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]; revert rg hrg; decide

private theorem onSendSuf_noWr (basePC exitPC : ℕ) :
    ∀ rg : Fin rRefuse, rg ∉ [regS2, regHeap, regCnt] →
      blkWritesReg rg (onSendSuf basePC exitPC) = false := fun rg hrg => by
  simp only [blkWritesReg, onSendSuf, instrWritesReg, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]; revert rg hrg; decide

private structure TransSlotFits (M : RefuseParams) (j : ℕ) : Prop where
  fj : Fits M.w j
  f6j : Fits M.w (6 * j)
  fj6 : Fits M.w (j * 6)
  fTB : Fits M.w M.transBase
  fa0 : Fits M.w (M.transBase + 6 * j)
  fa1 : Fits M.w (M.transBase + 6 * j + 1)
  fa2 : Fits M.w (M.transBase + 6 * j + 2)
  fa3 : Fits M.w (M.transBase + 6 * j + 3)
  fa4 : Fits M.w (M.transBase + 6 * j + 4)
  fa5 : Fits M.w (M.transBase + 6 * j + 5)
  fj1 : Fits M.w (j + 1)

private theorem transSlot_fits {bankSize : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    {j : ℕ} (hj : j < M.q) : TransSlotFits M j := by
  have hBts := hB.bases_lt
  exact ⟨hB.fit_le_top (by omega), hB.fit_le_top (by omega), hB.fit_le_top (by omega),
    hB.fit_le_top (by omega), hB.fit_le_top (by omega), hB.fit_le_top (by omega),
    hB.fit_le_top (by omega), hB.fit_le_top (by omega), hB.fit_le_top (by omega),
    hB.fit_le_top (by omega), hB.fit_le_top (by omega)⟩

private theorem upd6_slot_vals (m : ℕ → ℕ) (a v0 v1 v2 v3 v4 v5 : ℕ) :
    let m123 := Function.update (Function.update (Function.update m (a + 1) v1) (a + 2) v2) (a + 3) v3
    let mFull := Function.update (Function.update (Function.update m123 a v0) (a + 4) v4) (a + 5) v5
    mFull a = v0 ∧ mFull (a + 1) = v1 ∧ mFull (a + 2) = v2 ∧
      mFull (a + 3) = v3 ∧ mFull (a + 4) = v4 ∧ mFull (a + 5) = v5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, Function.update_self _ _ _⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]

private theorem upd6_gt5 (m : ℕ → ℕ) (a v0 v1 v2 v3 v4 v5 x : ℕ) (hx : a + 5 < x) :
    let m123 := Function.update (Function.update (Function.update m (a + 1) v1) (a + 2) v2) (a + 3) v3
    let mFull := Function.update (Function.update (Function.update m123 a v0) (a + 4) v4) (a + 5) v5
    mFull x = m x := by
  dsimp only
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem onSend_runPreA_at10 (w basePC exitPC outBufBase w0 cBitLen epP idxP : ℕ)
    (P : Party) (d : RAMData rRefuse) (tch : Finset ℕ)
    (hZ : d.regs regZ = 0) (hO : d.regs regO = 1) (hOB : d.regs regOutB = outBufBase)
    (hAL : d.regs regAnsL = cBitLen + 1) (hPty : d.regs regParty = partyBit P)
    (hEpA : P = .A → d.regs regEpA = epP) (hIdxA : P = .A → d.regs regIdxA = idxP)
    (hEpB : P = .B → d.regs regEpB = epP) (hIdxB : P = .B → d.regs regIdxB = idxP)
    (hw0 : d.mem outBufBase = w0) (hw0_1 : w0 &&& 1 = 1) (hFit1 : Fits w 1) :
    ∃ n ≤ 8,
      runSegSafe w basePC (onSendPreA basePC exitPC) n basePC d ∧
      let res := runSeg basePC (onSendPreA basePC exitPC) n basePC d tch
      res.1 = basePC + 10 ∧ res.2.2 = insert outBufBase tch ∧
      res.2.1.regs regP1 = epP ∧ res.2.1.regs regP2 = idxP ∧
      ∀ rg : Fin rRefuse, rg ∉ [regS1, regP1, regP2] → res.2.1.regs rg = d.regs rg := by
  have hALNe0 : cBitLen + 1 ≠ 0 := Nat.succ_ne_zero _
  dsimp only [regZ, regO, regOutB, regAnsL, regParty, regEpA, regIdxA, regEpB, regIdxB]
    at hZ hO hOB hAL hPty hEpA hIdxA hEpB hIdxB
  cases P with
  | A =>
      have hEpA' := hEpA rfl; have hIdxA' := hIdxA rfl
      refine ⟨7, by decide, ?_⟩
      seg_simp [onSendPreA, regZ, regO, regEpA, regIdxA, regParty, regOutB, regAnsL, regS1, regP1, regP2,
        hZ, hO, hEpA', hIdxA', hPty, hOB, hAL, hALNe0, partyBit, hw0, hw0_1, hFit1]
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
  | B =>
      have hEpB' := hEpB rfl; have hIdxB' := hIdxB rfl
      refine ⟨8, by decide, ?_⟩
      seg_simp [onSendPreA, regZ, regO, regEpB, regIdxB, regParty, regOutB, regAnsL, regS1, regP1, regP2,
        hZ, hO, hEpB', hIdxB', hPty, hOB, hAL, hALNe0, partyBit, hw0, hw0_1, hFit1]
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]

private theorem onSend_runPreA_at20 (w basePC exitPC epP idxP : ℕ) (P : Party)
    (d : RAMData rRefuse) (tch : Finset ℕ) (hw : 64 ≤ w)
    (hO : d.regs regO = 1) (hW : d.regs regWidth = w) (hPty : d.regs regParty = partyBit P)
    (hP1 : d.regs regP1 = epP) (hP2 : d.regs regP2 = idxP)
    (hFitP : Fits w (partyBit P)) (hFitMod : Fits w (epP % 2)) (hFitIdx1 : Fits w (idxP + 1)) :
    let newEp := if epP % 2 = partyBit P then (if epP < 2 ^ (w - 1) then epP + 1 else epP) else epP
    let newIdx := if epP % 2 = partyBit P then 1 else idxP + 1
    ∃ n ≤ 7,
      runSegSafe w basePC (onSendPreA basePC exitPC) n (basePC + 10) d ∧
      let res := runSeg basePC (onSendPreA basePC exitPC) n (basePC + 10) d tch
      res.1 = basePC + 20 ∧ res.2.2 = tch ∧ res.2.1.regs regP1 = newEp ∧ res.2.1.regs regP2 = newIdx ∧
      ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regP1, regP2] → res.2.1.regs rg = d.regs rg := by
  intro newEp newIdx
  have hAndMod : epP &&& 1 = epP % 2 := Nat.and_one_is_mod epP
  have hShiftHalf : 1 <<< (w - 1) = 2 ^ (w - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  dsimp only [regO, regWidth, regParty, regP1, regP2] at hO hW hPty hP1 hP2
  by_cases hPar : epP % 2 = partyBit P
  · have hFitW1 : Fits w (w - 1) := lt_trans (by omega : w - 1 < w) Nat.lt_two_pow_self
    have hFitHalf : Fits w (2 ^ (w - 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    by_cases hHalf : epP < 2 ^ (w - 1)
    · have hFitEp1 : Fits w (epP + 1) := by
        unfold Fits; have := Nat.pow_lt_pow_right (a := 2) (by decide) (by omega : w - 1 < w); omega
      refine ⟨7, by decide, ?_⟩
      seg_simp [onSendPreA, regO, regWidth, regParty, regP1, regP2, regS1, regS2,
        hO, hW, hPty, hP1, hP2, hAndMod, hPar, hShiftHalf, hHalf, hFitP, hFitW1, hFitHalf, hFitEp1, newEp, newIdx]
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
    · refine ⟨7, by decide, ?_⟩
      seg_simp [onSendPreA, regO, regWidth, regParty, regP1, regP2, regS1, regS2,
        hO, hW, hPty, hP1, hP2, hAndMod, hPar, hShiftHalf, hHalf, hFitP, hFitW1, hFitHalf, newEp, newIdx]
      intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]
  · refine ⟨4, by decide, ?_⟩
    seg_simp [onSendPreA, regO, regWidth, regParty, regP1, regP2, regS1, regS2,
      hO, hW, hPty, hP1, hP2, hAndMod, hPar, hFitMod, hFitIdx1, newEp, newIdx]
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [hrg]

private theorem onSend_runPreA_at26 (w basePC exitPC newEp newIdx epA0 epB0 idxA0 idxB0 : ℕ)
    (P : Party) (d : RAMData rRefuse) (tch : Finset ℕ)
    (hZ : d.regs regZ = 0) (hPty : d.regs regParty = partyBit P)
    (hP1 : d.regs regP1 = newEp) (hP2 : d.regs regP2 = newIdx)
    (hEpA : d.regs regEpA = epA0) (hEpB : d.regs regEpB = epB0)
    (hIdxA : d.regs regIdxA = idxA0) (hIdxB : d.regs regIdxB = idxB0) :
    ∃ n ≤ 4,
      runSegSafe w basePC (onSendPreA basePC exitPC) n (basePC + 20) d ∧
      let res := runSeg basePC (onSendPreA basePC exitPC) n (basePC + 20) d tch
      res.1 = basePC + 26 ∧ res.2.2 = tch ∧ res.2.1.regs regP1 = newEp ∧ res.2.1.regs regP2 = newIdx ∧
      res.2.1.regs regEpA = (if P = .A then newEp else epA0) ∧
      res.2.1.regs regEpB = (if P = .B then newEp else epB0) ∧
      res.2.1.regs regIdxA = (if P = .A then newIdx else idxA0) ∧
      res.2.1.regs regIdxB = (if P = .B then newIdx else idxB0) := by
  dsimp only [regZ, regParty, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB]
    at hZ hPty hP1 hP2 hEpA hEpB hIdxA hIdxB
  cases P with
  | A => exact ⟨3, by decide, by seg_simp [onSendPreA, regZ, regParty, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB, hZ, hPty, hP1, hP2, hEpA, hEpB, hIdxA, hIdxB, partyBit]⟩
  | B => exact ⟨4, by decide, by seg_simp [onSendPreA, regZ, regParty, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB, hZ, hPty, hP1, hP2, hEpA, hEpB, hIdxA, hIdxB, partyBit]⟩

private theorem onSend_runPreB_38 (M : RefuseParams) (basePC cnt newEp newIdx cBitLen : ℕ)
    (P : Party) (d : RAMData rRefuse) (tch : Finset ℕ)
    (hCnt : d.regs regCnt = cnt) (hO : d.regs regO = 1) (hPty : d.regs regParty = partyBit P)
    (hP1 : d.regs regP1 = newEp) (hP2 : d.regs regP2 = newIdx) (hAL : d.regs regAnsL = cBitLen + 1)
    (hFit6 : Fits M.w 6) (hFit6Cnt : Fits M.w (6 * cnt)) (hFitTB : Fits M.w M.transBase)
    (hFitA0 : Fits M.w (M.transBase + 6 * cnt)) (hFitA1 : Fits M.w (M.transBase + 6 * cnt + 1))
    (hFitA2 : Fits M.w (M.transBase + 6 * cnt + 2)) (hFitA3 : Fits M.w (M.transBase + 6 * cnt + 3))
    (hFitCBL : Fits M.w cBitLen) (hFitCap : Fits M.w M.ctCap) :
    let addr := M.transBase + 6 * cnt
    let m123 := Function.update (Function.update (Function.update d.mem (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
    runSegSafe M.w (basePC + 26) (onSendPreB M basePC) 12 (basePC + 26) d ∧
    let res := runSeg (basePC + 26) (onSendPreB M basePC) 12 (basePC + 26) d tch
    res.1 = basePC + 26 + 12 ∧ res.2.1.mem = m123 ∧
    res.2.2 = insert (addr + 3) (insert (addr + 2) (insert (addr + 1) tch)) ∧
    res.2.1.regs regCurB = addr ∧ res.2.1.regs regS3 = addr + 3 ∧
    res.2.1.regs regL1 = cBitLen ∧ res.2.1.regs regS2 = M.ctCap := by
  intro addr m123
  have hMul6 : cnt * 6 = 6 * cnt := Nat.mul_comm cnt 6
  have hSubCBL : cBitLen + 1 - 1 = cBitLen := Nat.add_sub_cancel cBitLen 1
  dsimp only [regCnt, regO, regParty, regP1, regP2, regAnsL] at hCnt hO hPty hP1 hP2 hAL
  dsimp only [m123]
  seg_simp [onSendPreB, regCnt, regO, regParty, regP1, regP2, regAnsL, regCurB, regL1, regS2, regS3,
    hCnt, hO, hPty, hP1, hP2, hAL, hMul6, hSubCBL, show M.transBase + 6 * cnt = addr from rfl,
    hFit6, hFit6Cnt, hFitTB, hFitA0, hFitA1, hFitA2, hFitA3, hFitCBL, hFitCap]
  exact ⟨hFitA0, hFitA1, hFitA2, hFitA3⟩

private theorem onSend_runPreB_44 (M : RefuseParams) (basePC addr cBitLen hp : ℕ)
    (d : RAMData rRefuse) (tch : Finset ℕ) (hNotOver : ¬ M.ctCap < cBitLen)
    (hO : d.regs regO = 1) (hHp : d.regs regHeap = hp) (hCurB : d.regs regCurB = addr)
    (hS3 : d.regs regS3 = addr + 3) (hL1 : d.regs regL1 = cBitLen) (hS2 : d.regs regS2 = M.ctCap)
    (hFitA4 : Fits M.w (addr + 4)) (hFitA5 : Fits M.w (addr + 5)) :
    let mFull := Function.update (Function.update (Function.update d.mem addr 1) (addr + 4) cBitLen) (addr + 5) hp
    runSegSafe M.w (basePC + 26) (onSendPreB M basePC) 6 (basePC + 26 + 12) d ∧
    let res := runSeg (basePC + 26) (onSendPreB M basePC) 6 (basePC + 26 + 12) d tch
    res.1 = basePC + 44 ∧ res.2.1.mem = mFull ∧
    res.2.2 = insert (addr + 5) (insert (addr + 4) (insert addr tch)) ∧
    res.2.1.regs regL1 = cBitLen := by
  intro mFull
  dsimp only [regO, regHeap] at hO hHp
  dsimp only [mFull]
  seg_simp [onSendPreB, regO, regHeap, regCurB, regL1, regS2, regS3,
    hO, hHp, hCurB, hS3, hL1, hS2, hNotOver, hFitA4, hFitA5]

private theorem onSend_runSuf_over (w basePC exitPC cnt addr : ℕ) (d : RAMData rRefuse) (tch : Finset ℕ)
    (hZ : d.regs regZ = 0) (hO : d.regs regO = 1) (hCnt : d.regs regCnt = cnt)
    (hCB : d.regs regCurB = addr) (hFitCnt1 : Fits w (cnt + 1)) :
    runSegSafe w (basePC + 68) (onSendSuf basePC exitPC) 3 (basePC + 68 + 4) d ∧
    let res := runSeg (basePC + 68) (onSendSuf basePC exitPC) 3 (basePC + 68 + 4) d tch
    res.1 = exitPC ∧ res.2.1.mem = Function.update d.mem addr 0 ∧
    res.2.2 = insert addr tch ∧ res.2.1.regs regCnt = cnt + 1 ∧
    ∀ rg : Fin rRefuse, rg ≠ regCnt → res.2.1.regs rg = d.regs rg := by
  seg_simp [onSendSuf, regZ, regO, regCnt, regCurB, hZ, hO, hCnt, hCB, hFitCnt1]
  intro rg hnw; exact dite_eq_right_iff.2 fun h => absurd h hnw

private theorem onSend_runSuf_ok (w basePC exitPC cnt cBitLen hp : ℕ) (d : RAMData rRefuse) (tch : Finset ℕ)
    (hL1 : d.regs regL1 = cBitLen) (hO : d.regs regO = 1) (hW : d.regs regWidth = w)
    (hCnt : d.regs regCnt = cnt) (hHp : d.regs regHeap = hp)
    (hFitDiv : Fits w (cBitLen / w)) (hFitDiv1 : Fits w (cBitLen / w + 1))
    (hFitHp1 : Fits w (hp + (cBitLen / w + 1))) (hFitCnt1 : Fits w (cnt + 1)) :
    runSegSafe w (basePC + 68) (onSendSuf basePC exitPC) 6 (basePC + 68) d ∧
    let res := runSeg (basePC + 68) (onSendSuf basePC exitPC) 6 (basePC + 68) d tch
    res.1 = exitPC ∧ res.2.1.mem = d.mem ∧ res.2.2 = tch ∧
    res.2.1.regs regHeap = hp + (cBitLen / w + 1) ∧ res.2.1.regs regCnt = cnt + 1 := by
  dsimp only [regL1, regO, regWidth, regCnt, regHeap] at hL1 hO hW hCnt hHp
  seg_simp [onSendSuf, regO, regWidth, regCnt, regHeap, regL1, regS2,
    hL1, hO, hW, hCnt, hHp, hFitDiv, hFitDiv1, hFitHp1, hFitCnt1]

private theorem onSend_ok_invs {bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (hCapLe : (BitCodec.encode ct).length ≤ M.ctCap)
    (m0 : ℕ → ℕ) (hMemHiC : ∀ a, M.transBase ≤ a → m0 a = snap.data.mem a)
    (newEp newIdx : ℕ)
    (hNewEpDef : newEp =
      (let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
       if epP % 2 = partyBit P then (if epP < 2 ^ (M.w - 1) then epP + 1 else epP) else epP))
    (hNewIdxDef : newIdx =
      (let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
       let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
       if epP % 2 = partyBit P then 1 else idxP + 1))
    (d : RAMData rRefuse)
    (hZ : d.regs regZ = 0) (hO : d.regs regO = 1) (hW : d.regs regWidth = M.w)
    (hEpA : d.regs regEpA = (if P = .A then newEp else snap.data.regs regEpA))
    (hEpB : d.regs regEpB = (if P = .B then newEp else snap.data.regs regEpB))
    (hIdxA : d.regs regIdxA = (if P = .A then newIdx else snap.data.regs regIdxA))
    (hIdxB : d.regs regIdxB = (if P = .B then newIdx else snap.data.regs regIdxB))
    (hCnt : d.regs regCnt = snap.data.regs regCnt + 1)
    (hHp : d.regs regHeap = snap.data.regs regHeap + ((BitCodec.encode ct).length / M.w + 1))
    (hMem :
      let addr := M.transBase + 6 * snap.data.regs regCnt
      let m123 := Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
      let mFull := Function.update (Function.update (Function.update m123 addr 1) (addr + 4) (BitCodec.encode ct).length) (addr + 5) (snap.data.regs regHeap)
      d.mem = writeWords mFull (snap.data.regs regHeap) (packBits M.w (BitCodec.encode ct))) :
    (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨d, t_f⟩) ∧
    (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
      ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
        ∃ es', HonestInv M bankSize qRem es' (rs.onSend P ct) ⟨d, t_f⟩) := by
  have hw := hB.w_ge; have hBts := hB.bases_lt
  let cnt := snap.data.regs regCnt; let addr := M.transBase + 6 * cnt; let hp := snap.data.regs regHeap
  let cBitLen := (BitCodec.encode ct).length
  let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
  let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
  let m123 := Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
  let mFull := Function.update (Function.update (Function.update m123 addr 1) (addr + 4) cBitLen) (addr + 5) hp
  have hCntLt : cnt < M.q := by have := hLoop.cnt_le; omega
  have hEpPLt : epP < 2 ^ M.w := by dsimp [epP]; split_ifs <;> [exact hLoop.epA_lt; exact hLoop.epB_lt]
  have hIdxPLe : idxP + (qRem + 1) ≤ M.q := by dsimp [idxP]; split_ifs <;> [exact hLoop.idxA_le; exact hLoop.idxB_le]
  have hNewEpLt : newEp < 2 ^ M.w := by
    rw [hNewEpDef]; change (if epP % 2 = partyBit P then if epP < 2 ^ (M.w - 1) then epP + 1 else epP else epP) < 2 ^ M.w; split_ifs
    · have hlt : 2 ^ (M.w - 1) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by omega); omega
    · exact hEpPLt
    · exact hEpPLt
  have hNewIdxLe : newIdx + qRem ≤ M.q := by
    rw [hNewIdxDef]; change (if epP % 2 = partyBit P then 1 else idxP + 1) + qRem ≤ M.q; split_ifs <;> omega
  have hHpGe : M.arenaBase ≤ hp := hLoop.heap_ge
  have hHpStepLe : hp + (cBitLen / M.w + 1) ≤ M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1) := by
    have h1 := hLoop.heap_le; have h2 := div_add_one_le_wordsFor_add_one hB.hw_pos hCapLe; have h3 := hLoop.cnt_le
    dsimp only [cBitLen]
    rw [show M.q - qRem = (M.q - (qRem + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
  have hWF_le_div := wordsFor_le_div_succ M.w cBitLen
  have hOldTrans : ∀ j < cnt, ∀ k < 6, d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := fun j hj k hk => by
    rw [hMem, writeWords_out _ _ _ _ (Or.inl (by omega))]
    simp only [Function.update_apply]; split_ifs <;> (try omega); exact hMemHiC _ (by omega)
  have hNewTrans : d.mem addr = 1 ∧ d.mem (addr + 1) = partyBit P ∧
      d.mem (addr + 2) = newEp ∧ d.mem (addr + 3) = newIdx ∧
      d.mem (addr + 4) = cBitLen ∧ d.mem (addr + 5) = hp := by
    have hOutHp : ∀ k < 6, writeWords mFull hp (packBits M.w (BitCodec.encode ct)) (addr + k) = mFull (addr + k) :=
      fun k hk => writeWords_out _ _ _ _ (Or.inl (by dsimp [addr]; omega))
    rw [hMem]; have h0 := hOutHp 0 (by decide); rw [Nat.add_zero] at h0
    rw [h0, hOutHp 1 (by decide), hOutHp 2 (by decide), hOutHp 3 (by decide), hOutHp 4 (by decide), hOutHp 5 (by decide)]
    exact upd6_slot_vals m0 addr 1 (partyBit P) newEp newIdx cBitLen hp
  have hLoop75 : ∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨d, t_f⟩ := fun t_f htf =>
    { z_eq := hZ, o_eq := hO, w_eq := hW
      epA_lt := by rw [hEpA]; split_ifs <;> [exact hNewEpLt; exact hLoop.epA_lt]
      epB_lt := by rw [hEpB]; split_ifs <;> [exact hNewEpLt; exact hLoop.epB_lt]
      idxA_le := by rw [hIdxA]; split_ifs <;> [exact hNewIdxLe; (have := hLoop.idxA_le; omega)]
      idxB_le := by rw [hIdxB]; split_ifs <;> [exact hNewIdxLe; (have := hLoop.idxB_le; omega)]
      cnt_le := by rw [hCnt]; have := hLoop.cnt_le; omega
      heap_ge := by rw [hHp]; exact le_trans hHpGe (Nat.le_add_right _ _), heap_le := by rw [hHp]; exact hHpStepLe, touched_lt := htf
      live_valid := fun j hj hAlive => by
        rw [hCnt] at hj; rw [hHp]
        by_cases hjc : j = cnt
        · subst hjc
          change d.mem (addr + 2) < 2 ^ M.w ∧ d.mem (addr + 4) ≤ M.ctCap ∧
            M.arenaBase ≤ d.mem (addr + 5) ∧ d.mem (addr + 5) + wordsFor M.w (d.mem (addr + 4)) ≤ hp + (cBitLen / M.w + 1)
          rw [hNewTrans.2.2.1, hNewTrans.2.2.2.2.1, hNewTrans.2.2.2.2.2]
          exact ⟨hNewEpLt, hCapLe, hHpGe, Nat.add_le_add_left hWF_le_div hp⟩
        · have hjLt : j < cnt := by omega
          have hA0 := hOldTrans j hjLt 0 (by decide); rw [Nat.add_zero] at hA0; rw [hA0] at hAlive
          have hLV := hLoop.live_valid j hjLt hAlive
          rw [hOldTrans j hjLt 2 (by decide), hOldTrans j hjLt 4 (by decide), hOldTrans j hjLt 5 (by decide)]
          exact ⟨hLV.1, hLV.2.1, hLV.2.2.1, le_trans hLV.2.2.2 (Nat.le_add_right hp _)⟩ }
  refine ⟨hLoop75, fun es rs hHon t_f htf => ?_⟩
  have hEpPEq : epP = rs.epoch P := by cases P <;> simp [epP, hHon.epA_eq, hHon.epB_eq]
  have hIdxPEq : idxP = rs.idx P := by cases P <;> simp [idxP, hHon.idxA_eq, hHon.idxB_eq]
  have hEpPHalf : rs.epoch P + (qRem + 1) < 2 ^ (M.w - 1) := by cases P <;> [exact hHon.epA_half; exact hHon.epB_half]
  have hNewEpEq : newEp = (if P.sendsIn (rs.epoch P + 1) then rs.epoch P + 1 else rs.epoch P) := by
    rw [hNewEpDef]; change (if epP % 2 = partyBit P then (if epP < 2 ^ (M.w - 1) then epP + 1 else epP) else epP) = _
    rw [hEpPEq]; have hLt : rs.epoch P < 2 ^ (M.w - 1) := by omega
    by_cases hPar : rs.epoch P % 2 = partyBit P <;> simp [sendsIn_succ_eq, hPar, hLt]
  have hNewIdxEq : newIdx = (if P.sendsIn (rs.epoch P + 1) then 1 else rs.idx P + 1) := by
    rw [hNewIdxDef]; change (if epP % 2 = partyBit P then 1 else idxP + 1) = _
    rw [hEpPEq, hIdxPEq]; by_cases hPar : rs.epoch P % 2 = partyBit P <;> simp [sendsIn_succ_eq, hPar]
  have hNewEpHalf : newEp + qRem < 2 ^ (M.w - 1) := by rw [hNewEpEq]; split_ifs <;> omega
  let pos : Pos := ⟨P, newEp, newIdx⟩
  have hOnSendEp : ∀ Q, (rs.onSend P ct).epoch Q = (if Q = P then newEp else rs.epoch Q) := fun Q => by
    unfold RefuseState.onSend; by_cases hQP : Q = P
    · subst hQP; by_cases hS : Q.sendsIn (rs.epoch Q + 1) = true <;> simp [hS, hNewEpEq]
    · by_cases hS : P.sendsIn (rs.epoch P + 1) = true <;> simp [hS, hQP]
  have hOnSendIdx : ∀ Q, (rs.onSend P ct).idx Q = (if Q = P then newIdx else rs.idx Q) := fun Q => by
    unfold RefuseState.onSend; by_cases hQP : Q = P
    · subst hQP; by_cases hS : Q.sendsIn (rs.epoch Q + 1) = true <;> simp [hS, hNewIdxEq]
    · by_cases hS : P.sendsIn (rs.epoch P + 1) = true <;> simp [hS, hQP]
  have hOnSendTrans : (rs.onSend P ct).trans = (pos, ct) :: rs.trans := by
    unfold RefuseState.onSend; dsimp only [pos]; congr 2; congr 1
    · rw [hNewEpEq]; by_cases hS : P.sendsIn (rs.epoch P + 1) = true <;> simp [hS]
    · rw [hNewIdxEq]; by_cases hS : P.sendsIn (rs.epoch P + 1) = true <;> simp [hS]
  refine ⟨es ++ [⟨true, pos, ct⟩],
    { toLoopInv := hLoop75 t_f htf
      epA_eq := by rw [hEpA, hOnSendEp .A, hHon.epA_eq]; cases P <;> simp
      epB_eq := by rw [hEpB, hOnSendEp .B, hHon.epB_eq]; cases P <;> simp
      epA_half := by rw [hOnSendEp .A]; split_ifs with hPA; (exact hNewEpHalf); (have := hHon.epA_half; omega)
      epB_half := by rw [hOnSendEp .B]; split_ifs with hPB; (exact hNewEpHalf); (have := hHon.epB_half; omega)
      idxA_eq := by rw [hIdxA, hOnSendIdx .A, hHon.idxA_eq]; cases P <;> simp
      idxB_eq := by rw [hIdxB, hOnSendIdx .B, hHon.idxB_eq]; cases P <;> simp
      cnt_eq := by rw [hCnt, List.length_append, List.length_singleton]; rw [hHon.cnt_eq]
      trans_eq := by rw [recsToTrans_append_live, hHon.trans_eq, hOnSendTrans]
      table_eq := fun j hj => by
        let rowProp (j0 : ℕ) (e : TransRec) : Prop :=
          let a0 := M.transBase + 6 * j0
          e.pos.epoch + qRem < 2 ^ (M.w - 1) ∧ d.mem a0 = (if e.alive then 1 else 0) ∧
          d.mem (a0 + 1) = partyBit e.pos.sender ∧ d.mem (a0 + 2) = e.pos.epoch ∧
          d.mem (a0 + 3) = e.pos.idx ∧
          (e.alive = true → (BitCodec.encode e.ct).length ≤ M.ctCap ∧
            d.mem (a0 + 4) = (BitCodec.encode e.ct).length ∧ M.arenaBase ≤ d.mem (a0 + 5) ∧
            d.mem (a0 + 5) + wordsFor M.w (BitCodec.encode e.ct).length ≤ d.regs regHeap ∧
            ∀ (hw : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode e.ct).length),
              d.mem (d.mem (a0 + 5) + i) = (packBits M.w (BitCodec.encode e.ct))[i]'(by rw [packBits_length hw]; exact hi))
        change rowProp j ((es ++ [⟨true, pos, ct⟩])[j]'hj)
        rw [List.length_append, List.length_singleton] at hj
        have hCntEqEs : cnt = es.length := hHon.cnt_eq
        by_cases hje : j < es.length
        · rw [List.getElem_append_left hje]; dsimp only [rowProp]
          have hT := hHon.table_eq j hje; dsimp only at hT; have hjc : j < cnt := by omega
          have h0 := hOldTrans j hjc 0 (by decide); rw [Nat.add_zero] at h0
          rw [h0, hOldTrans j hjc 1 (by decide), hOldTrans j hjc 2 (by decide), hOldTrans j hjc 3 (by decide)]
          refine ⟨by have := hT.1; omega, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun hAl => ?_⟩
          obtain ⟨hCp, hL4, hAr, hEnd, hWds⟩ := hT.2.2.2.2.2 hAl
          rw [hOldTrans j hjc 4 (by decide), hOldTrans j hjc 5 (by decide), hHp]
          refine ⟨hCp, hL4, hAr, le_trans hEnd (Nat.le_add_right hp _), fun hw0 i hi => ?_⟩
          have hLtHp : snap.data.mem (M.transBase + 6 * j + 5) + i < hp := by dsimp [hp]; omega
          have hNeAddr : addr + 5 < snap.data.mem (M.transBase + 6 * j + 5) + i := by dsimp [addr]; omega
          rw [hMem, writeWords_out _ _ _ _ (Or.inl hLtHp),
              upd6_gt5 m0 addr 1 (partyBit P) newEp newIdx cBitLen hp _ hNeAddr,
              hMemHiC _ (by omega)]
          exact hWds hw0 i hi
        · have hjeq : j = es.length := by omega
          subst hjeq
          rw [List.getElem_append_right le_rfl]; simp only [Nat.sub_self, List.getElem_singleton]
          dsimp only [rowProp]; rw [← hCntEqEs, hHp]; dsimp [pos]
          change (newEp + qRem < 2 ^ (M.w - 1)) ∧ d.mem addr = 1 ∧
            d.mem (addr + 1) = partyBit P ∧ d.mem (addr + 2) = newEp ∧ d.mem (addr + 3) = newIdx ∧ _
          refine ⟨hNewEpHalf, hNewTrans.1, hNewTrans.2.1, hNewTrans.2.2.1, hNewTrans.2.2.2.1,
            fun _ => ⟨hCapLe, hNewTrans.2.2.2.2.1, hNewTrans.2.2.2.2.2.symm ▸ hHpGe,
              by rw [hNewTrans.2.2.2.2.2]; exact Nat.add_le_add_left hWF_le_div hp, fun hw0 i hi => ?_⟩⟩
          rw [hNewTrans.2.2.2.2.2, hMem]
          exact writeWords_in mFull hp (packBits M.w (BitCodec.encode ct)) i (by rw [packBits_length hw0]; exact hi) }⟩

private theorem onSend_over_loopInv {bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (m0 : ℕ → ℕ) (hMemHiC : ∀ a, M.transBase ≤ a → m0 a = snap.data.mem a)
    (newEp newIdx : ℕ)
    (hNewEpDef : newEp =
      (let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
       if epP % 2 = partyBit P then (if epP < 2 ^ (M.w - 1) then epP + 1 else epP) else epP))
    (hNewIdxDef : newIdx =
      (let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
       let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
       if epP % 2 = partyBit P then 1 else idxP + 1))
    (d : RAMData rRefuse)
    (hZ : d.regs regZ = 0) (hO : d.regs regO = 1) (hW : d.regs regWidth = M.w)
    (hEpA : d.regs regEpA = (if P = .A then newEp else snap.data.regs regEpA))
    (hEpB : d.regs regEpB = (if P = .B then newEp else snap.data.regs regEpB))
    (hIdxA : d.regs regIdxA = (if P = .A then newIdx else snap.data.regs regIdxA))
    (hIdxB : d.regs regIdxB = (if P = .B then newIdx else snap.data.regs regIdxB))
    (hCnt : d.regs regCnt = snap.data.regs regCnt + 1)
    (hHp : d.regs regHeap = snap.data.regs regHeap)
    (hMem :
      let addr := M.transBase + 6 * snap.data.regs regCnt
      let m123 := Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
      d.mem = Function.update m123 addr 0) :
    ∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨d, t_f⟩ := fun t_f htf => by
  have hw := hB.w_ge
  let cnt := snap.data.regs regCnt; let addr := M.transBase + 6 * cnt
  let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
  let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
  let m123 := Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
  have hEpPLt : epP < 2 ^ M.w := by dsimp [epP]; split_ifs <;> [exact hLoop.epA_lt; exact hLoop.epB_lt]
  have hIdxPLe : idxP + (qRem + 1) ≤ M.q := by dsimp [idxP]; split_ifs <;> [exact hLoop.idxA_le; exact hLoop.idxB_le]
  have hNewEpLt : newEp < 2 ^ M.w := by
    rw [hNewEpDef]; change (if epP % 2 = partyBit P then if epP < 2 ^ (M.w - 1) then epP + 1 else epP else epP) < 2 ^ M.w; split_ifs
    · have hlt : 2 ^ (M.w - 1) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by omega); omega
    · exact hEpPLt
    · exact hEpPLt
  have hNewIdxLe : newIdx + qRem ≤ M.q := by
    rw [hNewIdxDef]; change (if epP % 2 = partyBit P then 1 else idxP + 1) + qRem ≤ M.q; split_ifs <;> omega
  exact
    { z_eq := hZ, o_eq := hO, w_eq := hW
      epA_lt := by rw [hEpA]; split_ifs <;> [exact hNewEpLt; exact hLoop.epA_lt]
      epB_lt := by rw [hEpB]; split_ifs <;> [exact hNewEpLt; exact hLoop.epB_lt]
      idxA_le := by rw [hIdxA]; split_ifs <;> [exact hNewIdxLe; (have := hLoop.idxA_le; omega)]
      idxB_le := by rw [hIdxB]; split_ifs <;> [exact hNewIdxLe; (have := hLoop.idxB_le; omega)]
      cnt_le := by rw [hCnt]; have := hLoop.cnt_le; omega
      heap_ge := by rw [hHp]; exact hLoop.heap_ge
      heap_le := by rw [hHp]; exact le_trans hLoop.heap_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      touched_lt := htf
      live_valid := fun j hj hAlive => by
        rw [hCnt] at hj; rw [hMem] at hAlive
        by_cases hjc : j = cnt
        · subst hjc; dsimp only [addr, cnt] at hAlive; simp at hAlive
        · have hjLt : j < cnt := by omega
          have hPres : ∀ k < 6, Function.update m123 addr 0 (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := fun k hk => by
            dsimp [m123, addr]; simp only [Function.update_apply]; split_ifs <;> (try omega); exact hMemHiC _ (by omega)
          have hA0 := hPres 0 (by decide); rw [Nat.add_zero] at hA0; rw [hA0] at hAlive
          rw [hHp, hMem, hPres 2 (by decide), hPres 4 (by decide), hPres 5 (by decide)]
          exact hLoop.live_valid j hjLt hAlive }

set_option maxHeartbeats 800000 in
theorem onSendCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (onSendCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ans : Option Bytes) (outBits : List Bool)
    (hOutAns : outBits = BitCodec.encode ans)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (22 * M.ctCap + 50) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
        Finset.Ico M.transBase M.memTop ∧
      c'.time ≤ c.time + (22 * M.ctCap + 50) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        (∀ ct, ans = some ct → (BitCodec.encode ct).length ≤ M.ctCap) →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with | some ct => rs.onSend P ct | none => rs)
            ⟨c'.data, t_f⟩) := by
  have hw := hB.w_ge; have hBts := hB.bases_lt; have hBitsFit := hB.bits_fit
  obtain ⟨hPreA, hPreB, hSl, hSuf⟩ := onSendCode_subprogs hProg
  have hNoStoreA := onSendPreA_noStore basePC exitPC
  have hNoWrA := onSendPreA_noWr basePC exitPC
  have hNoWrB := onSendPreB_noWr M basePC
  have hNoWrSuf := onSendSuf_noWr basePC exitPC
  have hZ : c.data.regs regZ = 0 := (hRegs regZ (by decide)).trans hLoop.z_eq
  have hO : c.data.regs regO = 1 := (hRegs regO (by decide)).trans hLoop.o_eq
  have hW : c.data.regs regWidth = M.w := (hRegs regWidth (by decide)).trans hLoop.w_eq
  have hCntLt : snap.data.regs regCnt < M.q := by have := hLoop.cnt_le; omega
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits := by
    rw [hMem]; exact unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMid a ha
  rcases ans with _ | ct
  · have hOutEq : outBits = [false] := hOutAns.trans encode_opt_bytes_none
    have hAL1 : c.data.regs regAnsL = 1 := by rw [hAL, hOutEq]; rfl
    let w0 := c.data.mem M.outBufBase
    have hw0_0 : w0 &&& 1 = 0 := by
      rw [and_one_eq_testBit_zero]
      have htb : w0.testBit 0 = outBits[0]'(by rw [hOutEq]; decide) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by rw [hOutEq]; decide) (by omega)
      rw [htb]; simp [hOutEq]
    have hZ' := hZ; have hO' := hO; have hOB' := hOB; have hAL1' := hAL1
    dsimp only [regZ, regO, regOutB, regAnsL] at hZ' hO' hOB' hAL1'
    have hFit0 : Fits M.w 0 := hB.fit_const (by decide)
    have hSeg4 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreA 4 c hpc
      (by seg_simp [onSendPreA, regZ, regO, regOutB, regAnsL, regS1, hZ', hO', hOB', hAL1',
        show c.data.mem M.outBufBase = w0 from rfl, hw0_0, hFit0]) (by omega)
    set res4 := runSeg basePC (onSendPreA basePC exitPC) 4 basePC c.data c.touched
    let c₄ : RAMCfg rRefuse := { c with pc := res4.1, data := res4.2.1, time := c.time + 4, touched := res4.2.2 }
    have hMem4 : c₄.data.mem = c.data.mem := runSeg_mem_of_no_store basePC _ hNoStoreA 4 basePC c.data c.touched
    have hEv4 : c₄.pc = exitPC ∧ c₄.touched = insert M.outBufBase c.touched ∧
        ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
          c₄.data.regs rg = snap.data.regs rg := by
      dsimp [c₄, res4]
      seg_simp [onSendPreA, regZ, regO, regOutB, regAnsL, regS1, hZ', hO', hOB', hAL1',
        show c.data.mem M.outBufBase = w0 from rfl, hw0_0]
      intro rg hrg; have hnw : rg ≠ regS1 := by revert rg hrg; decide
      have hrg0 := hRegs rg hrg; dsimp only [regS1] at hnw; simp [hnw, hrg0]
    refine ⟨c₄, by simpa [c₄, res4] using hSeg4, hEv4.1,
      (runSeg_regs_of_not_written basePC _ regOutB (hNoWrA regOutB (by decide)) 4 basePC c.data c.touched).trans hOB,
      (runSeg_regs_of_not_written basePC _ regAnsL (hNoWrA regAnsL (by decide)) 4 basePC c.data c.touched).trans hAL,
      by rw [hMem4]; exact hUnpC, rfl,
      fun x hx => by
        rw [hEv4.2.1] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [RefuseParams.scratchCBase]; omega⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0),
      by dsimp [c₄]; omega,
      fun t_f htf => loopInv_step_noop hLoop c₄.data t_f hEv4.2.2 (fun a ha => (congrFun hMem4 a).trans (hMemHiC a ha)) htf,
      fun es rs hHon _ t_f htf => ⟨es, honestInv_step_noop hHon c₄.data t_f hEv4.2.2
        (fun a ha => (congrFun hMem4 a).trans (hMemHiC a ha)) htf⟩⟩
  · have hOutEq : outBits = true :: BitCodec.encode ct := hOutAns.trans (encode_opt_bytes_some ct)
    let cBitLen := (BitCodec.encode ct).length
    have hOutLen : outBits.length = cBitLen + 1 := by rw [hOutEq]; rfl
    let w0 := c.data.mem M.outBufBase
    have hw0_1 : w0 &&& 1 = 1 := by
      rw [and_one_eq_testBit_zero]
      have htb : w0.testBit 0 = outBits[0]'(by rw [hOutLen]; omega) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by rw [hOutLen]; omega) (by omega)
      rw [htb]; simp [hOutEq]
    let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
    let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
    have hIdxPLe : idxP + (qRem + 1) ≤ M.q := by dsimp [idxP]; split_ifs <;> [exact hLoop.idxA_le; exact hLoop.idxB_le]
    let newEp := if epP % 2 = partyBit P then (if epP < 2 ^ (M.w - 1) then epP + 1 else epP) else epP
    let newIdx := if epP % 2 = partyBit P then 1 else idxP + 1
    have hFitIdx1 : Fits M.w (idxP + 1) := hB.fit_le_top (by omega)
    have hFit1 := hB.fit_const (by decide : 1 ≤ 16); have hFit6 := hB.fit_const (by decide : 6 ≤ 16)
    have hFitP : Fits M.w (partyBit P) := hB.fit_const (by cases P <;> decide)
    have hFitMod : Fits M.w (epP % 2) := hB.fit_const (by omega)
    obtain ⟨n10, hn10, hSafe10, hpc10', htc10', hp1_10, hp2_10, hfr10'⟩ :=
      onSend_runPreA_at10 M.w basePC exitPC M.outBufBase w0 cBitLen epP idxP P c.data c.touched
        hZ hO hOB (hAL.trans hOutLen) hPty
        (fun h => by rw [hRegs regEpA (by decide)]; simp [epP, h])
        (fun h => by rw [hRegs regIdxA (by decide)]; simp [idxP, h])
        (fun h => by rw [hRegs regEpB (by decide)]; simp [epP, h])
        (fun h => by rw [hRegs regIdxB (by decide)]; simp [idxP, h]) rfl hw0_1 hFit1
    let res10 := runSeg basePC (onSendPreA basePC exitPC) n10 basePC c.data c.touched
    let c₁₀ : RAMCfg rRefuse := { c with pc := res10.1, data := res10.2.1, time := c.time + n10, touched := res10.2.2 }
    have hs0_10 : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₁₀ :=
      ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreA n10 c hpc hSafe10 (by omega)
    have hmem10 : c₁₀.data.mem = c.data.mem := runSeg_mem_of_no_store basePC _ hNoStoreA n10 basePC c.data c.touched
    obtain ⟨n20, hn20, hSafe20, hpc20', htc20', hp1_20, hp2_20, hfr20'⟩ :=
      onSend_runPreA_at20 M.w basePC exitPC epP idxP P c₁₀.data c₁₀.touched hw
        ((hfr10' regO (by decide)).trans hO) ((hfr10' regWidth (by decide)).trans hW)
        ((hfr10' regParty (by decide)).trans hPty) hp1_10 hp2_10 hFitP hFitMod hFitIdx1
    let res20 := runSeg basePC (onSendPreA basePC exitPC) n20 (basePC + 10) c₁₀.data c₁₀.touched
    let c₂₀ : RAMCfg rRefuse := { c₁₀ with pc := res20.1, data := res20.2.1, time := c₁₀.time + n20, touched := res20.2.2 }
    have hs10_20 : ramExec (spec := spec) M.w p maxTime c₁₀ = ramExec (spec := spec) M.w p maxTime c₂₀ :=
      ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreA n20 c₁₀ hpc10' hSafe20 (by dsimp [c₁₀]; omega)
    have hmem20 : c₂₀.data.mem = c.data.mem := (runSeg_mem_of_no_store basePC _ hNoStoreA n20 _ c₁₀.data c₁₀.touched).trans hmem10
    have hfr20 : ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regP1, regP2] → c₂₀.data.regs rg = c.data.regs rg :=
      fun rg hrg => (hfr20' rg hrg).trans (hfr10' rg (by revert rg hrg; decide))
    obtain ⟨n26, hn26, hSafe26, hpc26, htc26', hp1_26, hp2_26, hepA26, hepB26, hidxA26, hidxB26⟩ :=
      onSend_runPreA_at26 M.w basePC exitPC newEp newIdx (snap.data.regs regEpA) (snap.data.regs regEpB)
        (snap.data.regs regIdxA) (snap.data.regs regIdxB) P c₂₀.data c₂₀.touched
        ((hfr20 regZ (by decide)).trans hZ) ((hfr20 regParty (by decide)).trans hPty) hp1_20 hp2_20
        ((hfr20 regEpA (by decide)).trans (hRegs regEpA (by decide)))
        ((hfr20 regEpB (by decide)).trans (hRegs regEpB (by decide)))
        ((hfr20 regIdxA (by decide)).trans (hRegs regIdxA (by decide)))
        ((hfr20 regIdxB (by decide)).trans (hRegs regIdxB (by decide)))
    let res26 := runSeg basePC (onSendPreA basePC exitPC) n26 (basePC + 20) c₂₀.data c₂₀.touched
    let c₂₆ : RAMCfg rRefuse := { c₂₀ with pc := res26.1, data := res26.2.1, time := c₂₀.time + n26, touched := res26.2.2 }
    have hs20_26 : ramExec (spec := spec) M.w p maxTime c₂₀ = ramExec (spec := spec) M.w p maxTime c₂₆ :=
      ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreA n26 c₂₀ hpc20' hSafe26 (by dsimp [c₂₀, c₁₀]; omega)
    have hmem26 : c₂₆.data.mem = c.data.mem := (runSeg_mem_of_no_store basePC _ hNoStoreA n26 _ c₂₀.data c₂₀.touched).trans hmem20
    have htc26 : c₂₆.touched = insert M.outBufBase c.touched := htc26'.trans (htc20'.trans htc10')
    have hfr26 : ∀ rg : Fin rRefuse, rg ∉ [regS1, regS2, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB] →
        c₂₆.data.regs rg = c.data.regs rg := fun rg hrg =>
      (runSeg_regs_of_not_written basePC _ rg (hNoWrA rg hrg) n26 _ c₂₀.data c₂₀.touched).trans
        (hfr20 rg (by revert rg hrg; decide))
    let cnt := snap.data.regs regCnt
    let addr := M.transBase + 6 * cnt
    have hCnt26 := (hfr26 regCnt (by decide)).trans (hRegs regCnt (by decide))
    have hO26 := (hfr26 regO (by decide)).trans hO; have hZ26 := (hfr26 regZ (by decide)).trans hZ
    have hW26 := (hfr26 regWidth (by decide)).trans hW; have hPty26 := (hfr26 regParty (by decide)).trans hPty
    have hAL26 : c₂₆.data.regs regAnsL = cBitLen + 1 := (hfr26 regAnsL (by decide)).trans (hAL.trans hOutLen)
    have hOB26 := (hfr26 regOutB (by decide)).trans hOB
    have hHp26 := (hfr26 regHeap (by decide)).trans (hRegs regHeap (by decide))
    have hSF := transSlot_fits M hB hCntLt
    have hFitCBL : Fits M.w cBitLen := by unfold Fits; omega
    have hFitCap : Fits M.w M.ctCap := by unfold Fits; omega
    let m123 := Function.update (Function.update (Function.update c.data.mem (addr + 1) (partyBit P)) (addr + 2) newEp) (addr + 3) newIdx
    obtain ⟨hSafe38, hPc38, hMem38', hTch38, hCurB38, hS3_38, hL1_38, hS2_38⟩ :=
      onSend_runPreB_38 M basePC cnt newEp newIdx cBitLen P c₂₆.data c₂₆.touched
        hCnt26 hO26 hPty26 hp1_26 hp2_26 hAL26 hFit6 hSF.f6j hSF.fTB hSF.fa0 hSF.fa1 hSF.fa2 hSF.fa3 hFitCBL hFitCap
    set res38 := runSeg (basePC + 26) (onSendPreB M basePC) 12 (basePC + 26) c₂₆.data c₂₆.touched
    let c₃₈ : RAMCfg rRefuse := { c₂₆ with pc := res38.1, data := res38.2.1, time := c₂₆.time + 12, touched := res38.2.2 }
    have hSeg38 : ramExec (spec := spec) M.w p maxTime c₂₆ = ramExec (spec := spec) M.w p maxTime c₃₈ :=
      ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreB 12 c₂₆ hpc26 hSafe38 (by dsimp [c₂₆, c₂₀, c₁₀]; omega)
    have hsTo38 : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₃₈ :=
      hs0_10.trans (hs10_20.trans (hs20_26.trans hSeg38))
    have hMem38 : c₃₈.data.mem = m123 := hMem38'.trans (by rw [hmem26])
    have hKeep38 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap, regOutB, regAnsL],
        c₃₈.data.regs rg = c₂₆.data.regs rg := fun rg hrg =>
      runSeg_regs_of_not_written (basePC + 26) _ rg (hNoWrB rg (by revert rg hrg; decide)) 12 _ c₂₆.data c₂₆.touched
    by_cases hOver : M.ctCap < cBitLen
    · let c₇₂ := RAMCfg.mk (basePC + 68 + 4) c₃₈.data (c₃₈.time + 1) c₃₈.queries c₃₈.touched
      have hPc38' : c₃₈.pc = basePC + 26 + 12 := hPc38
      have y38 : ramExec (spec := spec) M.w p maxTime c₃₈ = ramExec (spec := spec) M.w p maxTime c₇₂ := by
        simpa [c₇₂, hPc38', show basePC + 72 = basePC + 68 + 4 by omega] using
          exec_branch_lt_true (spec := spec) c₃₈ (by rw [hPc38']; exact (hPreB 12 (by simp)).trans rfl)
            (by dsimp only [c₃₈]; rw [hS2_38, hL1_38]; exact hOver) (by dsimp [c₃₈, c₂₆, c₂₀, c₁₀]; omega)
      obtain ⟨hSafe75, hPc75, hMem75', hTch75, hCnt75, hKeep75'⟩ :=
        onSend_runSuf_over M.w basePC exitPC cnt addr c₇₂.data c₇₂.touched
          ((hKeep38 regZ (by decide)).trans hZ26) ((hKeep38 regO (by decide)).trans hO26)
          ((hKeep38 regCnt (by decide)).trans hCnt26) hCurB38 hSF.fj1
      set res75 := runSeg (basePC + 68) (onSendSuf basePC exitPC) 3 (basePC + 68 + 4) c₇₂.data c₇₂.touched
      let c₇₅ : RAMCfg rRefuse := { c₇₂ with pc := res75.1, data := res75.2.1, time := c₇₂.time + 3, touched := res75.2.2 }
      have hSeg75 : ramExec (spec := spec) M.w p maxTime c₇₂ = ramExec (spec := spec) M.w p maxTime c₇₅ :=
        ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hSuf 3 c₇₂
          (startPC := basePC + 68 + 4) rfl hSafe75 (by dsimp [c₇₂, c₃₈, c₂₆, c₂₀, c₁₀]; omega)
      have hMem75 : c₇₅.data.mem = Function.update m123 addr 0 := hMem75'.trans (by dsimp [c₇₂]; rw [hMem38])
      have hRegKeep75 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regHeap, regOutB, regAnsL],
          c₇₅.data.regs rg = c₂₆.data.regs rg := fun rg hrg =>
        (hKeep75' rg (by revert rg hrg; decide)).trans (hKeep38 rg (by revert rg hrg; decide))
      have hUnp75 : unpackWords M.w c₇₅.data.mem M.outBufBase outBits.length = outBits := by
        refine (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_).trans hUnpC
        have hLtTB : M.outBufBase + i < M.transBase := by
          have := wordsFor_mono M.w hoLen; dsimp [RefuseParams.transBase, RefuseParams.scratchCBase]; omega
        rw [hMem75]; dsimp [m123, addr]; simp only [Function.update_apply]; split_ifs <;> omega
      refine ⟨c₇₅, hsTo38.trans (y38.trans hSeg75), hPc75,
        (hRegKeep75 regOutB (by decide)).trans hOB26, (hRegKeep75 regAnsL (by decide)).trans (hAL26.trans hOutLen.symm),
        hUnp75, rfl,
        fun x hx => by
          dsimp only [c₇₅] at hx; rw [hTch75] at hx; dsimp only [c₇₂, c₃₈] at hx; rw [hTch38, htc26] at hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | hx0
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by dsimp [addr]; omega, by dsimp [addr]; omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [RefuseParams.scratchCBase]; omega⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0),
        by dsimp [c₇₅, c₇₂, c₃₈, c₂₆, c₂₀, c₁₀]; omega,
        onSend_over_loopInv M hB snap hLoop P c.data.mem hMemHiC newEp newIdx rfl rfl c₇₅.data
          ((hRegKeep75 regZ (by decide)).trans hZ26) ((hRegKeep75 regO (by decide)).trans hO26)
          ((hRegKeep75 regWidth (by decide)).trans hW26)
          ((hRegKeep75 regEpA (by decide)).trans hepA26) ((hRegKeep75 regEpB (by decide)).trans hepB26)
          ((hRegKeep75 regIdxA (by decide)).trans hidxA26) ((hRegKeep75 regIdxB (by decide)).trans hidxB26)
          hCnt75 ((hRegKeep75 regHeap (by decide)).trans hHp26) hMem75,
        fun _ _ _ hCap => absurd (hCap ct rfl) (by omega)⟩
    · have hCapLe : cBitLen ≤ M.ctCap := Nat.le_of_not_lt hOver
      let hp := snap.data.regs regHeap
      let mFull := Function.update (Function.update (Function.update m123 addr 1) (addr + 4) cBitLen) (addr + 5) hp
      obtain ⟨hSafe44, hPc44, hMem44', hTch44, hL1_44⟩ :=
        onSend_runPreB_44 M basePC addr cBitLen hp c₃₈.data c₃₈.touched hOver
          ((hKeep38 regO (by decide)).trans hO26) ((hKeep38 regHeap (by decide)).trans hHp26)
          hCurB38 hS3_38 hL1_38 hS2_38 hSF.fa4 hSF.fa5
      set res44 := runSeg (basePC + 26) (onSendPreB M basePC) 6 (basePC + 26 + 12) c₃₈.data c₃₈.touched
      let c₄₄ : RAMCfg rRefuse := { c₃₈ with pc := res44.1, data := res44.2.1, time := c₃₈.time + 6, touched := res44.2.2 }
      have hSeg44 : ramExec (spec := spec) M.w p maxTime c₃₈ = ramExec (spec := spec) M.w p maxTime c₄₄ :=
        ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPreB 6 c₃₈ hPc38 hSafe44 (by dsimp [c₃₈, c₂₆, c₂₀, c₁₀]; omega)
      have hMem44 : c₄₄.data.mem = mFull := hMem44'.trans (by rw [hMem38])
      have hKeep44 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap, regOutB, regAnsL],
          c₄₄.data.regs rg = c₂₆.data.regs rg := fun rg hrg =>
        (runSeg_regs_of_not_written (basePC + 26) _ rg (hNoWrB rg (by revert rg hrg; decide)) 6 _ c₃₈.data c₃₈.touched).trans (hKeep38 rg hrg)
      have hOB44 := (hKeep44 regOutB (by decide)).trans hOB26; have hO44 := (hKeep44 regO (by decide)).trans hO26
      have hZ44 := (hKeep44 regZ (by decide)).trans hZ26; have hW44 := (hKeep44 regWidth (by decide)).trans hW26
      have hHp44 : c₄₄.data.regs regHeap = hp := (hKeep44 regHeap (by decide)).trans hHp26
      have hHpGe : M.arenaBase ≤ hp := hLoop.heap_ge
      have hHpStepLe : hp + (cBitLen / M.w + 1) ≤ M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1) := by
        have h1 := hLoop.heap_le; have h2 := div_add_one_le_wordsFor_add_one hB.hw_pos hCapLe
        rw [show M.q - qRem = (M.q - (qRem + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
      have hHpTop : hp + (cBitLen / M.w + 1) ≤ M.memTop := by
        unfold RefuseParams.memTop; have := Nat.mul_le_mul_right (wordsFor M.w M.ctCap + 1) (Nat.sub_le M.q qRem); omega
      have hWF_le_div := wordsFor_le_div_succ M.w cBitLen
      have hWF_out : wordsFor M.w (1 + cBitLen) ≤ wordsFor M.w M.nAns := wordsFor_mono M.w (by omega)
      have hBR : BitSliceRegs regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop regS1 regS2 regS3 := ⟨by decide, by decide⟩
      obtain ⟨c₆₈, hsSl, hpc68, _, hMem68, hq68, htc68, ht68, hfr68⟩ :=
        bitSlicePackCode_exec (spec := spec) (maxTime := maxTime) hB.hw_pos hBR hSl c₄₄ hPc44 hZ44 hO44 hW44
          (Or.inl (by rw [hOB44, hO44, hL1_44, hHp44]; unfold RefuseParams.transBase at hBts; omega))
          (by rw [hO44, hL1_44]; unfold Fits; omega)
          (by rw [hOB44, hO44, hL1_44]; exact hB.fit_le_top (by omega))
          (by rw [hL1_44]; exact hFitCBL)
          (by rw [hHp44, hL1_44]; exact hB.fit_le_top (by omega))
          (by rw [hL1_44]; dsimp [c₄₄, c₃₈, c₂₆, c₂₀, c₁₀]; omega)
      have hSliceCt : (unpackWords M.w c₄₄.data.mem (c₄₄.data.regs regOutB)
          (c₄₄.data.regs regO + c₄₄.data.regs regL1)).drop (c₄₄.data.regs regO) = BitCodec.encode ct := by
        rw [hOB44, hO44, hL1_44, show 1 + cBitLen = outBits.length by omega]
        have hCon : unpackWords M.w c₄₄.data.mem M.outBufBase outBits.length = unpackWords M.w c.data.mem M.outBufBase outBits.length := by
          refine unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_
          have hLtTB : M.outBufBase + i < M.transBase := by
            have := wordsFor_mono M.w hoLen; dsimp [RefuseParams.transBase, RefuseParams.scratchCBase]; omega
          rw [hMem44]; dsimp [mFull, m123, addr]; simp only [Function.update_apply]; split_ifs <;> omega
        rw [hCon, hUnpC, hOutEq]; rfl
      rw [hSliceCt, hHp44, hMem44] at hMem68; rw [hOB44, hO44, hL1_44, hHp44] at htc68; rw [hL1_44] at ht68
      have hKeep68 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap, regOutB, regAnsL],
          c₆₈.data.regs rg = c₂₆.data.regs rg := fun rg hrg => (hfr68 rg (by revert rg hrg; decide)).trans (hKeep44 rg hrg)
      have hFitDiv : Fits M.w (cBitLen / M.w) := lt_of_le_of_lt (Nat.div_le_self _ _) hFitCBL
      have hFitDiv1 : Fits M.w (cBitLen / M.w + 1) := hB.fit_le_top (by omega)
      have hFitHp1 : Fits M.w (hp + (cBitLen / M.w + 1)) := hB.fit_le_top hHpTop
      obtain ⟨hSafe75, hPc75, hMem75', hTch75, hHp75, hCnt75⟩ :=
        onSend_runSuf_ok M.w basePC exitPC cnt cBitLen hp c₆₈.data c₆₈.touched
          ((hfr68 regL1 (by decide)).trans hL1_44) ((hKeep68 regO (by decide)).trans hO26)
          ((hKeep68 regWidth (by decide)).trans hW26) ((hKeep68 regCnt (by decide)).trans hCnt26)
          ((hKeep68 regHeap (by decide)).trans hHp26) hFitDiv hFitDiv1 hFitHp1 hSF.fj1
      set res75 := runSeg (basePC + 68) (onSendSuf basePC exitPC) 6 (basePC + 68) c₆₈.data c₆₈.touched
      let c₇₅ : RAMCfg rRefuse := { c₆₈ with pc := res75.1, data := res75.2.1, time := c₆₈.time + 6, touched := res75.2.2 }
      have hSeg75 : ramExec (spec := spec) M.w p maxTime c₆₈ = ramExec (spec := spec) M.w p maxTime c₇₅ :=
        ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hSuf 6 c₆₈ (startPC := basePC + 68) (by omega)
          hSafe75 (by dsimp [c₄₄, c₃₈, c₂₆, c₂₀, c₁₀] at ht68; omega)
      have hMem75Eq : c₇₅.data.mem = writeWords mFull hp (packBits M.w (BitCodec.encode ct)) := hMem75'.trans hMem68
      have hRegKeep75 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regOutB, regAnsL],
          c₇₅.data.regs rg = c₂₆.data.regs rg := fun rg hrg =>
        (runSeg_regs_of_not_written (basePC + 68) _ rg (hNoWrSuf rg (by revert rg hrg; decide)) 6 _ c₆₈.data c₆₈.touched).trans (hKeep68 rg (by revert rg hrg; decide))
      have hUnp75 : unpackWords M.w c₇₅.data.mem M.outBufBase outBits.length = outBits := by
        refine (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_).trans hUnpC
        have hLtTB : M.outBufBase + i < M.transBase := by
          have := wordsFor_mono M.w hoLen; dsimp [RefuseParams.transBase, RefuseParams.scratchCBase]; omega
        rw [hMem75Eq, writeWords_out _ _ _ _ (Or.inl (by omega))]
        dsimp [mFull, m123, addr]; simp only [Function.update_apply]; split_ifs <;> omega
      have hTchAll : c₇₅.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪ Finset.Ico M.transBase M.memTop := by
        have hInIco : ∀ d < 6, addr + d ∈ Finset.Ico M.transBase M.memTop :=
          fun d hd => Finset.mem_Ico.2 ⟨by dsimp [addr]; omega, by dsimp [addr]; omega⟩
        have hIn0 : addr ∈ Finset.Ico M.transBase M.memTop := by simpa [Nat.add_zero] using hInIco 0 (by decide)
        intro x hx
        dsimp only [c₇₅] at hx; rw [hTch75] at hx; have hx68 := htc68 hx; simp only [Finset.mem_union] at hx68
        rcases hx68 with (hx44 | hxOB) | hxAr
        · dsimp only [c₄₄] at hx44; rw [hTch44] at hx44; dsimp only [c₃₈] at hx44; rw [hTch38, htc26] at hx44; simp only [Finset.mem_insert] at hx44
          rcases hx44 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx0
          · exact Finset.mem_union_right _ (hInIco 5 (by decide))
          · exact Finset.mem_union_right _ (hInIco 4 (by decide))
          · exact Finset.mem_union_right _ hIn0
          · exact Finset.mem_union_right _ (hInIco 3 (by decide))
          · exact Finset.mem_union_right _ (hInIco 2 (by decide))
          · exact Finset.mem_union_right _ (hInIco 1 (by decide))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [RefuseParams.scratchCBase]; omega⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0)
        · rw [Finset.mem_Ico] at hxOB; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxOB.1, by dsimp [RefuseParams.scratchCBase]; omega⟩))
        · rw [Finset.mem_Ico] at hxAr; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      obtain ⟨hLoop75, hHon75⟩ := onSend_ok_invs M hB snap hLoop P ct hCapLe c.data.mem hMemHiC newEp newIdx rfl rfl c₇₅.data
        ((hRegKeep75 regZ (by decide)).trans hZ26) ((hRegKeep75 regO (by decide)).trans hO26)
        ((hRegKeep75 regWidth (by decide)).trans hW26)
        ((hRegKeep75 regEpA (by decide)).trans hepA26) ((hRegKeep75 regEpB (by decide)).trans hepB26)
        ((hRegKeep75 regIdxA (by decide)).trans hidxA26) ((hRegKeep75 regIdxB (by decide)).trans hidxB26)
        hCnt75 hHp75 hMem75Eq
      refine ⟨c₇₅, hsTo38.trans (hSeg44.trans (hsSl.trans hSeg75)), hPc75,
        (hRegKeep75 regOutB (by decide)).trans hOB26, (hRegKeep75 regAnsL (by decide)).trans (hAL26.trans hOutLen.symm),
        hUnp75, hq68, hTchAll,
        by dsimp [c₇₅]; dsimp [c₄₄, c₃₈, c₂₆, c₂₀, c₁₀] at ht68; omega, hLoop75,
        fun es rs hHon _ t_f htf => hHon75 es rs hHon t_f htf⟩

/-- Sub-block 7 (`119` instructions): on `.deliver (P, ct)`, if `ans = some (.accepted _ _ _)` and
`ctLen = regQLen - 4 ≤ M.ctCap`, slice `BitCodec.encode ct` into `M.scratchCBase`, reverse-scan
`M.transBase` for the newest live `(P.other, ct)` entry (`revFindPos`), and run `onAcceptSubCode`
on match (`≤ 22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48` steps, `0` queries). -/
@[expose] def deliverLookupCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  let loopPC := basePC + 46
  [ .const regS2 2,
    .branch (.lt regAnsL regS2) exitPC,
    .load regS1 regOutB,
    .const regS2 3,
    .bin .and regS1 regS1 regS2,
    .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC,
    .const regP2 4,
    .branch (.lt regQLen regP2) exitPC,
    .bin .sub regCurB regQLen regP2,
    .const regS2 M.ctCap,
    .branch (.lt regS2 regCurB) exitPC,
    .const regP1 M.scratchCBase ] ++
  bitSlicePackCode regO regP2 regCurB regP1 regL1 regZ regO regWidth regLoop
    regS1 regS2 regS3 (basePC + 13) ++
  [ .copy regQLen regCurB,
    .copy regTag regP1,
    .const regL1 0,
    .branch (.eq regCurB regZ) (basePC + 44),
    .bin .sub regL1 regCurB regO,
    .bin .div regL1 regL1 regWidth,
    .bin .add regL1 regL1 regO,
    .bin .sub regS1 regO regParty,
    .copy regLoop regCnt,
    .branch (.eq regLoop regZ) exitPC,
    .bin .sub regLoop regLoop regO,
    .const regS2 6,
    .bin .mul regCurB regLoop regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .load regS2 regCurB,
    .branch (.eq regS2 regO) (loopPC + 9),
    .jump loopPC,
    .bin .add regS3 regCurB regO,
    .load regS2 regS3,
    .branch (.eq regS2 regS1) (loopPC + 13),
    .jump loopPC,
    .const regS2 4,
    .bin .add regS3 regCurB regS2,
    .load regS2 regS3,
    .branch (.eq regS2 regQLen) (loopPC + 18),
    .jump loopPC,
    .bin .add regS3 regS3 regO,
    .load regP2 regS3 ] ++
  wordsEqCode regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO (loopPC + 20) ++
  [ .branch (.eq regP1 regO) (loopPC + 34),
    .jump loopPC,
    .const regS2 6,
    .bin .mul regCurB regLoop regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .const regS2 2,
    .bin .add regS3 regCurB regS2,
    .load regP1 regS3,
    .bin .add regS3 regS3 regO,
    .load regP2 regS3 ] ++
  onAcceptSubCode M (loopPC + 43) ++
  [ .jump exitPC ]

@[simp] theorem deliverLookupCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (deliverLookupCode M basePC exitPC).length = 119 := rfl

private abbrev delivPre13 (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  recvTagCheck7 basePC exitPC ++
  [ .const regP2 4, .branch (.lt regQLen regP2) exitPC, .bin .sub regCurB regQLen regP2,
    .const regS2 M.ctCap, .branch (.lt regS2 regCurB) exitPC, .const regP1 M.scratchCBase ]

private abbrev delivMid9 (basePC : ℕ) : RAMProgram rRefuse :=
  [ .copy regQLen regCurB, .copy regTag regP1, .const regL1 0,
    .branch (.eq regCurB regZ) (basePC + 44), .bin .sub regL1 regCurB regO,
    .bin .div regL1 regL1 regWidth, .bin .add regL1 regL1 regO,
    .bin .sub regS1 regO regParty, .copy regLoop regCnt ]

private abbrev delivLoopPre20 (M : RefuseParams) (loopPC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regLoop regZ) exitPC, .bin .sub regLoop regLoop regO, .const regS2 6,
    .bin .mul regCurB regLoop regS2, .const regS2 M.transBase, .bin .add regCurB regS2 regCurB,
    .load regS2 regCurB, .branch (.eq regS2 regO) (loopPC + 9), .jump loopPC,
    .bin .add regS3 regCurB regO, .load regS2 regS3, .branch (.eq regS2 regS1) (loopPC + 13),
    .jump loopPC, .const regS2 4, .bin .add regS3 regCurB regS2, .load regS2 regS3,
    .branch (.eq regS2 regQLen) (loopPC + 18), .jump loopPC, .bin .add regS3 regS3 regO,
    .load regP2 regS3 ]

private abbrev delivPost11 (M : RefuseParams) (loopPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regP1 regO) (loopPC + 34), .jump loopPC, .const regS2 6,
    .bin .mul regCurB regLoop regS2, .const regS2 M.transBase, .bin .add regCurB regS2 regCurB,
    .const regS2 2, .bin .add regS3 regCurB regS2, .load regP1 regS3,
    .bin .add regS3 regS3 regO, .load regP2 regS3 ]

private theorem deliverLookupCode_subprogs {p : RAMProgram rRefuse} {M : RefuseParams}
    {basePC exitPC : ℕ} (hProg : ProgAt p basePC (deliverLookupCode M basePC exitPC)) :
    let loopPC := basePC + 46
    ProgAt p basePC (delivPre13 M basePC exitPC) ∧
    ProgAt p (basePC + 13)
      (bitSlicePackCode regO regP2 regCurB regP1 regL1 regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 13)) ∧
    ProgAt p (basePC + 37) (delivMid9 basePC) ∧
    ProgAt p loopPC (delivLoopPre20 M loopPC exitPC) ∧
    ProgAt p (loopPC + 20)
      (wordsEqCode regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO (loopPC + 20)) ∧
    ProgAt p (loopPC + 32) (delivPost11 M loopPC) ∧
    ProgAt p (loopPC + 43) (onAcceptSubCode M (loopPC + 43)) ∧
    p[loopPC + 72]? = some (.jump exitPC) := by
  intro loopPC
  have hPre118 := progAt_append_left hProg; have hPre89 := progAt_append_left hPre118
  have hPre78 := progAt_append_left hPre89; have hPre66 := progAt_append_left hPre78
  have hPre37 := progAt_append_left hPre66
  have hMid : ProgAt p (basePC + 37) (delivMid9 basePC ++ delivLoopPre20 M loopPC exitPC) := by
    simpa [List.length_append, bitSlicePackCode_length, delivMid9, delivLoopPre20,
      show basePC + (13 + 24) = basePC + 37 by omega] using progAt_append_right hPre66
  refine ⟨progAt_append_left hPre37, by simpa using progAt_append_right hPre37,
    progAt_append_left hMid,
    by simpa [delivMid9, loopPC, show basePC + 37 + 9 = basePC + 46 by omega] using progAt_append_right hMid,
    by simpa [List.length_append, bitSlicePackCode_length, loopPC, show basePC + (13 + 24 + 29) = basePC + 46 + 20 by omega] using progAt_append_right hPre78,
    by simpa [List.length_append, bitSlicePackCode_length, wordsEqCode_length, loopPC, show basePC + (13 + 24 + 29 + 12) = basePC + 46 + 32 by omega] using progAt_append_right hPre89,
    by simpa [List.length_append, bitSlicePackCode_length, wordsEqCode_length, loopPC, show basePC + (13 + 24 + 29 + 12 + 11) = basePC + 46 + 43 by omega] using progAt_append_right hPre118,
    by simpa [List.length_append, bitSlicePackCode_length, wordsEqCode_length, onAcceptSubCode_length, loopPC, show basePC + (13 + 24 + 29 + 12 + 11 + 29) = basePC + 46 + 72 by omega] using (progAt_append_right hProg) 0 (by simp)⟩

/-- Inductive reverse-scan helper for `deliverLookupCode` (`k` from `regCnt` down to `0`). -/
private theorem deliverLookupCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (deliverLookupCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (outBits : List Bool)
    (hoLen : outBits.length ≤ M.nAns)
    (hCapLe : (BitCodec.encode ct).length ≤ M.ctCap)
    (m_sc : ℕ → ℕ)
    (hScHi : ∀ a, M.transBase ≤ a → m_sc a = snap.data.mem a)
    (hScUnp : unpackWords M.w m_sc M.outBufBase outBits.length = outBits)
    (hScWords : ∀ (hw : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode ct).length),
      m_sc (M.scratchCBase + i) = (packBits M.w (BitCodec.encode ct))[i]'(by
        rw [packBits_length hw]; exact hi)) :
    ∀ (k : ℕ) (c : RAMCfg rRefuse),
      k ≤ snap.data.regs regCnt →
      c.pc = basePC + 46 →
      c.data.mem = m_sc →
      c.data.regs regLoop = k →
      c.data.regs regQLen = (BitCodec.encode ct).length →
      c.data.regs regTag = M.scratchCBase →
      c.data.regs regL1 = wordsFor M.w (BitCodec.encode ct).length →
      c.data.regs regS1 = partyBit P.other →
      c.data.regs regParty = partyBit P →
      c.data.regs regOutB = M.outBufBase →
      c.data.regs regAnsL = outBits.length →
      (∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
        c.data.regs rg = snap.data.regs rg) →
      c.time + (k * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20) ≤ maxTime →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = exitPC ∧
        c'.data.regs regOutB = M.outBufBase ∧
        c'.data.regs regAnsL = outBits.length ∧
        unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop ∧
        c'.time ≤ c.time + (k * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20) ∧
        (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es'
              (match revFindPos P (BitCodec.encode ct) (es.take k) with
               | some pos => rs.onAccept P pos
               | none => rs)
              ⟨c'.data, t_f⟩)
  | 0, c, _, hpc, hMem, hLp, _, _, _, _, _, hOB, hAL, hRegs, hTime => by
      obtain ⟨_, _, _, hLoopPre, _, _, _, _⟩ := deliverLookupCode_subprogs hProg
      have hZ : c.data.regs regZ = 0 := (hRegs regZ (by decide)).trans hLoop.z_eq
      let c₁ := RAMCfg.mk exitPC c.data (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_branch_eq_true (spec := spec) c
          (by rw [hpc]; exact (hLoopPre 0 (by simp)).trans rfl) (by rw [hLp, hZ]) (by omega)
      refine ⟨c₁, hs0, rfl, hOB, hAL, by dsimp [c₁]; rw [hMem]; exact hScUnp,
        rfl, Finset.subset_union_left, by dsimp [c₁]; omega,
        fun t_f htf => loopInv_step_noop hLoop c₁.data t_f hRegs (by dsimp [c₁]; rw [hMem]; exact hScHi) htf,
        fun es rs hHon t_f htf => by
          simp only [List.take_zero, revFindPos]
          exact ⟨es, honestInv_step_noop hHon c₁.data t_f hRegs (by dsimp [c₁]; rw [hMem]; exact hScHi) htf⟩⟩
  | j + 1, c, hkLe, hpc, hMem, hLp, hQL, hTg, hL1, hS1, hPty, hOB, hAL, hRegs, hTime => by
      have hBts := hB.bases_lt
      obtain ⟨_, _, _, hLoopPre, hWE, hPost, hOA, hpEnd⟩ := deliverLookupCode_subprogs hProg
      set loopPC := basePC + 46
      have hjLtCnt : j < snap.data.regs regCnt := by omega
      have hCntLe : snap.data.regs regCnt ≤ M.q := by have := hLoop.cnt_le; omega
      have hZ : c.data.regs regZ = 0 := (hRegs regZ (by decide)).trans hLoop.z_eq
      have hO : c.data.regs regO = 1 := (hRegs regO (by decide)).trans hLoop.o_eq
      let addr := M.transBase + 6 * j
      have hFitJ : Fits M.w j := hB.fit_le_top (by omega)
      have hFitJ6 : Fits M.w (j * 6) := hB.fit_le_top (by omega)
      have hFitTB : Fits M.w M.transBase := hB.fit_le_top (by omega)
      have hFitAddr0 : Fits M.w addr := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr1 : Fits M.w (addr + 1) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr2 : Fits M.w (addr + 2) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr3 : Fits M.w (addr + 3) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr4 : Fits M.w (addr + 4) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFitAddr5 : Fits M.w (addr + 5) := hB.fit_le_top (by dsimp [addr]; omega)
      have hFit2 := hB.fit_const (by decide : 2 ≤ 16)
      have hFit4 := hB.fit_const (by decide : 4 ≤ 16)
      have hFit6 := hB.fit_const (by decide : 6 ≤ 16)
      have hJ6Eq : M.transBase + j * 6 = addr := by dsimp [addr]; omega
      have hNe0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hStepBd : (j + 1) * (24 + 8 * wordsFor M.w M.ctCap) =
          24 + 8 * wordsFor M.w M.ctCap + j * (24 + 8 * wordsFor M.w M.ctCap) := by
        rw [Nat.add_comm j 1, Nat.add_mul, Nat.one_mul]
      have hWF_ct : wordsFor M.w (BitCodec.encode ct).length ≤ wordsFor M.w M.ctCap := wordsFor_mono M.w hCapLe
      have hNoStoreLP : blkNoStore (delivLoopPre20 M loopPC exitPC) = true := by
        simp [blkNoStore, delivLoopPre20, instrIsStore]
      have hNoWrLP : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP2, regS2, regS3] →
          blkWritesReg rg (delivLoopPre20 M loopPC exitPC) = false := fun rg hrg => by
        simp only [blkWritesReg, delivLoopPre20, instrWritesReg, List.any_cons, List.any_nil,
          Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        revert rg hrg; decide
      let LoopGoal : Prop :=
        ∃ c' : RAMCfg rRefuse,
          ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
          c'.pc = exitPC ∧ c'.data.regs regOutB = M.outBufBase ∧ c'.data.regs regAnsL = outBits.length ∧
          unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
          c'.queries = c.queries ∧ c'.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop ∧
          c'.time ≤ c.time + ((j + 1) * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20) ∧
          (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
          (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
            ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
              ∃ es', HonestInv M bankSize qRem es'
                (match revFindPos P (BitCodec.encode ct) (es.take (j + 1)) with
                 | some pos => rs.onAccept P pos | none => rs) ⟨c'.data, t_f⟩)
      have hStepMiss : ∀ (cM : RAMCfg rRefuse),
          ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime cM →
          cM.pc = loopPC → cM.data.mem = m_sc → cM.queries = c.queries →
          cM.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop →
          cM.time ≤ c.time + (24 + 8 * wordsFor M.w M.ctCap) →
          cM.data.regs regLoop = j →
          (∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] → cM.data.regs rg = c.data.regs rg) →
          (∀ es rs (hHon : HonestInv M bankSize (qRem + 1) es rs snap),
            ¬ (((es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).alive &&
              ((es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).pos.sender == P.other) &&
              decide (BitCodec.encode (es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).ct = BitCodec.encode ct)) = true)) →
          LoopGoal := by
        intro cM hsM hpcM hmemM hqM htcM htM hlpM hfrM hNoMatch
        obtain ⟨c', hc', hpc', hob', hal', hunp', hq', htc', ht', hlp', hhon'⟩ :=
          deliverLookupCode_loop (spec := spec) (maxTime := maxTime) M hB hProg snap hLoop
            P ct outBits hoLen hCapLe m_sc hScHi hScUnp hScWords j cM (by omega) hpcM hmemM hlpM
            ((hfrM regQLen (by decide)).trans hQL) ((hfrM regTag (by decide)).trans hTg)
            ((hfrM regL1 (by decide)).trans hL1) ((hfrM regS1 (by decide)).trans hS1)
            ((hfrM regParty (by decide)).trans hPty) ((hfrM regOutB (by decide)).trans hOB)
            ((hfrM regAnsL (by decide)).trans hAL)
            (fun rg hrg => (hfrM rg (by revert rg hrg; decide)).trans (hRegs rg hrg)) (by omega)
        refine ⟨c', hsM.trans hc', hpc', hob', hal', hunp', hq'.trans hqM,
          fun x hx => by rcases Finset.mem_union.1 (htc' hx) with hx1 | hx2; exact htcM hx1; exact Finset.mem_union_right _ hx2,
          by omega, hlp', fun es rs hHon t_f htf => ?_⟩
        have hjEs : j < es.length := by rw [← hHon.cnt_eq]; exact hjLtCnt
        rw [revFindPos_take_succ P (BitCodec.encode ct) es hjEs]
        have hNM := hNoMatch es rs hHon
        cases hCond : (es[j].alive && (es[j].pos.sender == P.other) &&
            decide (BitCodec.encode es[j].ct = BitCodec.encode ct))
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hhon' es rs hHon t_f htf
        · exact absurd hCond hNM
      have hAddrIn : ∀ d < 6, addr + d ∈ Finset.Ico M.scratchCBase M.memTop := fun d hd =>
        Finset.mem_Ico.2 ⟨by dsimp [addr, RefuseParams.transBase]; omega, by dsimp [addr]; omega⟩
      have hpcLP : c.pc = loopPC := hpc
      have finishMiss : ∀ (n : ℕ), n ≤ 16 →
          (runSegSafe M.w loopPC (delivLoopPre20 M loopPC exitPC) n loopPC c.data ∧
           let res := runSeg loopPC (delivLoopPre20 M loopPC exitPC) n loopPC c.data c.touched
           res.1 = loopPC ∧ res.2.1.regs regLoop = j ∧
           res.2.2 ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop) →
          (∀ es rs (hHon : HonestInv M bankSize (qRem + 1) es rs snap),
            ¬ (((es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).alive &&
              ((es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).pos.sender == P.other) &&
              decide (BitCodec.encode (es[j]'(by rw [← hHon.cnt_eq]; exact hjLtCnt)).ct = BitCodec.encode ct)) = true)) →
          LoopGoal := by
        intro n hn ⟨hSafe, h1, h2, h3⟩ hNM
        have hExec := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hLoopPre n c hpcLP hSafe (by omega)
        exact hStepMiss _ hExec h1
          ((runSeg_mem_of_no_store loopPC _ hNoStoreLP n loopPC c.data c.touched).trans hMem) rfl h3
          (by dsimp; omega) h2
          (fun rg hrg => runSeg_regs_of_not_written loopPC _ rg (hNoWrLP rg (by revert rg hrg; decide)) n _ _ _) hNM
      by_cases hAlive : m_sc addr = 1
      · have hSnapAlive : snap.data.mem addr = 1 := (hScHi addr (by dsimp [addr]; omega)).symm.trans hAlive
        have hLV_j := hLoop.live_valid j hjLtCnt hSnapAlive
        by_cases hSend : m_sc (addr + 1) = partyBit P.other
        · by_cases hLenEq : m_sc (addr + 4) = (BitCodec.encode ct).length
          · have hSeg17 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hLoopPre 17 c hpcLP
              (by seg_simp [delivLoopPre20, regLoop, regZ, regO, regS1, regS2, regS3, regCurB, regQLen, regP2,
                hLp, hZ, hO, hS1, hQL, hMem, hNe0, hJ6Eq, hAlive, hSend, hLenEq,
                hFitJ, hFit6, hFitJ6, hFitTB, hFitAddr0, hFitAddr1, hFit4, hFitAddr4, hFitAddr5]) (by omega)
            set res17 := runSeg loopPC (delivLoopPre20 M loopPC exitPC) 17 loopPC c.data c.touched
            let c₂₀ : RAMCfg rRefuse := { c with pc := res17.1, data := res17.2.1, time := c.time + 17, touched := res17.2.2 }
            have hEv17 : c₂₀.pc = loopPC + 20 ∧
                c₂₀.touched = insert (addr + 5) (insert (addr + 4) (insert (addr + 1) (insert addr c.touched))) ∧
                c₂₀.data.regs regLoop = j ∧ c₂₀.data.regs regP2 = m_sc (addr + 5) := by
              dsimp [c₂₀, res17]; seg_simp [delivLoopPre20, regLoop, regZ, regO, regS1, regS2, regS3, regCurB, regQLen, regP2,
                hLp, hZ, hO, hS1, hQL, hMem, hNe0, hJ6Eq, hAlive, hSend, hLenEq]
            obtain ⟨hpc20, htc20, hLp20, hP2_20⟩ := hEv17
            have hMem20Eq : c₂₀.data.mem = m_sc :=
              (runSeg_mem_of_no_store loopPC _ hNoStoreLP 17 loopPC c.data c.touched).trans hMem
            have hKeep20 : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP2, regS2, regS3] →
                c₂₀.data.regs rg = c.data.regs rg :=
              fun rg hrg => runSeg_regs_of_not_written loopPC _ rg (hNoWrLP rg hrg) 17 loopPC c.data c.touched
            have hsTo20 : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₂₀ := by
              simpa [c₂₀, res17] using hSeg17
            have hWR : WordsEqRegs regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO := ⟨by decide, by decide⟩
            have hTg20 := (hKeep20 regTag (by decide)).trans hTg
            have hL1_20 := (hKeep20 regL1 (by decide)).trans hL1
            have hPtrSnap : m_sc (addr + 5) = snap.data.mem (addr + 5) := hScHi (addr + 5) (by dsimp [addr]; omega)
            have hLenSnap : snap.data.mem (addr + 4) = (BitCodec.encode ct).length :=
              (hScHi (addr + 4) (by dsimp [addr]; omega)).symm.trans hLenEq
            have hPtrEnd : m_sc (addr + 5) + wordsFor M.w (BitCodec.encode ct).length ≤ M.memTop := by
              rw [hPtrSnap, ← hLenSnap]; have hHp := hLoop.heap_le; unfold RefuseParams.memTop
              have hSub : (M.q - (qRem + 1)) * (wordsFor M.w M.ctCap + 1) ≤ M.q * (wordsFor M.w M.ctCap + 1) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              have hLV5 := hLV_j.2.2.2; dsimp [addr] at *; omega
            obtain ⟨c₃₂, hsWE, hpc32, hmem32, hres32, hq32, htc32, ht32, hfr32⟩ :=
              wordsEqCode_exec (spec := spec) (w := M.w) (maxTime := maxTime) hWR hWE c₂₀ hpc20
                ((hKeep20 regZ (by decide)).trans hZ) ((hKeep20 regO (by decide)).trans hO)
                (by rw [hL1_20]; exact hB.fit_le_top (by unfold RefuseParams.transBase at hBts; omega))
                (by rw [hTg20, hL1_20]; exact hB.fit_le_top (by unfold RefuseParams.transBase at hBts; omega))
                (by rw [hP2_20, hL1_20]; exact hB.fit_le_top hPtrEnd) (by rw [hL1_20]; dsimp [c₂₀]; omega)
            rw [hMem20Eq] at hres32 hmem32; rw [hTg20, hP2_20, hL1_20] at hres32 htc32; rw [hL1_20] at ht32
            have hsTo32 := hsTo20.trans hsWE
            have hTc32Sub : c₃₂.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop := by
              intro x hx; have hx32 := htc32 hx; simp only [Finset.mem_union] at hx32
              rcases hx32 with (hx20 | hxSc) | hxAr
              · rw [htc20] at hx20; simp only [Finset.mem_insert] at hx20
                rcases hx20 with rfl | rfl | rfl | rfl | hx0
                · exact Finset.mem_union_right _ (hAddrIn 5 (by decide))
                · exact Finset.mem_union_right _ (hAddrIn 4 (by decide))
                · exact Finset.mem_union_right _ (hAddrIn 1 (by decide))
                · exact Finset.mem_union_right _ (hAddrIn 0 (by decide))
                · exact Finset.mem_union_left _ hx0
              · rw [Finset.mem_Ico] at hxSc
                exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxSc.1, by unfold RefuseParams.transBase at hBts; omega⟩)
              · rw [Finset.mem_Ico] at hxAr
                have hGeAr : M.arenaBase ≤ m_sc (addr + 5) := by rw [hPtrSnap]; exact hLV_j.2.2.1
                exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by unfold RefuseParams.transBase at hBts; omega, by omega⟩)
            have hKeep32 : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] →
                c₃₂.data.regs rg = c.data.regs rg := fun rg hrg =>
              (hfr32 rg (by revert rg hrg; decide)).trans (hKeep20 rg (by revert rg hrg; decide))
            have hO32 := (hKeep32 regO (by decide)).trans hO; have hLp32 := (hfr32 regLoop (by decide)).trans hLp20
            set postPC := loopPC + 32
            have hNoStoreP : blkNoStore (delivPost11 M loopPC) = true := by simp [blkNoStore, delivPost11, instrIsStore]
            have hNoWrP : ∀ rg : Fin rRefuse, rg ∉ [regCurB, regP1, regP2, regS2, regS3] →
                blkWritesReg rg (delivPost11 M loopPC) = false := fun rg hrg => by
              simp only [blkWritesReg, delivPost11, instrWritesReg, List.any_cons, List.any_nil,
                Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
              revert rg hrg; decide
            by_cases hWordsEq : ∀ i < wordsFor M.w (BitCodec.encode ct).length,
                m_sc (M.scratchCBase + i) = m_sc (m_sc (addr + 5) + i)
            · have hRes1 : c₃₂.data.regs regP1 = 1 := by rw [hres32]; split_ifs; rfl
              have hSeg10 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPost 10 c₃₂ hpc32
                (by dsimp [postPC]; seg_simp [delivPost11, regP1, regP2, regO, regLoop, regCurB, regS2, regS3,
                  hRes1, hO32, hLp32, hJ6Eq, hFit6, hFitJ6, hFitTB, hFitAddr0, hFit2, hFitAddr2, hFitAddr3,
                  show loopPC + 32 ≤ loopPC + 34 by omega, show loopPC + 34 - (loopPC + 32) = 2 by omega]) (by dsimp [c₂₀] at ht32; omega)
              set res10 := runSeg postPC (delivPost11 M loopPC) 10 postPC c₃₂.data c₃₂.touched
              let c₄₃ : RAMCfg rRefuse := { c₃₂ with pc := res10.1, data := res10.2.1, time := c₃₂.time + 10, touched := res10.2.2 }
              have hEv10 : c₄₃.pc = postPC + 11 ∧ c₄₃.touched = insert (addr + 3) (insert (addr + 2) c₃₂.touched) ∧
                  c₄₃.data.regs regP1 = m_sc (addr + 2) ∧ c₄₃.data.regs regP2 = m_sc (addr + 3) := by
                dsimp [c₄₃, res10, postPC]; seg_simp [delivPost11, regP1, regP2, regO, regLoop, regCurB, regS2, regS3,
                  hRes1, hO32, hLp32, hJ6Eq, hmem32,
                  show loopPC + 32 ≤ loopPC + 34 by omega, show loopPC + 34 - (loopPC + 32) = 2 by omega]
              obtain ⟨hpc43', htc43, hP1_43, hP2_43⟩ := hEv10
              have hpc43 : c₄₃.pc = loopPC + 43 := by omega
              have hMem43Eq : c₄₃.data.mem = m_sc :=
                (runSeg_mem_of_no_store postPC _ hNoStoreP 10 postPC c₃₂.data c₃₂.touched).trans hmem32
              have hKeep43 : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] →
                  c₄₃.data.regs rg = c.data.regs rg := fun rg hrg =>
                (runSeg_regs_of_not_written postPC _ rg (hNoWrP rg (by revert rg hrg; decide)) 10 _ _ _).trans (hKeep32 rg hrg)
              have hCnt43 := (hKeep43 regCnt (by decide)).trans (hRegs regCnt (by decide))
              obtain ⟨cOA, hsOA, hpcOA, hepAOA, hepBOA, hmemOA, hqOA, htcOA, htOA, hfrOA⟩ :=
                onAcceptSubCode_exec (spec := spec) (maxTime := maxTime) M hB hOA P c₄₃ hpc43
                  ((hKeep43 regZ (by decide)).trans hZ) ((hKeep43 regO (by decide)).trans hO)
                  ((hKeep43 regParty (by decide)).trans hPty) (by rw [hCnt43]; exact hCntLe)
                  (by rw [hCnt43]; dsimp [c₄₃]; dsimp [c₂₀] at ht32; omega)
              let cEnd := RAMCfg.mk exitPC cOA.data (cOA.time + 1) cOA.queries cOA.touched
              have hsEnd : ramExec (spec := spec) M.w p maxTime cOA = ramExec (spec := spec) M.w p maxTime cEnd := by
                simpa [cEnd, hpcOA] using exec_jump (spec := spec) cOA (by rw [hpcOA]; exact hpEnd)
                  (by rw [hCnt43] at htOA; dsimp [c₄₃] at htOA; dsimp [c₂₀] at ht32; omega)
              have hS1_43 := (hKeep43 regS1 (by decide)).trans hS1
              rw [hKeep43 regEpA (by decide), hRegs regEpA (by decide), hP1_43] at hepAOA
              rw [hKeep43 regEpB (by decide), hRegs regEpB (by decide), hP1_43] at hepBOA
              rw [hS1_43, hP1_43, hP2_43, hCnt43, hMem43Eq] at hmemOA; rw [hCnt43] at htcOA htOA
              have hKeepEnd : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
                  cEnd.data.regs rg = snap.data.regs rg := fun rg hrg =>
                (hfrOA rg (by revert rg hrg; decide)).trans ((hKeep43 rg (by revert rg hrg; decide)).trans (hRegs rg (by revert rg hrg; decide)))
              have hUnpEnd : unpackWords M.w cEnd.data.mem M.outBufBase outBits.length = outBits := by
                have hWF_o := wordsFor_mono M.w hoLen
                refine (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_).trans hScUnp
                change cOA.data.mem (M.outBufBase + i) = m_sc (M.outBufBase + i); rw [hmemOA]
                exact killMatching_preserve_nonFlag M _ _ _ _ m_sc _ fun l _ hEq => by
                  dsimp [RefuseParams.transBase, RefuseParams.scratchCBase] at hEq; omega
              have hEp2Lt : m_sc (addr + 2) < 2 ^ M.w := by rw [hScHi (addr + 2) (by dsimp [addr]; omega)]; exact hLV_j.1
              refine ⟨cEnd, hsTo32.trans ((by simpa [c₄₃, res10] using hSeg10 : ramExec (spec := spec) M.w p maxTime c₃₂ = _).trans (hsOA.trans hsEnd)), rfl,
                (hfrOA regOutB (by decide)).trans ((hKeep43 regOutB (by decide)).trans hOB),
                (hfrOA regAnsL (by decide)).trans ((hKeep43 regAnsL (by decide)).trans hAL),
                hUnpEnd, hqOA.trans hq32,
                fun x hx => by
                  rcases Finset.mem_union.1 (htcOA hx) with hx43 | hxTr
                  · rw [htc43] at hx43; simp only [Finset.mem_insert] at hx43
                    rcases hx43 with rfl | rfl | hx32
                    · exact Finset.mem_union_right _ (hAddrIn 3 (by decide))
                    · exact Finset.mem_union_right _ (hAddrIn 2 (by decide))
                    · exact hTc32Sub hx32
                  · rw [Finset.mem_Ico] at hxTr
                    exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by unfold RefuseParams.transBase at hxTr; omega, by omega⟩),
                by dsimp [cEnd]; dsimp [c₄₃] at htOA; dsimp [c₂₀] at ht32; omega,
                fun t_f htf => onAccept_preserves_loopInv hLoop P (partyBit P.other)
                  (m_sc (addr + 2)) (m_sc (addr + 3)) hEp2Lt m_sc hScHi cEnd.data t_f hepAOA hepBOA hKeepEnd hmemOA htf,
                fun es rs hHon t_f htf => ?_⟩
              have hjEs : j < es.length := by rw [← hHon.cnt_eq]; exact hjLtCnt
              have hTj := hHon.table_eq j hjEs; dsimp only at hTj
              have hAlTrue : es[j].alive = true := by
                have hA := hTj.2.1; rw [← hScHi addr (by dsimp [addr]; omega), hAlive] at hA
                cases h : es[j].alive; (rw [h] at hA; simp at hA); rfl
              have hSendEq : es[j].pos.sender = P.other := by
                have hS := hTj.2.2.1; rw [← hScHi (addr + 1) (by dsimp [addr]; omega), hSend] at hS
                exact partyBit_inj.1 hS.symm
              have hEpEq : m_sc (addr + 2) = es[j].pos.epoch := (hScHi (addr + 2) (by dsimp [addr]; omega)).trans hTj.2.2.2.1
              have hIxEq : m_sc (addr + 3) = es[j].pos.idx := (hScHi (addr + 3) (by dsimp [addr]; omega)).trans hTj.2.2.2.2.1
              obtain ⟨_, hL4, _, _, hWdsJ⟩ := hTj.2.2.2.2.2 hAlTrue
              have hLenCtJ : (BitCodec.encode es[j].ct).length = (BitCodec.encode ct).length := by rw [← hL4, ← hLenSnap]
              have hPackEq : packBits M.w (BitCodec.encode es[j].ct) = packBits M.w (BitCodec.encode ct) := by
                refine List.ext_getElem (by rw [packBits_length hB.hw_pos, packBits_length hB.hw_pos, hLenCtJ]) fun i h1 h2 => ?_
                have hiW : i < wordsFor M.w (BitCodec.encode ct).length := by rwa [packBits_length hB.hw_pos] at h2
                have hEqM := hWordsEq i hiW
                rw [hPtrSnap, hScHi (snap.data.mem (addr + 5) + i) (by
                  have hAr := (hTj.2.2.2.2.2 hAlTrue).2.2.1; dsimp [addr]; omega)] at hEqM
                exact (hWdsJ hB.hw_pos i (by rwa [hLenCtJ])).symm.trans (hEqM.symm.trans (hScWords hB.hw_pos i hiW))
              have hCtBitsEq := (packBits_eq_iff hB.hw_pos hLenCtJ).1 hPackEq
              rw [revFindPos_take_succ P (BitCodec.encode ct) es hjEs]
              simp only [show (es[j].alive && (es[j].pos.sender == P.other) &&
                decide (BitCodec.encode es[j].ct = BitCodec.encode ct)) = true by simp [hAlTrue, hSendEq, hCtBitsEq], ↓reduceIte]
              have hPosEta : (⟨P.other, es[j].pos.epoch, es[j].pos.idx⟩ : Pos) = es[j].pos := by
                cases hP : es[j].pos with | mk s0 e0 i0 => simp [show s0 = P.other by simpa [hP] using hSendEq]
              rw [hEpEq] at hepAOA hepBOA hmemOA; rw [hIxEq] at hmemOA
              have hHonRes := onAccept_preserves_honestInv hB hHon P ⟨P.other, es[j].pos.epoch, es[j].pos.idx⟩
                (by dsimp; have := hTj.1; omega) m_sc hScHi cEnd.data t_f hepAOA hepBOA hKeepEnd hmemOA htf
              rw [hPosEta] at hHonRes; exact ⟨_, hHonRes⟩
            · have hRes0 : c₃₂.data.regs regP1 = 0 := by rw [hres32]; split_ifs; rfl
              have hSeg2 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPost 2 c₃₂ hpc32
                (by seg_simp [delivPost11, regP1, regO, hRes0, hO32]) (by dsimp [c₂₀] at ht32; omega)
              have hEv2 : (runSeg postPC (delivPost11 M loopPC) 2 postPC c₃₂.data c₃₂.touched).1 = loopPC ∧
                  (runSeg postPC (delivPost11 M loopPC) 2 postPC c₃₂.data c₃₂.touched).2.2 = c₃₂.touched := by
                dsimp [postPC]; seg_simp [delivPost11, regP1, regO, hRes0, hO32]
              refine hStepMiss _ (hsTo32.trans hSeg2) hEv2.1
                ((runSeg_mem_of_no_store postPC _ hNoStoreP 2 postPC c₃₂.data c₃₂.touched).trans hmem32) hq32
                (by dsimp only; rw [hEv2.2]; exact hTc32Sub) (by dsimp; dsimp [c₂₀] at ht32; omega)
                ((runSeg_regs_of_not_written postPC _ regLoop (hNoWrP regLoop (by decide)) 2 _ _ _).trans hLp32)
                (fun rg hrg => (runSeg_regs_of_not_written postPC _ rg (hNoWrP rg (by revert rg hrg; decide)) 2 _ _ _).trans (hKeep32 rg hrg))
                (fun es rs hHon hCond => ?_)
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
              have hTj := hHon.table_eq j (by rw [← hHon.cnt_eq]; exact hjLtCnt); dsimp only at hTj
              obtain ⟨_, _, hAr, _, hWdsJ⟩ := hTj.2.2.2.2.2 hCond.1.1
              apply hWordsEq; intro i hi
              rw [hScWords hB.hw_pos i hi, hPtrSnap, hScHi _ (by dsimp [addr] at hAr ⊢; omega)]
              simpa [hCond.2] using (hWdsJ hB.hw_pos i (by rwa [hCond.2])).symm
          · refine finishMiss 16 (by decide) ?_ (fun es rs hHon hCond => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
              have hTj := hHon.table_eq j (by rw [← hHon.cnt_eq]; exact hjLtCnt); dsimp only at hTj
              apply hLenEq; rw [hScHi (addr + 4) (by dsimp [addr]; omega), (hTj.2.2.2.2.2 hCond.1.1).2.1, hCond.2])
            seg_simp [delivLoopPre20, regLoop, regZ, regO, regS1, regS2, regS3, regCurB, regQLen,
              hLp, hZ, hO, hS1, hQL, hMem, hNe0, hJ6Eq, hAlive, hSend, hLenEq,
              hFitJ, hFit6, hFitJ6, hFitTB, hFitAddr0, hFitAddr1, hFit4, hFitAddr4]
            intro x hx; simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | rfl | hx0
            · exact Finset.mem_union_right _ (hAddrIn 4 (by decide))
            · exact Finset.mem_union_right _ (hAddrIn 1 (by decide))
            · exact Finset.mem_union_right _ (hAddrIn 0 (by decide))
            · exact Finset.mem_union_left _ hx0
        · refine finishMiss 12 (by decide) ?_ (fun es rs hHon hCond => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            have hTj := hHon.table_eq j (by rw [← hHon.cnt_eq]; exact hjLtCnt); dsimp only at hTj
            apply hSend; rw [hScHi (addr + 1) (by dsimp [addr]; omega), hTj.2.2.1, hCond.1.2])
          seg_simp [delivLoopPre20, regLoop, regZ, regO, regS1, regS2, regS3, regCurB,
            hLp, hZ, hO, hS1, hMem, hNe0, hJ6Eq, hAlive, hSend,
            hFitJ, hFit6, hFitJ6, hFitTB, hFitAddr0, hFitAddr1]
          intro x hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx0
          · exact Finset.mem_union_right _ (hAddrIn 1 (by decide))
          · exact Finset.mem_union_right _ (hAddrIn 0 (by decide))
          · exact Finset.mem_union_left _ hx0
      · refine finishMiss 9 (by decide) ?_ (fun es rs hHon hCond => by
          simp only [Bool.and_eq_true] at hCond
          have hTj := hHon.table_eq j (by rw [← hHon.cnt_eq]; exact hjLtCnt); dsimp only at hTj
          apply hAlive; rw [hScHi addr (by dsimp [addr]; omega), hTj.2.1, hCond.1.1]; rfl)
        seg_simp [delivLoopPre20, regLoop, regZ, regO, regS2, regCurB,
          hLp, hZ, hO, hMem, hNe0, hJ6Eq, hAlive, hFitJ, hFit6, hFitJ6, hFitTB, hFitAddr0]
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx0
        · exact Finset.mem_union_right _ (hAddrIn 0 (by decide))
        · exact Finset.mem_union_left _ hx0

theorem deliverLookupCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (deliverLookupCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (ans : Option (RecvResult (Plain ℓ)))
    (outBits : List Bool)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (hqFit : (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length ≤ M.n)
    (m_mid : ℕ → ℕ)
    (hMidIn : unpackWords M.w m_mid 1
        (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length =
      BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain))
    (hMidHi : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hQL : c.data.regs regQLen =
      (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪
        Finset.Ico M.outBufBase M.memTop ∧
      c'.time ≤ c.time + (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with
             | some (.accepted _ _ _) => rs.onDeliver P ct
             | _ => rs)
            ⟨c'.data, t_f⟩) := by
  have hw := hB.w_ge; have hBts := hB.bases_lt; have hBitsFit := hB.bits_fit
  obtain ⟨hPre13, hSl, hMid9, _, _, _, _, _⟩ := deliverLookupCode_subprogs hProg
  have hZ : c.data.regs regZ = 0 := (hRegs regZ (by decide)).trans hLoop.z_eq
  have hO : c.data.regs regO = 1 := (hRegs regO (by decide)).trans hLoop.o_eq
  have hW : c.data.regs regWidth = M.w := (hRegs regWidth (by decide)).trans hLoop.w_eq
  have hCntLe : snap.data.regs regCnt ≤ M.q := by have := hLoop.cnt_le; omega
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits := by
    rw [hMem]; exact unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMidHi a ha
  have hEncQ := encode_sess_deliver (ℓ := ℓ) P ct
  have hQLLen : (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length =
      4 + (BitCodec.encode ct).length := by rw [hEncQ]; simp; omega
  have hNoStore13 : blkNoStore (delivPre13 M basePC exitPC) = true := by
    simp [blkNoStore, delivPre13, instrIsStore]
  have hNoWr13 : ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regCurB, regS1, regS2] →
      blkWritesReg rg (delivPre13 M basePC exitPC) = false := fun rg hrg => by
    simp only [blkWritesReg, delivPre13, recvTagCheck7, instrWritesReg, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    revert rg hrg; decide
  have hEarlyCase : (ans = none ∨ ans = some .rejected) →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = exitPC ∧ c'.data.regs regOutB = M.outBufBase ∧ c'.data.regs regAnsL = outBits.length ∧
        unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧ c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪ Finset.Ico M.outBufBase M.memTop ∧
        c'.time ≤ c.time + (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48) ∧
        (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es'
              (match ans with | some (.accepted _ _ _) => rs.onDeliver P ct | _ => rs)
              ⟨c'.data, t_f⟩) := fun hE => by
    obtain ⟨c', hs, hpc', hmem', hq', htc', ht', hfr'⟩ :=
      recvTagCheck7_exec_early (spec := spec) (maxTime := maxTime) M hB (progAt_append_left hPre13)
        ans outBits hE hOutAns m_mid c hpc hOB hAL hMem (by omega)
    have hKeep : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
        c'.data.regs rg = snap.data.regs rg := fun rg hrg => (hfr' rg (by revert rg hrg; decide)).trans (hRegs rg hrg)
    refine ⟨c', hs, hpc', (hfr' regOutB (by decide)).trans hOB, (hfr' regAnsL (by decide)).trans hAL,
      by rw [hmem']; exact hUnpC, hq', fun x hx => ?_, by omega,
      fun t_f htf => loopInv_step_noop hLoop _ t_f hKeep (fun a ha => (congrFun hmem' a).trans (hMemHiC a ha)) htf,
      fun es rs hHon t_f htf => ?_⟩
    · rcases Finset.mem_insert.1 (htc' hx) with rfl | hx0
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0)
    · rcases hE with rfl | rfl <;>
        exact ⟨es, honestInv_step_noop hHon _ t_f hKeep (fun a ha => (congrFun hmem' a).trans (hMemHiC a ha)) htf⟩
  rcases ans with _ | ⟨_ | ⟨t', i', msg⟩⟩
  · exact hEarlyCase (Or.inl rfl)
  · exact hEarlyCase (Or.inr rfl)
  · have hOutEq := hOutAns.trans (encode_opt_recv_accepted t' i' msg)
    have hGe2 : 2 ≤ outBits.length := by rw [hOutEq]; simp
    have hNotLt2 : ¬ (outBits.length < 2) := by omega
    let ctLen := (BitCodec.encode ct).length
    have hQL4 : c.data.regs regQLen = 4 + ctLen := hQL.trans hQLLen
    have hNotLt4 : ¬ (4 + ctLen < 4) := by omega
    have hSub4 : 4 + ctLen - 4 = ctLen := by omega
    let w0 := c.data.mem M.outBufBase
    have hw0_eq3 : w0 &&& 3 = 3 := by
      rw [and_three_eq_three_iff]
      have htb0 : w0.testBit 0 = outBits[0]'(by omega) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by omega) (by omega)
      have htb1 : w0.testBit 1 = outBits[1]'(by omega) := by
        dsimp [w0]; rw [hMem]; exact mem_base_testBit_eq hB.hw_pos m_mid outBits (by omega) (by omega)
      rw [htb0, htb1]; simp [hOutEq]
    have hFit2 := hB.fit_const (by decide : 2 ≤ 16); have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
    have hFit4 := hB.fit_const (by decide : 4 ≤ 16)
    have hFitCap : Fits M.w M.ctCap := by unfold Fits; omega
    have hFitSC : Fits M.w M.scratchCBase := hB.fit_le_top (le_of_lt hBts.2.2.2.2.2.1)
    have hFitCBL : Fits M.w ctLen := by rw [hQLLen] at hqFit; unfold Fits; omega
    by_cases hOver : M.ctCap < ctLen
    · have hSeg := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPre13 11 c hpc
        (by seg_simp [delivPre13, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regQLen, regS1, regS2, regP2, regCurB,
          hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4, show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3, hOver,
          hFit2, hFit3, hFit4, hFitCBL, hFitCap]) (by omega)
      have hEv11 : (runSeg basePC (delivPre13 M basePC exitPC) 11 basePC c.data c.touched).1 = exitPC ∧
          (runSeg basePC (delivPre13 M basePC exitPC) 11 basePC c.data c.touched).2.2 = insert M.outBufBase c.touched := by
        seg_simp [delivPre13, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regQLen, regS1, regS2, regP2, regCurB,
          hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4, show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3, hOver]
      have hMem11 : (runSeg basePC (delivPre13 M basePC exitPC) 11 basePC c.data c.touched).2.1.mem = c.data.mem :=
        runSeg_mem_of_no_store basePC _ hNoStore13 11 basePC c.data c.touched
      have hKeep11 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
          (runSeg basePC (delivPre13 M basePC exitPC) 11 basePC c.data c.touched).2.1.regs rg = snap.data.regs rg :=
        fun rg hrg => (runSeg_regs_of_not_written basePC _ rg (hNoWr13 rg (by revert rg hrg; decide)) 11 _ _ _).trans (hRegs rg hrg)
      refine ⟨_, hSeg, hEv11.1,
        (runSeg_regs_of_not_written basePC _ regOutB (hNoWr13 regOutB (by decide)) 11 _ _ _).trans hOB,
        (runSeg_regs_of_not_written basePC _ regAnsL (hNoWr13 regAnsL (by decide)) 11 _ _ _).trans hAL,
        by rw [hMem11]; exact hUnpC, rfl,
        fun x hx => by
          rw [hEv11.2] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0),
        by dsimp; omega,
        fun t_f htf => loopInv_step_noop hLoop _ t_f hKeep11 (fun a ha => (congrFun hMem11 a).trans (hMemHiC a ha)) htf,
        fun es rs hHon t_f htf => ?_⟩
      have hFindNone : revFindPos P (BitCodec.encode ct) es = none := by
        suffices ∀ k ≤ es.length, revFindPos P (BitCodec.encode ct) (es.take k) = none by
          simpa [List.take_length] using this es.length le_rfl
        intro k hk; induction k with
        | zero => rfl
        | succ k' ih =>
            rw [revFindPos_take_succ P (BitCodec.encode ct) es (by omega), ih (by omega)]
            cases hAl : es[k'].alive
            · simp
            · have hNe : BitCodec.encode es[k'].ct ≠ BitCodec.encode ct := fun hEqB => by
                have hCp := (hHon.table_eq k' (by omega)).2.2.2.2.2 hAl |>.1; rw [hEqB] at hCp; omega
              simp [hNe]
      have hOnDel : rs.onDeliver P ct = rs := by
        unfold RefuseState.onDeliver; rw [← hHon.trans_eq]
        have hMap := revFindPos_eq_find P ct es; rw [hFindNone] at hMap
        rcases hF : (recsToTrans es).find? (fun pc => pc.1.sender == P.other && decide (pc.2 = ct)) with _ | ⟨pos, _⟩
        · simp [hF]
        · rw [hF] at hMap; simp at hMap
      rw [hOnDel]
      exact ⟨es, honestInv_step_noop hHon _ t_f hKeep11 (fun a ha => (congrFun hMem11 a).trans (hMemHiC a ha)) htf⟩
    · have hCapLe : ctLen ≤ M.ctCap := Nat.le_of_not_lt hOver
      have hSeg12 := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hPre13 12 c hpc
        (by seg_simp [delivPre13, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regQLen, regS1, regS2, regP1, regP2, regCurB,
          hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4, show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3, hOver,
          hFit2, hFit3, hFit4, hFitCBL, hFitCap, hFitSC]) (by omega)
      set res12 := runSeg basePC (delivPre13 M basePC exitPC) 12 basePC c.data c.touched
      let c₁₃ : RAMCfg rRefuse := { c with pc := res12.1, data := res12.2.1, time := c.time + 12, touched := res12.2.2 }
      have hEv12 : c₁₃.pc = basePC + 13 ∧ c₁₃.touched = insert M.outBufBase c.touched ∧
          c₁₃.data.regs regP2 = 4 ∧ c₁₃.data.regs regCurB = ctLen ∧ c₁₃.data.regs regP1 = M.scratchCBase := by
        dsimp [c₁₃, res12]; seg_simp [delivPre13, recvTagCheck7, List.cons_append, List.nil_append, regAnsL, regOutB, regQLen, regS1, regS2, regP1, regP2, regCurB,
          hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4, show c.data.mem M.outBufBase = w0 from rfl, hw0_eq3, hOver]
      obtain ⟨hpc13, hTch13, hP2_13, hCB13, hP1_13⟩ := hEv12
      have hMem13 : c₁₃.data.mem = c.data.mem := runSeg_mem_of_no_store basePC _ hNoStore13 12 basePC c.data c.touched
      have hKeep13 : ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regCurB, regS1, regS2] →
          c₁₃.data.regs rg = c.data.regs rg :=
        fun rg hrg => runSeg_regs_of_not_written basePC _ rg (hNoWr13 rg hrg) 12 basePC c.data c.touched
      have hBR : BitSliceRegs regO regP2 regCurB regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3 :=
        ⟨by decide, by decide⟩
      have hO13 := (hKeep13 regO (by decide)).trans hO; have hZ13 := (hKeep13 regZ (by decide)).trans hZ
      have hW13 := (hKeep13 regWidth (by decide)).trans hW
      have hWF_in : wordsFor M.w (4 + ctLen) ≤ wordsFor M.w M.n := by rw [← hQLLen]; exact wordsFor_mono M.w hqFit
      have hWF_ct : wordsFor M.w ctLen ≤ wordsFor M.w M.ctCap := wordsFor_mono M.w hCapLe
      obtain ⟨c₃₇, hsSl, hpc37, _, hMem37, hq37, htc37, ht37, hfr37⟩ :=
        bitSlicePackCode_exec (spec := spec) (maxTime := maxTime) hB.hw_pos hBR hSl c₁₃ hpc13 hZ13 hO13 hW13
          (Or.inl (by rw [hO13, hP2_13, hCB13, hP1_13]
                      dsimp [RefuseParams.scratchCBase, RefuseParams.outBufBase, RefuseParams.pairBufBase,
                        RefuseParams.qBufBase, RefuseParams.inEnd]; omega))
          (by rw [hP2_13, hCB13]; rw [hQLLen] at hqFit; unfold Fits; omega)
          (by rw [hO13, hP2_13, hCB13]; exact hB.fit_le_top (by unfold RefuseParams.inEnd at hBts; omega))
          (by rw [hCB13]; exact hFitCBL)
          (by rw [hP1_13, hCB13]; exact hB.fit_le_top (by unfold RefuseParams.transBase at hBts; omega))
          (by rw [hCB13]; dsimp [c₁₃]; omega)
      have hSliceCt : (unpackWords M.w c₁₃.data.mem (c₁₃.data.regs regO)
          (c₁₃.data.regs regP2 + c₁₃.data.regs regCurB)).drop (c₁₃.data.regs regP2) = BitCodec.encode ct := by
        rw [hMem13, hO13, hP2_13, hCB13, ← hQLLen]
        have hCon : unpackWords M.w c.data.mem 1 (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length =
            unpackWords M.w m_mid 1 (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length := by
          refine unpackWords_congr M.w 1 _ fun i hi => ?_
          have hiN : i < wordsFor M.w M.n := lt_of_lt_of_le hi (wordsFor_mono M.w hqFit)
          rw [hMem]; exact writeWords_out _ _ _ _ (Or.inl (by
            dsimp [RefuseParams.outBufBase, RefuseParams.pairBufBase, RefuseParams.qBufBase, RefuseParams.inEnd]; omega))
        rw [hCon, hMidIn, hEncQ]; rfl
      rw [hSliceCt, hP1_13, hMem13] at hMem37; rw [hO13, hP2_13, hCB13, hP1_13] at htc37; rw [hCB13] at ht37
      let m_sc := writeWords c.data.mem M.scratchCBase (packBits M.w (BitCodec.encode ct))
      have hScHi : ∀ a, M.transBase ≤ a → m_sc a = snap.data.mem a := fun a ha => by
        dsimp [m_sc]; rw [writeWords_out _ _ _ _ (Or.inr (by
          rw [packBits_length hB.hw_pos]; dsimp [ctLen] at hWF_ct; dsimp [RefuseParams.transBase] at ha; omega))]
        exact hMemHiC a ha
      have hScUnp : unpackWords M.w m_sc M.outBufBase outBits.length = outBits := by
        refine (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => ?_).trans hUnpC
        dsimp [m_sc]; exact writeWords_out _ _ _ _ (Or.inl (by have := wordsFor_mono M.w hoLen; dsimp [RefuseParams.scratchCBase]; omega))
      have hScWords : ∀ (hw0 : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode ct).length),
          m_sc (M.scratchCBase + i) = (packBits M.w (BitCodec.encode ct))[i]'(by rw [packBits_length hw0]; exact hi) :=
        fun hw0 i hi => writeWords_in c.data.mem M.scratchCBase (packBits M.w (BitCodec.encode ct)) i
          (by rw [packBits_length hw0]; exact hi)
      have hKeep37 : ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regCurB, regL1, regLoop, regS1, regS2, regS3] →
          c₃₇.data.regs rg = c.data.regs rg := fun rg hrg =>
        (hfr37 rg (by revert rg hrg; decide)).trans (hKeep13 rg (by revert rg hrg; decide))
      have hCB37 := (hfr37 regCurB (by decide)).trans hCB13; have hP1_37 := (hfr37 regP1 (by decide)).trans hP1_13
      have hZ37 := (hKeep37 regZ (by decide)).trans hZ; have hO37 := (hKeep37 regO (by decide)).trans hO
      have hW37 := (hKeep37 regWidth (by decide)).trans hW; have hPty37 := (hKeep37 regParty (by decide)).trans hPty
      have hCnt37 := (hKeep37 regCnt (by decide)).trans (hRegs regCnt (by decide))
      set midPC := basePC + 37
      have hNoStoreM9 : blkNoStore (delivMid9 basePC) = true := by simp [blkNoStore, delivMid9, instrIsStore]
      have hNoMemM9 : blkNoMem (delivMid9 basePC) = true := by simp [blkNoMem, delivMid9, instrTouchesMem]
      have hNoWrM9 : ∀ rg : Fin rRefuse, rg ∉ [regQLen, regTag, regL1, regS1, regLoop] →
          blkWritesReg rg (delivMid9 basePC) = false := fun rg hrg => by
        simp only [blkWritesReg, delivMid9, instrWritesReg, List.any_cons, List.any_nil,
          Bool.or_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        revert rg hrg; decide
      have hFit0 := hB.fit_const (by decide : 0 ≤ 16)
      have hFitPO : Fits M.w (partyBit P.other) := hB.fit_const (le_of_lt (lt_trans (partyBit_lt_two P.other) (by decide)))
      have hPartySub : 1 - partyBit P = partyBit P.other := by cases P <;> decide
      let Goal46 : Prop := ∃ c₄₆ : RAMCfg rRefuse,
          ramExec (spec := spec) M.w p maxTime c₃₇ = ramExec (spec := spec) M.w p maxTime c₄₆ ∧
          c₄₆.pc = basePC + 46 ∧ c₄₆.data.mem = m_sc ∧ c₄₆.queries = c₃₇.queries ∧
          c₄₆.touched = c₃₇.touched ∧ c₄₆.time ≤ c₃₇.time + 9 ∧
          c₄₆.data.regs regLoop = snap.data.regs regCnt ∧ c₄₆.data.regs regQLen = ctLen ∧
          c₄₆.data.regs regTag = M.scratchCBase ∧ c₄₆.data.regs regL1 = wordsFor M.w ctLen ∧
          c₄₆.data.regs regS1 = partyBit P.other ∧
          ∀ rg : Fin rRefuse, rg ∉ [regQLen, regTag, regL1, regS1, regLoop] → c₄₆.data.regs rg = c₃₇.data.regs rg
      have hAt46 : Goal46 := by
        have finishM9 : ∀ (n : ℕ), n ≤ 9 →
            (runSegSafe M.w midPC (delivMid9 basePC) n midPC c₃₇.data ∧
             let res := runSeg midPC (delivMid9 basePC) n midPC c₃₇.data c₃₇.touched
             res.1 = midPC + 9 ∧ res.2.1.regs regLoop = snap.data.regs regCnt ∧
             res.2.1.regs regQLen = ctLen ∧ res.2.1.regs regTag = M.scratchCBase ∧
             res.2.1.regs regL1 = wordsFor M.w ctLen ∧ res.2.1.regs regS1 = partyBit P.other) → Goal46 := by
          intro n hn ⟨hSafe, h1, h2, h3, h4, h5, h6⟩
          have hExec := ramExec_runSeg_at (spec := spec) (w := M.w) (maxTime := maxTime) hMid9 n c₃₇ hpc37 hSafe
            (by dsimp [c₁₃] at ht37; omega)
          exact ⟨_, hExec, by omega,
            (runSeg_mem_of_no_store midPC _ hNoStoreM9 n midPC c₃₇.data c₃₇.touched).trans hMem37, rfl,
            runSeg_touched_of_no_mem midPC _ hNoMemM9 n midPC c₃₇.data c₃₇.touched, by dsimp; omega,
            h2, h3, h4, h5, h6,
            fun rg hrg => runSeg_regs_of_not_written midPC _ rg (hNoWrM9 rg hrg) n midPC c₃₇.data c₃₇.touched⟩
        by_cases hCt0 : ctLen = 0
        · have hw0 := wordsFor_zero_eq hB.hw_pos
          exact finishM9 6 (by decide) (by
            dsimp [midPC]; seg_simp [delivMid9, regQLen, regTag, regL1, regS1, regLoop, regCurB, regP1,
              regZ, regO, regParty, regCnt, hCB37, hP1_37, hZ37, hO37, hPty37, hCnt37, hCt0, hw0,
              hFit0, hFitPO, hPartySub,
              show basePC + 37 ≤ basePC + 44 by omega, show basePC + 44 - (basePC + 37) = 7 by omega])
        · have hwPosEq := wordsFor_pos_eq hB.hw_pos (Nat.pos_of_ne_zero hCt0)
          have hFitCm1 : Fits M.w (ctLen - 1) := by unfold Fits at hFitCBL ⊢; omega
          have hFitDiv : Fits M.w ((ctLen - 1) / M.w) := lt_of_le_of_lt (Nat.div_le_self _ _) hFitCm1
          have hFitWF : Fits M.w ((ctLen - 1) / M.w + 1) := by
            unfold Fits at hFitCBL ⊢; have := Nat.div_le_self (ctLen - 1) M.w; omega
          exact finishM9 9 (by decide) (by
            dsimp [midPC]; seg_simp [delivMid9, regQLen, regTag, regL1, regS1, regLoop, regCurB, regP1,
              regZ, regO, regWidth, regParty, regCnt, hCB37, hP1_37, hZ37, hO37, hW37, hPty37, hCnt37,
              hCt0, hwPosEq, hFit0, hFitCm1, hFitDiv, hFitWF, hFitPO, hPartySub])
      obtain ⟨c₄₆, hs37_46, hpc46, hmem46, hq46, htc46, ht46, hLp46, hQL46, hTg46, hL1_46, hS1_46, hfr46⟩ := hAt46
      have hLoopTimeLe : snap.data.regs regCnt * (24 + 8 * wordsFor M.w M.ctCap) ≤ M.q * (24 + 8 * wordsFor M.w M.ctCap) :=
        Nat.mul_le_mul_right _ hCntLe
      have hQM44 : M.q * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q ≤ M.q * (44 + 8 * wordsFor M.w M.ctCap) := by
        have : M.q * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q = M.q * (43 + 8 * wordsFor M.w M.ctCap) := by
          rw [Nat.mul_comm 19 M.q, ← Nat.mul_add]; congr 1; omega
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨c', hc', hpc', hob', hal', hunp', hq', htc', ht', hlp', hhon'⟩ :=
        deliverLookupCode_loop (spec := spec) (maxTime := maxTime) M hB hProg snap hLoop
          P ct outBits hoLen hCapLe m_sc hScHi hScUnp hScWords (snap.data.regs regCnt) c₄₆
          le_rfl hpc46 hmem46 hLp46 hQL46 hTg46 hL1_46 hS1_46
          ((hfr46 regParty (by decide)).trans hPty37)
          ((hfr46 regOutB (by decide)).trans ((hKeep37 regOutB (by decide)).trans hOB))
          ((hfr46 regAnsL (by decide)).trans ((hKeep37 regAnsL (by decide)).trans hAL))
          (fun rg hrg => (hfr46 rg (by revert rg hrg; decide)).trans ((hKeep37 rg (by revert rg hrg; decide)).trans (hRegs rg hrg)))
          (by dsimp [c₁₃] at ht37; omega)
      refine ⟨c', (by simpa [c₁₃, res12] using hSeg12 : ramExec (spec := spec) M.w p maxTime c = _).trans
        (hsSl.trans (hs37_46.trans hc')), hpc', hob', hal', hunp', hq'.trans (hq46.trans hq37),
        fun x hx => by
          rcases Finset.mem_union.1 (htc' hx) with hx46 | hxScTop
          · rw [htc46] at hx46; have hx37 := htc37 hx46; simp only [Finset.mem_union] at hx37
            rcases hx37 with (hx13 | hxIn) | hxSc
            · rw [hTch13] at hx13; rcases Finset.mem_insert.1 hx13 with rfl | hx0
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0)
            · rw [Finset.mem_Ico] at hxIn; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hxIn.1, by omega⟩))
            · rw [Finset.mem_Ico] at hxSc
              exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by dsimp [RefuseParams.scratchCBase] at hxSc; omega, by unfold RefuseParams.transBase at hBts; omega⟩)
          · rw [Finset.mem_Ico] at hxScTop
            exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by dsimp [RefuseParams.scratchCBase] at hxScTop; omega, hxScTop.2⟩),
        by dsimp [c₁₃] at ht37; omega, hlp',
        fun es rs hHon t_f htf => ?_⟩
      obtain ⟨es', hHon'⟩ := hhon' es rs hHon t_f htf
      rw [hHon.cnt_eq, List.take_length, revFindPos_eq_find] at hHon'
      unfold RefuseState.onDeliver; rw [← hHon.trans_eq]
      rcases hF : (recsToTrans es).find? (fun pc => pc.1.sender == P.other && decide (pc.2 = ct)) with _ | ⟨pos, _⟩ <;>
        (simp only [hF, Option.map] at hHon' ⊢; exact ⟨es', hHon'⟩)

end TransducerSubblocks

/-! ## §4. Full `handleProg` assembly, `RAMPhaseHaltsStepAt`, and `RAMPhaseCanonQueriesWhere` -/

section HandlePhase

/-- Pure state transition of `RefuseB0.refuseCorrB0Impl` on a forwarded `SessG ℓ` query/answer. -/
@[expose] def refuseStepState {ℓ : ℕ} :
    (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → RefuseState Bytes → RefuseState Bytes
  | .inl (.inl (.inl (.inl (P, _, _)))), some ct, rs => rs.onSend P ct
  | .inl (.inl (.inl (.inr (P, _, _, _)))), some ct, rs => rs.onSend P ct
  | .inl (.inl (.inr (P, ct))), some (.accepted _ _ _), rs => rs.onDeliver P ct
  | .inl (.inr (P, _)), some (.accepted t' i' _), rs => rs.onAccept P ⟨P.other, t', i'⟩
  | _, _, rs => rs

theorem decR_gameOf_sessG_encode {ℓ : ℕ} (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    (gameOf (SessG ℓ)).decR gq (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans) =
      ans := by
  have hDec := lawful_sessG_range gq ans []
  rw [List.append_nil] at hDec
  unfold gameOf nativeGameCodecR nativeGameCodec WireCodec.decodeOut nativeWire
  dsimp only
  rw [hDec]

theorem decR_gameOf_sessG_corr_false {ℓ : ℕ} (P : Party) :
    (gameOf (SessG ℓ)).decR (.inr P) [false] = (none : Option (GhostState Bytes)) :=
  decR_gameOf_sessG_encode (ℓ := ℓ) (.inr P) none

theorem shortAns_inr_sessG_len {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {bPrim : Prim.Domain → ℕ} {nAns : ℕ}
    {gq : (SessG ℓ).Domain} {ans : (SessG ℓ).Range gq}
    (h : ShortAnsAt (Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => nAns)) (.inr gq) ans) :
    (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans).length ≤ nAns := by
  unfold ShortAnsAt ansBudgetSum at h
  dsimp only at h
  rw [encode_prim_sessG_inr, List.length_append, List.length_cons] at h
  have hDom : (BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain)).length =
      (BitCodec.encode gq).length + 1 := by
    change (true :: BitCodec.encode gq).length = _
    simp
  omega

theorem shortAnsNonemptyAt_prim_sessG {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ nAns : ℕ} {bPrim : Prim.Domain → ℕ}
    (hPrim : ShortAnsNonemptyAt Prim bPrim) (hnAns : 1 ≤ nAns) :
    ShortAnsNonemptyAt (Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => nAns))
  | .inl pq => by
      obtain ⟨a, ha⟩ := hPrim pq
      refine ⟨a, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt at ha ⊢
      unfold ansBudgetSum
      dsimp only at ha ⊢
      change (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', Prim.Range q')).length ≤
        (false :: BitCodec.encode pq).length + bPrim pq
      simp only [List.length_cons]
      omega
  | .inr gq => by
      have hNone : ∃ a0 : (SessG ℓ).Range gq,
          (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) a0).length = 1 := by
        rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, rfl⟩
      obtain ⟨a0, ha0⟩ := hNone
      refine ⟨a0, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt ansBudgetSum
      dsimp only
      rw [encode_prim_sessG_inr, List.length_append, ha0]
      have hDom : (BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain)).length =
          (true :: BitCodec.encode gq).length := rfl
      rw [hDom, List.length_cons]
      omega

/-- Complete `handleP` (`389` instructions):
`0..28` `parseTagCode`, `29..40` `corrCheckCode`, `41..93` `forwardAndExtractCode` (`.query` at `67`),
`94..98` tag dispatch, `99..173` `onSendCode`, `174..292` `deliverLookupCode`,
`293..387` `injectParseCode`, `388` `.halt regOutB regAnsL`. -/
@[expose] def handleProg (M : RefuseParams) : RAMProgram rRefuse :=
  parseTagCode 0 ++
  corrCheckCode M 29 388 ++
  forwardAndExtractCode M 41 ++
  [ .branch (.eq regTag regZ) 99,
    .branch (.eq regTag regO) 174,
    .const regS2 2,
    .branch (.eq regTag regS2) 293,
    .jump 388 ] ++
  onSendCode M 99 388 ++
  deliverLookupCode M 174 388 ++
  injectParseCode M 293 388 ++
  [ .halt regOutB regAnsL ]

@[simp] theorem handleProg_length (M : RefuseParams) : (handleProg M).length = 389 := by
  simp [handleProg]

private theorem handleProg_subprogs (M : RefuseParams) :
    ProgAt (handleProg M) 0 (parseTagCode 0) ∧
    ProgAt (handleProg M) 29 (corrCheckCode M 29 388) ∧
    ProgAt (handleProg M) 41 (forwardAndExtractCode M 41) ∧
    ProgAt (handleProg M) 94
      [ .branch (.eq regTag regZ) 99,
        .branch (.eq regTag regO) 174,
        .const regS2 2,
        .branch (.eq regTag regS2) 293,
        .jump 388 ] ∧
    ProgAt (handleProg M) 99 (onSendCode M 99 388) ∧
    ProgAt (handleProg M) 174 (deliverLookupCode M 174 388) ∧
    ProgAt (handleProg M) 293 (injectParseCode M 293 388) ∧
    (handleProg M)[388]? = some (.halt regOutB regAnsL) := by
  have hAll : ProgAt (handleProg M) 0 (handleProg M) :=
    fun i hi => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi
  have h388 : ProgAt (handleProg M) 0
      (parseTagCode 0 ++ corrCheckCode M 29 388 ++ forwardAndExtractCode M 41 ++
       [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174, .const regS2 2,
         .branch (.eq regTag regS2) 293, .jump 388 ] ++
       onSendCode M 99 388 ++ deliverLookupCode M 174 388 ++ injectParseCode M 293 388) :=
    progAt_append_left (b := [ .halt regOutB regAnsL ]) hAll
  have h293 := progAt_append_left h388
  have h174 := progAt_append_left h293
  have h99 := progAt_append_left h174
  have h94 := progAt_append_left h99
  have h41 := progAt_append_left h94
  have h29 := progAt_append_left h41
  refine ⟨h29,
    by simpa using progAt_append_right h41,
    by simpa [List.length_append] using progAt_append_right h94,
    by simpa [List.length_append] using progAt_append_right h99,
    by simpa [List.length_append] using progAt_append_right h174,
    by simpa [List.length_append] using progAt_append_right h293,
    by simpa [List.length_append] using progAt_append_right h388,
    ?_⟩
  have hEnd := (progAt_append_right (a := parseTagCode 0 ++ corrCheckCode M 29 388 ++
      forwardAndExtractCode M 41 ++
      [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174, .const regS2 2,
        .branch (.eq regTag regS2) 293, .jump 388 ] ++
      onSendCode M 99 388 ++ deliverLookupCode M 174 388 ++ injectParseCode M 293 388)
      (b := [ .halt regOutB regAnsL ]) hAll) 0 (by simp)
  simpa [List.length_append] using hEnd

theorem ramLoad_gq_eq {ℓ bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize qRem snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    ramLoad M.w snap (BitCodec.encode gq) =
      some
        { pc := 0
          data := ⟨snap.data.regs,
            writeWords snap.data.mem 0
              ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq))⟩
          time := 0
          queries := 0
          touched := snap.touched ∪
            Finset.range ((packBits M.w (BitCodec.encode gq)).length + 1) } ∧
    unpackWords M.w
      (writeWords snap.data.mem 0
        ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)))
      1 (BitCodec.encode gq).length = BitCodec.encode gq ∧
    (∀ a, M.inEnd ≤ a →
      writeWords snap.data.mem 0
        ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) a =
      snap.data.mem a) ∧
    (∀ a ∈ snap.touched ∪ Finset.range ((packBits M.w (BitCodec.encode gq)).length + 1),
      a < bankSize) := by
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  have hBitsFit := hB.bits_fit
  have hWsLen : (packBits M.w (BitCodec.encode gq)).length ≤ wordsFor M.w M.n := by
    rw [packBits_length (by omega)]
    exact wordsFor_mono M.w hqFit
  have hInEndLt : M.inEnd < M.memTop := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase
    omega
  have hFitBs : Fits M.w (BitCodec.encode gq).length := by unfold Fits; omega
  have hFitWs1 : Fits M.w ((packBits M.w (BitCodec.encode gq)).length + 1) := by
    unfold RefuseParams.inEnd at hInEndLt
    unfold Fits at hTopFit ⊢; omega
  refine ⟨by unfold ramLoad; simp [hFitBs, hFitWs1], ?_, ?_, ?_⟩
  · rw [writeWords_cons]
    exact unpackWords_writeWords_packBits (by omega) _ 1 (BitCodec.encode gq)
  · intro a ha
    apply writeWords_out
    right
    simp only [List.length_cons]
    unfold RefuseParams.inEnd at ha
    omega
  · intro a ha
    simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with ha | ha
    · exact hLoop.touched_lt a ha
    · have := hB.mem_le
      unfold RefuseParams.inEnd at hInEndLt
      omega

theorem handleProg_refuse_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀)
    (hTime : 30 ≤ maxTime) :
    ∃ c_end : RAMCfg rRefuse,
      ramExec (spec := spec) M.w (handleProg M) maxTime c₀ = pure (some ([false], c_end)) ∧
      c_end.pc = 388 ∧
      c_end.time ≤ 30 ∧
      c_end.queries = 0 ∧
      (∀ a ∈ c_end.touched, a < bankSize) ∧
      LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        HonestInv M bankSize qRem es rs ⟨c_end.data, c_end.touched⟩) := by
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  obtain ⟨hLoadEq, _, hC0Hi, hC0Tc⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  rw [hLoad] at hLoadEq
  injection hLoadEq with hC0
  have hc0pc : c₀.pc = 0 := by rw [hC0]
  have hc0t : c₀.time = 0 := by rw [hC0]
  have hc0q : c₀.queries = 0 := by rw [hC0]
  have hc0r : c₀.data.regs = snap.data.regs := by rw [hC0]
  have hc0m : c₀.data.mem = writeWords snap.data.mem 0
      ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) := by rw [hC0]
  have hc0tc : ∀ a ∈ c₀.touched, a < bankSize := by rw [hC0]; exact hC0Tc
  obtain ⟨hP0, hP29, _, _, _, _, _, hp388⟩ := handleProg_subprogs M
  obtain ⟨c₁, hs1, hpc1, hmem1, _, htag1, hpty1, hq1, htc1, ht1, hfr1⟩ :=
    parseTagCode_exec (spec := spec) (maxTime := maxTime) hw hP0 snap.data.mem gq c₀ hc0pc
      (hc0r ▸ hLoop.z_eq) (hc0r ▸ hLoop.o_eq) hc0m (by omega)
  have hEpA1 : c₁.data.regs regEpA = snap.data.regs regEpA :=
    (hfr1 regEpA (by decide)).trans (congrFun hc0r regEpA)
  have hEpB1 : c₁.data.regs regEpB = snap.data.regs regEpB :=
    (hfr1 regEpB (by decide)).trans (congrFun hc0r regEpB)
  obtain ⟨c₂, hs2, hpc2, hOB2, hAL2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    corrCheckCode_refuse (spec := spec) (maxTime := maxTime) M hB hP29 gq c₁ hpc1
      ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq))
      ((hfr1 regO (by decide)).trans (hc0r ▸ hLoop.o_eq))
      htag1 hpty1 (by rwa [hEpA1, hEpB1]) (by omega)
  have hw1 : wordsFor M.w 1 = 1 := by
    rw [wordsFor_pos_eq (by omega) (by decide), Nat.div_eq_of_lt (by omega)]
  have hFitH : Fits M.w (c₂.data.regs regOutB + wordsFor M.w (c₂.data.regs regAnsL)) := by
    rw [hOB2, hAL2, hw1]
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hsH := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := handleProg M)
    (ptr := regOutB) (len := regAnsL) c₂ (by rw [hpc2]; exact hp388) hFitH
    (by rw [hAL2, hw1]; omega)
  have hUnp : unpackWords M.w c₂.data.mem (c₂.data.regs regOutB) (c₂.data.regs regAnsL) =
      [false] := by
    rw [hOB2, hAL2, hmem2]
    exact unpackWords_writeWords_packBits (by omega) c₁.data.mem M.outBufBase [false]
  rw [hUnp] at hsH
  let c_end : RAMCfg rRefuse :=
    { c₂ with
      time := c₂.time + 1 + wordsFor M.w (c₂.data.regs regAnsL)
      touched := c₂.touched ∪ Finset.Ico (c₂.data.regs regOutB)
        (c₂.data.regs regOutB + wordsFor M.w (c₂.data.regs regAnsL)) }
  have hTcEnd : ∀ a ∈ c_end.touched, a < bankSize := by
    intro a ha
    have hMemLe := hB.mem_le
    have hSubM : M.outBufBase + 2 < M.memTop := by
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase
      omega
    dsimp [c_end] at ha
    rw [htc2, hOB2, hAL2, hw1] at ha
    rcases Finset.mem_union.1 ha with ha1 | ha2
    · rcases Finset.mem_insert.1 ha1 with rfl | ha0
      · omega
      · rcases Finset.mem_union.1 (htc1 ha0) with haInit | ha01
        · exact hc0tc a haInit
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha01
          have : 2 < M.outBufBase := by
            unfold RefuseParams.outBufBase RefuseParams.pairBufBase RefuseParams.qBufBase
              RefuseParams.inEnd; omega
          rcases ha01 with rfl | rfl <;> omega
    · rw [Finset.mem_Ico] at ha2; omega
  have hKeepRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c_end.data.regs rg = snap.data.regs rg := fun rg hrg => by
    have hn2 : rg ∉ [regS2, regOutB, regAnsL] := by revert rg hrg; decide
    have hn1 : rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] := by revert rg hrg; decide
    exact ((hfr2 rg hn2).trans (hfr1 rg hn1)).trans (congrFun hc0r rg)
  have hKeepMem : ∀ a, M.transBase ≤ a → c_end.data.mem a = snap.data.mem a := by
    intro a ha
    change c₂.data.mem a = snap.data.mem a
    rw [hmem2]
    have hOut : writeWords c₁.data.mem M.outBufBase (packBits M.w [false]) a = c₁.data.mem a := by
      apply writeWords_out; right
      rw [packBits_length (by omega)]; change M.outBufBase + wordsFor M.w 1 ≤ a
      rw [hw1]
      unfold RefuseParams.transBase RefuseParams.scratchCBase at ha; omega
    rw [hOut, hmem1, hc0m]
    exact hC0Hi a (by
      unfold RefuseParams.transBase RefuseParams.scratchCBase RefuseParams.outBufBase
        RefuseParams.pairBufBase RefuseParams.qBufBase at ha; omega)
  refine ⟨c_end, hs1.trans (hs2.trans hsH), hpc2,
    by dsimp [c_end]; rw [hAL2, hw1]; omega,
    (hq2.trans hq1).trans hc0q, hTcEnd,
    loopInv_step_noop hLoop c_end.data c_end.touched hKeepRegs hKeepMem hTcEnd,
    fun es rs hHon => honestInv_step_noop hHon c_end.data c_end.touched hKeepRegs hKeepMem hTcEnd⟩

private theorem handleProg_post_query {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (ans : (SessG ℓ).Range gq)
    (hoLen : (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans).length ≤ M.nAns)
    (c_q : RAMCfg rRefuse)
    (hQIn : unpackWords M.w c_q.data.mem 1 (BitCodec.encode gq).length = BitCodec.encode gq)
    (hQHi : ∀ a, M.transBase ≤ a → c_q.data.mem a = snap.data.mem a)
    (c_q1 : RAMCfg rRefuse)
    (hpc1 : c_q1.pc = 68)
    (hP2_1 : c_q1.data.regs regP2 = M.pairBufBase)
    (hL1_1 : c_q1.data.regs regL1 = (true :: BitCodec.encode gq).length)
    (hS3_1 : c_q1.data.regs regS3 =
      ((true :: BitCodec.encode gq) ++
        @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans).length)
    (hQL_1 : c_q1.data.regs regQLen = (BitCodec.encode gq).length)
    (hTag_1 : c_q1.data.regs regTag = sessQueryTag gq)
    (hPty_1 : c_q1.data.regs regParty = partyBit (sessQueryParty gq))
    (hRegs_1 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c_q1.data.regs rg = snap.data.regs rg)
    (hMem_1 : c_q1.data.mem = writeWords c_q.data.mem M.pairBufBase
      (packBits M.w ((true :: BitCodec.encode gq) ++
        @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans)))
    (hq_1 : c_q1.queries = 1)
    (hTc_1 : ∀ a ∈ c_q1.touched, a < bankSize)
    (ht_1 : c_q1.time ≤ 23 * M.n + M.nAns + 70) :
    let outBits := @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans
    ∃ c_end : RAMCfg rRefuse,
      ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c_q1 =
        pure (some (outBits, c_end)) ∧
      c_end.time ≤ M.stepBudget ∧
      c_end.queries = 1 ∧
      (∀ a ∈ c_end.touched, a < bankSize) ∧
      LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        SessHonestAns M.ctCap M.w gq ans →
        ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq ans rs)
          ⟨c_end.data, c_end.touched⟩) := by
  intro outBits
  have hoLen' : outBits.length ≤ M.nAns := hoLen
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  have hMemLe := hB.mem_le
  obtain ⟨_, _, hP41, hP94, hP99, hP174, hP293, hp388⟩ := handleProg_subprogs M
  let qBits := true :: BitCodec.encode gq
  have hqLen : qBits.length ≤ 1 + M.n := by dsimp [qBits]; simp; omega
  have hOutWordsLe : wordsFor M.w outBits.length ≤ M.nAns + 1 :=
    le_trans (wordsFor_le_self M.w outBits.length) (by omega)
  have hMulQ44 : M.q * (44 + 8 * wordsFor M.w M.ctCap) ≤
      M.q * (64 + 8 * wordsFor M.w M.ctCap) :=
    Nat.mul_le_mul_left M.q (by omega)
  have hMulQ19 : 19 * M.q ≤ M.q * (44 + 8 * wordsFor M.w M.ctCap) := by
    rw [Nat.mul_comm 19]
    exact Nat.mul_le_mul_left M.q (by omega)
  have hBudgetGe : 23 * M.n + 48 * M.nAns + 22 * M.ctCap +
      M.q * (44 + 8 * wordsFor M.w M.ctCap) + 300 ≤ M.stepBudget := by
    unfold RefuseParams.stepBudget
    omega
  obtain ⟨c₉₄, hsPost, hpc94, hOB94, hAL94, hMem94, _, hq94, htc94, ht94, hfr94⟩ :=
    forwardAndExtract_post (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP41
      c_q.data.mem qBits outBits hqLen hoLen' c_q1 hpc1
      ((hRegs_1 regZ (by decide)).trans hLoop.z_eq)
      ((hRegs_1 regO (by decide)).trans hLoop.o_eq)
      ((hRegs_1 regWidth (by decide)).trans hLoop.w_eq)
      hP2_1 hL1_1 hS3_1 hMem_1 (by omega)
  have hMidHi : ∀ a, M.transBase ≤ a → c_q1.data.mem a = snap.data.mem a := by
    intro a ha
    rw [hMem_1]
    have hOut : writeWords c_q.data.mem M.pairBufBase (packBits M.w (qBits ++ outBits)) a =
        c_q.data.mem a := by
      apply writeWords_out; right
      rw [packBits_length (by omega), List.length_append]
      have := wordsFor_mono M.w (show qBits.length + outBits.length ≤ 1 + M.n + M.nAns by omega)
      unfold RefuseParams.transBase RefuseParams.scratchCBase RefuseParams.outBufBase at ha
      omega
    exact hOut.trans (hQHi a ha)
  have hMidIn : unpackWords M.w c_q1.data.mem 1 (BitCodec.encode gq).length =
      BitCodec.encode gq := by
    have hCon : unpackWords M.w c_q1.data.mem 1 (BitCodec.encode gq).length =
        unpackWords M.w c_q.data.mem 1 (BitCodec.encode gq).length := by
      refine unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => ?_
      rw [hMem_1]
      apply writeWords_out; left
      have := wordsFor_mono M.w hqFit
      unfold RefuseParams.pairBufBase RefuseParams.qBufBase RefuseParams.inEnd
      omega
    exact hCon.trans hQIn
  have hRegs94 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c₉₄.data.regs rg = snap.data.regs rg := fun rg hrg => by
    have hn : rg ∉ [regCurB, regOutB, regAnsL, regLoop, regS1, regS2, regS3] := by
      revert rg hrg; decide
    exact (hfr94 rg hn).trans (hRegs_1 rg hrg)
  have hZ94 : c₉₄.data.regs regZ = 0 := (hRegs94 regZ (by decide)).trans hLoop.z_eq
  have hO94 : c₉₄.data.regs regO = 1 := (hRegs94 regO (by decide)).trans hLoop.o_eq
  have hTag94 : c₉₄.data.regs regTag = sessQueryTag gq :=
    (hfr94 regTag (by decide)).trans hTag_1
  have hPty94 : c₉₄.data.regs regParty = partyBit (sessQueryParty gq) :=
    (hfr94 regParty (by decide)).trans hPty_1
  have hQL94 : c₉₄.data.regs regQLen = (BitCodec.encode gq).length :=
    (hfr94 regQLen (by decide)).trans hQL_1
  have hTc94 : ∀ a ∈ c₉₄.touched, a < bankSize := by
    intro a ha
    rcases Finset.mem_union.1 (htc94 ha) with ha1 | ha2
    · exact hTc_1 a ha1
    · rw [Finset.mem_Ico] at ha2
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase at hMemLe
      omega
  have hAt388 : ∃ c₃₈₈ : RAMCfg rRefuse,
      ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₉₄ =
        ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₃₈₈ ∧
      c₃₈₈.pc = 388 ∧
      c₃₈₈.data.regs regOutB = M.outBufBase ∧
      c₃₈₈.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c₃₈₈.data.mem M.outBufBase outBits.length = outBits ∧
      c₃₈₈.queries = 1 ∧
      (∀ a ∈ c₃₈₈.touched, a < bankSize) ∧
      c₃₈₈.time + 1 + wordsFor M.w outBits.length ≤ M.stepBudget ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c₃₈₈.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        SessHonestAns M.ctCap M.w gq ans →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq ans rs) ⟨c₃₈₈.data, t_f⟩) := by
    let disp5 : RAMProgram rRefuse :=
      [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174,
        .const regS2 2, .branch (.eq regTag regS2) 293, .jump 388 ]
    have hDisp5 : ProgAt (handleProg M) 94 disp5 := hP94
    have hNoStoreD5 : blkNoStore disp5 = true := by simp [blkNoStore, disp5, instrIsStore]
    have hNoMemD5 : blkNoMem disp5 = true := by simp [blkNoMem, disp5, instrTouchesMem]
    have hNoWrD5 : ∀ rg : Fin rRefuse, rg ≠ regS2 → blkWritesReg rg disp5 = false := fun rg hrg => by
      simp only [blkWritesReg, disp5, instrWritesReg, List.any_cons, List.any_nil,
        Bool.or_false, Bool.false_or, decide_eq_false_iff_not]; exact hrg.symm
    have hFit2 : Fits M.w 2 := hB.fit_const (by decide)
    have hSendArm : ∀ (P : Party) (hT0 : sessQueryTag gq = 0) (hP0 : sessQueryParty gq = P)
        (ans' : Option Bytes) (hOut' : outBits = BitCodec.encode ans')
        (hStep : ∀ rs, refuseStepState gq ans rs = match ans' with | some ct => rs.onSend P ct | none => rs)
        (hCap : SessHonestAns M.ctCap M.w gq ans → ∀ ct, ans' = some ct → (BitCodec.encode ct).length ≤ M.ctCap),
        ∃ c₃₈₈ : RAMCfg rRefuse,
          ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₉₄ =
            ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₃₈₈ ∧
          c₃₈₈.pc = 388 ∧ c₃₈₈.data.regs regOutB = M.outBufBase ∧ c₃₈₈.data.regs regAnsL = outBits.length ∧
          unpackWords M.w c₃₈₈.data.mem M.outBufBase outBits.length = outBits ∧ c₃₈₈.queries = 1 ∧
          (∀ a ∈ c₃₈₈.touched, a < bankSize) ∧ c₃₈₈.time + 1 + wordsFor M.w outBits.length ≤ M.stepBudget ∧
          (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c₃₈₈.data, t_f⟩) ∧
          (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap → SessHonestAns M.ctCap M.w gq ans →
            ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
              ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq ans rs) ⟨c₃₈₈.data, t_f⟩) := by
      intro P hT0 hP0 ans' hOut' hStep hCap
      have hSeg := ramExec_runSeg_at (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget) hDisp5 1 c₉₄ hpc94
        (by seg_simp [disp5]) (by omega)
      set r1 := runSeg 94 disp5 1 94 c₉₄.data c₉₄.touched
      have hr1 : r1.1 = 99 ∧ r1.2.1 = c₉₄.data ∧ r1.2.2 = c₉₄.touched := by
        dsimp [r1]; seg_simp [disp5, regTag, regZ, hTag94, hZ94, hT0]
      let c1 : RAMCfg rRefuse := { pc := r1.1, data := r1.2.1, time := c₉₄.time + 1, queries := c₉₄.queries, touched := r1.2.2 }
      obtain ⟨c', hsArm, hpc', hOB', hAL', hUnp', hq', htc', ht', hLp', hHon'⟩ :=
        onSendCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP99
          snap hLoop P ans' outBits hOut' c_q1.data.mem hMidHi c1 hr1.1
          (by dsimp only [c1]; rw [hr1.2.1, hPty94, hP0])
          (by dsimp only [c1]; rw [hr1.2.1]; exact hOB94)
          (by dsimp only [c1]; rw [hr1.2.1]; exact hAL94) hoLen'
          (fun rg hrg => by dsimp only [c1]; rw [hr1.2.1]; exact hRegs94 rg hrg)
          (by dsimp only [c1]; rw [hr1.2.1]; exact hMem94) (by dsimp [c1]; omega)
      refine ⟨c', hSeg.trans hsArm, hpc', hOB', hAL', hUnp', hq'.trans (hq94.trans hq_1),
        fun a ha => by
          have hMemTc := htc' ha; simp only [Finset.mem_union] at hMemTc
          rcases hMemTc with (ha0 | ha1) | ha2
          · dsimp only [c1] at ha0; rw [hr1.2.2] at ha0; exact hTc94 a ha0
          · rw [Finset.mem_Ico] at ha1; unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase at hMemLe; omega
          · rw [Finset.mem_Ico] at ha2; omega,
        by dsimp [c1] at ht'; omega, hLp',
        fun es rs hHon hSHA t_f htf => by
          rw [hStep rs]; obtain ⟨es', hH⟩ := hHon' es rs hHon (hCap hSHA) t_f htf; cases ans' <;> exact ⟨es', hH⟩⟩
    rcases gq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, ct⟩) | ⟨P, ct⟩) | P
    · exact hSendArm P rfl rfl ans rfl (fun _ => by cases ans <;> rfl) (fun hSHA _ h => by subst h; exact hSHA)
    · exact hSendArm P rfl rfl ans rfl (fun _ => by cases ans <;> rfl) (fun hSHA _ h => by subst h; exact hSHA)
    · -- `.deliver`
      have hSeg := ramExec_runSeg_at (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget) hDisp5 2 c₉₄ hpc94
        (by seg_simp [disp5, regTag, regZ, regO, hTag94, hZ94, hO94, sessQueryTag]) (by omega)
      set r2 := runSeg 94 disp5 2 94 c₉₄.data c₉₄.touched
      have hr2 : r2.1 = 174 ∧ r2.2.1 = c₉₄.data ∧ r2.2.2 = c₉₄.touched := by
        dsimp [r2]; seg_simp [disp5, regTag, regZ, regO, hTag94, hZ94, hO94, sessQueryTag]
      let c2 : RAMCfg rRefuse := { pc := r2.1, data := r2.2.1, time := c₉₄.time + 2, queries := c₉₄.queries, touched := r2.2.2 }
      obtain ⟨c', hsArm, hpc', hOB', hAL', hUnp', hq', htc', ht', hLp', hHon'⟩ :=
        deliverLookupCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP174
          snap hLoop P ct ans outBits rfl hqFit c_q1.data.mem hMidIn hMidHi c2 hr2.1
          (by dsimp only [c2]; rw [hr2.2.1]; exact hQL94)
          (by dsimp only [c2]; rw [hr2.2.1]; simpa [sessQueryParty] using hPty94)
          (by dsimp only [c2]; rw [hr2.2.1]; exact hOB94)
          (by dsimp only [c2]; rw [hr2.2.1]; exact hAL94) hoLen'
          (fun rg hrg => by dsimp only [c2]; rw [hr2.2.1]; exact hRegs94 rg hrg)
          (by dsimp only [c2]; rw [hr2.2.1]; exact hMem94) (by dsimp [c2]; omega)
      refine ⟨c', hSeg.trans hsArm, hpc', hOB', hAL', hUnp', hq'.trans (hq94.trans hq_1),
        fun a ha => by
          have hMemTc := htc' ha; simp only [Finset.mem_union] at hMemTc
          rcases hMemTc with (ha0 | ha1) | ha2
          · dsimp only [c2] at ha0; rw [hr2.2.2] at ha0; exact hTc94 a ha0
          · rw [Finset.mem_Ico] at ha1
            unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
              RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
              RefuseParams.qBufBase RefuseParams.inEnd at hMemLe; omega
          · rw [Finset.mem_Ico] at ha2; omega,
        by dsimp [c2] at ht'; omega, hLp',
        fun es rs hHon _ t_f htf => by
          obtain ⟨es', hH⟩ := hHon' es rs hHon t_f htf
          rcases ans with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> exact ⟨es', hH⟩⟩
    · -- `.inject`
      have hSeg := ramExec_runSeg_at (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget) hDisp5 4 c₉₄ hpc94
        (by seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag, hFit2]) (by omega)
      set r4 := runSeg 94 disp5 4 94 c₉₄.data c₉₄.touched
      let c4 : RAMCfg rRefuse := { pc := r4.1, data := r4.2.1, time := c₉₄.time + 4, queries := c₉₄.queries, touched := r4.2.2 }
      have hMem4 : c4.data.mem = writeWords c_q1.data.mem M.outBufBase (packBits M.w outBits) :=
        (runSeg_mem_of_no_store 94 disp5 hNoStoreD5 4 94 c₉₄.data c₉₄.touched).trans hMem94
      have hTc4 : c4.touched = c₉₄.touched := runSeg_touched_of_no_mem 94 disp5 hNoMemD5 4 94 c₉₄.data c₉₄.touched
      have hFr4 : ∀ rg : Fin rRefuse, rg ≠ regS2 → c4.data.regs rg = c₉₄.data.regs rg :=
        fun rg hrg => runSeg_regs_of_not_written 94 disp5 rg (hNoWrD5 rg hrg) 4 94 c₉₄.data c₉₄.touched
      obtain ⟨c', hsArm, hpc', hOB', hAL', hUnp', hq', htc', ht', hLp', hHon'⟩ :=
        injectParseCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP293
          snap hLoop P ct ans outBits rfl c_q1.data.mem hMidHi c4
          (by dsimp only [c4, r4]; seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag])
          ((hFr4 regParty (by decide)).trans (by simpa [sessQueryParty] using hPty94))
          ((hFr4 regOutB (by decide)).trans hOB94) ((hFr4 regAnsL (by decide)).trans hAL94) hoLen'
          (fun rg hrg => (hFr4 rg (by revert rg hrg; decide)).trans (hRegs94 rg hrg)) hMem4 (by dsimp [c4]; omega)
      refine ⟨c', hSeg.trans hsArm, hpc', hOB', hAL', hUnp', hq'.trans (hq94.trans hq_1),
        fun a ha => by
          have hMemTc := htc' ha; simp only [Finset.mem_union] at hMemTc
          rcases hMemTc with (ha0 | ha1) | ha2
          · rw [hTc4] at ha0; exact hTc94 a ha0
          · rw [Finset.mem_Ico] at ha1; unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase at hMemLe; omega
          · rw [Finset.mem_Ico] at ha2; unfold RefuseParams.memTop at hMemLe; omega,
        by dsimp [c4] at ht'; omega, hLp',
        fun es rs hHon hSHA t_f htf => by
          obtain ⟨es', hH⟩ := hHon' es rs hHon hSHA t_f htf
          rcases ans with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> exact ⟨es', hH⟩⟩
    · -- `.corr`
      have hSeg := ramExec_runSeg_at (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget) hDisp5 5 c₉₄ hpc94
        (by seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag, hFit2]) (by omega)
      have hMem5 := runSeg_mem_of_no_store 94 disp5 hNoStoreD5 5 94 c₉₄.data c₉₄.touched
      have hTc5 := runSeg_touched_of_no_mem 94 disp5 hNoMemD5 5 94 c₉₄.data c₉₄.touched
      have hFr5 : ∀ rg : Fin rRefuse, rg ≠ regS2 → (runSeg 94 disp5 5 94 c₉₄.data c₉₄.touched).2.1.regs rg = c₉₄.data.regs rg :=
        fun rg hrg => runSeg_regs_of_not_written 94 disp5 rg (hNoWrD5 rg hrg) 5 94 c₉₄.data c₉₄.touched
      have hRegs388 : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
          (runSeg 94 disp5 5 94 c₉₄.data c₉₄.touched).2.1.regs rg = snap.data.regs rg :=
        fun rg hrg => (hFr5 rg (by revert rg hrg; decide)).trans (hRegs94 rg hrg)
      have hMem388Hi : ∀ a, M.transBase ≤ a → (runSeg 94 disp5 5 94 c₉₄.data c₉₄.touched).2.1.mem a = snap.data.mem a := by
        intro a ha; rw [hMem5, hMem94]
        have hOut : writeWords c_q1.data.mem M.outBufBase (packBits M.w outBits) a = c_q1.data.mem a := by
          apply writeWords_out; right; rw [packBits_length (by omega)]
          have := wordsFor_mono M.w hoLen'; unfold RefuseParams.transBase RefuseParams.scratchCBase at ha; omega
        exact hOut.trans (hMidHi a ha)
      have hUnp388 : unpackWords M.w (runSeg 94 disp5 5 94 c₉₄.data c₉₄.touched).2.1.mem M.outBufBase outBits.length = outBits := by
        rw [hMem5, hMem94]; exact unpackWords_writeWords_packBits (by omega) c_q1.data.mem M.outBufBase outBits
      exact ⟨_, hSeg,
        by seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag],
        (hFr5 regOutB (by decide)).trans hOB94, (hFr5 regAnsL (by decide)).trans hAL94,
        hUnp388, hq94.trans hq_1, by dsimp; rw [hTc5]; exact hTc94, by dsimp; omega,
        fun t_f htf => loopInv_step_noop hLoop _ t_f hRegs388 hMem388Hi htf,
        fun es rs hHon _ t_f htf => ⟨es, honestInv_step_noop hHon _ t_f hRegs388 hMem388Hi htf⟩⟩
  obtain ⟨c₃₈₈, hsMid, hpc388, hOB388, hAL388, hUnp388, hq388, hTc388, ht388, hLp388, hHon388⟩ :=
    hAt388
  have hFitH : Fits M.w (c₃₈₈.data.regs regOutB + wordsFor M.w (c₃₈₈.data.regs regAnsL)) := by
    rw [hOB388, hAL388]
    have := wordsFor_mono M.w hoLen'
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase at hTopFit
    unfold Fits at hTopFit ⊢; omega
  have hsH := exec_halt (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
    (p := handleProg M) (ptr := regOutB) (len := regAnsL) c₃₈₈
    (by rw [hpc388]; exact hp388) hFitH (by rw [hAL388]; exact ht388)
  rw [hOB388, hAL388, hUnp388] at hsH
  let c_end : RAMCfg rRefuse :=
    { c₃₈₈ with
      time := c₃₈₈.time + 1 + wordsFor M.w outBits.length
      touched := c₃₈₈.touched ∪ Finset.Ico M.outBufBase
        (M.outBufBase + wordsFor M.w outBits.length) }
  have hTcEnd : ∀ a ∈ c_end.touched, a < bankSize := by
    intro a ha
    dsimp [c_end] at ha
    rcases Finset.mem_union.1 ha with ha1 | ha2
    · exact hTc388 a ha1
    · rw [Finset.mem_Ico] at ha2
      have := wordsFor_mono M.w hoLen'
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase at hMemLe
      omega
  exact ⟨c_end, hsPost.trans (hsMid.trans hsH), ht388, hq388, hTcEnd,
    hLp388 c_end.touched hTcEnd,
    fun es rs hHon hSHA => hHon388 es rs hHon hSHA c_end.touched hTcEnd⟩

theorem handleProg_pass_exec {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    ∃ f_end : { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a } →
        RAMCfg rRefuse,
      simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
            (.inr (.inr gq)) :
            OracleComp (unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
              { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a }) >>=
          fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1,
              f_end sub))) ∧
      ∀ sub,
        (f_end sub).time ≤ M.stepBudget ∧
        (f_end sub).queries = 1 ∧
        (∀ a ∈ (f_end sub).touched, a < bankSize) ∧
        LoopInv M bankSize qRem ⟨(f_end sub).data, (f_end sub).touched⟩ ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq sub.1 →
          ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq sub.1 rs)
            ⟨(f_end sub).data, (f_end sub).touched⟩) := by
  intro ansB
  have hw := hB.w_ge
  have hTopFit := hB.memTop_fits
  have hBitsFit := hB.bits_fit
  have hMemLe := hB.mem_le
  obtain ⟨hLoadEq, hC0In, hC0Hi, hC0Tc⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  rw [hLoad] at hLoadEq
  injection hLoadEq with hC0
  have hc0pc : c₀.pc = 0 := by rw [hC0]
  have hc0t : c₀.time = 0 := by rw [hC0]
  have hc0q : c₀.queries = 0 := by rw [hC0]
  have hc0r : c₀.data.regs = snap.data.regs := by rw [hC0]
  have hc0m : c₀.data.mem = writeWords snap.data.mem 0
      ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) := by rw [hC0]
  have hc0tc : ∀ a ∈ c₀.touched, a < bankSize := by rw [hC0]; exact hC0Tc
  obtain ⟨hP0, hP29, hP41, _, _, _, _, _⟩ := handleProg_subprogs M
  have hBudgetPre : 23 * M.n + M.nAns + 80 ≤ M.stepBudget := by
    unfold RefuseParams.stepBudget; omega
  obtain ⟨c₁, hs1, hpc1, hmem1, hql1, htag1, hpty1, hq1, htc1, ht1, hfr1⟩ :=
    parseTagCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) hw hP0
      snap.data.mem gq c₀ hc0pc (hc0r ▸ hLoop.z_eq) (hc0r ▸ hLoop.o_eq) hc0m (by omega)
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    corrCheckCode_pass (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP29 gq c₁ hpc1
      ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq)) htag1 hpty1
      (by rwa [hfr1 regEpA (by decide), hfr1 regEpB (by decide), hc0r]) (by omega)
  obtain ⟨c_q, hs3, hpcQ, hP1Q, hL1Q, hP2Q, hqQ, _, htQ, hFitQ, _, hDecQ, hMemQ, htcQ, hfrQ⟩ :=
    forwardAndExtract_pre (Prim := Prim) (maxTime := M.stepBudget) (p := handleProg M)
      (basePC := 41) M hB
      (fun k hk => by
        have hkL : k < (forwardAndExtractCode M 41).length := by
          rw [forwardAndExtractCode_length]; omega
        rw [List.getElem?_eq_getElem hkL]
        exact hP41 k hkL)
      snap.data.mem gq hqFit c₂ hpc2
      ((hfr2 regZ (by decide)).trans ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq)))
      ((hfr2 regO (by decide)).trans ((hfr1 regO (by decide)).trans (hc0r ▸ hLoop.o_eq)))
      ((hfr2 regWidth (by decide)).trans ((hfr1 regWidth (by decide)).trans (hc0r ▸ hLoop.w_eq)))
      ((hfr2 regQLen (by decide)).trans hql1)
      (hmem2.trans (hmem1.trans hc0m)) (by omega)
  have hp67 : (handleProg M)[c_q.pc]? = some (.query regP1 regL1 regP2 regS3) := by
    rw [hpcQ]; exact (hP41 26 (by simp)).trans rfl
  have hNWQ : wordsFor M.w (c_q.data.regs regL1) ≤ M.n + 2 := by
    rw [hL1Q]
    exact le_trans (wordsFor_le_self M.w _) (by omega)
  have hsQ := exec_query (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
    (p := handleProg M) c_q hp67 hFitQ (by omega) hDecQ
  have hQIn : unpackWords M.w c_q.data.mem 1 (BitCodec.encode gq).length = BitCodec.encode gq := by
    have hCon : unpackWords M.w c_q.data.mem 1 (BitCodec.encode gq).length =
        unpackWords M.w (writeWords snap.data.mem 0
          ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)))
          1 (BitCodec.encode gq).length := by
      refine unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => ?_
      rw [hMemQ (1 + i) (Or.inl (by
        have := wordsFor_mono M.w hqFit
        unfold RefuseParams.qBufBase RefuseParams.inEnd; omega)), hmem2, hmem1, hc0m]
    exact hCon.trans hC0In
  have hQHi : ∀ a, M.transBase ≤ a → c_q.data.mem a = snap.data.mem a := by
    intro a ha
    rw [hMemQ a (Or.inr (by
      unfold RefuseParams.transBase RefuseParams.scratchCBase RefuseParams.outBufBase at ha
      omega)), hmem2, hmem1, hc0m]
    exact hC0Hi a (by
      unfold RefuseParams.transBase RefuseParams.scratchCBase RefuseParams.outBufBase
        RefuseParams.pairBufBase RefuseParams.qBufBase at ha; omega)
  have hTcQ : ∀ a ∈ c_q.touched, a < bankSize := by
    intro a ha
    have hMemTc := htcQ ha
    simp only [Finset.mem_union] at hMemTc
    rcases hMemTc with (ha2 | haIn) | haQB
    · rw [htc2] at ha2
      rcases Finset.mem_union.1 (htc1 ha2) with ha0 | ha01
      · exact hc0tc a ha0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha01
        have : 2 < bankSize := by
          unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
            RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
            RefuseParams.qBufBase RefuseParams.inEnd at hMemLe; omega
        rcases ha01 with rfl | rfl <;> omega
    · rw [Finset.mem_Ico] at haIn
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
        RefuseParams.qBufBase RefuseParams.inEnd at hMemLe; omega
    · rw [Finset.mem_Ico] at haQB
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase at hMemLe; omega
  have hStepSub : ∀ sub : { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a },
      ∃ c_end : RAMCfg rRefuse,
        (let bits := BitCodec.encode
            (⟨.inr gq, sub.1⟩ : Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q')
         let ws := packBits M.w bits
         let o := c_q.data.regs regP2
         let nw := wordsFor M.w (c_q.data.regs regL1)
         if (Fits M.w bits.length ∧ Fits M.w (o + ws.length)) ∧
             c_q.time + 1 + nw + ws.length ≤ M.stepBudget then
           ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget
             { pc := c_q.pc + 1
               data := ⟨Function.update c_q.data.regs regS3 bits.length,
                 writeWords c_q.data.mem o ws⟩
               time := c_q.time + 1 + nw + ws.length
               queries := c_q.queries + 1
               touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regP1)
                 (c_q.data.regs regP1 + nw) ∪ Finset.Ico o (o + ws.length) }
         else pure none) =
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1, c_end)) ∧
        c_end.time ≤ M.stepBudget ∧
        c_end.queries = 1 ∧
        (∀ a ∈ c_end.touched, a < bankSize) ∧
        LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq sub.1 →
          ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq sub.1 rs)
            ⟨c_end.data, c_end.touched⟩) := by
    intro sub
    have hoLen := shortAns_inr_sessG_len sub.2
    let outBits := @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1
    let bits := BitCodec.encode
      (⟨.inr gq, sub.1⟩ : Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q')
    have hBitsEq : bits = (true :: BitCodec.encode gq) ++ outBits :=
      encode_prim_sessG_inr gq sub.1
    have hBitsLen : bits.length ≤ 1 + M.n + M.nAns := by
      rw [hBitsEq, List.length_append, List.length_cons]
      dsimp [outBits]; omega
    have hWsLen : (packBits M.w bits).length ≤ wordsFor M.w (1 + M.n + M.nAns) := by
      rw [packBits_length (by omega)]; exact wordsFor_mono M.w hBitsLen
    have hWsSelf : (packBits M.w bits).length ≤ 1 + M.n + M.nAns := by
      rw [packBits_length (by omega)]
      exact le_trans (wordsFor_le_self M.w _) hBitsLen
    have hG1 : Fits M.w bits.length := by unfold Fits; omega
    have hG2 : Fits M.w (c_q.data.regs regP2 + (packBits M.w bits).length) := by
      rw [hP2Q]
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase at hTopFit
      unfold Fits at hTopFit ⊢; omega
    have hG3 : c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) +
        (packBits M.w bits).length ≤ M.stepBudget := by omega
    let c_q1 : RAMCfg rRefuse :=
      { pc := c_q.pc + 1
        data := ⟨Function.update c_q.data.regs regS3 bits.length,
          writeWords c_q.data.mem (c_q.data.regs regP2) (packBits M.w bits)⟩
        time := c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) + (packBits M.w bits).length
        queries := c_q.queries + 1
        touched := c_q.touched ∪
          Finset.Ico (c_q.data.regs regP1)
            (c_q.data.regs regP1 + wordsFor M.w (c_q.data.regs regL1)) ∪
          Finset.Ico (c_q.data.regs regP2) (c_q.data.regs regP2 + (packBits M.w bits).length) }
    have hIfEq : (if (Fits M.w bits.length ∧
          Fits M.w (c_q.data.regs regP2 + (packBits M.w bits).length)) ∧
          c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) +
            (packBits M.w bits).length ≤ M.stepBudget then
        ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c_q1
      else pure none) =
        ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c_q1 := by
      simp [hG1, hG2, hG3]
    have hRegsQ1 :
        ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
        c_q1.data.regs rg = snap.data.regs rg := fun rg hrg => by
      have hnS3 : rg ≠ regS3 := by revert rg hrg; decide
      have hnQ : rg ∉ [regP1, regP2, regL1, regLoop, regS1, regS2, regS3] := by
        revert rg hrg; decide
      have hn2 : rg ≠ regS2 := by revert rg hrg; decide
      have hn1 : rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] := by
        revert rg hrg; decide
      simp only [c_q1, Function.update_of_ne hnS3]
      exact ((hfrQ rg hnQ).trans ((hfr2 rg hn2).trans (hfr1 rg hn1))).trans (congrFun hc0r rg)
    have hTcQ1 : ∀ a ∈ c_q1.touched, a < bankSize := by
      intro a ha
      dsimp [c_q1] at ha
      simp only [Finset.mem_union] at ha
      rcases ha with (ha0 | ha1) | ha2
      · exact hTcQ a ha0
      · rw [Finset.mem_Ico, hP1Q, hL1Q] at ha1
        have := wordsFor_mono M.w (show 1 + (BitCodec.encode gq).length ≤ 1 + M.n by omega)
        unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
          RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase at hMemLe
        omega
      · rw [Finset.mem_Ico, hP2Q] at ha2
        unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
          RefuseParams.scratchCBase RefuseParams.outBufBase at hMemLe
        omega
    obtain ⟨c_end, hsEnd, htEnd, hqEnd, hTcEnd, hLpEnd, hHonEnd⟩ :=
      handleProg_post_query (Prim := Prim) M hB snap hLoop gq hqFit sub.1 hoLen c_q hQIn hQHi c_q1
        (by dsimp [c_q1]; rw [hpcQ])
        (by simp [c_q1, Function.update_of_ne (by decide : regP2 ≠ regS3), hP2Q])
        (by simp [c_q1, Function.update_of_ne (by decide : regL1 ≠ regS3), hL1Q]; omega)
        (by simp [c_q1, bits, outBits, hBitsEq])
        (by simp only [c_q1, Function.update_of_ne (by decide : regQLen ≠ regS3)]
            exact (hfrQ regQLen (by decide)).trans ((hfr2 regQLen (by decide)).trans hql1))
        (by simp only [c_q1, Function.update_of_ne (by decide : regTag ≠ regS3)]
            exact (hfrQ regTag (by decide)).trans ((hfr2 regTag (by decide)).trans htag1))
        (by simp only [c_q1, Function.update_of_ne (by decide : regParty ≠ regS3)]
            exact (hfrQ regParty (by decide)).trans ((hfr2 regParty (by decide)).trans hpty1))
        hRegsQ1
        (by dsimp [c_q1]; rw [hP2Q, hBitsEq, List.cons_append])
        (by dsimp [c_q1]; rw [hqQ, hq2, hq1, hc0q])
        hTcQ1
        (by dsimp [c_q1]; omega)
    exact ⟨c_end, hIfEq.trans hsEnd, htEnd, hqEnd, hTcEnd, hLpEnd, hHonEnd⟩
  choose f_end hf_end using hStepSub
  refine ⟨f_end, ?_, fun sub => (hf_end sub).2⟩
  rw [hs1, hs2, hs3, hsQ, simulateQ_bind, simulateQ_HasQuery_query]
  dsimp only [restrictAnsAt]
  rw [bind_map_left]
  refine bind_congr fun sub => ?_
  rw [(hf_end sub).1, simulateQ_pure]

private theorem card_le_of_forall_lt {s : Finset ℕ} {B : ℕ} (h : ∀ a ∈ s, a < B) :
    s.card ≤ B := by
  calc s.card ≤ (Finset.range B).card :=
        Finset.card_le_card fun a ha => Finset.mem_range.2 (h a ha)
    _ = B := Finset.card_range B

private theorem np_ramRunHaltsAt_to_main {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt
        spec w p maxTime Q S ansBudget memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _, h => h
  | fuel + 1, c, h => by
      have hSupp : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
          (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) =
        supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨h1, h2, h3, h4, h5, fun st hst => ?_⟩
      have hst' := h6 st (hSupp ▸ hst)
      cases st with
      | fault => exact hst'
      | next c' => exact np_ramRunHaltsAt_to_main spec hst'
      | halt _ _ => exact hst'

theorem initProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (initProg M) 16 0 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out σ => out = [] ∧ LoopInv M bankSize M.q σ)
      (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) := by
  obtain ⟨c₀, c', hLoad, hExec, ht', hq', hHon'⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main (Prim + SessG ℓ)
    (ramRunHaltsAt_of_supportAnsAt (Prim + SessG ℓ)
      (memOK := fun s => ∀ a ∈ s, a < bankSize)
      (shortAnsNonemptyAt_prim_sessG hNE hB.nAns_pos)
      (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
  rw [ramRunWithin_eq_ramExec M.w (initProg M) 16 16 c₀ (by omega), hExec] at ho
  simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
  exact ⟨[], c', ho, le_trans ht' (by decide), by omega, card_le_of_forall_lt hHon'.touched_lt,
    ⟨rfl, hHon'.toLoopInv⟩, hHon'.touched_lt⟩

theorem finProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize qRem snap) (b : Bool) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (finProg M) 16 0 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out _ => out = [b])
      snap (BitCodec.encode b) := by
  obtain ⟨c₀, c', hLoad, hExec, ht', hq', hTc'⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap hLoop b (by decide)
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main (Prim + SessG ℓ)
    (ramRunHaltsAt_of_supportAnsAt (Prim + SessG ℓ)
      (memOK := fun s => ∀ a ∈ s, a < bankSize)
      (shortAnsNonemptyAt_prim_sessG hNE hB.nAns_pos)
      (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
  rw [ramRunWithin_eq_ramExec M.w (finProg M) 16 16 c₀ (by omega), hExec] at ho
  simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
  exact ⟨[b], c', ho, le_trans ht' (by decide), by omega, card_le_of_forall_lt hTc', rfl, hTc'⟩

theorem handleProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (handleProg M) M.stepBudget 1 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun _ σ => LoopInv M bankSize qRem σ)
      snap (BitCodec.encode gq) := by
  obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  refine ⟨_, hLoad, np_ramRunHaltsAt_to_main (Prim + SessG ℓ)
    (ramRunHaltsAt_of_supportAnsAt (Prim + SessG ℓ)
      (memOK := fun s => ∀ a ∈ s, a < bankSize)
      (shortAnsNonemptyAt_prim_sessG hNE hB.nAns_pos)
      (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
  rw [ramRunWithin_eq_ramExec M.w (handleProg M) M.stepBudget M.stepBudget _ (by dsimp; omega)] at ho
  have hSuppEq : ∀ X : OracleComp (unifSpec + (Prim + SessG ℓ))
      (Option (List Bool × RAMCfg rRefuse)),
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
        (spec := Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => M.nAns)) X =
      supportAnsAt (spec := Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => M.nAns)) X :=
    fun _ => rfl
  rw [hSuppEq] at ho
  by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
  · obtain ⟨c_end, hExec, _, ht, hq, hTc, hLp, _⟩ :=
      handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
        M hB snap hLoop gq hqFit hRef _ hLoad (by unfold RefuseParams.stepBudget; omega)
    rw [hExec] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    exact ⟨[false], c_end, ho, le_trans ht (by unfold RefuseParams.stepBudget; omega),
      by omega, card_le_of_forall_lt hTc, hLp, hTc⟩
  · have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false :=
      Bool.eq_false_iff.2 hRef
    obtain ⟨f_end, hSim, hPost⟩ :=
      handleProg_pass_exec (bPrim := bPrim) M hB snap hLoop gq hqFit hPass _ hLoad
    rw [supportAnsAt, hSim, mem_support_bind_iff] at ho
    obtain ⟨sub, _, hoSub⟩ := ho
    rw [support_pure, Set.mem_singleton_iff] at hoSub
    obtain ⟨ht, hq, hTc, hLp, _⟩ := hPost sub
    exact ⟨_, f_end sub, hoSub, ht, by omega, card_le_of_forall_lt hTc, hLp, hTc⟩

private def instrNoQuery {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => false
  | _ => true

private theorem ramCanonQueriesWhere_of_noQuery {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ}
    (hNoQ : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrNoQuery ins = true) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _ => trivial
  | fuel + 1, c => by
      refine ⟨?_, fun st _ => ?_⟩
      · rcases hp : p[c.pc]? with _ | ins
        · trivial
        · have h := hNoQ c.pc ins hp
          match ins with
          | .query _ _ _ _ => cases h
          | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
          | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
      · cases st with
        | next c' => exact ramCanonQueriesWhere_of_noQuery hNoQ fuel c'
        | halt _ _ => trivial
        | fault => trivial

theorem initProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {qBufOK : ℕ → List Bool → Prop} {bPrim : Prim.Domain → ℕ} (M : RefuseParams) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (initProg M) 16
      (ansBudgetSum bPrim (fun _ => M.nAns)) (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) := by
  intro c₀ _
  refine ramCanonQueriesWhere_of_noQuery (fun pc ins hp => ?_) 16 c₀
  have hAll : (initProg M).all instrNoQuery = true := rfl
  exact List.all_eq_true.1 hAll ins (List.mem_of_getElem? hp)

theorem finProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {qBufOK : ℕ → List Bool → Prop} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (snap : RAMSnapshot rRefuse) (bs : List Bool) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (finProg M) 16
      (ansBudgetSum bPrim (fun _ => M.nAns)) snap bs := by
  intro c₀ _
  refine ramCanonQueriesWhere_of_noQuery (fun pc ins hp => ?_) 16 c₀
  have hAll : (finProg M).all instrNoQuery = true := rfl
  exact List.all_eq_true.1 hAll ins (List.mem_of_getElem? hp)

private def instrStaysGe {r : ℕ} (lo : ℕ) : RAMInstr r → Bool
  | .jump t => decide (lo ≤ t)
  | .branch _ t => decide (lo ≤ t)
  | .query _ _ _ _ => false
  | _ => true

private theorem ramCanonQueriesWhere_of_staysGe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime lo : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ}
    (hGe : ∀ (pc : ℕ), lo ≤ pc → ∀ (ins : RAMInstr r), p[pc]? = some ins →
      instrStaysGe lo ins = true) :
    ∀ fuel c, lo ≤ c.pc → ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, hpc => by
      refine ⟨?_, fun st hst => ?_⟩
      · rcases hp : p[c.pc]? with _ | ins
        · trivial
        · have h := hGe c.pc hpc ins hp
          match ins with
          | .query _ _ _ _ => cases h
          | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
          | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
      · cases st with
        | halt _ _ => trivial
        | fault => trivial
        | next c' =>
            have hSupp : RAMStep.next c' ∈
                support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) :=
              supportAnsAt_subset_support ansB _ hst
            refine ramCanonQueriesWhere_of_staysGe hGe fuel c' ?_
            unfold ramStepWithin at hSupp
            rcases hp : p[c.pc]? with _ | ins
            · simp [hp] at hSupp
            · have hIns := hGe c.pc hpc ins hp
              rw [hp] at hSupp
              by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
              · simp only [hPre, ↓reduceIte] at hSupp
                rw [mem_support_bind_iff] at hSupp
                obtain ⟨s0, hs0, hAfter⟩ := hSupp
                have hsNext : ∃ c0, s0 = .next c0 ∧ c0 = c' := by
                  cases s0 with
                  | fault => simp at hAfter
                  | halt out c0 => by_cases hT : c0.time ≤ maxTime <;> simp [hT] at hAfter
                  | next c0 =>
                      by_cases hT : c0.time ≤ maxTime
                      · simp [hT] at hAfter; exact ⟨c0, rfl, hAfter.symm⟩
                      · simp [hT] at hAfter
                obtain ⟨c0, rfl, rfl⟩ := hsNext
                unfold ramStep at hs0
                rw [hp] at hs0
                match ins with
                | .query _ _ _ _ => cases hIns
                | .jump t =>
                    simp only [instrStaysGe, decide_eq_true_eq] at hIns
                    simp at hs0; rcases hs0 with rfl; exact hIns
                | .branch cnd t =>
                    simp only [instrStaysGe, decide_eq_true_eq] at hIns
                    simp at hs0; rcases hs0 with rfl
                    dsimp only; split_ifs <;> omega
                | .const d v =>
                    by_cases hF : Fits w v <;> simp [hF] at hs0
                    rcases hs0 with rfl; dsimp only; omega
                | .copy d s =>
                    simp at hs0; rcases hs0 with rfl; dsimp only; omega
                | .bin f d i j =>
                    by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
                      simp [hF] at hs0
                    rcases hs0 with rfl; dsimp only; omega
                | .load d a =>
                    simp at hs0; rcases hs0 with rfl; dsimp only; omega
                | .store a s =>
                    simp at hs0; rcases hs0 with rfl; dsimp only; omega
                | .halt ptr len =>
                    by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
                      simp [hF] at hs0
                | .rand d s =>
                    rw [mem_support_bind_iff] at hs0
                    obtain ⟨v, _, hs0⟩ := hs0
                    by_cases hF : Fits w v.val <;> simp [hF] at hs0
                    rcases hs0 with rfl; dsimp only; omega
                | .macro tag p1 l1 p2 l2 =>
                    by_cases hF : Fits w (c.data.regs p1 + wordsFor w (c.data.regs l1)) <;>
                      simp [hF, RAMMacros.none] at hs0
              · simp [hPre] at hSupp

private def instrIsDet {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => false
  | .rand _ _ => false
  | .macro _ _ _ _ _ => false
  | _ => true

private theorem ramStepWithin_eq_pure_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (hDet : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrIsDet ins = true)
    (c : RAMCfg r) :
    ∃ s : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure s := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · exact ⟨.fault, rfl⟩
  · have hd := hDet c.pc ins hp
    by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
    · simp only [hPre, ↓reduceIte]
      unfold ramStep; rw [hp]
      match ins with
      | .query _ _ _ _ => cases hd
      | .rand _ _ => cases hd
      | .macro _ _ _ _ _ => cases hd
      | .const d v =>
          by_cases hF : Fits w v <;> simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
      | .copy d s =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .bin f d i j =>
          by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
            simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
      | .load d a =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .store a s =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .jump t =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .branch cnd t =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .halt ptr len =>
          by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
            simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
    · simp [hPre]

private theorem ramStepWithin_congr_instr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p₁ p₂ : RAMProgram r} {c : RAMCfg r}
    (hEq : p₁[c.pc]? = p₂[c.pc]?) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p₁ c =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p₂ c := by
  unfold ramStepWithin ramStep
  rw [hEq]

private theorem handleProg_staysGe_68 (M : RefuseParams) :
    ∀ (pc : ℕ), 68 ≤ pc → ∀ (ins : RAMInstr rRefuse),
      (handleProg M)[pc]? = some ins → instrStaysGe 68 ins = true := by
  let pre68 : RAMProgram rRefuse :=
    parseTagCode 0 ++ corrCheckCode M 29 388 ++
    [ .const regP1 M.qBufBase, .store regP1 regO, .copy regL1 regO ] ++
    streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3 44 ++
    [ .const regP2 M.pairBufBase, .query regP1 regL1 regP2 regS3 ]
  let tail68 : RAMProgram rRefuse :=
    [ .bin .sub regCurB regS3 regL1, .const regOutB M.outBufBase ] ++
    bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop
      regS1 regS2 regS3 70 ++
    [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174, .const regS2 2,
      .branch (.eq regTag regS2) 293, .jump 388 ] ++
    onSendCode M 99 388 ++ deliverLookupCode M 174 388 ++ injectParseCode M 293 388 ++
    [ .halt regOutB regAnsL ]
  have hSplit : handleProg M = pre68 ++ tail68 := by
    simp [handleProg, forwardAndExtractCode, pre68, tail68, List.append_assoc]
  have hPreLen : pre68.length = 68 := by simp [pre68]
  have hTailAll : tail68.all (instrStaysGe 68) = true := by
    simp only [tail68, onSendCode, deliverLookupCode, injectParseCode, rdBoundedNatCode,
      List.all_append, Bool.and_eq_true]
    repeat' constructor
  intro pc hpc ins hp
  rw [hSplit, List.getElem?_append_right (by rw [hPreLen]; exact hpc), hPreLen] at hp
  exact List.all_eq_true.1 hTailAll ins (List.mem_of_getElem? hp)

private theorem handleProg_det_ne67 (M : RefuseParams) :
    ∀ (pc : ℕ) (ins : RAMInstr rRefuse),
      (handleProg M)[pc]? = some ins → pc ≠ 67 → instrIsDet ins = true := by
  let pre67 : RAMProgram rRefuse :=
    parseTagCode 0 ++ corrCheckCode M 29 388 ++
    [ .const regP1 M.qBufBase, .store regP1 regO, .copy regL1 regO ] ++
    streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3 44 ++
    [ .const regP2 M.pairBufBase ]
  let tail68 : RAMProgram rRefuse :=
    [ .bin .sub regCurB regS3 regL1, .const regOutB M.outBufBase ] ++
    bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop
      regS1 regS2 regS3 70 ++
    [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174, .const regS2 2,
      .branch (.eq regTag regS2) 293, .jump 388 ] ++
    onSendCode M 99 388 ++ deliverLookupCode M 174 388 ++ injectParseCode M 293 388 ++
    [ .halt regOutB regAnsL ]
  have hSplit : handleProg M = pre67 ++ ([ .query regP1 regL1 regP2 regS3 ] ++ tail68) := by
    simp [handleProg, forwardAndExtractCode, pre67, tail68, List.append_assoc]
  have hPreLen : pre67.length = 67 := by simp [pre67]
  have hPreAll : pre67.all instrIsDet = true := by
    simp only [pre67, List.all_append, Bool.and_eq_true]; repeat' constructor
  have hTailAll : tail68.all instrIsDet = true := by
    simp only [tail68, onSendCode, deliverLookupCode, injectParseCode, rdBoundedNatCode,
      List.all_append, Bool.and_eq_true]
    repeat' constructor
  intro pc ins hp hne
  rw [hSplit] at hp
  by_cases hlt : pc < 67
  · rw [List.getElem?_append_left (by rw [hPreLen]; exact hlt)] at hp
    exact List.all_eq_true.1 hPreAll ins (List.mem_of_getElem? hp)
  · rw [List.getElem?_append_right (by rw [hPreLen]; omega), hPreLen,
      show pc - 67 = (pc - 68) + 1 by omega, List.singleton_append, List.getElem?_cons_succ] at hp
    exact List.all_eq_true.1 hTailAll ins (List.mem_of_getElem? hp)

theorem handleProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w
      (fun rawLen bs => rawLen ≤ 1 + M.n ∧
        ∃ gq' : (SessG ℓ).Domain, bs = BitCodec.encode (.inr gq' : (Prim + SessG ℓ).Domain))
      (handleProg M) M.stepBudget (ansBudgetSum bPrim (fun _ => M.nAns))
      snap (BitCodec.encode gq) := by
  let ansB : (Prim + SessG ℓ).Domain → ℕ := ansBudgetSum bPrim (fun _ => M.nAns)
  let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
    rawLen ≤ 1 + M.n ∧
      ∃ gq' : (SessG ℓ).Domain, bs = BitCodec.encode (.inr gq' : (Prim + SessG ℓ).Domain)
  have hTailGe : ∀ fuel c, 68 ≤ c.pc →
      ramCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (handleProg M) M.stepBudget ansB fuel c :=
    ramCanonQueriesWhere_of_staysGe (handleProg_staysGe_68 M)
  let p_probe : RAMProgram rRefuse := (handleProg M).set 67 (.halt regP1 regL1)
  have hp67_probe : p_probe[67]? = some (.halt regP1 regL1) := by
    dsimp [p_probe]
    rw [List.getElem?_set_self (by rw [handleProg_length]; decide)]
  have hp67_real : (handleProg M)[67]? = some (.query regP1 regL1 regP2 regS3) := by
    obtain ⟨_, _, hP41, _, _, _, _, _⟩ := handleProg_subprogs M
    exact (hP41 26 (by simp)).trans rfl
  have hp_ne67 : ∀ pc, pc ≠ 67 → (handleProg M)[pc]? = p_probe[pc]? := fun pc hne => by
    dsimp [p_probe]; rw [List.getElem?_set_ne (Ne.symm hne)]
  have hDetProbe : ∀ (pc : ℕ) (ins : RAMInstr rRefuse),
      p_probe[pc]? = some ins → instrIsDet ins = true := by
    intro pc ins hp
    by_cases h67 : pc = 67
    · subst h67; rw [hp67_probe] at hp; injection hp with hEq; subst hEq; rfl
    · rw [← hp_ne67 pc h67] at hp
      exact handleProg_det_ne67 M pc ins hp h67
  have hStepProbe : ∀ (fuel : ℕ) (c c_halt : RAMCfg rRefuse) (out : List Bool),
      ramExec (spec := Prim + SessG ℓ) M.w p_probe M.stepBudget c = pure (some (out, c_halt)) →
      (c_halt.pc = 388 ∨
        (c_halt.pc = 67 ∧ c_halt.data.regs regL1 ≤ 1 + M.n ∧
          out = BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain))) →
      ramCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (handleProg M) M.stepBudget ansB fuel c := by
    intro fuel
    induction fuel with
    | zero => intros; trivial
    | succ fuel ih =>
        intro c c_halt out hExP hCases
        have hTimeLt : c.time < M.stepBudget := by
          by_contra hGe
          unfold ramExec at hExP
          rw [show M.stepBudget - c.time = 0 by omega] at hExP
          simp [ramRunWithin] at hExP
        by_cases hpc67 : c.pc = 67
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hpc67, hp67_real]
            intro _
            rw [ramExec_step M.w p_probe M.stepBudget c hTimeLt] at hExP
            unfold ramStepWithin ramStep at hExP
            rw [hpc67, hp67_probe] at hExP
            dsimp only [ramInstrPreCost] at hExP
            by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs regL1)) ≤ M.stepBudget
            · simp only [hPre, ↓reduceIte] at hExP
              by_cases hFit : Fits M.w (c.data.regs regP1 + wordsFor M.w (c.data.regs regL1))
              · simp only [hFit, ↓reduceIte, pure_bind] at hExP
                by_cases hPostT2 : c.time + 1 + wordsFor M.w (c.data.regs regL1) ≤ M.stepBudget
                · simp only [hPostT2, ↓reduceIte, pure_bind] at hExP
                  have hEqS := congrArg support hExP
                  simp only [support_pure, Set.singleton_eq_singleton_iff, Option.some.injEq,
                    Prod.mk.injEq] at hEqS
                  obtain ⟨hOutEq, hCHaltEq⟩ := hEqS
                  have hCHaltPC : c_halt.pc = 67 := by rw [← hCHaltEq]
                  have hCHaltL1 : c_halt.data.regs regL1 = c.data.regs regL1 := by
                    rw [← hCHaltEq]
                  rcases hCases with h388 | ⟨_, hL1Le, hOutEnc⟩
                  · omega
                  · exact ⟨by omega, gq, hOutEq.trans hOutEnc⟩
                · simp [hPostT2] at hExP
              · simp [hFit] at hExP
            · simp [hPre] at hExP
          · cases st with
            | halt _ _ => trivial
            | fault => trivial
            | next c' =>
                have hSupp : RAMStep.next c' ∈
                    support (ramStepWithin (spec := Prim + SessG ℓ) M.w RAMMacros.none
                      M.stepBudget (handleProg M) c) :=
                  supportAnsAt_subset_support ansB _ hst
                unfold ramStepWithin ramStep at hSupp
                rw [hpc67, hp67_real] at hSupp
                dsimp only [ramInstrPreCost] at hSupp
                by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs regL1)) ≤ M.stepBudget
                · simp only [hPre, ↓reduceIte] at hSupp
                  by_cases hFit : Fits M.w (c.data.regs regP1 + wordsFor M.w (c.data.regs regL1))
                  · simp only [hFit, ↓reduceIte] at hSupp
                    rcases hDec : BitCodec.decode (α := (Prim + SessG ℓ).Domain) _ with _ | qr
                    · rw [hDec] at hSupp; simp at hSupp
                    · rw [hDec, bind_assoc, mem_support_bind_iff] at hSupp
                      obtain ⟨ans, _, hSupp⟩ := hSupp
                      by_cases hF2 :
                          Fits M.w
                            (BitCodec.encode (⟨qr.1, ans⟩ :
                              Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q')).length ∧
                          Fits M.w
                            (c.data.regs regP2 +
                              (packBits M.w
                                (BitCodec.encode (⟨qr.1, ans⟩ :
                                  Σ q' : (Prim + SessG ℓ).Domain,
                                    (Prim + SessG ℓ).Range q'))).length)
                      · simp only [hF2] at hSupp
                        by_cases hT2 : c.time + 1 + wordsFor M.w (c.data.regs regL1) +
                            (packBits M.w
                              (BitCodec.encode (⟨qr.1, ans⟩ :
                                Σ q' : (Prim + SessG ℓ).Domain,
                                  (Prim + SessG ℓ).Range q'))).length ≤ M.stepBudget <;>
                          simp [hT2] at hSupp
                        rcases hSupp with rfl
                        exact hTailGe fuel _ (by dsimp only; omega)
                      · simp [hF2] at hSupp
                  · simp [hFit] at hSupp
                · simp [hPre] at hSupp
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hp_ne67 c.pc hpc67]
            rcases hp : p_probe[c.pc]? with _ | ins
            · trivial
            · have hd := hDetProbe c.pc ins hp
              match ins with
              | .query _ _ _ _ => cases hd
              | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
              | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
          · rw [ramStepWithin_congr_instr (hp_ne67 c.pc hpc67)] at hst
            obtain ⟨s, hs⟩ := ramStepWithin_eq_pure_of_det (spec := Prim + SessG ℓ)
              (w := M.w) (maxTime := M.stepBudget) hDetProbe c
            rw [hs] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            rcases hst with rfl
            rw [ramExec_step M.w p_probe M.stepBudget c hTimeLt, hs, pure_bind] at hExP
            cases st with
            | fault => simp at hExP
            | halt _ _ => trivial
            | next c' => exact ih c' c_halt out hExP hCases
  intro c₀ hLoad
  obtain ⟨hLoadEq, _, _, _⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  rw [hLoad] at hLoadEq
  injection hLoadEq with hC0
  have hc0pc : c₀.pc = 0 := by rw [hC0]
  have hc0t : c₀.time = 0 := by rw [hC0]
  have hc0r : c₀.data.regs = snap.data.regs := by rw [hC0]
  have hc0m : c₀.data.mem = writeWords snap.data.mem 0
      ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) := by rw [hC0]
  obtain ⟨hP0, hP29, hP41, _, _, _, _, hp388⟩ := handleProg_subprogs M
  have hP0_probe : ProgAt p_probe 0 (parseTagCode 0) := fun k hk => by
    rw [← hp_ne67 _ (by rw [parseTagCode_length] at hk; omega)]; exact hP0 k hk
  have hP29_probe : ProgAt p_probe 29 (corrCheckCode M 29 388) := fun k hk => by
    rw [← hp_ne67 _ (by rw [corrCheckCode_length] at hk; omega)]; exact hP29 k hk
  have hBudget30 : 30 ≤ M.stepBudget := by unfold RefuseParams.stepBudget; omega
  by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
  · have hw := hB.w_ge
    have hTopFit := hB.memTop_fits
    obtain ⟨c₁, hs1, hpc1, _, _, htag1, hpty1, _, _, ht1, hfr1⟩ :=
      parseTagCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) hw hP0_probe
        snap.data.mem gq c₀ hc0pc (hc0r ▸ hLoop.z_eq) (hc0r ▸ hLoop.o_eq) hc0m (by omega)
    obtain ⟨c₂, hs2, hpc2, hOB2, hAL2, _, _, _, ht2, _⟩ :=
      corrCheckCode_refuse (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP29_probe
        gq c₁ hpc1 ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq))
        ((hfr1 regO (by decide)).trans (hc0r ▸ hLoop.o_eq)) htag1 hpty1
        (by rwa [hfr1 regEpA (by decide), hfr1 regEpB (by decide), hc0r]) (by omega)
    have hw1 : wordsFor M.w 1 = 1 := by
      rw [wordsFor_pos_eq (by omega) (by decide), Nat.div_eq_of_lt (by omega)]
    have hp388_probe : p_probe[c₂.pc]? = some (.halt regOutB regAnsL) := by
      rw [hpc2, ← hp_ne67 388 (by decide)]; exact hp388
    have hFitH : Fits M.w (c₂.data.regs regOutB + wordsFor M.w (c₂.data.regs regAnsL)) := by
      rw [hOB2, hAL2, hw1]
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase at hTopFit
      unfold Fits at hTopFit ⊢; omega
    have hsH := exec_halt (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
      (p := p_probe) (ptr := regOutB) (len := regAnsL) c₂ hp388_probe hFitH
      (by rw [hAL2, hw1]; omega)
    exact hStepProbe M.stepBudget c₀ _ _ (hs1.trans (hs2.trans hsH)) (Or.inl hpc2)
  · have hw := hB.w_ge
    have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false :=
      Bool.eq_false_iff.2 hRef
    have hBudgetPre : 23 * M.n + 60 ≤ M.stepBudget := by unfold RefuseParams.stepBudget; omega
    obtain ⟨c₁, hs1, hpc1, hmem1, hql1, htag1, hpty1, _, _, ht1, hfr1⟩ :=
      parseTagCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) hw hP0_probe
        snap.data.mem gq c₀ hc0pc (hc0r ▸ hLoop.z_eq) (hc0r ▸ hLoop.o_eq) hc0m (by omega)
    obtain ⟨c₂, hs2, hpc2, hmem2, _, _, ht2, hfr2⟩ :=
      corrCheckCode_pass (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP29_probe
        gq c₁ hpc1 ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq)) htag1 hpty1
        (by rwa [hfr1 regEpA (by decide), hfr1 regEpB (by decide), hc0r]) (by omega)
    obtain ⟨c_q, hs3, hpcQ, _, hL1Q, _, _, hTimePreQ, _, hFitQ, hUnpQ, _, _, _, _⟩ :=
      forwardAndExtract_pre (Prim := Prim) (maxTime := M.stepBudget) (p := p_probe)
        (basePC := 41) M hB
        (fun k hk => by
          have hkL : k < (forwardAndExtractCode M 41).length := by
            rw [forwardAndExtractCode_length]; omega
          rw [← hp_ne67 (41 + k) (by omega), List.getElem?_eq_getElem hkL]
          exact hP41 k hkL)
        snap.data.mem gq hqFit c₂ hpc2
        ((hfr2 regZ (by decide)).trans ((hfr1 regZ (by decide)).trans (hc0r ▸ hLoop.z_eq)))
        ((hfr2 regO (by decide)).trans ((hfr1 regO (by decide)).trans (hc0r ▸ hLoop.o_eq)))
        ((hfr2 regWidth (by decide)).trans ((hfr1 regWidth (by decide)).trans (hc0r ▸ hLoop.w_eq)))
        ((hfr2 regQLen (by decide)).trans hql1)
        (hmem2.trans (hmem1.trans hc0m)) (by omega)
    have hNW1 : wordsFor M.w (1 + M.n) ≤ M.n + 1 := by
      have := wordsFor_le_self M.w (1 + M.n); omega
    have hsH := exec_halt (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
      (p := p_probe) (ptr := regP1) (len := regL1) c_q
      (by rw [hpcQ]; exact hp67_probe) hFitQ (by omega)
    rw [hUnpQ] at hsH
    exact hStepProbe M.stepBudget c₀ _ _ (hs1.trans (hs2.trans (hs3.trans hsH)))
      (Or.inr ⟨hpcQ, by dsimp only; rw [hL1Q]; omega, rfl⟩)

end HandlePhase

/-! ## §5. Complete `refuseCorrB0Transducer`, `descBits` bound, and `evalKernel` equivalence -/

section TransducerEquiv

/-- Standalone DSL-free native `OracleRAMTransducer` implementing `RefuseB0.refuseCorrB0`. -/
@[expose] def refuseCorrB0Transducer (M : RefuseParams) : OracleRAMTransducer where
  r := rRefuse
  initP := initProg M
  handleP := handleProg M
  finishP := finProg M
  tInit := 16
  tStep := M.stepBudget
  tFin := 16
  tStepK := []

private def instrImm {r : ℕ} : RAMInstr r → ℕ
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

private theorem ramInstrBits_le_500 (ins : RAMInstr rRefuse) (hImm : instrImm ins < 2 ^ 192) :
    ramInstrBits ins ≤ 500 := by
  have hReg : ∀ rg : Fin rRefuse, natFieldBits rg.val ≤ 12 := fun rg =>
    natFieldBits_le_of_lt_pow (k := 5) (lt_trans rg.isLt (by decide))
  have hImmB : natFieldBits (instrImm ins) ≤ 386 := natFieldBits_le_of_lt_pow (k := 192) hImm
  cases ins with
  | const d _ => dsimp [instrImm] at hImmB; dsimp [ramInstrBits]; have := hReg d; omega
  | copy d s | load d s | store d s | rand d s | halt d s =>
      dsimp [ramInstrBits]; have := hReg d; have := hReg s; omega
  | bin _ d i j => dsimp [ramInstrBits]; have := hReg d; have := hReg i; have := hReg j; omega
  | jump _ => dsimp [instrImm] at hImmB; dsimp [ramInstrBits]; omega
  | branch cnd _ =>
      dsimp [instrImm] at hImmB
      cases cnd with | eq i j | lt i j => dsimp [ramInstrBits]; have := hReg i; have := hReg j; omega
  | query p l o n | «macro» _ p l o n =>
      dsimp [instrImm] at hImmB; dsimp [ramInstrBits]
      have := hReg p; have := hReg l; have := hReg o; have := hReg n; omega

private theorem sum_ramInstrBits_le_500 :
    ∀ (ps : RAMProgram rRefuse),
      (∀ ins ∈ ps, instrImm ins < 2 ^ 192) →
      (ps.map ramInstrBits).sum ≤ 500 * ps.length
  | [], _ => by simp
  | ins :: rest, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hHead := ramInstrBits_le_500 ins (h ins (List.mem_cons_self ..))
      have hTail := sum_ramInstrBits_le_500 rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega

private def ProgImmLt (B : ℕ) (ps : RAMProgram rRefuse) : Prop :=
  ∀ ins ∈ ps, instrImm ins < B

@[simp] private theorem progImmLt_append {B : ℕ} {a b : RAMProgram rRefuse} :
    ProgImmLt B (a ++ b) ↔ ProgImmLt B a ∧ ProgImmLt B b := by
  simp [ProgImmLt, List.mem_append, or_imp, forall_and]

@[simp] private theorem progImmLt_cons {B : ℕ} {x : RAMInstr rRefuse} {xs : RAMProgram rRefuse} :
    ProgImmLt B (x :: xs) ↔ instrImm x < B ∧ ProgImmLt B xs := by
  simp [ProgImmLt]

@[simp] private theorem progImmLt_nil {B : ℕ} : ProgImmLt B [] := by
  simp [ProgImmLt]

theorem refuseCorrB0Transducer_descBits_lt {bankSize : ℕ} (M : RefuseParams)
    (hB : M.BoundsOK bankSize) :
    (refuseCorrB0Transducer M).descBits < 2 ^ 20 := by
  have hwLe := hB.w_le
  have hPowLe : 2 ^ M.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwLe
  have hTop192 : M.memTop < 2 ^ 192 := lt_of_lt_of_le hB.memTop_fits hPowLe
  have hBits192 : 1 + M.n + M.nAns + M.ctCap + 16 < 2 ^ 192 := lt_of_lt_of_le hB.bits_fit hPowLe
  have hSubTop : M.qBufBase < M.memTop ∧ M.pairBufBase < M.memTop ∧ M.outBufBase < M.memTop ∧
      M.scratchCBase < M.memTop ∧ M.transBase < M.memTop ∧ M.arenaBase < M.memTop := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase RefuseParams.inEnd; omega
  have hS1 := sum_ramInstrBits_le_500 (initProg M) (show ProgImmLt (2 ^ 192) (initProg M) by
    simp only [initProg, progImmLt_cons, progImmLt_nil, instrImm, and_true]
    (repeat' apply And.intro) <;> omega)
  have hS3 := sum_ramInstrBits_le_500 (finProg M) (show ProgImmLt (2 ^ 192) (finProg M) by
    simp only [finProg, progImmLt_cons, progImmLt_nil, instrImm, and_true]
    (repeat' apply And.intro) <;> omega)
  have hS2 := sum_ramInstrBits_le_500 (handleProg M) (show ProgImmLt (2 ^ 192) (handleProg M) by
    simp only [handleProg, parseTagCode, corrCheckCode, forwardAndExtractCode, streamAppendCode,
      bitSlicePackCode, onSendCode, onSendPreA, onSendPreB, onSendSuf, deliverLookupCode,
      wordsEqCode, onAcceptSubCode, injectParseCode, rdBoundedNatCode, rdBitCode,
      progImmLt_append, progImmLt_cons, progImmLt_nil, instrImm, and_true]
    (repeat' apply And.intro) <;> omega)
  rw [initProg_length] at hS1; rw [handleProg_length] at hS2; rw [finProg_length] at hS3
  have hR : natFieldBits rRefuse ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hL1 : natFieldBits 10 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hL2 : natFieldBits 389 ≤ 20 := natFieldBits_le_of_lt_pow (k := 9) (by decide)
  have hL3 : natFieldBits 6 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  unfold OracleRAMTransducer.descBits refuseCorrB0Transducer ramProgramBits
  dsimp only; rw [initProg_length, handleProg_length, finProg_length]; omega

/-- Lift a `SessG ℓ` adversary computation into `unifSpec + (Prim + SessG ℓ)` by routing game
queries into `.inr (.inr ·)`. -/
@[expose] def liftSessToPrim {ιP : Type} (Prim : OracleSpec ιP) (ℓ : ℕ) :
    QueryImpl (unifSpec + SessG ℓ) (OracleComp (unifSpec + (Prim + SessG ℓ)))
  | .inl u => (OracleSpec.query (spec := unifSpec + (Prim + SessG ℓ)) (.inl u) :
      OracleComp (unifSpec + (Prim + SessG ℓ)) (unifSpec.Range u))
  | .inr gq => (OracleSpec.query (spec := unifSpec + (Prim + SessG ℓ)) (.inr (.inr gq)) :
      OracleComp (unifSpec + (Prim + SessG ℓ)) ((SessG ℓ).Range gq))

/-- Honest-answer side condition on `Prim + SessG ℓ` for `refuseCorrB0Transducer M`. -/
@[expose] def refuseHonestOnly {ιP : Type} (Prim : OracleSpec ιP) {ℓ : ℕ} (M : RefuseParams) :
    (q : (Prim + SessG ℓ).Domain) → (Prim + SessG ℓ).Range q → Prop
  | .inl _, _ => True
  | .inr gq, ans => SessHonestAns M.ctCap M.w gq ans

private theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem refuseCorrB0Impl_inr_run {ℓ : ℕ} (gq : (SessG ℓ).Domain) (rs : RefuseState Bytes) :
    ((refuseCorrB0Impl (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512)
        (C := Bytes) (.inr gq)).run rs) =
      if shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq then
        match gq with
        | .inr _ => pure (none, rs)
        | .inl q' =>
            (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr (.inl q')) :
              OracleComp (unifSpec + SessG ℓ) ((SessG ℓ).Range (.inl q'))) >>=
              fun res => pure (res, refuseStepState (.inl q') res rs)
      else
        (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr gq) :
          OracleComp (unifSpec + SessG ℓ) ((SessG ℓ).Range gq)) >>=
          fun res => pure (res, refuseStepState gq res rs) := by
  rcases gq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change (refuseTransmit (P, m, r)).run rs = _
    unfold refuseTransmit transmitQuery shouldRefuseCorr
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run, bind_assoc,
      pure_bind]
    exact bind_congr fun res => by cases res <;> rfl
  · change (refuseChall (P, m₀, m₁, r)).run rs = _
    unfold refuseChall challQuery shouldRefuseCorr
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run, bind_assoc,
      pure_bind]
    exact bind_congr fun res => by cases res <;> rfl
  · change (refuseDeliver (P, c)).run rs = _
    unfold refuseDeliver deliverQuery shouldRefuseCorr
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run, bind_assoc,
      pure_bind]
    refine bind_congr fun res => ?_
    rcases res with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> rfl
  · change (refuseInject (P, c)).run rs = _
    unfold refuseInject injectQuery shouldRefuseCorr
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run, bind_assoc,
      pure_bind]
    refine bind_congr fun res => ?_
    rcases res with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> rfl
  · change (refuseCorr P).run rs = _
    unfold refuseCorr corrQuery shouldRefuseCorr
    cases P with
    | A => simp [refuseStepState]
    | B =>
        simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_self_eq_true, Bool.true_and]
        by_cases hC : ((rs.epoch .B == 0) || decide (rs.epoch .A < 10)) = true
        · simp [hC]
        · simp [hC, refuseStepState]

private theorem evalRAMPhase_eq_ramExec_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs =
      (ramExec (spec := W) w p fuel c₀ >>= fun o =>
        match o with
        | some (out, c) => pure (out, ⟨c.data, c.touched⟩)
        | none => pure ([], RAMSnapshot.empty r)) := by
  unfold evalRAMPhase
  rw [ramRunPhase_eq_ramExec, hLoad]
  rfl

theorem runRAMHandleLoop_eq_refuseCorrB0 {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    let honestW' := fun (q : (Prim + SessG ℓ).Domain) a =>
      refuseHonestOnly Prim M q a ∧ ShortAnsAt (Prim + SessG ℓ) ansB q a
    ∀ (oa : OracleComp (unifSpec + SessG ℓ) Bool) (qRem : ℕ),
      MakesAtMostQueries oa qRem →
      AllGameQueriesFit M.n oa →
      ∀ (es : List TransRec) (rs : RefuseState Bytes) (snap : RAMSnapshot rRefuse)
        (K : Bool → RAMSnapshot rRefuse →
          OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW') Bool)
        (g : Bool → OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW') Bool),
        HonestInv M bankSize qRem es rs snap →
        (∀ b es' rs' snap', HonestInv M bankSize 0 es' rs' snap' ∨
            (∃ q', HonestInv M bankSize q' es' rs' snap') →
          K b snap' = g b) →
        (simulateQ (restrictHonest honestW')
          (runRAMHandleLoop (W_chal := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
            (fun _ => M.stepBudget) (gameOf (SessG ℓ)) (nativeWire false) oa qRem snap) >>=
          fun bs => K bs.1 bs.2) =
        (simulateQ (restrictHonest honestW')
          (simulateQ (liftSessToPrim Prim ℓ)
            ((simulateQ refuseCorrB0Impl oa).run rs)) >>=
          fun br => g br.1) := by
  intro ansB honestW' oa
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro qRem _ _ es rs snap K g hHon hKg
      simp only [runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure, StateT.run_pure,
        pure_bind]
      exact hKg b es rs snap (Or.inr ⟨qRem, hHon⟩)
  | query_bind t mx ih =>
      intro qRem hQB hFit es rs snap K g hHon hKg
      rcases t with u | gq
      · simp only [MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hQB
        have hQB' : ∀ v, MakesAtMostQueries (mx v) qRem :=
          fun v => by simpa [MakesAtMostQueries] using hQB.2 v
        have hFit' : ∀ v, AllGameQueriesFit M.n (mx v) := hFit
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have hImplInl : ((refuseCorrB0Impl (St := GhostState Bytes) (Msg := Plain ℓ)
            (Coins := BitVec 512) (C := Bytes) (.inl u)).run rs) =
            ((OracleSpec.query (spec := unifSpec + SessG ℓ) (.inl u) :
              OracleComp (unifSpec + SessG ℓ) (unifSpec.Range u)) >>=
              fun v => pure (v, rs)) := rfl
        rw [StateT.run_bind, hImplInl]
        simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, liftSessToPrim, restrictHonest]
        exact bind_congr fun v => ih v qRem (hQB' v) (hFit' v) es rs snap K g hHon hKg
      · simp only [MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hQB
        have hqPos : 0 < qRem := hQB.1.resolve_left (by simp)
        obtain ⟨qRem', rfl⟩ : ∃ qRem', qRem = qRem' + 1 := ⟨qRem - 1, by omega⟩
        have hQB' : ∀ ans, MakesAtMostQueries (mx ans) qRem' :=
          fun ans => by simpa [MakesAtMostQueries] using hQB.2 ans
        obtain ⟨hqFit, hFit'⟩ :
            (BitCodec.encode gq).length ≤ M.n ∧ ∀ ans, AllGameQueriesFit M.n (mx ans) := hFit
        obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hHon.toLoopInv gq hqFit
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [StateT.run_bind, refuseCorrB0Impl_inr_run]
        have hEpEq : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq =
            shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq := by
          rw [hHon.epA_eq, hHon.epB_eq]
        by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
        · have hRefRS : shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq = true :=
            hEpEq ▸ hRef
          rcases gq with (((_ | _) | _) | _) | P
          · simp [shouldRefuseCorr] at hRef
          · simp [shouldRefuseCorr] at hRef
          · simp [shouldRefuseCorr] at hRef
          · simp [shouldRefuseCorr] at hRef
          · obtain ⟨c_end, hExec, _, _, _, _, _, hHonStep⟩ :=
              handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
                M hB snap hHon.toLoopInv (.inr P) hqFit hRef _ hLoad
                (by unfold RefuseParams.stepBudget; omega)
            have hEncInrP : (gameOf (SessG ℓ)).encQ (.inr P) =
                BitCodec.encode (.inr P : (SessG ℓ).Domain) := rfl
            have hPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none
                (handleProg M) M.stepBudget snap ((gameOf (SessG ℓ)).encQ (.inr P)) =
                pure ([false], ⟨c_end.data, c_end.touched⟩) := by
              rw [hEncInrP, evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind]
            rw [hPhase, hRefRS]
            simp only [↓reduceIte, pure_bind, simulateQ_pure,
              decR_gameOf_sessG_corr_false]
            exact ih none qRem' (hQB' none) (hFit' none) es rs ⟨c_end.data, c_end.touched⟩ K g
              (hHonStep es rs hHon) hKg
        · have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq =
              false := Bool.eq_false_iff.2 hRef
          have hPassRS : shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq = false :=
            hEpEq ▸ hPass
          obtain ⟨f_end, hSimAns, hPost⟩ :=
            handleProg_pass_exec (bPrim := bPrim) M hB snap hHon.toLoopInv gq hqFit hPass _ hLoad
          have hEncGQ : (gameOf (SessG ℓ)).encQ gq = BitCodec.encode gq := rfl
          have hPhaseH : simulateQ (restrictHonest honestW')
              (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
                M.stepBudget snap ((gameOf (SessG ℓ)).encQ gq)) =
              ((OracleSpec.query (spec := unifSpec + specHonest (Prim + SessG ℓ) honestW')
                  (.inr (.inr gq)) :
                  OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW')
                    { a : (SessG ℓ).Range gq // honestW' (.inr gq) a }) >>= fun s =>
                pure (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) s.1,
                  ⟨(f_end ⟨s.1, s.2.2⟩).data, (f_end ⟨s.1, s.2.2⟩).touched⟩)) := by
            rw [hEncGQ, ← simulateQ_narrowHonest ansB (refuseHonestOnly Prim M),
              evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, hSimAns, bind_assoc,
              simulateQ_bind]
            simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
              narrowHonest, bind_map_left]
            refine bind_congr fun s => ?_
            simp
          rw [hPhaseH, hPassRS]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map, liftSessToPrim, restrictHonest,
            bind_map_left, pure_bind]
          refine bind_congr fun s => ?_
          rw [decR_gameOf_sessG_encode]
          obtain ⟨_, _, _, _, hHonSub⟩ := hPost ⟨s.1, s.2.2⟩
          obtain ⟨es', hHon'⟩ := hHonSub es rs hHon s.2.1
          exact ih s.1 qRem' (hQB' s.1) (hFit' s.1) es' (refuseStepState gq s.1 rs)
            ⟨(f_end ⟨s.1, s.2.2⟩).data, (f_end ⟨s.1, s.2.2⟩).touched⟩ K g hHon' hKg

/-- **Main observational equivalence of `refuseCorrB0Transducer`:**
along all execution paths whose `(Prim + SessG ℓ)` answers satisfy `SessHonestAns M.ctCap M.w` and
`ShortAnsAt … (ansBudgetSum bPrim (fun _ => M.nAns))`, running `refuseCorrB0Transducer M` on any
`oa` with `MakesAtMostQueries oa M.q` and `AllGameQueriesFit M.n oa` produces the exact same
computation tree as `simulateQ (liftSessToPrim Prim ℓ) (refuseCorrB0 oa)`. -/
theorem evalKernel_eq_lift_refuseCorrB0 {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (oa : OracleComp (unifSpec + SessG ℓ) Bool)
    (hQB : MakesAtMostQueries oa M.q)
    (hFit : AllGameQueriesFit M.n oa) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    let honestW' := fun (q : (Prim + SessG ℓ).Domain) a =>
      refuseHonestOnly Prim M q a ∧ ShortAnsAt (Prim + SessG ℓ) ansB q a
    simulateQ (restrictHonest honestW')
      ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none (refuseWire Prim ℓ)
        (fun _ => oa) () M.q) =
    simulateQ (restrictHonest honestW')
      (simulateQ (liftSessToPrim Prim ℓ) (refuseCorrB0 oa)) := by
  intro ansB honestW'
  obtain ⟨c₀, c_init, hLoad0, hExec0, _, _, hHon0⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  have hEncIn : (refuseWire Prim ℓ).cIn.encode () = BitCodec.encode () := rfl
  have hInitPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
      (RAMSnapshot.empty rRefuse) ((refuseWire Prim ℓ).cIn.encode ()) =
      pure ([], ⟨c_init.data, c_init.touched⟩) := by
    rw [hEncIn, evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]
  unfold OracleRAMTransducer.evalKernel refuseCorrB0Transducer refuseCorrB0
  dsimp only [stepFuel]
  change simulateQ (restrictHonest honestW')
      (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
        (RAMSnapshot.empty rRefuse) ((refuseWire Prim ℓ).cIn.encode ()) >>= fun p₀ =>
        runRAMHandleLoop (W_chal := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
          (fun _ => M.stepBudget) (gameOf (SessG ℓ)) (nativeWire false) oa M.q p₀.2 >>= fun bs =>
        evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16 bs.2
          ((refuseWire Prim ℓ).cAOut.encode bs.1) >>= fun outP =>
        pure ((refuseWire Prim ℓ).cOut.decodeOut outP.1)) =
    simulateQ (restrictHonest honestW')
      (simulateQ (liftSessToPrim Prim ℓ) (Prod.fst <$> (simulateQ refuseCorrB0Impl oa).run {}))
  rw [hInitPhase, pure_bind, simulateQ_bind, map_eq_bind_pure_comp,
    simulateQ_bind, simulateQ_bind]
  dsimp only [Function.comp_apply]
  simp only [simulateQ_pure]
  refine runRAMHandleLoop_eq_refuseCorrB0 (Prim := Prim) (bPrim := bPrim) M hB oa M.q hQB hFit []
    {} ⟨c_init.data, c_init.touched⟩
    (fun b snap' =>
      simulateQ (restrictHonest honestW')
        (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16 snap'
          ((refuseWire Prim ℓ).cAOut.encode b) >>= fun outP =>
        pure ((refuseWire Prim ℓ).cOut.decodeOut outP.1)))
    (fun b => pure b) hHon0 fun b es' rs' snap' hH => ?_
  have ⟨qRem', hLp⟩ : ∃ qRem', LoopInv M bankSize qRem' snap' := by
    rcases hH with h0 | ⟨q', hq'⟩
    · exact ⟨0, h0.toLoopInv⟩
    · exact ⟨q', hq'.toLoopInv⟩
  obtain ⟨c_f0, c_f1, hLoadF, hExecF, _, _, _⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap' hLp b (by decide)
  have hEncB : (refuseWire Prim ℓ).cAOut.encode b = BitCodec.encode b := rfl
  have hFinPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16
      snap' ((refuseWire Prim ℓ).cAOut.encode b) = pure ([b], ⟨c_f1.data, c_f1.touched⟩) := by
    rw [hEncB, evalRAMPhase_eq_ramExec_bind hLoadF, hExecF, pure_bind]
  rw [hFinPhase, pure_bind, simulateQ_pure]
  have hDecB : (refuseWire Prim ℓ).cOut.decodeOut [b] = b := by
    unfold refuseWire WireCodec.decodeOut nativeWire
    cases b <;> rfl
  rw [hDecB]

/-- Pure evaluation shape of `initProg M` (`0` queries). -/
theorem initProg_eval_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize) :
    ∃ snap₀ : RAMSnapshot rRefuse,
      evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
        (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = pure ([], snap₀) := by
  obtain ⟨c₀, c_init, hLoad0, hExec0, _, _, _⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  exact ⟨⟨c_init.data, c_init.touched⟩,
    by rw [evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]⟩

/-- Pure evaluation shape of `finProg M` (`0` queries). -/
theorem finProg_eval_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLp : LoopInv M bankSize qRem snap) (b : Bool) :
    ∃ snap₁ : RAMSnapshot rRefuse,
      evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16
        snap [b] = pure ([b], snap₁) := by
  obtain ⟨c_f0, c_f1, hLoadF, hExecF, _, _, _⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap hLp b (by decide)
  have hLoadF' : ramLoad M.w snap [b] = some c_f0 := hLoadF
  exact ⟨⟨c_f1.data, c_f1.touched⟩,
    by rw [evalRAMPhase_eq_ramExec_bind hLoadF', hExecF, pure_bind]⟩

/-- Full `Step1Spec`-ready halting + answer-round-trip + `restrictAnsAt` evaluation shape for
`handleProg M`. -/
theorem handleProg_haltsStep_and_eval {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (handleProg M) M.stepBudget 1 bankSize
      ansB (fun s => ∀ a ∈ s, a < bankSize)
      (fun outBits σ =>
        outBits.length ≤ M.nAns ∧
        BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
          BitCodec.encode gq ++ outBits ∧
        LoopInv M bankSize qRem σ)
      snap (BitCodec.encode gq) ∧
    ((∃ snap',
        simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M) M.stepBudget
            snap (BitCodec.encode gq)) = pure ([false], snap')) ∨
     (∃ k_end : { a : (Prim + SessG ℓ).Range (.inr gq) //
          ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a } → List Bool × RAMSnapshot rRefuse,
        simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M) M.stepBudget
            snap (BitCodec.encode gq)) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
            (.inr (.inr gq)) :
            OracleComp (unifSpec + specAnsAt (Prim + SessG ℓ) ansB) _) >>=
          fun sub => pure (k_end sub)))) := by
  intro ansB
  obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  have hFalseSigma : ∀ q' : (SessG ℓ).Domain,
      BitCodec.encode (⟨q', (gameOf (SessG ℓ)).decR q' [false]⟩ : Σ x, (SessG ℓ).Range x) =
        BitCodec.encode q' ++ [false] := by
    intro q'
    rcases q' with (((q1 | q2) | q3) | q4) | q5 <;> rfl
  refine ⟨⟨_, hLoad, np_ramRunHaltsAt_to_main (Prim + SessG ℓ)
    (ramRunHaltsAt_of_supportAnsAt (Prim + SessG ℓ)
      (memOK := fun s => ∀ a ∈ s, a < bankSize)
      (shortAnsNonemptyAt_prim_sessG hNE hB.nAns_pos)
      (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩, ?_⟩
  · rw [ramRunWithin_eq_ramExec M.w (handleProg M) M.stepBudget M.stepBudget _
      (by dsimp; omega)] at ho
    have hSuppEq : ∀ X : OracleComp (unifSpec + (Prim + SessG ℓ))
        (Option (List Bool × RAMCfg rRefuse)),
        Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
          (spec := Prim + SessG ℓ) ansB X =
        supportAnsAt (spec := Prim + SessG ℓ) ansB X :=
      fun _ => rfl
    rw [hSuppEq] at ho
    by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
    · obtain ⟨c_end, hExec, _, ht, hq, hTc, hLp, _⟩ :=
        handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
          M hB snap hLoop gq hqFit hRef _ hLoad (by unfold RefuseParams.stepBudget; omega)
      rw [hExec] at ho
      simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
      exact ⟨[false], c_end, ho, le_trans ht (by unfold RefuseParams.stepBudget; omega),
        by omega, card_le_of_forall_lt hTc,
        ⟨hB.nAns_pos, hFalseSigma gq, hLp⟩, hTc⟩
    · have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false :=
        Bool.eq_false_iff.2 hRef
      obtain ⟨f_end, hSim, hPost⟩ :=
        handleProg_pass_exec (bPrim := bPrim) M hB snap hLoop gq hqFit hPass _ hLoad
      rw [supportAnsAt, hSim, mem_support_bind_iff] at ho
      obtain ⟨sub, _, hoSub⟩ := ho
      rw [support_pure, Set.mem_singleton_iff] at hoSub
      obtain ⟨ht, hq, hTc, hLp, _⟩ := hPost sub
      have hoLen := shortAns_inr_sessG_len sub.2
      have hDecE := decR_gameOf_sessG_encode (ℓ := ℓ) gq sub.1
      have hInrSig := encode_prim_sessG_inr (Prim := Prim) gq sub.1
      have hSig : BitCodec.encode (⟨gq, sub.1⟩ : Σ q', (SessG ℓ).Range q') =
          BitCodec.encode gq ++ @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1 := by
        injection hInrSig with _ hTail
      exact ⟨_, f_end sub, hoSub, ht, by omega, card_le_of_forall_lt hTc,
        ⟨hoLen, by rw [hDecE, hSig], hLp⟩, hTc⟩
  · by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
    · obtain ⟨c_end, hExec, _, _, _, _, _, _⟩ :=
        handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
          M hB snap hLoop gq hqFit hRef _ hLoad (by unfold RefuseParams.stepBudget; omega)
      refine Or.inl ⟨⟨c_end.data, c_end.touched⟩, ?_⟩
      rw [evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind, simulateQ_pure]
    · have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false :=
        Bool.eq_false_iff.2 hRef
      obtain ⟨f_end, hSim, _⟩ :=
        handleProg_pass_exec (bPrim := bPrim) M hB snap hLoop gq hqFit hPass _ hLoad
      refine Or.inr ⟨fun sub =>
        (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1,
          ⟨(f_end sub).data, (f_end sub).touched⟩), ?_⟩
      rw [evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, hSim, bind_assoc]
      exact bind_congr fun sub => by simp

end TransducerEquiv

end Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile
