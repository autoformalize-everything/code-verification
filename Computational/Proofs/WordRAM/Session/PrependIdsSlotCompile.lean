/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appears in exported equivalence theorems
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, sessSlotAnsCap, sessQueryMaxSlot, sessQueryMaxWire, sessSlotQPred, sessPhaseTimeSlot appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import red1Bits and red1Len appear in exported static-cap theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile
import ProofLib.Solvers

/-!
# Standalone Native Word-RAM Compiler for `prependIdsSlot` (`PrependIdsSlotCompile`)

**Not trusted** (`0` `ReductionDsl` imports). Compiles `LibsignalInst.prependIdsSlot` to a
117-instruction, macro-free (`RAMMacros.none`), zero-primitive-query `OracleRAMTransducer`
from `SlotG Pt ℓ` to `MultiSlotWireGA Pt ℓ`, certifying `SessAdv1Spec` and `eqOnAnsAt`
equivalence along `multiSlotWireAnsBudget ℓ`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  prependIdsSlot)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E.Abstract (MultiSlotWireGA multiSlotWireAnsBudget sessionCostSum
  sessionIOBound sessionTimeH)
open CryptoVerification.E2E.RAM (SessPrimArgs SlotG advWire gameOf runAdv)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec WireCodec
  ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalRAMPhase linkOverhead natFieldBits natToBits
  nativeWire packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop
  specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum
  lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_prod_len encode_publicKey_len encode_unit_len)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey
  lawful_libsignalMsgPublicPart lawful_party)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere PhaseQSpec
  SplitQWithin StagePhaseQBound stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt StreamAppendRegs
  exec_bin exec_const exec_copy exec_load exec_store packBits_length packBits_nil
  ramRunHaltsAt_of_supportAnsAt streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono
  writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow ramExec
  ramExec_det_halt ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAdv1Spec_hQOutSem_of_qGame_le
  sessPhaseTimeSlot sessQueryMaxSlot sessQueryMaxWire sessSendMaxSlot sessSlotAnsCap sessSlotQPred
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (BitSliceRegs bitSlicePackCode
  bitSlicePackCode_exec bitSlicePackCode_length)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len)

namespace Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile

/-! ## §1. `MultiSlotWireGA` Codec Laws, `prependIdsSlotQ`, & Budget Inequalities -/

/-- Query-level counterpart of `prependIdsSlot`: appends `ids` to a `SlotG` query. -/
@[expose] def prependIdsSlotQ {Pt : Type} {ℓ : ℕ} (ids : IdentityKey × IdentityKey) :
    (SlotG Pt ℓ).Domain → (MultiSlotWireGA Pt ℓ).Domain
  | .inl qEnc => .inl (qEnc, ids)
  | .inr qDec => .inr (qDec, ids)

theorem encode_identityKey_len (id : IdentityKey) : (BitCodec.encode id).length = 256 :=
  encode_publicKey_len id.publicKey

theorem encode_ids_len (ids : IdentityKey × IdentityKey) : (BitCodec.encode ids).length = 512 := by
  rw [encode_prod_len, encode_identityKey_len, encode_identityKey_len]

private theorem encode_idsUnit_len (x : (IdentityKey × IdentityKey) × Unit) :
    (BitCodec.encode x).length = 512 := by
  rw [encode_prod_len, encode_ids_len, encode_unit_len]

private theorem encode_prependIdsSlotQ {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain) :
    BitCodec.encode (prependIdsSlotQ ids gq) = BitCodec.encode gq ++ BitCodec.encode ids := by
  rcases gq with _ | _ <;> rfl

private def multiWireToSlotAns {Pt : Type} {ℓ : ℕ} {ids : IdentityKey × IdentityKey} :
    ∀ {gq : (SlotG Pt ℓ).Domain},
      (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq) → (SlotG Pt ℓ).Range gq
  | .inl _, a => a
  | .inr _, a => a

private theorem encode_sigma_inr_prependIdsSlotQ {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain)
    (a : (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq)) :
    BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), a⟩ :
      Σ q' : (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Domain,
        (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Range q') =
    (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) ++
      @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) (multiWireToSlotAns a) := by
  rcases gq with _ | _ <;>
    (change true :: _ = _; simp [BitCodec.encode, prependIdsSlotQ, multiWireToSlotAns, List.append_assoc])

private theorem encode_sigma_slotG {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (gq : (SlotG Pt ℓ).Domain) (a : (SlotG Pt ℓ).Range gq) :
    BitCodec.encode (⟨gq, a⟩ : Σ q' : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range q') =
      BitCodec.encode gq ++ @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) a := by
  rcases gq with _ | _ <;> simp [BitCodec.encode]

private theorem lawful_ct : LawfulBitCodec LibsignalCiphertextWithSalt32 :=
  lawfulBitCodec_prod
    (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (lawfulBitCodec_bitVec 64))
    (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))

theorem lawful_multiSlotWireGA_domain (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (MultiSlotWireGA Pt ℓ).Domain := by
  have hAd := lawfulBitCodec_prod lawfulBitCodec_nat
    (lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hPt))
      lawful_libsignalMsgPublicPart)
  have hIds := lawfulBitCodec_prod lawful_identityKey lawful_identityKey
  exact lawfulBitCodec_sum
    (lawfulBitCodec_prod (lawfulBitCodec_prod hAd (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))) hIds)
    (lawfulBitCodec_prod (lawfulBitCodec_prod hAd lawful_ct) hIds)

private theorem decR_gameOf_slotG_encode {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (gq : (SlotG Pt ℓ).Domain) (a : (SlotG Pt ℓ).Range gq) :
    (gameOf (SlotG Pt ℓ)).decR gq
      (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) a) = a := by
  have hOf : ∀ {α : Type} [BitCodec α] [Inhabited α] (hL : LawfulBitCodec α) (x : α),
      (nativeWire (default : α)).decodeOut (BitCodec.encode x) = x := fun hL x => by
    have h := hL x []; rw [List.append_nil] at h; unfold nativeWire WireCodec.decodeOut; dsimp only; rw [h]
  rcases gq with _ | _
  · exact hOf (lawfulBitCodec_option lawful_ct) a
  · exact hOf (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))) a

theorem sigmaAppend_multiSlotWireGA (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (q : (MultiSlotWireGA Pt ℓ).Domain) (a : (MultiSlotWireGA Pt ℓ).Range q) :
    ∃ ab : List Bool,
      BitCodec.encode (⟨q, a⟩ : Σ q' : (MultiSlotWireGA Pt ℓ).Domain,
        (MultiSlotWireGA Pt ℓ).Range q') =
      BitCodec.encode q ++ ab := by
  rcases q with _ | _
  · exact ⟨BitCodec.encode (α := Option LibsignalCiphertextWithSalt32) a, rfl⟩
  · exact ⟨BitCodec.encode (α := Option (Plain ℓ)) a, rfl⟩

theorem shortAnsNonemptyAt_multiSlotWireGA (Pt : Type) [BitCodec Pt] (ℓ : ℕ) :
    ShortAnsNonemptyAt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) := by
  intro q; rcases q with qEnc | qDec
  · refine ⟨(none : Option LibsignalCiphertextWithSalt32), ?_⟩
    unfold Link.NativePhaseReloc.ShortAnsAt; dsimp only [multiSlotWireAnsBudget]
    change (false :: (BitCodec.encode qEnc ++ [false])).length ≤ (false :: BitCodec.encode qEnc).length + _
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨(none : Option (Plain ℓ)), ?_⟩
    unfold Link.NativePhaseReloc.ShortAnsAt; dsimp only [multiSlotWireAnsBudget]
    change (true :: (BitCodec.encode qDec ++ [false])).length ≤ (true :: BitCodec.encode qDec).length + _
    simp only [List.length_cons, List.length_append, List.length_nil]; omega

theorem multiSlotWireAnsBudget_le_maxWire {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (gq : (MultiSlotWireGA Pt ℓ).Domain)
    (hq : (BitCodec.encode gq).length ≤ sessQueryMaxWire ℓ n_red) :
    multiSlotWireAnsBudget ℓ gq ≤ sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18 := by
  rcases gq with _ | _ <;> (dsimp only [multiSlotWireAnsBudget]; omega)

private theorem multiSlotWireAnsBudget_le_sessSlotAnsCap {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (ids : IdentityKey × IdentityKey) {gq : (SlotG Pt ℓ).Domain}
    (hq : sessSlotQPred ℓ n_red gq) :
    multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) ≤ sessSlotAnsCap ℓ gq := by
  have hFit := hq.1
  rcases gq with qEnc | _
  · dsimp only [multiSlotWireAnsBudget, prependIdsSlotQ, sessSlotAnsCap]
    change (false :: (BitCodec.encode qEnc ++ BitCodec.encode ids)).length + 9 * ℓ + 2 ^ 18 ≤ _
    rw [List.length_cons, List.length_append, encode_ids_len]
    dsimp only [slotQueryFit, sessSendMaxSlot] at hFit
    change (false :: BitCodec.encode qEnc).length ≤ _ at hFit
    rw [List.length_cons] at hFit; omega
  · dsimp only [multiSlotWireAnsBudget, prependIdsSlotQ, sessSlotAnsCap]; omega

private theorem multiSlotWireAnsBudget_le_48_23 {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (ids : IdentityKey × IdentityKey) {gq : (SlotG Pt ℓ).Domain}
    (hq : sessSlotQPred ℓ n_red gq) :
    multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) ≤ 48 * ℓ + 2 ^ 23 := by
  have h1 := multiSlotWireAnsBudget_le_sessSlotAnsCap ids hq
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap] at h1; omega)

private theorem shortAns_inr_multiSlotWire_len {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain)
    (a : (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq))
    (hS : ShortAnsAt (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ)
      (ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)) (.inr (prependIdsSlotQ ids gq)) a) :
    (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
        (multiWireToSlotAns a)).length ≤
      multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) := by
  unfold ShortAnsAt ansBudgetSum at hS
  rw [encode_sigma_inr_prependIdsSlotQ ids gq a] at hS
  have hDom : (BitCodec.encode (.inr (prependIdsSlotQ ids gq) :
      (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Domain)).length =
      (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length := by
    change (true :: BitCodec.encode (prependIdsSlotQ ids gq)).length = _
    rw [encode_prependIdsSlotQ]
  rw [hDom, List.length_append] at hS; dsimp only at hS; omega

/-! ## §2. Parameters, Memory Layout, Registers, and Programs (`117` instructions total) -/

/-- Register count (`6 ≤ 14 ≤ 256`). -/
@[expose] def rPrepend : ℕ := 14

abbrev rZero : Fin rPrepend := ⟨0, by decide⟩
abbrev rOne : Fin rPrepend := ⟨1, by decide⟩
abbrev rW : Fin rPrepend := ⟨2, by decide⟩
abbrev rSrcBase : Fin rPrepend := ⟨3, by decide⟩
abbrev rSrcLen : Fin rPrepend := ⟨4, by decide⟩
abbrev rDstBase : Fin rPrepend := ⟨5, by decide⟩
abbrev rSrcOff : Fin rPrepend := ⟨6, by decide⟩
abbrev rAnsBase : Fin rPrepend := ⟨7, by decide⟩
abbrev rAnsLen : Fin rPrepend := ⟨8, by decide⟩
abbrev rDstLen : Fin rPrepend := ⟨9, by decide⟩
abbrev rIdx : Fin rPrepend := ⟨10, by decide⟩
abbrev rT1 : Fin rPrepend := ⟨11, by decide⟩
abbrev rT2 : Fin rPrepend := ⟨12, by decide⟩
abbrev rT3 : Fin rPrepend := ⟨13, by decide⟩

private theorem prepend_streamAppendRegs :
    StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 :=
  ⟨by decide, by decide⟩

private theorem prepend_bitSliceRegs :
    BitSliceRegs rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 :=
  ⟨by decide, by decide⟩

/-- Memory layout & fuel parameters for `prependIdsSlotTransducer`. -/
structure PrependIdsParams where
  ℓ : ℕ
  w : ℕ
  n_in : ℕ
  tStep : ℕ

/-- Concrete parameters at Session wire bound `n_red`. -/
@[expose] def prependIdsSlotParams (ℓ w n_red : ℕ) : PrependIdsParams where
  ℓ := ℓ
  w := w
  n_in := sessQueryMaxSlot ℓ n_red
  tStep := 24 * (sessQueryMaxSlot ℓ n_red + (48 * ℓ + 2 ^ 23)) + 2 ^ 15

@[expose] def PrependIdsParams.maxAns (M : PrependIdsParams) : ℕ := 48 * M.ℓ + 2 ^ 23
@[expose] def PrependIdsParams.inEnd (M : PrependIdsParams) : ℕ := 1 + wordsFor M.w M.n_in + 2
@[expose] def PrependIdsParams.idsBase (M : PrependIdsParams) : ℕ := M.inEnd
@[expose] def PrependIdsParams.outBase (M : PrependIdsParams) : ℕ := M.idsBase + wordsFor M.w 512 + 2
@[expose] def PrependIdsParams.ansBase (M : PrependIdsParams) : ℕ :=
  M.outBase + wordsFor M.w (M.n_in + 513) + 2
@[expose] def PrependIdsParams.retBase (M : PrependIdsParams) : ℕ :=
  M.ansBase + wordsFor M.w (M.n_in + 513 + M.maxAns) + 2
@[expose] def PrependIdsParams.memEnd (M : PrependIdsParams) : ℕ :=
  M.retBase + wordsFor M.w M.maxAns

/-- Sufficient side conditions for `prependIdsSlotTransducer M` to run fault-free inside `bankSz M.w`. -/
structure PrependIdsParams.BoundsOK (M : PrependIdsParams) : Prop where
  w_ge : 64 ≤ M.w
  w_le : M.w ≤ 192
  n_ge : 4096 ≤ M.n_in
  mem_lt : M.memEnd < bankSz M.w
  bits_lt : M.n_in + 513 + M.maxAns < bankSz M.w
  step_ge : 24 * (M.n_in + M.maxAns) + 2 ^ 15 ≤ M.tStep

/-- `initProg` (`30` instrs): save the 512-bit `(idA, idB)` pair from input `mem[1..]` to
`M.idsBase`, then halt with `[]`. -/
@[expose] def initProg (M : PrependIdsParams) : RAMProgram rPrepend :=
  [ .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
    .load rSrcLen rZero, .const rDstBase M.idsBase, .const rDstLen 0 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 7 ++
  [ .halt rZero rZero ]

/-- `handleProg` (`84` instrs): pack `true :: (BitCodec.encode gq ++ BitCodec.encode ids)` at
`M.outBase`, issue `.query` into `M.ansBase`, slice the answer suffix into `M.retBase`, and halt. -/
@[expose] def handleProg (M : PrependIdsParams) : RAMProgram rPrepend :=
  [ .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
    .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
  [ .const rSrcBase M.idsBase, .const rSrcLen 512 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
  [ .const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
    .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase ] ++
  bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
  [ .halt rDstBase rDstLen ]

/-- `finProg` (`3` instrs): echo `[b]` from `mem[1]`. -/
@[expose] def finProg : RAMProgram rPrepend :=
  [ .const rZero 0, .const rOne 1, .halt rOne rOne ]

@[simp] theorem initProg_length (M : PrependIdsParams) : (initProg M).length = 30 := by
  simp [initProg, streamAppendCode_length]

@[simp] theorem handleProg_length (M : PrependIdsParams) : (handleProg M).length = 84 := by
  simp [handleProg, streamAppendCode_length, bitSlicePackCode_length]

@[simp] theorem finProg_length : finProg.length = 3 := rfl

/-- Standalone native `OracleRAMTransducer` for `prependIdsSlot`. -/
@[expose] def prependIdsSlotTransducerOf (M : PrependIdsParams) : OracleRAMTransducer where
  r := rPrepend
  initP := initProg M
  handleP := handleProg M
  finishP := finProg
  tInit := 12000
  tStep := M.tStep
  tFin := 16
  tStepK := []

/-- Concrete `prependIdsSlot` transducer at `(ℓ, w, n_red)`. -/
@[expose] def prependIdsSlotTransducer (ℓ w n_red : ℕ) : OracleRAMTransducer :=
  prependIdsSlotTransducerOf (prependIdsSlotParams ℓ w n_red)

/-! ## §3. Static Size & Tight Relocation Bounds (`red1Len = 117`, `red1Bits < 1048576`) -/

theorem prependIdsSlotTransducerOf_len_eq (M : PrependIdsParams) :
    red1Len (prependIdsSlotTransducerOf M) = 117 := by
  dsimp only [red1Len, prependIdsSlotTransducerOf]
  rw [initProg_length, handleProg_length, finProg_length]

theorem prependIdsSlotTransducer_len_eq (ℓ w n_red : ℕ) :
    red1Len (prependIdsSlotTransducer ℓ w n_red) = 117 :=
  prependIdsSlotTransducerOf_len_eq _

private def SmallInstr : RAMInstr rPrepend → Prop
  | .const _ v | .jump v | .branch _ v | .macro v _ _ _ _ => v < 2 ^ 192
  | _ => True

private theorem instrBits_le_500_of_small {p : RAMProgram rPrepend}
    (h : ∀ ins ∈ p, SmallInstr ins) : (p.map ramInstrBits).sum ≤ 500 * p.length := by
  have hReg : ∀ rg : Fin rPrepend, natFieldBits rg.val ≤ 12 := fun rg =>
    le_trans (natFieldBits_le_of_lt_pow (lt_of_lt_of_le rg.isLt (by decide : rPrepend ≤ 2 ^ 4))) (by decide)
  have hImm : ∀ {v}, v < 2 ^ 192 → natFieldBits v ≤ 386 := fun hv =>
    le_trans (natFieldBits_le_of_lt_pow hv) (by decide)
  have hAll : ∀ ins ∈ p, ramInstrBits ins ≤ 500 := fun ins hi => by
    have hH := h ins hi
    cases ins with
    | const d v => have := hReg d; have := hImm hH; dsimp only [ramInstrBits]; omega
    | jump t => have := hImm hH; dsimp only [ramInstrBits]; omega
    | bin _ d i j => have := hReg d; have := hReg i; have := hReg j; dsimp only [ramInstrBits]; omega
    | branch c t =>
        have := hImm hH; cases c with | eq i j | lt i j =>
          have := hReg i; have := hReg j; dsimp only [ramInstrBits]; omega
    | query p l o n =>
        have := hReg p; have := hReg l; have := hReg o; have := hReg n; dsimp only [ramInstrBits]; omega
    | «macro» m p l o n =>
        have := hImm hH; have := hReg p; have := hReg l; have := hReg o; have := hReg n
        dsimp only [ramInstrBits]; omega
    | copy a b | load a b | store a b | rand a b | halt a b =>
        have := hReg a; have := hReg b; dsimp only [ramInstrBits]; omega
  rw [Nat.mul_comm]
  exact AtomSep.Solvers.sum_map_le_length_mul p ramInstrBits 500 hAll

theorem prependIdsSlotTransducerOf_bits_lt {M : PrependIdsParams} (hB : M.BoundsOK) :
    red1Bits (prependIdsSlotTransducerOf M) < 1048576 := by
  have hMem : M.memEnd < 2 ^ 192 :=
    lt_trans hB.mem_lt (by have := hB.w_le; bound_solve [bankSz])
  have hBases : M.idsBase < 2 ^ 192 ∧ M.outBase < 2 ^ 192 ∧ M.ansBase < 2 ^ 192 ∧ M.retBase < 2 ^ 192 := by
    unfold PrependIdsParams.memEnd at hMem
    unfold PrependIdsParams.retBase PrependIdsParams.ansBase PrependIdsParams.outBase at hMem ⊢; omega
  have hW : M.w < 2 ^ 192 := lt_of_le_of_lt hB.w_le (by norm_num)
  have hSA : ∀ pc, pc + 100 < 2 ^ 192 →
      ∀ ins ∈ streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 pc,
        SmallInstr ins := fun pc hpc ins hi => by
    simp only [streamAppendCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact True.intro | (dsimp only [SmallInstr]; omega)
  have hBS : ∀ ins ∈ bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59,
      SmallInstr ins := fun ins hi => by
    simp only [bitSlicePackCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact True.intro | (dsimp only [SmallInstr]; norm_num)
  have hInit := instrBits_le_500_of_small (p := initProg M) fun ins hi => by
    simp only [initProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h) | rfl
    all_goals first | exact True.intro | exact hSA 7 (by norm_num) _ h | exact hW | exact hBases.1 | (dsimp only [SmallInstr]; norm_num)
  have hHandle := instrBits_le_500_of_small (p := handleProg M) fun ins hi => by
    simp only [handleProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((((((h0 | h1) | h2) | h3) | h4) | h5) | rfl)
    · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact True.intro | exact hW | exact hBases.2.1 | (dsimp only [SmallInstr]; norm_num)
    · exact hSA 8 (by norm_num) _ h1
    · rcases h2 with rfl | rfl
      · exact hBases.1
      · dsimp only [SmallInstr]; norm_num
    · exact hSA 32 (by norm_num) _ h3
    · rcases h4 with rfl | rfl | rfl | rfl | rfl <;>
        first | exact True.intro | exact hBases.2.2.1 | exact hBases.2.2.2
    · exact hBS _ h5
    · exact True.intro
  have hFin := instrBits_le_500_of_small (p := finProg) fun ins hi => by
    simp only [finProg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> first | exact True.intro | (dsimp only [SmallInstr]; norm_num)
  have hR : natFieldBits rPrepend ≤ 20 :=
    le_trans (natFieldBits_le_of_lt_pow (by decide : rPrepend < 2 ^ 4)) (by decide)
  have hL1 : natFieldBits (initProg M).length ≤ 20 := by
    rw [initProg_length]; exact le_trans (natFieldBits_le_of_lt_pow (by decide : 30 < 2 ^ 5)) (by decide)
  have hL2 : natFieldBits (handleProg M).length ≤ 20 := by
    rw [handleProg_length]; exact le_trans (natFieldBits_le_of_lt_pow (by decide : 84 < 2 ^ 7)) (by decide)
  have hL3 : natFieldBits finProg.length ≤ 20 :=
    le_trans (natFieldBits_le_of_lt_pow (by decide : finProg.length < 2 ^ 4)) (by decide)
  rw [initProg_length] at hInit; rw [handleProg_length] at hHandle; rw [finProg_length] at hFin
  dsimp only [red1Bits, prependIdsSlotTransducerOf, ramProgramBits]; omega

/-! ## §4. Concrete `BoundsOK` from Session `RAMWidthOK` -/

theorem prependIdsSlotParams_boundsOK {ℓ w n qep q qInst T_base n_red : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n) :
    (prependIdsSlotParams ℓ w n_red).BoundsOK := by
  obtain ⟨hw64, hw192⟩ := hWin
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
  have hBankGe : 2 ^ 60 ≤ bankSz w := by bound_solve [bankSz]
  have hPow : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by unfold RAMWidthOK at hW; omega)
  have hTH_bank : sessionTimeH ℓ qep qInst T_base n < bankSz w := by
    have : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * 1 ≤
        (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) := by bound_solve
    omega
  have hIO_lt : 24576 * (sessionIOBound ℓ qep n + 1) < bankSz w := by
    have hLink : 24576 * (sessionIOBound ℓ qep n + 1) ≤ sessionTimeH ℓ qep qInst T_base n := by
      unfold sessionTimeH linkOverhead; dsimp only
      have : 3 * (sessionIOBound ℓ qep n + 1) ≤ (qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1) := by bound_solve
      omega
    omega
  clear hPow hTwoW hTH_bank hW
  refine ⟨hw64, hw192, by dsimp only [prependIdsSlotParams, sessQueryMaxSlot]; omega, ?_, ?_, le_rfl⟩
  · dsimp only [PrependIdsParams.memEnd, PrependIdsParams.retBase, PrependIdsParams.ansBase,
      PrependIdsParams.outBase, PrependIdsParams.idsBase, PrependIdsParams.inEnd,
      PrependIdsParams.maxAns, prependIdsSlotParams, sessQueryMaxSlot]
    have := wordsFor_le_self w (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16)
    have := wordsFor_le_self w 512
    have := wordsFor_le_self w (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513)
    have := wordsFor_le_self w (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513 + (48 * ℓ + 2 ^ 23))
    have := wordsFor_le_self w (48 * ℓ + 2 ^ 23); omega
  · dsimp only [PrependIdsParams.maxAns, prependIdsSlotParams, sessQueryMaxSlot]
    have h1 : 8 * n_red < bankSz w := by linarith
    have h2 : 2 * (72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513 + (48 * ℓ + 2 ^ 23)) < bankSz w := by
      have : ℓ < 1000000 := hℓ; have : 1152921504606846976 ≤ bankSz w := hBankGe; linarith
    linarith

/-! ## §5. Phase Execution Semantics (`initProg`, `handleProg`, `finProg`) -/

private theorem fits_of_lt_bankSz {w v : ℕ} (hw : 64 ≤ w) (h : v < bankSz w) : Fits w v := by
  have h2 : 2 ^ w = 16 * bankSz w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
  unfold Fits; omega

private theorem wordsFor_le_div64_add_one {w : ℕ} (hw : 64 ≤ w) (x : ℕ) :
    wordsFor w x ≤ x / 64 + 1 := by
  have hw0 : 0 < w := by omega
  unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  have h1 : (x + w - 1) / w ≤ x / w + 1 := by
    have : x + w - 1 < (x / w + 2) * w := by
      have := Nat.lt_div_mul_add (a := x) (b := w) hw0; rw [Nat.add_mul]; omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 this)
  have h2 := Nat.div_le_div_left (a := x) hw (by decide)
  omega

private theorem progAt_of_append {r : ℕ} {p₁ p₂ p₃ : RAMProgram r} {off : ℕ}
    (hOff : off = p₁.length) : ProgAt (p₁ ++ p₂ ++ p₃) off p₂ := by
  intro i hi; subst hOff
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]; rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem packBits_singleton_true {w : ℕ} (hw : 0 < w) : packBits w [true] = [1] := by
  have hwf : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw, ↓reduceIte]
    rw [show 1 + w - 1 = w by omega, Nat.div_self hw]
  unfold packBits; change MainSecurity.packBitsAux w (wordsFor w 1) [true] = [1]
  rw [hwf]; simp only [MainSecurity.packBitsAux]
  rw [List.take_of_length_le (by simp; omega)]; rfl

private theorem writeWords_singleton_eq_update (m : ℕ → ℕ) (a v : ℕ) :
    writeWords m a [v] = Function.update m a v := by
  funext i; by_cases hi : i = a
  · subst hi; simp [writeWords, Function.update]
  · simp [writeWords, Function.update, hi]; intro h1 h2; omega

private theorem writeWords_cons_ne0 (m : ℕ → ℕ) (a : ℕ) (l : List ℕ) {i : ℕ} (hi : i ≠ 0) :
    writeWords m 0 (a :: l) i = writeWords m 1 l i := by
  rw [writeWords_cons]; by_cases hlt : i < 1 + l.length
  · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
    rw [writeWords_in _ 1 l j (by omega), writeWords_in _ 1 l j (by omega)]
  · rw [writeWords_out _ 1 l i (Or.inr (by omega)), writeWords_out _ 1 l i (Or.inr (by omega)),
      Function.update_of_ne hi]

private theorem unpackWords_writeWords_disj (w a n b : ℕ) (m : ℕ → ℕ) (l : List ℕ)
    (h : a + wordsFor w n ≤ b ∨ b + l.length ≤ a) :
    unpackWords w (writeWords m b l) a n = unpackWords w m a n :=
  unpackWords_congr w a n fun _ hj => writeWords_out m b l _ (by omega)

private theorem unpackWords_load_eq {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (bs : List Bool) :
    unpackWords w (writeWords m 0 (bs.length :: packBits w bs)) 1 bs.length = bs :=
  (unpackWords_congr w 1 bs.length fun _ _ => writeWords_cons_ne0 _ _ _ (by omega)).trans
    (unpackWords_writeWords_packBits hw m 1 bs)

/-- Canonical slice facts for `handleProg M`, factored once to eliminate repeated reassociation. -/
private theorem handleProg_slices (M : PrependIdsParams) :
    (∀ i (hi : i < 8), (handleProg M)[i]? = some ([
      .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1][i])) ∧
    ProgAt (handleProg M) 8 (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8) ∧
    (handleProg M)[30]? = some (.const rSrcBase M.idsBase) ∧
    (handleProg M)[31]? = some (.const rSrcLen 512) ∧
    ProgAt (handleProg M) 32 (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32) ∧
    (∀ i (hi : i < 5), (handleProg M)[54 + i]? = some ([
      .const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
      .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase][i])) ∧
    ProgAt (handleProg M) 59 (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59) ∧
    (handleProg M)[83]? = some (.halt rDstBase rDstLen) := by
  let s0 : RAMProgram rPrepend := [.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
    .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1]
  let s1 := streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8
  let s2 : RAMProgram rPrepend := [.const rSrcBase M.idsBase, .const rSrcLen 512]
  let s3 := streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32
  let s4 : RAMProgram rPrepend := [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
    .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase]
  let s5 := bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59
  let s6 : RAMProgram rPrepend := [.halt rDstBase rDstLen]
  have hH : handleProg M = s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 := rfl
  have hPA : ∀ (a b c : RAMProgram rPrepend) (off : ℕ), handleProg M = a ++ b ++ c → off = a.length →
      ProgAt (handleProg M) off b := fun a b c off hEq hL => hEq ▸ progAt_of_append hL
  have hP0 := hPA [] s0 (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) 0 (by rw [hH]; simp [List.append_assoc]) rfl
  have hP1 := hPA s0 s1 (s2 ++ s3 ++ s4 ++ s5 ++ s6) 8 (by rw [hH]; simp [List.append_assoc]) rfl
  have hP2 := hPA (s0 ++ s1) s2 (s3 ++ s4 ++ s5 ++ s6) 30 (by rw [hH]; simp [List.append_assoc])
    (by simp [s0, s1, streamAppendCode_length])
  have hP3 := hPA (s0 ++ s1 ++ s2) s3 (s4 ++ s5 ++ s6) 32 (by rw [hH]; simp [List.append_assoc])
    (by simp [s0, s1, s2, streamAppendCode_length])
  have hP4 := hPA (s0 ++ s1 ++ s2 ++ s3) s4 (s5 ++ s6) 54 (by rw [hH]; simp [List.append_assoc])
    (by simp [s0, s1, s2, s3, streamAppendCode_length])
  have hP5 := hPA (s0 ++ s1 ++ s2 ++ s3 ++ s4) s5 s6 59 rfl
    (by simp [s0, s1, s2, s3, s4, streamAppendCode_length])
  have hP6 := hPA (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) s6 [] 83 (by rw [hH]; simp [List.append_assoc])
    (by simp [s0, s1, s2, s3, s4, s5, streamAppendCode_length, bitSlicePackCode_length])
  exact ⟨fun i hi => by simpa using hP0 i hi, hP1, hP2 0 (by simp [s2]), hP2 1 (by simp [s2]), hP3,
    fun i hi => hP4 i hi, hP5, hP6 0 (by simp [s6])⟩

private theorem exec_halt_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime a n : ℕ} {p : RAMProgram rPrepend} {c : RAMCfg rPrepend}
    {rP rL : Fin rPrepend} {out : List Bool}
    (hp : p[c.pc]? = some (.halt rP rL))
    (hP : c.data.regs rP = a) (hL : c.data.regs rL = n)
    (hFit : Fits w (a + wordsFor w n)) (hUnp : unpackWords w c.data.mem a n = out)
    (hT : c.time + 1 + wordsFor w n ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      pure (some (out, { c with time := c.time + 1 + wordsFor w n,
                                touched := c.touched ∪ Finset.Ico a (a + wordsFor w n) })) :=
  ramExec_det_halt (spec := spec) hp
    (by dsimp only [ramInstrPreCost]; rw [hL]; omega)
    (by unfold ramStep; rw [hp]; dsimp only; rw [hP, hL]; simp only [hFit, hUnp, ↓reduceIte])
    hT

/-- Persistent snapshot invariant between phases of `prependIdsSlotTransducerOf M`. -/
@[expose] def LoopInv (M : PrependIdsParams) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) : Prop :=
  unpackWords M.w snap.data.mem M.idsBase 512 = BitCodec.encode ids ∧
  ∀ a ∈ snap.touched, a < bankSz M.w

private theorem initProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey) :
    ∃ c₀ c' : RAMCfg rPrepend,
      ramLoad M.w (RAMSnapshot.empty rPrepend) (BitCodec.encode (ids, ())) = some c₀ ∧
      ramExec (spec := spec) M.w (initProg M) 12000 c₀ = pure (some ([], c')) ∧
      c'.time ≤ 12000 ∧ c'.queries = 0 ∧ LoopInv M ids ⟨c'.data, c'.touched⟩ := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  have hLen : (BitCodec.encode (ids, ())).length = 512 := encode_idsUnit_len (ids, ())
  have hPBL : (packBits M.w (BitCodec.encode (ids, ()))).length = wordsFor M.w 512 := by
    rw [packBits_length hw0, hLen]
  have hW512 : wordsFor M.w 512 ≤ 512 := wordsFor_le_self M.w 512
  have hOut_lt : M.idsBase + wordsFor M.w 512 < bankSz M.w := by
    have := hB.mem_lt; unfold PrependIdsParams.memEnd PrependIdsParams.retBase
      PrependIdsParams.ansBase PrependIdsParams.outBase at this; omega
  have hFit : ∀ v, v < bankSz M.w → Fits M.w v := fun _ hv => fits_of_lt_bankSz hB.w_ge hv
  have hFit512 := hFit 512 (by have := hB.bits_lt; omega)
  have hFitLoad : Fits M.w ((packBits M.w (BitCodec.encode (ids, ()))).length + 1) := by
    rw [hPBL]; exact hFit _ (by have := hB.bits_lt; omega)
  let c₀ : RAMCfg rPrepend :=
    ⟨0, ⟨(RAMData.zero rPrepend).regs, writeWords (RAMData.zero rPrepend).mem 0
      ((BitCodec.encode (ids, ())).length :: packBits M.w (BitCodec.encode (ids, ())))⟩,
     0, 0, ∅ ∪ Finset.range ((packBits M.w (BitCodec.encode (ids, ()))).length + 1)⟩
  have hLoad : ramLoad M.w (RAMSnapshot.empty rPrepend) (BitCodec.encode (ids, ())) = some c₀ := by
    unfold ramLoad RAMSnapshot.empty; simp only [hLen, hFit512, hFitLoad, and_self, ↓reduceIte, c₀]
  have hP : ∀ i (hi : i < 7), (initProg M)[i]? = some ([
      .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.idsBase, .const rDstLen 0][i]) := fun i hi => by
    unfold initProg; rw [List.append_assoc, List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem]
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  let c3 : RAMCfg rPrepend := ⟨3, c2.data.set rW M.w, 3, 0, c₀.touched⟩
  let c4 : RAMCfg rPrepend := ⟨4, c3.data.set rSrcBase 1, 4, 0, c₀.touched⟩
  let c5 : RAMCfg rPrepend := ⟨5, c4.data.set rSrcLen 512, 5, 0, insert 0 c₀.touched⟩
  let c6 : RAMCfg rPrepend := ⟨6, c5.data.set rDstBase M.idsBase, 6, 0, insert 0 c₀.touched⟩
  let c7 : RAMCfg rPrepend := ⟨7, c6.data.set rDstLen 0, 7, 0, insert 0 c₀.touched⟩
  have hMem0 : c4.data.mem 0 = 512 := by
    dsimp only [c4, c3, c2, c1, c₀, RAMData.set]
    rw [hLen, writeWords_cons, writeWords_out _ 1 _ 0 (Or.inl (by omega))]; simp
  have hs07 : ramExec (spec := spec) M.w (initProg M) 12000 c₀ = ramExec (spec := spec) M.w (initProg M) 12000 c7 :=
    (exec_const c₀ (hP 0 (by decide)) (Nat.two_pow_pos _) (by dsimp [c₀]; omega)).trans
    ((exec_const c1 (hP 1 (by decide)) (hFit 1 (by have := hB.bits_lt; omega)) (by dsimp [c1]; omega)).trans
    ((exec_const c2 (hP 2 (by decide)) (hFit M.w (by have := hB.w_le; have := hB.bits_lt; omega)) (by dsimp [c2]; omega)).trans
    ((exec_const c3 (hP 3 (by decide)) (hFit 1 (by have := hB.bits_lt; omega)) (by dsimp [c3]; omega)).trans
    ((exec_load c4 (hP 4 (by decide)) (by simp [c4, c3, c2, c1, RAMData.set]) hMem0 (by dsimp [c4]; omega)).trans
    ((exec_const c5 (hP 5 (by decide)) (hFit M.idsBase (by omega)) (by dsimp [c5]; omega)).trans
    (exec_const c6 (hP 6 (by decide)) (Nat.two_pow_pos _) (by dsimp [c6]; omega)))))))
  have hDisj : 1 + wordsFor M.w 512 ≤ M.idsBase := by
    unfold PrependIdsParams.idsBase PrependIdsParams.inEnd
    have := wordsFor_mono M.w (show 512 ≤ M.n_in by have := hB.n_ge; omega); omega
  have hR7 : c7.data.regs rZero = 0 ∧ c7.data.regs rOne = 1 ∧ c7.data.regs rW = M.w ∧
      c7.data.regs rSrcBase = 1 ∧ c7.data.regs rSrcLen = 512 ∧
      c7.data.regs rDstBase = M.idsBase ∧ c7.data.regs rDstLen = 0 := by
    simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  obtain ⟨c29, hc29, hpc29, _, hmem29, hq29, htc29, ht29, hrg29⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := 12000) hw0 prepend_streamAppendRegs
      (progAt_of_append rfl : ProgAt (initProg M) 7 _) c7.data.mem [] c7 rfl
      hR7.1 hR7.2.1 hR7.2.2.1 hR7.2.2.2.2.2.2 (by simp [packBits_nil, writeWords_nil])
      (Or.inl (by rw [hR7.2.2.2.1, hR7.2.2.2.2.1, hR7.2.2.2.2.2.1]; exact hDisj))
      (by rw [hR7.2.2.2.2.1]; exact hFit512)
      (by rw [hR7.2.2.2.1, hR7.2.2.2.2.1]; exact hFit _ (by omega))
      (by rw [hR7.2.2.2.2.1]; exact hFit512)
      (by rw [hR7.2.2.2.2.2.1, hR7.2.2.2.2.1]; simpa using hFit _ hOut_lt)
      (by dsimp [c7]; rw [hR7.2.2.2.2.1]; omega)
  have hUnpSrc : unpackWords M.w c7.data.mem 1 512 = BitCodec.encode ids := by
    change unpackWords M.w (writeWords (RAMData.zero rPrepend).mem 0
      ((BitCodec.encode (ids, ())).length :: packBits M.w (BitCodec.encode (ids, ())))) 1 512 = _
    rw [← hLen, unpackWords_load_eq hw0]; exact List.append_nil _
  have hWF0 : wordsFor M.w 0 = 0 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
  have hp29 : (initProg M)[c29.pc]? = some (.halt rZero rZero) := by
    rw [hpc29]; unfold initProg; rw [List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  have h29Z : c29.data.regs rZero = 0 := by rw [hrg29 rZero (by decide), hR7.1]
  have hHalt := exec_halt_at (spec := spec) (maxTime := 12000) (out := []) hp29 h29Z h29Z
    (by rw [hWF0]; exact Nat.two_pow_pos _) (by simp [unpackWords, hWF0])
    (by dsimp [c7] at ht29; rw [hR7.2.2.2.2.1] at ht29; rw [hWF0]; omega)
  refine ⟨c₀, _, hLoad, hs07.trans (hc29.trans hHalt),
    by dsimp only; dsimp [c7] at ht29; rw [hR7.2.2.2.2.1] at ht29; rw [hWF0]; omega, hq29, ?_, fun a ha => ?_⟩
  · dsimp only
    rw [hmem29, hR7.2.2.2.2.2.1, hR7.2.2.2.1, hR7.2.2.2.2.1, hUnpSrc, List.nil_append,
      ← encode_ids_len ids, unpackWords_writeWords_packBits hw0]
  · simp only [hWF0, Nat.add_zero, Finset.Ico_self, Finset.union_empty] at ha
    have ha1 := htc29 ha; rw [hR7.2.2.2.1, hR7.2.2.2.2.1, hR7.2.2.2.2.2.1] at ha1
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.empty_union,
      Finset.mem_range, c7, c₀, List.length_nil, Nat.zero_add, hPBL] at ha1
    rcases ha1 with ((rfl | ha0) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega

private theorem finProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap) (b : Bool) :
    ∃ c₀ c' : RAMCfg rPrepend,
      ramLoad M.w snap [b] = some c₀ ∧
      ramExec (spec := spec) M.w finProg 16 c₀ = pure (some ([b], c')) ∧
      c'.time ≤ 16 ∧ c'.queries = 0 ∧ ∀ a ∈ c'.touched, a < bankSz M.w := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  have hWF1 : wordsFor M.w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [show 1 + M.w - 1 = M.w by omega, Nat.div_self hw0]
  have hPBL : (packBits M.w [b]).length = 1 := by rw [packBits_length hw0]; exact hWF1
  have hFit1 : Fits M.w 1 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFit2 : Fits M.w 2 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  let c₀ : RAMCfg rPrepend :=
    ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (1 :: packBits M.w [b])⟩,
     0, 0, snap.touched ∪ Finset.range 2⟩
  have hLoad : ramLoad M.w snap [b] = some c₀ := by
    unfold ramLoad; simp only [List.length_singleton, hPBL, hFit1, hFit2, and_self, ↓reduceIte, c₀]
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  have hs02 : ramExec (spec := spec) M.w finProg 16 c₀ = ramExec (spec := spec) M.w finProg 16 c2 :=
    (exec_const c₀ rfl (Nat.two_pow_pos _) (by dsimp [c₀]; omega)).trans
    (exec_const c1 rfl hFit1 (by dsimp [c1]; omega))
  have hHalt := exec_halt_at (spec := spec) (p := finProg) (c := c2) (maxTime := 16)
    (a := 1) (n := 1) (out := [b]) rfl
    (by simp [c2, c1, RAMData.set]) (by simp [c2, c1, RAMData.set])
    (by rw [hWF1]; exact hFit2)
    (by simpa [c2, c1, c₀, RAMData.set] using unpackWords_load_eq hw0 snap.data.mem [b])
    (by dsimp [c2]; rw [hWF1]; omega)
  refine ⟨c₀, _, hLoad, hs02.trans hHalt, by dsimp [c2]; rw [hWF1]; omega, rfl, fun a ha => ?_⟩
  simp only [c2, c₀, hWF1, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha
  rcases ha with (haS | _) | ⟨_, _⟩
  · exact hInv.2 a haS
  · have := hB.bits_lt; omega
  · have := hB.bits_lt; omega

/-- Execute `handleProg M` from `c₀` up to PC `55` for any program agreeing with `handleProg M` on `0..54`. -/
private theorem handleProg_preQuery_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Pt : Type} [BitCodec Pt]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    (p : RAMProgram rPrepend) (hpPre : ∀ i < 55, p[i]? = (handleProg M)[i]?) :
    ∃ c₀ c55 : RAMCfg rPrepend,
      ramLoad M.w snap (BitCodec.encode gq) = some c₀ ∧
      ramExec (spec := spec) M.w p M.tStep c₀ = ramExec (spec := spec) M.w p M.tStep c55 ∧
      c55.pc = 55 ∧ c55.data.regs rZero = 0 ∧ c55.data.regs rOne = 1 ∧ c55.data.regs rW = M.w ∧
      c55.data.regs rDstBase = M.outBase ∧
      c55.data.regs rDstLen = 1 + (BitCodec.encode gq).length + 512 ∧
      c55.data.regs rAnsBase = M.ansBase ∧
      unpackWords M.w c55.data.mem M.outBase (1 + (BitCodec.encode gq).length + 512) =
        true :: (BitCodec.encode gq ++ BitCodec.encode ids) ∧
      unpackWords M.w c55.data.mem M.idsBase 512 = BitCodec.encode ids ∧
      c55.queries = 0 ∧ c55.time ≤ 21 * (BitCodec.encode gq).length + 10800 ∧
      ∀ a ∈ c55.touched, a < bankSz M.w := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  let qLen := (BitCodec.encode gq).length
  have hPBL : (packBits M.w (BitCodec.encode gq)).length = wordsFor M.w qLen := packBits_length hw0 _
  have hWF_q : wordsFor M.w qLen ≤ wordsFor M.w M.n_in := wordsFor_mono M.w hqFit
  have hMemB := hB.mem_lt
  have hOutEnd_lt : M.outBase + wordsFor M.w (1 + qLen + 512) < bankSz M.w := by
    have := wordsFor_mono M.w (show 1 + qLen + 512 ≤ M.n_in + 513 by omega)
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at hMemB; omega
  have hBasesLt : M.idsBase < bankSz M.w ∧ M.outBase < bankSz M.w ∧ M.ansBase < bankSz M.w := by
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase at hMemB
    unfold PrependIdsParams.ansBase PrependIdsParams.outBase at hMemB ⊢; omega
  have hFit : ∀ v, v < bankSz M.w → Fits M.w v := fun _ hv => fits_of_lt_bankSz hB.w_ge hv
  have hFitQ : Fits M.w qLen := hFit _ (by have := hB.bits_lt; omega)
  have hFitLoad : Fits M.w (wordsFor M.w qLen + 1) := hFit _ (by
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
      PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd at hMemB; omega)
  have hStepGe := hB.step_ge
  let c₀ : RAMCfg rPrepend :=
    ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (qLen :: packBits M.w (BitCodec.encode gq))⟩,
     0, 0, snap.touched ∪ Finset.range (wordsFor M.w qLen + 1)⟩
  have hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀ := by
    unfold ramLoad; simp only [hPBL, qLen, hFitQ, hFitLoad, and_self, ↓reduceIte, c₀]
  obtain ⟨hS0, hS8, hS30, hS31, hS32, hS54, _, _⟩ := handleProg_slices M
  have hP07 : ∀ i (hi : i < 8), p[i]? = some ([
      .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1][i]) :=
    fun i hi => (hpPre i (by omega)).trans (hS0 i hi)
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  let c3 : RAMCfg rPrepend := ⟨3, c2.data.set rW M.w, 3, 0, c₀.touched⟩
  let c4 : RAMCfg rPrepend := ⟨4, c3.data.set rSrcBase 1, 4, 0, c₀.touched⟩
  let c5 : RAMCfg rPrepend := ⟨5, c4.data.set rSrcLen qLen, 5, 0, insert 0 c₀.touched⟩
  let c6 : RAMCfg rPrepend := ⟨6, c5.data.set rDstBase M.outBase, 6, 0, insert 0 c₀.touched⟩
  let c7 : RAMCfg rPrepend := ⟨7, ⟨c6.data.regs, Function.update c6.data.mem M.outBase 1⟩, 7, 0,
    insert M.outBase (insert 0 c₀.touched)⟩
  let c8 : RAMCfg rPrepend := ⟨8, c7.data.set rDstLen 1, 8, 0, c7.touched⟩
  have hMem0 : c4.data.mem 0 = qLen := by
    change writeWords snap.data.mem 0 (qLen :: packBits M.w (BitCodec.encode gq)) 0 = qLen
    rw [writeWords_cons, writeWords_out _ 1 _ 0 (Or.inl (by omega))]; simp
  have hs08 : ramExec (spec := spec) M.w p M.tStep c₀ = ramExec (spec := spec) M.w p M.tStep c8 :=
    (exec_const c₀ (hP07 0 (by decide)) (Nat.two_pow_pos _) (by dsimp [c₀]; omega)).trans
    ((exec_const c1 (hP07 1 (by decide)) (hFit 1 (by have := hB.bits_lt; omega)) (by dsimp [c1]; omega)).trans
    ((exec_const c2 (hP07 2 (by decide)) (hFit M.w (by have := hB.w_le; have := hB.bits_lt; omega)) (by dsimp [c2]; omega)).trans
    ((exec_const c3 (hP07 3 (by decide)) (hFit 1 (by have := hB.bits_lt; omega)) (by dsimp [c3]; omega)).trans
    ((exec_load c4 (hP07 4 (by decide)) (by simp [c4, c3, c2, c1, RAMData.set]) hMem0 (by dsimp [c4]; omega)).trans
    ((exec_const c5 (hP07 5 (by decide)) (hFit _ hBasesLt.2.1) (by dsimp [c5]; omega)).trans
    ((exec_store c6 (hP07 6 (by decide)) (by simp [c6, RAMData.set])
      (by simp [c6, c5, c4, c3, c2, c1, RAMData.set]) (by dsimp [c6]; omega)).trans
    (exec_const c7 (hP07 7 (by decide)) (hFit 1 (by have := hB.bits_lt; omega)) (by dsimp [c7]; omega))))))))
  have hR8 : c8.data.regs rZero = 0 ∧ c8.data.regs rOne = 1 ∧ c8.data.regs rW = M.w ∧
      c8.data.regs rSrcBase = 1 ∧ c8.data.regs rSrcLen = qLen ∧
      c8.data.regs rDstBase = M.outBase ∧ c8.data.regs rDstLen = 1 := by
    simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hMem8 : c8.data.mem = writeWords c₀.data.mem M.outBase (packBits M.w [true]) := by
    rw [packBits_singleton_true hw0, writeWords_singleton_eq_update]; rfl
  have hDisj1 : 1 + wordsFor M.w qLen ≤ M.outBase := by
    unfold PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd; omega
  obtain ⟨c30, hc30, hpc30, hdl30, hmem30, hq30, htc30, ht30, hrg30⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep) hw0 prepend_streamAppendRegs
      (fun i hi => (hpPre (8 + i) (by rw [streamAppendCode_length] at hi; omega)).trans (hS8 i hi))
      c₀.data.mem [true] c8 rfl hR8.1 hR8.2.1 hR8.2.2.1 hR8.2.2.2.2.2.2
      (by rw [hR8.2.2.2.2.2.1]; exact hMem8)
      (Or.inl (by rw [hR8.2.2.2.1, hR8.2.2.2.2.1, hR8.2.2.2.2.2.1]; exact hDisj1))
      (by rw [hR8.2.2.2.2.1]; exact hFitQ)
      (by rw [hR8.2.2.2.1, hR8.2.2.2.2.1]; exact hFit _ (by omega))
      (by rw [hR8.2.2.2.2.1]; exact hFit _ (by have := hB.bits_lt; dsimp only [List.length_singleton, qLen]; omega))
      (by rw [hR8.2.2.2.2.2.1, hR8.2.2.2.2.1]; simp only [List.length_singleton]
          have := wordsFor_mono M.w (show 1 + qLen ≤ 1 + qLen + 512 by omega); exact hFit _ (by omega))
      (by dsimp [c8]; rw [hR8.2.2.2.2.1]; omega)
  have hUnpQ : unpackWords M.w c8.data.mem 1 qLen = BitCodec.encode gq := by
    rw [hMem8, unpackWords_writeWords_disj M.w 1 qLen M.outBase c₀.data.mem _ (Or.inl hDisj1)]
    exact unpackWords_load_eq hw0 snap.data.mem (BitCodec.encode gq)
  let c31 : RAMCfg rPrepend := ⟨31, c30.data.set rSrcBase M.idsBase, c30.time + 1, 0, c30.touched⟩
  let c32 : RAMCfg rPrepend := ⟨32, c31.data.set rSrcLen 512, c30.time + 2, 0, c30.touched⟩
  have hT30 : c30.time ≤ 21 * qLen + 10 := by dsimp [c8] at ht30; rw [hR8.2.2.2.2.1] at ht30; omega
  have hs3031 : ramExec (spec := spec) M.w p M.tStep c30 = ramExec (spec := spec) M.w p M.tStep c31 := by
    simpa [c31, hpc30, hq30] using exec_const (spec := spec) (maxTime := M.tStep) c30
      (by rw [hpc30]; exact (hpPre 30 (by decide)).trans hS30) (hFit _ hBasesLt.1) (by omega)
  have hs3132 : ramExec (spec := spec) M.w p M.tStep c31 = ramExec (spec := spec) M.w p M.tStep c32 := by
    simpa [c32, c31] using exec_const (spec := spec) (maxTime := M.tStep) c31
      ((hpPre 31 (by decide)).trans hS31) (hFit 512 (by have := hB.bits_lt; omega)) (by dsimp [c31]; omega)
  have hs3032 := hs3031.trans hs3132
  have hR32 : c32.data.regs rZero = 0 ∧ c32.data.regs rOne = 1 ∧ c32.data.regs rW = M.w ∧
      c32.data.regs rSrcBase = M.idsBase ∧ c32.data.regs rSrcLen = 512 ∧
      c32.data.regs rDstBase = M.outBase ∧ c32.data.regs rDstLen = (true :: BitCodec.encode gq).length := by
    refine ⟨by simp [c32, c31, RAMData.set, hrg30 rZero (by decide), hR8.1],
      by simp [c32, c31, RAMData.set, hrg30 rOne (by decide), hR8.2.1],
      by simp [c32, c31, RAMData.set, hrg30 rW (by decide), hR8.2.2.1],
      by simp [c32, c31, RAMData.set], by simp [c32, c31, RAMData.set],
      by simp [c32, c31, RAMData.set, hrg30 rDstBase (by decide), hR8.2.2.2.2.2.1], ?_⟩
    have h1 : c32.data.regs rDstLen = c30.data.regs rDstLen := by simp [c32, c31, RAMData.set]
    rw [h1, hdl30, hR8.2.2.2.2.1]; dsimp only [qLen]; simp only [List.length_cons, List.length_nil]; omega
  have hMem32 : c32.data.mem = writeWords c₀.data.mem M.outBase (packBits M.w (true :: BitCodec.encode gq)) := by
    change c30.data.mem = _; rw [hmem30, hR8.2.2.2.2.2.1, hR8.2.2.2.1, hR8.2.2.2.2.1, hUnpQ]; rfl
  have hDisj2 : M.idsBase + wordsFor M.w 512 ≤ M.outBase := by unfold PrependIdsParams.outBase; omega
  obtain ⟨c54, hc54, hpc54, hdl54, hmem54, hq54, htc54, ht54, hrg54⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep) hw0 prepend_streamAppendRegs
      (fun i hi => (hpPre (32 + i) (by rw [streamAppendCode_length] at hi; omega)).trans (hS32 i hi))
      c₀.data.mem (true :: BitCodec.encode gq) c32 rfl hR32.1 hR32.2.1 hR32.2.2.1 hR32.2.2.2.2.2.2
      (by rw [hR32.2.2.2.2.2.1]; exact hMem32)
      (Or.inl (by rw [hR32.2.2.2.1, hR32.2.2.2.2.1, hR32.2.2.2.2.2.1]; exact hDisj2))
      (by rw [hR32.2.2.2.2.1]; exact hFit 512 (by have := hB.bits_lt; omega))
      (by rw [hR32.2.2.2.1, hR32.2.2.2.2.1]; exact hFit _ (by omega))
      (by rw [hR32.2.2.2.2.1]; exact hFit _ (by simp only [List.length_cons]; have := hB.bits_lt; omega))
      (by rw [hR32.2.2.2.2.2.1, hR32.2.2.2.2.1]; simp only [List.length_cons]
          rw [show qLen + 1 + 512 = 1 + qLen + 512 by omega]; exact hFit _ hOutEnd_lt)
      (by dsimp [c32]; rw [hR32.2.2.2.2.1]; omega)
  have hInIds : unpackWords M.w c₀.data.mem M.idsBase 512 = BitCodec.encode ids :=
    (unpackWords_writeWords_disj M.w M.idsBase 512 0 snap.data.mem _
      (Or.inr (by simp only [List.length_cons, hPBL]; unfold PrependIdsParams.idsBase PrependIdsParams.inEnd; omega))).trans hInv.1
  have hUnpIds : unpackWords M.w c32.data.mem M.idsBase 512 = BitCodec.encode ids := by
    rw [hMem32, unpackWords_writeWords_disj M.w M.idsBase 512 M.outBase c₀.data.mem _ (Or.inl hDisj2), hInIds]
  let c55 : RAMCfg rPrepend := ⟨55, c54.data.set rAnsBase M.ansBase, c54.time + 1, 0, c54.touched⟩
  have hT54 : c54.time ≤ 21 * qLen + 10766 := by dsimp [c32] at ht54; rw [hR32.2.2.2.2.1] at ht54; omega
  have hs54 : ramExec (spec := spec) M.w p M.tStep c54 = ramExec (spec := spec) M.w p M.tStep c55 := by
    simpa [c55, hpc54, hq54] using exec_const (spec := spec) (maxTime := M.tStep) c54
      (by rw [hpc54]; exact (hpPre 54 (by decide)).trans (hS54 0 (by decide))) (hFit _ hBasesLt.2.2) (by omega)
  have hMem55 : c55.data.mem =
      writeWords c₀.data.mem M.outBase (packBits M.w (true :: (BitCodec.encode gq ++ BitCodec.encode ids))) := by
    change c54.data.mem = _; rw [hmem54, hR32.2.2.2.2.2.1, hR32.2.2.2.1, hR32.2.2.2.2.1, hUnpIds]; rfl
  refine ⟨c₀, c55, hLoad, hs08.trans (hc30.trans (hs3032.trans (hc54.trans hs54))), rfl,
    by simp [c55, RAMData.set, hrg54 rZero (by decide), hR32.1],
    by simp [c55, RAMData.set, hrg54 rOne (by decide), hR32.2.1],
    by simp [c55, RAMData.set, hrg54 rW (by decide), hR32.2.2.1],
    by simp [c55, RAMData.set, hrg54 rDstBase (by decide), hR32.2.2.2.2.2.1],
    by simp only [c55, RAMData.set, Function.update_of_ne (show rDstLen ≠ rAnsBase by decide),
         hdl54, hR32.2.2.2.2.1, List.length_cons]; omega,
    by simp [c55, RAMData.set], ?_, ?_, rfl, by dsimp [c55]; omega, fun a ha => ?_⟩
  · rw [hMem55, show 1 + (BitCodec.encode gq).length + 512 =
      (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length by
      simp only [List.length_cons, List.length_append, encode_ids_len]; omega]
    exact unpackWords_writeWords_packBits hw0 c₀.data.mem M.outBase _
  · rw [hMem55, unpackWords_writeWords_disj M.w M.idsBase 512 M.outBase c₀.data.mem _ (Or.inl hDisj2), hInIds]
  · have ha54 := htc54 ha; rw [hR32.2.2.2.1, hR32.2.2.2.2.1, hR32.2.2.2.2.2.1] at ha54
    simp only [Finset.mem_union, Finset.mem_Ico, List.length_cons] at ha54
    rcases ha54 with (ha32 | ⟨_, _⟩) | ⟨_, haOut⟩
    · have ha30 := htc30 ha32; rw [hR8.2.2.2.1, hR8.2.2.2.2.1, hR8.2.2.2.2.2.1] at ha30
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_range,
        c8, c7, c₀, List.length_singleton] at ha30
      rcases ha30 with (((rfl | rfl | (haS | _)) | ⟨_, _⟩) | ⟨_, _⟩)
      · exact hBasesLt.2.1
      · omega
      · exact hInv.2 a haS
      · unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
          PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd at hMemB; omega
      · omega
      · have := wordsFor_mono M.w (show 1 + qLen ≤ 1 + qLen + 512 by omega); omega
    · omega
    · rw [show qLen + 1 + 512 = 1 + qLen + 512 by omega] at haOut; omega

private theorem shortAns_lift_inr {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (q : (MultiSlotWireGA Pt ℓ).Domain) (a : (MultiSlotWireGA Pt ℓ).Range q)
    (h : ShortAnsAt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) q a) :
    ShortAnsAt (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ)
      (ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)) (.inr q) a := by
  dsimp only [ShortAnsAt, ansBudgetSum] at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', (MultiSlotWireGA Pt ℓ).Range q')).length ≤
    (true :: BitCodec.encode q).length + multiSlotWireAnsBudget ℓ q
  simp only [List.length_cons]; omega

/-- Full `handleProg M` execution under `restrictAnsAt` (directly and after `simPrimAdv`). -/
private theorem handleProg_exec_restricted {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLawPt : LawfulBitCodec Pt) (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    {n_red : ℕ} (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (_hqPred : sessSlotQPred M.ℓ n_red gq)
    (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    (hAnsCap : multiSlotWireAnsBudget M.ℓ (prependIdsSlotQ ids gq) ≤ M.maxAns) :
    let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
    let ansB := ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ)
    ∃ c₀ : RAMCfg rPrepend,
      ramLoad M.w snap (BitCodec.encode gq) = some c₀ ∧
      ∃ f_end : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
            ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a } → RAMCfg rPrepend,
        (simulateQ (restrictAnsAt (spec := spec) ansB)
          (ramExec (spec := spec) M.w (handleProg M) M.tStep c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB)
            (.inr (.inr (prependIdsSlotQ ids gq))) :
            OracleComp (unifSpec + specAnsAt spec ansB) _) >>= fun sub =>
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
            (multiWireToSlotAns sub.1), f_end sub)))) ∧
        (∀ (primImpl : QueryImpl (sessPrimSpec M.ℓ Pt) ProbComp) (qRem' : ℕ),
          simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
            (simulateQ (simPrimAdv primImpl (MultiSlotWireGA Pt M.ℓ))
              ((simulateQ (MainSecurity.capImpl
                  (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
                  (CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ)))
                (ramExec (spec := spec) M.w (handleProg M) M.tStep c₀)).run ![qRem' + 1, 0])) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq)) :
            OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) _) >>= fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
              (multiWireToSlotAns sub.1),
              f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩), ![qRem', 0]))) ∧
        ∀ sub, (f_end sub).time ≤ M.tStep ∧ (f_end sub).queries = 1 ∧
          LoopInv M ids ⟨(f_end sub).data, (f_end sub).touched⟩ := by
  intro spec ansB
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  obtain ⟨c₀, c55, hLoad, hPre, hpc55, hZ55, hO55, hW55, hDB55, hDL55, hAB55, hUnpOut,
    hUnpIds55, hq55, ht55, htc55⟩ :=
    handleProg_preQuery_exec (spec := spec) M hB ids snap hInv gq hqFit (handleProg M) (fun _ _ => rfl)
  let qLen := (BitCodec.encode gq).length; let qOutLen := 1 + qLen + 512
  have hStepGe := hB.step_ge; have hMemB := hB.mem_lt
  have hOutEnd_lt : M.outBase + wordsFor M.w qOutLen < bankSz M.w := by
    have := wordsFor_mono M.w (show qOutLen ≤ M.n_in + 513 by omega)
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at hMemB; omega
  have hRet_lt : M.retBase < bankSz M.w := by unfold PrependIdsParams.memEnd at hMemB; omega
  obtain ⟨_, _, _, _, _, hS54, hProg59, hp83⟩ := handleProg_slices M
  have hDec : BitCodec.decode (α := spec.Domain) (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) =
      some (.inr (prependIdsSlotQ ids gq), []) := by
    have hLawG := lawful_multiSlotWireGA_domain Pt M.ℓ hLawPt (prependIdsSlotQ ids gq) []
    rw [List.append_nil, encode_prependIdsSlotQ] at hLawG
    change Option.map (fun p => (Sum.inr p.1, p.2))
      (BitCodec.decode (α := (MultiSlotWireGA Pt M.ℓ).Domain) (BitCodec.encode gq ++ BitCodec.encode ids)) = _
    rw [hLawG]; rfl
  have hPost : ∀ sub : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
      ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a },
      let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), sub.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits M.w bits
      let c56 : RAMCfg rPrepend :=
        ⟨56, ⟨Function.update c55.data.regs rAnsLen bits.length, writeWords c55.data.mem M.ansBase ws⟩,
         c55.time + 1 + wordsFor M.w qOutLen + ws.length, 1,
         c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
           Finset.Ico M.ansBase (M.ansBase + ws.length)⟩
      ∃ cEnd : RAMCfg rPrepend,
        Fits M.w bits.length ∧ Fits M.w (M.ansBase + ws.length) ∧ c56.time ≤ M.tStep ∧
        ramExec (spec := spec) M.w (handleProg M) M.tStep c56 =
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
            (multiWireToSlotAns sub.1), cEnd)) ∧
        cEnd.time ≤ M.tStep ∧ cEnd.queries = 1 ∧ LoopInv M ids ⟨cEnd.data, cEnd.touched⟩ := by
    intro sub bits ws c56
    let ansBits := @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq) (multiWireToSlotAns sub.1)
    have hBitsEq : bits = (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) ++ ansBits :=
      encode_sigma_inr_prependIdsSlotQ ids gq sub.1
    have hAnsLe : ansBits.length ≤ M.maxAns := (shortAns_inr_multiSlotWire_len ids gq sub.1 sub.2).trans hAnsCap
    have hBitsLen : bits.length = qOutLen + ansBits.length := by
      rw [hBitsEq, List.length_append, List.length_cons, List.length_append, encode_ids_len]
      dsimp [qOutLen, qLen]; omega
    have hWsLen : ws.length = wordsFor M.w (qOutLen + ansBits.length) := by
      dsimp [ws]; rw [packBits_length hw0, hBitsLen]
    have hAnsEnd_lt : M.ansBase + ws.length < bankSz M.w := by
      rw [hWsLen]; have := wordsFor_mono M.w (show qOutLen + ansBits.length ≤ M.n_in + 513 + M.maxAns by omega)
      unfold PrependIdsParams.memEnd PrependIdsParams.retBase at hMemB; omega
    have hRetEnd_lt : M.retBase + wordsFor M.w ansBits.length < bankSz M.w := by
      have := wordsFor_mono M.w hAnsLe; unfold PrependIdsParams.memEnd at hMemB; omega
    have hW1 := wordsFor_le_div64_add_one hB.w_ge qOutLen
    have hW2 := wordsFor_le_div64_add_one hB.w_ge (qOutLen + ansBits.length)
    have hW3 := wordsFor_le_div64_add_one hB.w_ge ansBits.length
    have hT56 : c56.time ≤ 21 * M.n_in + M.n_in / 32 + M.maxAns / 64 + 10900 := by
      dsimp [c56]; rw [hWsLen]; omega
    let c57 : RAMCfg rPrepend := ⟨57, c56.data.set rSrcOff qOutLen, c56.time + 1, 1, c56.touched⟩
    let c58 : RAMCfg rPrepend := ⟨58, c57.data.set rSrcLen ansBits.length, c56.time + 2, 1, c56.touched⟩
    let c59 : RAMCfg rPrepend := ⟨59, c58.data.set rDstBase M.retBase, c56.time + 3, 1, c56.touched⟩
    have hs5659 : ramExec (spec := spec) M.w (handleProg M) M.tStep c56 =
        ramExec (spec := spec) M.w (handleProg M) M.tStep c59 :=
      (exec_copy c56 (hS54 2 (by decide)) (by simp [c56, hDL55, qOutLen, qLen]) (by dsimp [c56]; omega)).trans
      ((exec_bin c57 (hS54 3 (by decide))
        (by dsimp [RAMBinOp.eval]; simp [c57, c56, RAMData.set, hBitsLen])
        (fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)) (by dsimp [c57, c56]; omega)).trans
      (exec_const c58 (hS54 4 (by decide)) (fits_of_lt_bankSz hB.w_ge hRet_lt) (by dsimp [c58, c56]; omega)))
    have hR59 : c59.data.regs rZero = 0 ∧ c59.data.regs rOne = 1 ∧ c59.data.regs rW = M.w ∧
        c59.data.regs rAnsBase = M.ansBase ∧ c59.data.regs rSrcOff = qOutLen ∧
        c59.data.regs rSrcLen = ansBits.length ∧ c59.data.regs rDstBase = M.retBase := by
      simp [c59, c58, c57, c56, RAMData.set, hZ55, hO55, hW55, hAB55]
    have hDisj3 : M.ansBase + wordsFor M.w (qOutLen + ansBits.length) ≤ M.retBase := by
      unfold PrependIdsParams.retBase
      have := wordsFor_mono M.w (show qOutLen + ansBits.length ≤ M.n_in + 513 + M.maxAns by omega); omega
    obtain ⟨c83, hc83, hpc83, hdl83, hmem83, hq83, htc83, ht83, hrg83⟩ :=
      bitSlicePackCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep) hw0 prepend_bitSliceRegs
        hProg59 c59 rfl hR59.1 hR59.2.1 hR59.2.2.1
        (Or.inl (by rw [hR59.2.2.2.1, hR59.2.2.2.2.1, hR59.2.2.2.2.2.1, hR59.2.2.2.2.2.2]; exact hDisj3))
        (by rw [hR59.2.2.2.2.1, hR59.2.2.2.2.2.1]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega))
        (by rw [hR59.2.2.2.1, hR59.2.2.2.2.1, hR59.2.2.2.2.2.1, ← hWsLen]; exact fits_of_lt_bankSz hB.w_ge hAnsEnd_lt)
        (by rw [hR59.2.2.2.2.2.1]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega))
        (by rw [hR59.2.2.2.2.2.2, hR59.2.2.2.2.2.1]; exact fits_of_lt_bankSz hB.w_ge hRetEnd_lt)
        (by dsimp [c59]; rw [hR59.2.2.2.2.2.1]; omega)
    have hSliceEq : (unpackWords M.w c59.data.mem M.ansBase (qOutLen + ansBits.length)).drop qOutLen = ansBits := by
      change (unpackWords M.w (writeWords c55.data.mem M.ansBase (packBits M.w bits)) M.ansBase _).drop _ = _
      rw [← hBitsLen, unpackWords_writeWords_packBits hw0, hBitsEq]
      have hPreL : (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length = qOutLen := by
        simp only [List.length_cons, List.length_append, encode_ids_len, qOutLen, qLen]; omega
      rw [List.drop_append, ← hPreL, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
    have hUnpRet : unpackWords M.w c83.data.mem M.retBase ansBits.length = ansBits := by
      rw [hmem83, hR59.2.2.2.2.2.2, hR59.2.2.2.1, hR59.2.2.2.2.1, hR59.2.2.2.2.2.1, hSliceEq]
      exact unpackWords_writeWords_packBits hw0 c59.data.mem M.retBase ansBits
    have hTEnd : c83.time + 1 + wordsFor M.w ansBits.length ≤ M.tStep := by
      dsimp [c59] at ht83; rw [hR59.2.2.2.2.2.1] at ht83; omega
    have hHalt := exec_halt_at (spec := spec) (maxTime := M.tStep) (by rw [hpc83]; exact hp83)
      (by rw [hrg83 rDstBase (by decide), hR59.2.2.2.2.2.2]) (by rw [hdl83, hR59.2.2.2.2.2.1])
      (fits_of_lt_bankSz hB.w_ge hRetEnd_lt) hUnpRet hTEnd
    refine ⟨_, fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega),
      fits_of_lt_bankSz hB.w_ge hAnsEnd_lt, by omega, hs5659.trans (hc83.trans hHalt), hTEnd, hq83, ?_, fun a ha => ?_⟩
    · dsimp only
      rw [hmem83, hR59.2.2.2.2.2.2, hR59.2.2.2.1, hR59.2.2.2.2.1, hR59.2.2.2.2.2.1,
        unpackWords_writeWords_disj M.w M.idsBase 512 M.retBase c59.data.mem _
          (Or.inl (by unfold PrependIdsParams.retBase PrependIdsParams.ansBase PrependIdsParams.outBase; omega))]
      exact (unpackWords_writeWords_disj M.w M.idsBase 512 M.ansBase c55.data.mem _
        (Or.inl (by unfold PrependIdsParams.ansBase PrependIdsParams.outBase; omega))).trans hUnpIds55
    · simp only [Finset.mem_union, Finset.mem_Ico] at ha
      rcases ha with ha83 | ⟨_, _⟩
      · have ha59 := htc83 ha83
        rw [hR59.2.2.2.1, hR59.2.2.2.2.1, hR59.2.2.2.2.2.1, hR59.2.2.2.2.2.2] at ha59
        simp only [Finset.mem_union, Finset.mem_Ico, c59, c56] at ha59
        rcases ha59 with (((ha55 | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, haA2⟩) | ⟨_, _⟩
        · exact htc55 a ha55
        · omega
        · omega
        · rw [← hWsLen] at haA2; omega
        · omega
      · omega
  let f_end := fun sub => (hPost sub).choose
  have hPre55 : c55.time + (1 + wordsFor M.w qOutLen) ≤ M.tStep := by
    have := wordsFor_le_self M.w qOutLen; omega
  have hExecBody : ramExec (spec := spec) M.w (handleProg M) M.tStep c₀ =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr (.inr (prependIdsSlotQ ids gq))) :
          OracleComp (unifSpec + spec) _) >>= fun ans =>
        let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits M.w bits
        if Fits M.w bits.length ∧ Fits M.w (M.ansBase + ws.length) then
          if c55.time + 1 + wordsFor M.w qOutLen + ws.length ≤ M.tStep then
            ramExec (spec := spec) M.w (handleProg M) M.tStep
              ⟨56, ⟨Function.update c55.data.regs rAnsLen bits.length, writeWords c55.data.mem M.ansBase ws⟩,
               c55.time + 1 + wordsFor M.w qOutLen + ws.length, 1,
               c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
                 Finset.Ico M.ansBase (M.ansBase + ws.length)⟩
          else pure none
        else pure none) := by
    have hp55q : (handleProg M)[55]? = some (.query rDstBase rDstLen rAnsBase rAnsLen) := hS54 1 (by decide)
    rw [hPre, ramExec_step M.w (handleProg M) M.tStep c55 (by omega)]
    unfold ramStepWithin ramStep; rw [hpc55, hp55q]; dsimp only [ramInstrPreCost]
    have hPre55' : c55.time + (1 + wordsFor M.w (1 + (BitCodec.encode gq).length + 512)) ≤ M.tStep := hPre55
    have hOutEnd_lt' : M.outBase + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) < bankSz M.w := hOutEnd_lt
    simp only [hDB55, hDL55, hAB55, hUnpOut, hDec, hPre55', ↓reduceIte,
      fits_of_lt_bankSz hB.w_ge hOutEnd_lt', bind_assoc]
    refine bind_congr fun ans => ?_; dsimp only [qOutLen, qLen]
    by_cases hF : Fits M.w (BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ : Σ q' : spec.Domain, spec.Range q')).length ∧
        Fits M.w (M.ansBase + (packBits M.w (BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ :
          Σ q' : spec.Domain, spec.Range q'))).length)
    · simp only [hF, and_self, ↓reduceIte]
      by_cases hT : c55.time + 1 + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) +
          (packBits M.w (BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ :
            Σ q' : spec.Domain, spec.Range q'))).length ≤ M.tStep <;>
        simp [hT, hq55, Finset.union_assoc]
    · simp [hF]
  have hSubTail : ∀ sub : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
        ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a },
      (let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), sub.1⟩ : Σ q' : spec.Domain, spec.Range q')
       let ws := packBits M.w bits
       if Fits M.w bits.length ∧ Fits M.w (M.ansBase + ws.length) then
         if c55.time + 1 + wordsFor M.w qOutLen + ws.length ≤ M.tStep then
           ramExec (spec := spec) M.w (handleProg M) M.tStep
             ⟨56, ⟨Function.update c55.data.regs rAnsLen bits.length, writeWords c55.data.mem M.ansBase ws⟩,
              c55.time + 1 + wordsFor M.w qOutLen + ws.length, 1,
              c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
                Finset.Ico M.ansBase (M.ansBase + ws.length)⟩
         else pure none
       else pure none) =
      pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
        (multiWireToSlotAns sub.1), f_end sub)) := fun sub => by
    obtain ⟨hF1, hF2, hT56, hEx, _⟩ := (hPost sub).choose_spec
    dsimp only; simp only [hF1, hF2, and_self, ↓reduceIte, hT56]; exact hEx
  refine ⟨c₀, hLoad, f_end, ?_, ?_, fun sub => (hPost sub).choose_spec.2.2.2.2⟩
  · rw [hExecBody, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
    rw [bind_map_left]; exact bind_congr fun sub => by rw [hSubTail sub, simulateQ_pure]
  · intro primImpl qRem'
    have hNotEx : ¬ ∃ j : Fin 2, CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain j
        (.inr (.inr (prependIdsSlotQ ids gq))) = true ∧ ![qRem' + 1, 0] j = 0 := by
      rintro ⟨j, hj1, hj2⟩; fin_cases j <;> simp [CryptoVerification.E2E.RAM.advCls] at hj1 hj2
    have hDecCap : MainSecurity.capDec (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
        (.inr (.inr (prependIdsSlotQ ids gq))) ![qRem' + 1, 0] = ![qRem', 0] := by
      funext j; fin_cases j <;> simp [MainSecurity.capDec, CryptoVerification.E2E.RAM.advCls]
    rw [hExecBody, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    dsimp only [MainSecurity.capImpl, StateT.run]
    simp only [hNotEx, ↓reduceIte, hDecCap, bind_map_left, simulateQ_bind, simulateQ_spec_query]
    dsimp only [simPrimAdv]; rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [bind_map_left]
    refine bind_congr fun sub => ?_
    rw [hSubTail ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩, simulateQ_pure]
    change simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
      (simulateQ (simPrimAdv primImpl (MultiSlotWireGA Pt M.ℓ)) (StateT.run (pure _) ![qRem', 0])) = _
    rw [StateT.run_pure, simulateQ_pure, simulateQ_pure]

/-! ## §6. `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, `StagePhaseQBound`, & `SessAdv1Spec` -/

section PhaseSpecHelpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem card_le_of_forall_lt {s : Finset ℕ} {B : ℕ} (h : ∀ a ∈ s, a < B) : s.card ≤ B :=
  (Finset.card_le_card fun a ha => Finset.mem_range.2 (h a ha)).trans (Finset.card_range B).le

private theorem np_ramRunHaltsAt_to_main {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt
        spec w p maxTime Q S ansBudget memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _, h => h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := h6 st hst
        cases st with | next _ => exact np_ramRunHaltsAt_to_main hst' | _ => exact hst'⟩

private theorem evalRAMPhase_eq_ramExec_bind {r w fuel : ℕ} {p : RAMProgram r}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs =
      (ramExec (spec := spec) w p fuel c₀ >>= fun o =>
        match o with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r)) := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; rfl

private theorem halts_of_exec_support {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    {post : List Bool → RAMSnapshot r → Prop}
    (hLoad : ramLoad w snap bs = some c₀) (hNE : ShortAnsNonemptyAt spec ansB)
    (hSupp : ∀ o ∈ supportAnsAt (spec := spec) ansB (ramExec (spec := spec) w p maxTime c₀),
      ∃ out c', o = some (out, c') ∧ c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧
        c'.touched.card ≤ S ∧ post out ⟨c'.data, c'.touched⟩ ∧ ∀ a ∈ c'.touched, a < bankSz w) :
    RAMPhaseHaltsStepAt spec w p maxTime Q S ansB (fun s => ∀ a ∈ s, a < bankSz w) post snap bs := by
  have hT0 : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; injection hLoad with hEq; rw [← hEq]
  refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main (ramRunHaltsAt_of_supportAnsAt spec
    (memOK := fun s => ∀ a ∈ s, a < bankSz w) hNE (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
  have hEq : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt (spec := spec) ansB
      (ramRunWithin (spec := spec) w RAMMacros.none p maxTime maxTime c₀) =
      supportAnsAt (spec := spec) ansB (ramExec (spec := spec) w p maxTime c₀) := by
    change supportAnsAt (spec := spec) ansB _ = _
    rw [ramRunWithin_eq_ramExec w p maxTime maxTime c₀ (by omega)]
  exact hSupp o (hEq ▸ ho)

private def instrNoQuery {r : ℕ} : RAMInstr r → Bool | .query _ _ _ _ => false | _ => true

private def instrStaysGe {r : ℕ} (lo : ℕ) : RAMInstr r → Bool
  | .jump t | .branch _ t => decide (lo ≤ t)
  | .query _ _ _ _ => false
  | _ => true

private def instrIsDet {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .rand _ _ | .macro _ _ _ _ _ => false
  | _ => true

private theorem ramCanonQueriesWhere_of_noQuery {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    (hNoQ : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrNoQuery ins = true) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _ => trivial
  | fuel + 1, c =>
      ⟨by rcases hp : p[c.pc]? with _ | ins
          · trivial
          · have h := hNoQ c.pc ins hp; cases ins with | query _ _ _ _ => cases h | _ => trivial,
       fun st _ => by cases st with | next c' => exact ramCanonQueriesWhere_of_noQuery hNoQ fuel c' | _ => trivial⟩

private theorem ramCanonQueriesWhere_of_staysGe {r w maxTime lo : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    (hGe : ∀ (pc : ℕ), lo ≤ pc → ∀ (ins : RAMInstr r), p[pc]? = some ins → instrStaysGe lo ins = true) :
    ∀ fuel c, lo ≤ c.pc → ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, hpc =>
      ⟨by rcases hp : p[c.pc]? with _ | ins
          · trivial
          · have h := hGe c.pc hpc ins hp; cases ins with | query _ _ _ _ => cases h | _ => trivial,
       fun st hst => by
         cases st with
         | halt _ _ | fault => trivial
         | next c' =>
             have hS := supportAnsAt_subset_support ansB _ hst
             unfold ramStepWithin ramStep at hS
             rcases hp : p[c.pc]? with _ | ins
             · rw [hp] at hS; simp at hS
             · have h := hGe c.pc hpc ins hp; rw [hp] at hS
               by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
               · simp only [hPre, ↓reduceIte] at hS
                 cases ins with
                 | query _ _ _ _ => cases h
                 | «macro» _ _ _ _ _ => dsimp only at hS; split_ifs at hS <;> simp [RAMMacros.none] at hS
                 | halt _ _ =>
                     dsimp only at hS; split_ifs at hS <;> simp only [pure_bind] at hS <;>
                       (try split_ifs at hS) <;> simp at hS
                 | const _ _ | bin _ _ _ _ =>
                     dsimp only at hS; split_ifs at hS <;> simp only [pure_bind] at hS
                     · split_ifs at hS <;> simp at hS
                       rcases hS with rfl; exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                     · simp at hS
                 | copy _ _ | load _ _ | store _ _ =>
                     dsimp only at hS; simp only [pure_bind] at hS; split_ifs at hS <;> simp at hS
                     rcases hS with rfl; exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                 | jump t | branch _ t =>
                     simp only [instrStaysGe, decide_eq_true_eq] at h
                     dsimp only at hS; simp only [pure_bind] at hS; split_ifs at hS <;> simp at hS
                     all_goals (rcases hS with rfl; exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega))
                 | rand _ _ =>
                     simp only [bind_assoc, mem_support_bind_iff] at hS
                     obtain ⟨v, _, hv⟩ := hS
                     by_cases hF : Fits w v.val
                     · simp only [hF, ↓reduceIte] at hv
                       by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hv
                       rcases hv with rfl; exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                     · simp [hF] at hv
               · simp [hPre] at hS⟩

private theorem ramStepWithin_eq_pure_of_det {r w maxTime : ℕ} {p : RAMProgram r}
    (hDet : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrIsDet ins = true) (c : RAMCfg r) :
    ∃ s : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure s := by
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | ins
  · exact ⟨.fault, rfl⟩
  · have hd := hDet c.pc ins hp; dsimp only; split_ifs with hPre
    · unfold ramStep; rw [hp]
      cases ins with
      | query _ _ _ _ | rand _ _ | «macro» _ _ _ _ _ => cases hd
      | const _ _ | copy _ _ | load _ _ | store _ _ | bin _ _ _ _ | jump _ | branch _ _ | halt _ _ =>
          dsimp only; try (split_ifs <;> simp only [pure_bind] <;> try split_ifs)
          all_goals try (simp only [pure_bind]; split_ifs)
          all_goals exact ⟨_, rfl⟩
    · exact ⟨.fault, rfl⟩

private theorem ramRunHaltsAt_mono_post {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hP : ∀ out snap, post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have h := h6 st hst
        cases st with
        | fault => exact h
        | next _ => exact ramRunHaltsAt_mono_post hP h
        | halt out _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hP out _ h.2.2.2.2⟩⟩

end PhaseSpecHelpers

private theorem handleProg_static_props (M : PrependIdsParams) :
    (∀ pc, 56 ≤ pc → ∀ ins, (handleProg M)[pc]? = some ins → instrStaysGe 56 ins = true) ∧
    (∀ pc ins, (handleProg M)[pc]? = some ins → pc ≠ 55 → instrIsDet ins = true) := by
  let pre55 : RAMProgram rPrepend :=
    [.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
    [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
    [.const rAnsBase M.ansBase]
  let post56 : RAMProgram rPrepend :=
    [.copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase] ++
    bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
    [.halt rDstBase rDstLen]
  have hSplit : handleProg M = (pre55 ++ [.query rDstBase rDstLen rAnsBase rAnsLen]) ++ post56 := by
    unfold handleProg; dsimp [pre55, post56]; simp [List.append_assoc]
  have hL55 : pre55.length = 55 := by dsimp [pre55]; simp [streamAppendCode_length]
  have hAllGe : post56.all (instrStaysGe 56) = true := by dsimp [post56, bitSlicePackCode]; rfl
  have hAllPre : pre55.all instrIsDet = true := by dsimp [pre55, streamAppendCode]; rfl
  have hAllPost : post56.all instrIsDet = true := by dsimp [post56, bitSlicePackCode]; rfl
  refine ⟨fun pc hpc ins hp => ?_, fun pc ins hp hne => ?_⟩
  · rw [hSplit, List.getElem?_append_right (by simp [hL55]; omega)] at hp
    exact List.all_eq_true.1 hAllGe ins (List.mem_of_getElem? hp)
  · rw [hSplit] at hp; by_cases hlt : pc < 55
    · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hp
      exact List.all_eq_true.1 hAllPre ins (List.mem_of_getElem? hp)
    · rw [List.getElem?_append_right (by simp [hL55]; omega)] at hp
      exact List.all_eq_true.1 hAllPost ins (List.mem_of_getElem? hp)

private theorem handleProg_canonQueries {Pt : Type} [BitCodec Pt]
    (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    {n_out : ℕ} (hNOut : M.n_in + 512 ≤ n_out) :
    RAMPhaseCanonQueriesWhere (sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ) M.w
      (stageQBufOKWhere (sessPrimSpec M.ℓ Pt) (MultiSlotWireGA Pt M.ℓ) n_out (fun _ => True))
      (handleProg M) M.tStep (ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ))
      snap (BitCodec.encode gq) := by
  let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
  let ansB : spec.Domain → ℕ := ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ)
  let qBufOK := stageQBufOKWhere (sessPrimSpec M.ℓ Pt) (MultiSlotWireGA Pt M.ℓ) n_out (fun _ => True)
  obtain ⟨hGe56, hDetNe55⟩ := handleProg_static_props M
  have hp55_real : (handleProg M)[55]? = some (.query rDstBase rDstLen rAnsBase rAnsLen) :=
    (handleProg_slices M).2.2.2.2.2.1 1 (by decide)
  let p_probe : RAMProgram rPrepend := (handleProg M).set 55 (.halt rDstBase rDstLen)
  have hp55_probe : p_probe[55]? = some (.halt rDstBase rDstLen) := by
    dsimp [p_probe]; rw [List.getElem?_set_self (by rw [handleProg_length]; decide)]
  have hp_ne55 : ∀ pc, pc ≠ 55 → (handleProg M)[pc]? = p_probe[pc]? := fun pc hne => by
    dsimp [p_probe]; rw [List.getElem?_set_ne (Ne.symm hne)]
  have hDetProbe : ∀ pc ins, p_probe[pc]? = some ins → instrIsDet ins = true := fun pc ins hp => by
    by_cases h55 : pc = 55
    · subst h55; rw [hp55_probe] at hp; injection hp with hEq; subst hEq; rfl
    · exact hDetNe55 pc ins ((hp_ne55 pc h55).trans hp) h55
  have hStepProbe : ∀ (fuel : ℕ) (c c_halt : RAMCfg rPrepend) (out : List Bool),
      ramExec (spec := spec) M.w p_probe M.tStep c = pure (some (out, c_halt)) →
      c_halt.data.regs rDstLen ≤ n_out + 1 →
      out = true :: BitCodec.encode (prependIdsSlotQ ids gq) →
      ramCanonQueriesWhere spec M.w qBufOK (handleProg M) M.tStep ansB fuel c := by
    intro fuel; induction fuel with
    | zero => intros; trivial
    | succ fuel ih =>
        intro c c_halt out hExP hLenLe hOutEq
        have hTimeLt : c.time < M.tStep := by
          by_contra hGe; unfold ramExec at hExP; rw [show M.tStep - c.time = 0 by omega] at hExP
          simp [ramRunWithin] at hExP
        by_cases hpc55 : c.pc = 55
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hpc55, hp55_real]; intro _
            rw [ramExec_step M.w p_probe M.tStep c hTimeLt] at hExP
            unfold ramStepWithin ramStep at hExP; rw [hpc55, hp55_probe] at hExP
            dsimp only [ramInstrPreCost] at hExP
            by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs rDstLen)) ≤ M.tStep
            · simp only [hPre, ↓reduceIte] at hExP
              by_cases hFit : Fits M.w (c.data.regs rDstBase + wordsFor M.w (c.data.regs rDstLen))
              · simp only [hFit, ↓reduceIte, pure_bind] at hExP
                by_cases hPostT : c.time + 1 + wordsFor M.w (c.data.regs rDstLen) ≤ M.tStep
                · simp only [hPostT, ↓reduceIte, pure_bind] at hExP
                  have hS := congrArg support hExP
                  simp only [support_pure, Set.singleton_eq_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hS
                  rw [hS.1.trans hOutEq]
                  exact ⟨by rw [← hS.2] at hLenLe; exact hLenLe, prependIdsSlotQ ids gq, trivial, rfl⟩
                · simp [hPostT] at hExP
              · simp [hFit] at hExP
            · simp [hPre] at hExP
          · cases st with
            | halt _ _ | fault => trivial
            | next c' =>
                have hS := supportAnsAt_subset_support ansB _ hst
                unfold ramStepWithin ramStep at hS; rw [hpc55, hp55_real] at hS
                dsimp only [ramInstrPreCost] at hS
                by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs rDstLen)) ≤ M.tStep
                · simp only [hPre, ↓reduceIte] at hS
                  by_cases hFit : Fits M.w (c.data.regs rDstBase + wordsFor M.w (c.data.regs rDstLen))
                  · simp only [hFit, ↓reduceIte] at hS
                    rcases hDec : BitCodec.decode (α := spec.Domain) _ with _ | qr
                    · rw [hDec] at hS; simp at hS
                    · rw [hDec, bind_assoc, mem_support_bind_iff] at hS
                      obtain ⟨_, _, hS⟩ := hS
                      split_ifs at hS <;> simp only [pure_bind] at hS <;>
                        (try split_ifs at hS) <;> simp at hS
                      rcases hS with rfl; exact ramCanonQueriesWhere_of_staysGe hGe56 fuel _ (by dsimp; omega)
                  · simp [hFit] at hS
                · simp [hPre] at hS
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hp_ne55 c.pc hpc55]; rcases hp : p_probe[c.pc]? with _ | ins
            · trivial
            · have hd := hDetProbe c.pc ins hp; cases ins with | query _ _ _ _ => cases hd | _ => trivial
          · have hCong : ramStepWithin (spec := spec) M.w RAMMacros.none M.tStep (handleProg M) c =
                ramStepWithin (spec := spec) M.w RAMMacros.none M.tStep p_probe c := by
              unfold ramStepWithin ramStep; rw [hp_ne55 c.pc hpc55]
            rw [hCong] at hst
            obtain ⟨s, hs⟩ := ramStepWithin_eq_pure_of_det (spec := spec) (w := M.w) (maxTime := M.tStep) hDetProbe c
            rw [hs] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst; rw [ramExec_step M.w p_probe M.tStep c hTimeLt, hs, pure_bind] at hExP
            cases st with
            | fault => simp at hExP
            | halt _ _ => trivial
            | next c' => exact ih c' c_halt out hExP hLenLe hOutEq
  intro c₀ hLoad
  obtain ⟨c₀', c55, hLoad', hPre, hpc55, _, _, _, hDB55, hDL55, _, hUnp55, _, _, ht55, _⟩ :=
    handleProg_preQuery_exec (spec := spec) M hB ids snap hInv gq hqFit p_probe
      (fun i hi => (hp_ne55 i (by omega)).symm)
  rw [hLoad] at hLoad'; injection hLoad' with hC0; subst hC0
  have hStepGe := hB.step_ge
  have hOutEnd_lt : M.outBase + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) < bankSz M.w := by
    have := wordsFor_mono M.w (show 1 + (BitCodec.encode gq).length + 512 ≤ M.n_in + 513 by omega)
    have := hB.mem_lt; unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at this; omega
  have hWF := wordsFor_le_self M.w (1 + (BitCodec.encode gq).length + 512)
  have hExHalt := exec_halt_at (spec := spec) (maxTime := M.tStep) (by rw [hpc55]; exact hp55_probe)
    hDB55 hDL55 (fits_of_lt_bankSz hB.w_ge hOutEnd_lt) hUnp55 (by omega)
  exact hStepProbe M.tStep c₀ _ _ (hPre.trans hExHalt) (by dsimp; rw [hDL55]; omega)
    (by rw [encode_prependIdsSlotQ])

/-- **Full `SessAdv1Spec` certificate for `prependIdsSlotTransducer ℓ w n_red`.** -/
theorem prependIdsSlot_sessAdv1Spec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLawPt : LawfulBitCodec Pt)
    {w n qep q qInst T_base n_red qF c_map : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n) (hqF : qF ≤ q + 2)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (MultiSlotWireGA Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (multiSlotWireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red qF qF 0 (sessPhaseTimeSlot ℓ q qF c_map n_red)
      primImpl (prependIdsSlotTransducer ℓ w n_red)
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim := by
  let M := prependIdsSlotParams ℓ w n_red
  have hB : M.BoundsOK := prependIdsSlotParams_boundsOK hWin hℓ hqInst hW hnRed
  let spec := sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ
  let ansB : spec.Domain → ℕ := ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)
  have hNESpec : ShortAnsNonemptyAt spec ansB := fun q => by
    rcases q with pq | gq
    · obtain ⟨a, ha⟩ := hNEPrim pq
      exact ⟨a, by dsimp only [ShortAnsAt, ansB, ansBudgetSum] at ha ⊢
                   change (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length ≤
                     (false :: BitCodec.encode pq).length + bPrim pq
                   simp only [List.length_cons]; omega⟩
    · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_multiSlotWireGA Pt ℓ gq
      exact ⟨a, shortAns_lift_inr gq a ha⟩
  let Q0 : PhaseQSpec := ⟨0, 0, 0, 0⟩; let Q1 : PhaseQSpec := ⟨0, 1, 0, 0⟩
  let Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot rPrepend → Prop :=
    fun x _ snap => LoopInv M x.1 snap
  have hTimeLe : 12000 + qF * M.tStep + 16 ≤ sessPhaseTimeSlot ℓ q qF c_map n_red := by
    unfold sessPhaseTimeSlot
    have hM : M.tStep = 24 * (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + (48 * ℓ + 2 ^ 23)) + 2 ^ 15 := rfl
    rw [hM]
    have h1 : qF * (96 * n_red) ≤ 1030 * (qF + 1) * (n_red + 1) := by
      have : qF * n_red ≤ (qF + 1) * (n_red + 1) := by bound_solve
      have : qF * (96 * n_red) = 96 * (qF * n_red) := by nat_ring
      have : 1030 * (qF + 1) * (n_red + 1) = 1030 * ((qF + 1) * (n_red + 1)) := by nat_ring
      omega
    have h2 : qF * (2880 * ℓ) ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by
      have : qF * ℓ ≤ (q + 2) * (ℓ + 1) := by bound_solve
      have : qF * (2880 * ℓ) = 2880 * (qF * ℓ) := by nat_ring
      rw [Nat.mul_assoc]; omega
    have h3 : 12016 + qF * 605585408 ≤ 2 * 2 ^ 40 * (q + 3) ^ 2 := by
      have hqS : qF ≤ (q + 3) ^ 2 := (show qF ≤ q + 3 by omega).trans (by rw [sq]; exact Nat.le_mul_self _)
      have h1S : 1 ≤ (q + 3) ^ 2 := by rw [sq]; exact (by bound_solve : 1 * 1 ≤ (q + 3) * (q + 3))
      omega
    have hExp : 12000 + qF * (24 * (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + (48 * ℓ + 2 ^ 23)) + 2 ^ 15) + 16 =
        qF * (96 * n_red) + qF * (2880 * ℓ) + (12016 + qF * 605585408) := by ring
    omega
  have hInitPhase : ∀ x : (IdentityKey × IdentityKey) × Unit,
      RAMPhaseHaltsStepAt spec w (initProg M) 12000 0 (bankSz w) ansB (fun s => ∀ a ∈ s, a < bankSz w)
        (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x qF snap₀)
        (RAMSnapshot.empty rPrepend) (BitCodec.encode x) ∧
      RAMPhaseCanonQueriesWhere spec w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
        (initProg M) 12000 ansB (RAMSnapshot.empty rPrepend) (BitCodec.encode x) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
        (initProg M) 12000 Q0 (RAMSnapshot.empty rPrepend) (BitCodec.encode x) := by
    rintro ⟨ids, ⟨⟩⟩
    obtain ⟨c₀, c', hLoad, hExec, ht', hq', hInv'⟩ := initProg_exec (spec := spec) M hB ids
    refine ⟨halts_of_exec_support (w := w) hLoad hNESpec fun o ho => by
      rw [show w = M.w from rfl, hExec] at ho
      simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
      exact ⟨[], c', ho, ht', by omega, card_le_of_forall_lt hInv'.2, ⟨rfl, hInv'⟩, hInv'.2⟩,
      fun c₀' _ => ramCanonQueriesWhere_of_noQuery (fun _ ins hp =>
        List.all_eq_true.1 (by unfold initProg streamAppendCode; rfl) ins (List.mem_of_getElem? hp)) 12000 c₀',
      by unfold StagePhaseQBound; rw [show w = M.w from rfl, evalRAMPhase_eq_ramExec_bind hLoad, hExec,
           pure_bind, simulateQ_pure]; trivial⟩
  have hHandlePhase : ∀ (x : (IdentityKey × IdentityKey) × Unit) (fuel : ℕ)
      (snap : RAMSnapshot rPrepend), Inv x (fuel + 1) snap →
      ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
        (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
        RAMPhaseHaltsStepAt spec w (handleProg M) M.tStep 1 (bankSz w) ansB (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => outBits.length ≤ sessSlotAnsCap ℓ gq ∧
            BitCodec.encode (⟨gq, (gameOf (SlotG Pt ℓ)).decR gq outBits⟩ :
              Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧ True ∧ Inv x fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere spec w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
          (handleProg M) M.tStep ansB snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
          (handleProg M) M.tStep Q1 snap (BitCodec.encode gq) := by
    rintro ⟨ids, ⟨⟩⟩ fuel snap hInv gq hqPred hqFit
    obtain ⟨c₀, hLoad, f_end, hSim, _, hPost⟩ := handleProg_exec_restricted (n_red := n_red) hLawPt
      (bPrim := bPrim) M hB ids snap hInv gq hqPred hqFit (multiSlotWireAnsBudget_le_48_23 ids hqPred)
    have hSim' : simulateQ (restrictAnsAt (spec := spec) ansB)
        (ramExec (spec := spec) w (handleProg M) M.tStep c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB)
            (.inr (.inr (prependIdsSlotQ ids gq))) :
          OracleComp (unifSpec + specAnsAt spec ansB) _) >>= fun sub =>
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
            (multiWireToSlotAns sub.1), f_end sub))) := hSim
    refine ⟨halts_of_exec_support (w := w) hLoad hNESpec fun o ho => by
      rw [supportAnsAt, hSim', mem_support_bind_iff] at ho
      obtain ⟨sub, _, hoSub⟩ := ho; rw [support_pure, Set.mem_singleton_iff] at hoSub
      obtain ⟨ht', hq', hInv'⟩ := hPost sub
      have hDecR := decR_gameOf_slotG_encode (ℓ := ℓ) gq (multiWireToSlotAns sub.1)
      exact ⟨_, f_end sub, hoSub, ht', by omega, card_le_of_forall_lt hInv'.2,
        ⟨(shortAns_inr_multiSlotWire_len ids gq sub.1 sub.2).trans (multiSlotWireAnsBudget_le_sessSlotAnsCap ids hqPred),
         (congrArg (fun a => BitCodec.encode (⟨gq, a⟩ : Σ q', (SlotG Pt ℓ).Range q')) hDecR).trans
           (encode_sigma_slotG (ℓ := ℓ) gq (multiWireToSlotAns sub.1)),
         trivial, hInv'⟩, hInv'.2⟩,
      handleProg_canonQueries (bPrim := bPrim) M hB ids snap hInv gq hqFit
        (by dsimp [M, prependIdsSlotParams]; unfold sessQueryMaxSlot sessQueryMaxWire; omega),
      by rw [StagePhaseQBound, evalRAMPhase_eq_ramExec_bind (spec := spec) (show ramLoad w snap (BitCodec.encode gq) = some c₀ from hLoad), simulateQ_bind, hSim', bind_assoc]
         simp only [SplitQWithin, OracleComp.construct_query_bind, pure_bind]
         exact ⟨le_rfl, fun _ => trivial⟩⟩
  have hFinPhase : ∀ (x : (IdentityKey × IdentityKey) × Unit) (fuel : ℕ)
      (snap : RAMSnapshot rPrepend), Inv x fuel snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt spec w finProg 16 0 (bankSz w) ansB (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere spec w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
        finProg 16 ansB snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
        finProg 16 Q0 snap [b] := by
    rintro ⟨ids, ⟨⟩⟩ fuel snap hInv b
    obtain ⟨c₀, c', hLoad, hExec, ht', hq', hTc'⟩ := finProg_exec (spec := spec) M hB ids snap hInv b
    refine ⟨halts_of_exec_support (w := w) hLoad hNESpec fun o ho => by
      rw [show w = M.w from rfl, hExec] at ho
      simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
      exact ⟨[b], c', ho, ht', by omega, card_le_of_forall_lt hTc', trivial, hTc'⟩,
      fun c₀' _ => ramCanonQueriesWhere_of_noQuery (fun _ ins hp =>
        List.all_eq_true.1 (rfl : finProg.all instrNoQuery = true) ins (List.mem_of_getElem? hp)) 16 c₀',
      by unfold StagePhaseQBound; rw [show w = M.w from rfl, evalRAMPhase_eq_ramExec_bind hLoad, hExec,
           pure_bind, simulateQ_pure]; trivial⟩
  exact
    { hr_lo := by change 6 ≤ rPrepend; decide, hr_hi := by change rPrepend ≤ 256; decide
      hProgBits := le_trans (Nat.le_of_lt (prependIdsSlotTransducerOf_bits_lt hB)) (by norm_num)
      hProgLen := by change red1Len (prependIdsSlotTransducerOf M) ≤ 2 ^ 42
                     rw [prependIdsSlotTransducerOf_len_eq]; norm_num
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le (ansPredIn := fun _ _ => True)
        (Q_init := Q0) (Q_step := Q1) (Q_fin := Q0) (Inv := Inv)
        le_rfl (fun _ _ _ => le_rfl) le_rfl (by dsimp [Q0, Q1]; omega)
        (fun x _ =>
          ⟨⟨let h := (hInitPhase x).1; ⟨h.choose, h.choose_spec.1,
              ramRunHaltsAt_mono_post (fun _ _ hp => hp.2) h.choose_spec.2⟩, (hInitPhase x).2.2⟩,
           fun fuel snap hI gq hqP hqF =>
            ⟨let h := (hHandlePhase x fuel snap hI gq hqP hqF).1; ⟨h.choose, h.choose_spec.1,
              ramRunHaltsAt_mono_post (fun _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩) h.choose_spec.2⟩,
             (hHandlePhase x fuel snap hI gq hqP hqF).2.2⟩,
           fun fuel snap hI b => ⟨(hFinPhase x fuel snap hI b).1, (hFinPhase x fuel snap hI b).2.2⟩⟩)
      hPhases := ⟨12000, M.tStep, 16, Q0, Q1, Q0, Inv, le_rfl, fun _ _ _ => le_rfl, le_rfl, hTimeLe,
        by dsimp [Q0, Q1]; omega, by decide, by decide, by decide, by decide, by decide, by decide,
        by dsimp [Q0, Q1]; omega,
        fun x _ => ⟨hInitPhase x, fun fuel snap hI gq hqP hqF => hHandlePhase x fuel snap hI gq hqP hqF,
          fun fuel snap hI b => hFinPhase x fuel snap hI b⟩⟩ }

/-! ## §7. Semantic `eqOnAnsAt` Equivalence with `LibsignalInst.prependIdsSlot` -/

/-- Every game query emitted along `restrictAnsAt ansG` paths satisfies `qPred` and encodes in `≤ n_G` bits. -/
@[expose] def AllGameQueriesShortOn {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n_G ∧ ∀ a, ShortAnsAt G ansG gq a → r a)
    oa

/-- Transfer `AllGameQueriesShortWhere` through `simPrimAdv` and `eqOnAnsAt` to `AllGameQueriesShortOn`. -/
theorem allGameQueriesShortOn_of_sub_eq {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {primImpl : QueryImpl Prim ProbComp}
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a)
    {sub : OracleComp (unifSpec + (Prim + G)) Bool}
    {sem : OracleComp (unifSpec + G) Bool}
    (hShort : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred sub)
    (hEq : eqOnAnsAt (spec := G) ansG (simulateQ (simPrimAdv primImpl G) sub) sem) :
    AllGameQueriesShortOn G ansG n_G qPred sem := by
  have h1 : ∀ {α : Type} (t : OracleComp (unifSpec + (Prim + G)) α),
      AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred t →
      AllGameQueriesShortOn G ansG n_G qPred (simulateQ (simPrimAdv primImpl G) t) := by
    intro α t ht; induction t using OracleComp.inductionOn with
    | pure _ => simp [AllGameQueriesShortOn]
    | query_bind q _ ih =>
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at ht
        rcases q with u | (pq | gq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, AllGameQueriesShortOn,
            OracleComp.construct_query_bind]; exact fun v => ih v (ht v)
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
          have hLift : ∀ {β : Type} (p : ProbComp β) (k : β → OracleComp (unifSpec + G) α),
              (∀ b ∈ support p, AllGameQueriesShortOn G ansG n_G qPred (k b)) →
              AllGameQueriesShortOn G ansG n_G qPred
                (simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + G))) p >>= k) := by
            intro β p k hk; induction p using OracleComp.inductionOn with
            | pure b => simp only [simulateQ_pure, pure_bind]; exact hk b (by simp)
            | query_bind u' _ ihy =>
                simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc, AllGameQueriesShortOn]
                exact fun v => ihy v fun b hb => hk b ((mem_support_bind_iff _ _ _).2
                  ⟨v, by change v ∈ support (OracleSpec.query u' : ProbComp _); rw [support_query]; exact Set.mem_univ _, hb⟩)
          exact hLift (primImpl pq) _ fun a ha => ih a (ht a (hPrimShort pq a ha))
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, AllGameQueriesShortOn,
            OracleComp.construct_query_bind]; exact ⟨ht.1, ht.2.1, fun a ha => ih a (ht.2.2 a ha)⟩
  have h2 : ∀ {α : Type} (t : OracleComp (unifSpec + G) α),
      AllGameQueriesShortOn G ansG n_G qPred t ↔
      OracleComp.construct (C := fun _ => Prop) (fun _ => True)
        (fun q _ r => match q with
          | .inl _ => ∀ u, r u
          | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n_G ∧ ∀ a, r a)
        (simulateQ (restrictAnsAt (spec := G) ansG) t) := by
    intro α t; induction t using OracleComp.inductionOn with
    | pure _ => simp [AllGameQueriesShortOn]
    | query_bind q _ ih =>
        rcases q with u | gq
        · simp only [AllGameQueriesShortOn, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            OracleComp.construct_query_bind]
          exact ⟨fun h v => (ih v).1 (h v), fun h v => (ih v).2 (h v)⟩
        · simp only [AllGameQueriesShortOn, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            OracleComp.construct_query_bind]
          exact ⟨fun ⟨hp, hl, hc⟩ => ⟨hp, hl, fun sub => (ih sub.1).1 (hc sub.1 sub.2)⟩,
            fun ⟨hp, hl, hc⟩ => ⟨hp, hl, fun a ha => (ih a).2 (hc ⟨a, ha⟩)⟩⟩
  exact (h2 sem).2 (hEq ▸ (h2 _).1 (h1 sub hShort))

private theorem runRAMHandleLoop_prependIdsSlot_eq {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawPt : LawfulBitCodec Pt)
    (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    (hB : M.BoundsOK) (P_args : SessPrimArgs M.ℓ Pt) (ids : IdentityKey × IdentityKey)
    (n_red : ℕ) :
    let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
    ∀ (oa : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool) (qRem : ℕ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) oa)
        (fun q => q.isRight = true) qRem →
      AllGameQueriesShortOn (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) M.n_in (sessSlotQPred M.ℓ n_red) oa →
      ∀ (snap : RAMSnapshot rPrepend), LoopInv M ids snap →
        simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
          (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
            (MainSecurity.capQ
              (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
              ![qRem, 0]
              (CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ))
              (runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) oa qRem snap >>=
              fun bs =>
                evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 bs.2
                  (BitCodec.encode bs.1) >>= fun outP =>
                pure ((nativeWire false).decodeOut outP.1)))) =
        simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
          (prependIdsSlot ids oa) := by
  intro spec oa
  let ps := CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain
  let dflt := CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ)
  let rW := restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ)
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro qRem _ _ snap hInv
      obtain ⟨c₀, c', hLoad, hExec, _, _, _⟩ := finProg_exec (spec := spec) M hB ids snap hInv b
      have hEval : evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 snap (BitCodec.encode b) =
          pure ([b], ⟨c'.data, c'.touched⟩) := by
        change evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 snap [b] = _
        rw [evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind]
      have hDec : (nativeWire false).decodeOut [b] = b := by unfold WireCodec.decodeOut nativeWire; cases b <;> rfl
      change simulateQ rW (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
        (MainSecurity.capQ ps ![qRem, 0] dflt (pure (b, snap) >>= _))) = _
      rw [pure_bind, hEval, pure_bind, hDec]
      unfold MainSecurity.capQ
      change simulateQ rW (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
        (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt) (pure b)).run ![qRem, 0])) = _
      rw [simulateQ_pure, StateT.run_pure, map_pure, simulateQ_pure, simulateQ_pure]
      simp only [prependIdsSlot, simulateQ_pure]
  | query_bind q mx ih =>
      intro qRem hQB hShort snap hInv; rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
        simp only [AllGameQueriesShortOn, OracleComp.construct_query_bind] at hShort
        have hQBu : ∀ v, IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) (mx v))
            (fun q => q.isRight = true) qRem := fun v => by
          change IsQueryBoundP (liftM (OracleSpec.query (Sum.inl u)) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB; simpa using hQB.2 v
        have hNotExU : ¬ ∃ j : Fin 2, ps j (.inl u) = true ∧ ![qRem, 0] j = 0 := by
          rintro ⟨j, hj1, _⟩; simp [ps, CryptoVerification.E2E.RAM.advCls] at hj1
        have hDecU : MainSecurity.capDec ps (.inl u) ![qRem, 0] = ![qRem, 0] := by
          funext j; simp [MainSecurity.capDec, ps, CryptoVerification.E2E.RAM.advCls]
        have hLoopInl : runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
            (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false)
            (liftM (OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inl u)) >>= mx) qRem snap =
          (liftM (OracleSpec.query (spec := unifSpec + spec) (.inl u)) >>= fun v =>
            runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
              (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) (mx v) qRem snap) := by
          unfold runRAMHandleLoop; rw [OracleComp.construct_query_bind]; rfl
        rw [hLoopInl, bind_assoc]; unfold MainSecurity.capQ
        change simulateQ rW (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
          (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt)
            (liftM (OracleSpec.query (spec := unifSpec + spec) (.inl u)) >>= _)).run ![qRem, 0])) = _
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]; dsimp only [MainSecurity.capImpl, StateT.run]
        rw [ite_eq_right_iff.2 fun h => absurd h hNotExU, hDecU, bind_map_left, map_bind,
          simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
        dsimp only [simPrimAdv]; rw [simulateQ_spec_query]; dsimp only [rW, restrictAnsAt]
        let qInl : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool :=
          liftM (OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inl u)) >>= mx
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
            (multiSlotWireAnsBudget M.ℓ)) (.inl u)) >>= _) = simulateQ rW (prependIdsSlot ids qInl)
        rw [show simulateQ rW (prependIdsSlot ids qInl) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ)) (.inl u)) >>=
            fun v => simulateQ rW (prependIdsSlot ids (mx v))) by simp [qInl, rW, prependIdsSlot, restrictAnsAt]]
        exact bind_congr fun v => ih v qRem (hQBu v) (hShort v) snap hInv
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
        simp only [AllGameQueriesShortOn, OracleComp.construct_query_bind] at hShort
        obtain ⟨hqPred, hqFit, hContShort⟩ := hShort
        cases qRem with
        | zero =>
            rw [bind_map_left] at hQB; change IsQueryBoundP (liftM (OracleSpec.query (Sum.inr gq)) >>= _) _ _ at hQB
            rw [isQueryBoundP_query_bind_iff] at hQB; simp at hQB
        | succ qRem' =>
            have hQB' : ∀ a (ha : ShortAnsAt (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) gq a),
                IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) (mx a))
                  (fun q => q.isRight = true) qRem' := fun a ha => by
              rw [bind_map_left] at hQB; change IsQueryBoundP (liftM (OracleSpec.query (Sum.inr gq)) >>= _) _ _ at hQB
              rw [isQueryBoundP_query_bind_iff] at hQB; simpa using hQB.2 ⟨a, ha⟩
            obtain ⟨c₀, hLoad, f_end, _, hSimPrim, hPost⟩ :=
              handleProg_exec_restricted (n_red := n_red) hLawPt M (bPrim := bPrim) hB ids snap
                hInv gq hqPred hqFit (multiSlotWireAnsBudget_le_48_23 ids hqPred)
            have hPhaseEq : simulateQ rW (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
                ((simulateQ (MainSecurity.capImpl ps dflt)
                  (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep snap (BitCodec.encode gq))).run ![qRem' + 1, 0])) =
                liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                    (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq))) >>= fun sub =>
                  pure ((@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq) (multiWireToSlotAns sub.1),
                    ⟨(f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩).data,
                     (f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩).touched⟩), ![qRem', 0]) := by
              rw [evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, StateT.run_bind,
                simulateQ_bind, simulateQ_bind, hSimPrim P_args.impl qRem', bind_assoc]
              exact bind_congr fun _ => by simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            let qInr : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool :=
              liftM (OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inr gq)) >>= mx
            have hLoopInr : runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) qInr (qRem' + 1) snap =
              (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep snap (BitCodec.encode gq) >>= fun x =>
                runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                  (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) (mx ((gameOf (SlotG Pt M.ℓ)).decR gq x.1)) qRem' x.2) := by
              unfold runRAMHandleLoop; dsimp only [qInr]; rw [OracleComp.construct_query_bind]; rfl
            rw [hLoopInr, bind_assoc]; unfold MainSecurity.capQ
            change simulateQ rW (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
              (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt)
                (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep snap (BitCodec.encode gq) >>= _)).run ![qRem' + 1, 0])) = _
            rw [simulateQ_bind, StateT.run_bind, map_bind, simulateQ_bind, simulateQ_bind, hPhaseEq, bind_assoc]
            have hPreRHS : simulateQ rW (prependIdsSlot ids qInr) =
                (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                    (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq))) >>= fun sub =>
                  simulateQ rW (prependIdsSlot ids (mx (multiWireToSlotAns sub.1)))) := by
              rcases gq with _ | _ <;>
                (simp [qInr, rW, prependIdsSlot, prependIdsSlotQ, multiWireToSlotAns, restrictAnsAt, bind_map_left]; rfl)
            change _ = simulateQ rW (prependIdsSlot ids qInr)
            rw [hPreRHS]; refine bind_congr fun sub => ?_
            simp only [pure_bind, decR_gameOf_slotG_encode]
            let hS := shortAns_lift_inr (bPrim := bPrim) (prependIdsSlotQ ids gq) sub.1 sub.2
            have hSlotShort : ShortAnsAt (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) gq (multiWireToSlotAns sub.1) := by
              unfold ShortAnsAt; rw [encode_sigma_slotG, List.length_append]
              have := shortAns_inr_multiSlotWire_len (bPrim := bPrim) ids gq sub.1 hS
              have := multiSlotWireAnsBudget_le_sessSlotAnsCap ids hqPred; omega
            exact ih (multiWireToSlotAns sub.1) qRem' (hQB' _ hSlotShort) (hContShort _ hSlotShort)
              ⟨(f_end ⟨sub.1, hS⟩).data, (f_end ⟨sub.1, hS⟩).touched⟩ (hPost ⟨sub.1, hS⟩).2.2

/-- **Main semantic `eqOnAnsAt` equivalence of `prependIdsSlotTransducer`.** -/
theorem runAdv_prependIdsSlot_eqOnAnsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawPt : LawfulBitCodec Pt)
    {w n qep q qInst T_base n_red qF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (P_args : SessPrimArgs ℓ Pt) (dIds : IdentityKey × IdentityKey) (idA idB : IdentityKey)
    (A : OracleComp (unifSpec + SlotG Pt ℓ) Bool)
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ)) A)
      (fun q => q.isRight = true) qF)
    (hShort : AllGameQueriesShortOn (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red) A) :
    eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      (runAdv P_args (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) () w qF qF 0
        (prependIdsSlotTransducer ℓ w n_red) (fun () => A) ((idA, idB), ()))
      (prependIdsSlot (idA, idB) A) := by
  let M := prependIdsSlotParams ℓ w n_red
  have hB : M.BoundsOK := prependIdsSlotParams_boundsOK hWin hℓ hqInst hW hnRed
  let spec := sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ
  obtain ⟨c₀, c_init, hLoad0, hExec0, _, _, hInv0⟩ := initProg_exec (spec := spec) M hB (idA, idB)
  have hBridge : ∀ {α : Type} (t : OracleComp (unifSpec + spec) α),
      simulateQ (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).bridge.toQueryImpl t = t :=
    fun t => by
      induction t using OracleComp.inductionOn with
      | pure _ => simp
      | query_bind q _ ih => rcases q with _ | (_ | _) <;>
          (simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun v => ih v)
  unfold eqOnAnsAt runAdv OracleRAMTransducer.eval; rw [hBridge]
  unfold OracleRAMTransducer.evalKernel prependIdsSlotTransducer prependIdsSlotTransducerOf
  dsimp only [stepFuel]
  have hInit : evalRAMPhase (spec := spec) w RAMMacros.none (initProg M) 12000
      (RAMSnapshot.empty rPrepend) (BitCodec.encode ((idA, idB), ())) = pure ([], ⟨c_init.data, c_init.touched⟩) := by
    rw [show w = M.w from rfl, evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]
  have hStepF : stepFuel w M.tStep [] (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).game =
      fun _ => M.tStep := funext fun _ => rfl
  have hSimAdv : P_args.simAdv (MultiSlotWireGA Pt ℓ) = simPrimAdv P_args.impl (MultiSlotWireGA Pt ℓ) := by
    funext x; rcases x with _ | (_ | _) <;> rfl
  rw [show (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).cIn.encode ((idA, idB), ()) =
        BitCodec.encode ((idA, idB), ()) from rfl, hInit, pure_bind, hStepF, hSimAdv]
  dsimp only [advWire]
  exact runRAMHandleLoop_prependIdsSlot_eq hLawPt M (bPrim := fun _ => 0) hB P_args (idA, idB)
    n_red A qF hQB hShort ⟨c_init.data, c_init.touched⟩ hInv0

end Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile
