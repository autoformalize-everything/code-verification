/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocPhaseBitsTight, rChain appear in public signatures
public import Computational.Specifications.Composition.AbstractInSec -- proof-setup: allow-public-import BhGA, MPrimGA, ModelPrimBundle, simMPrimAdv, KeyIndQuery, QueryBudget, QueryBounded, KeyIndAdversary, Setup, keyIndSpec, bhQueryKind appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import ProofLib.Solvers

/-!
# Flat 2-Stage Bank-`0..3` Catch-C Abort & 6-Cap Coroutine Core (`FlatBank3AbortCore`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Constructs the Catch-C abort-aware, per-kind-guarded, 6-cap-enforced Bank-`0..3` flat 2-stage
program `FB3AParams.prog` linking `p_A` (Bank `0`), `R₁` (Bank `1`, `relocCallUnit2`), and `R₂`
(Bank `2`, hybrid MPrim fast-path + shared `KeyIndQuery` 5-cap Hub `relocR2Unit`), with scratch
slots in Bank `3` (`< 4 * 2 ^ (w - 4)`).

1. **§1. `KeyIndQuery` / `BhG` Bit-Mask Classification & `DecodeEncodeLenLe (KeyIndQuery S)`.**
2. **§2. Hybrid `relocR2Unit` (`+13` steps on `MPrimGA`, shared 5-cap Hub on `KeyIndQuery`),
   `FB3AParams.prog`, `ProgAt` extraction, & tight `< immCapC` description-bit bound
   (`≤ 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000`).**
3. **§3. Unconditional Syntactic 6-Cap `QueryBounded (KeyIndAdversary S) b_ki`,
   `AllGameQueriesFit n_ki`, and `MPrimGA`/`KeyInd` `IsQueryBoundP` (`queryBounded_and_fit_prog`).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMStep bitsToNat evalOracleRAM
  instBitCodecAddOracleSigma instBitCodecBool instBitCodecFin instBitCodecList instBitCodecNat
  instBitCodecOption instBitCodecProd instBitCodecSingleOracleSigma instBitCodecSum
  instBitCodecUnit natFieldBits packBits ramInstrBits ramLoad ramProgramBits ramStepWithin
  unpackWords wordsFor)
open _root_.SignalPqxdh (Bytes HandshakeHdr KeyIndAdversary KeyIndQuery PreKeyBundleInput
  QueryBounded QueryBudget SessionId Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open _root_.SignalPqxdh.NativeCodecs (dec enc instBitCodecHandshakeHdr instBitCodecKeyIndQuery
  instBitCodecPreKeyBundleInput instBitCodecSessionId instBitCodecUInt32)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle simMPrimAdv)
open SessionPrim (sessPrimImpl)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allGameQueriesFit_of_allQ allQ_bind
  allQ_liftM_probComp allQ_pure allQ_query allQ_simulateQ)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt binTreeAux
  binTreeAux_exec binTreeAux_length_le isQueryBoundP_evalOracleRAM_of_cfgBudget
  isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow natFieldBits_mono ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (DecodeEncodeLenLe RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys concatPackToACode concatPackToACode_length
  decodeEncodeLenLe_bitVec decodeEncodeLenLe_fin decodeEncodeLenLe_list decodeEncodeLenLe_nat
  decodeEncodeLenLe_of_via decodeEncodeLenLe_option decodeEncodeLenLe_prod decodeEncodeLenLe_uint8
  fA fA_injective fR fR_injective fR_ne_fA linkRegs natFieldBits_pos_two packBits_nil queryAddrPre
  queryAddrPre_length ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_length regALen regAOut regAPtr regBank
  regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero relocHaltCode relocHaltCode_length streamAppendCode streamAppendCode_length
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advHaltSitesAux advQuerySitesAux binTreeAux_progAllowed compileAdvUnit
  compileAdvUnit_length_le compileAdvUnit_progAllowed mapCond
  progAllowed_append progAllowed_cons progAllowed_nil ramLoadAtBankCode_progAllowed
  streamAppendCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux concatPackToACode_progAllowed extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode idxTableCode_length
  idxTableCode_progAllowed loadBoolAtBankCode loadBoolAtBankCode_length
  loadBoolAtBankCode_progAllowed qRouter2Code regHubCaller wordShiftLeft1Code
  wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed wordShiftRight1PackCode
  wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_fR regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (InstrSmallC ProgSmallC bankSz
  concatPackToACode_progSmallC embStage embStage_injective extractBoolBitCode_progSmallC hrChain
  idxTableCode_progSmallC immCapC loadBoolAtBankCode_progSmallC progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC ramLoadAtBankCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regSmall_fR_chain sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet
  streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC wordShiftRight1PackCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (binTreeAux_length_of_eq_len callDispLeaves2
  compileCallBodyAux2 compileCallInstr2 relocCallDispPC2 relocCallUnit2 relocCallUnit2_length_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode
  stagePhaseRouterCode_length stagePhaseRouterCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advHaltSitesAux_len_shift
  advQuerySitesAux_len_shift binTreeAux_instrSum_le_param natFieldBits_of_regSmall
  relocCallUnit2_instrSum_le_sites_immCapC relocPhaseBitsTight relocTransducer1BitsTight)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CProg " rA:arg => RAMProgram (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S

/-! ## §1. `DecodeEncodeLenLe (KeyIndQuery S)` & `w ≥ 12` Bit-Mask Classification -/

section KeyIndQueryMasks

private theorem decodeEncodeLenLe_uint32 : DecodeEncodeLenLe UInt32 :=
  decodeEncodeLenLe_of_via UInt32.toBitVec UInt32.ofBitVec (fun _ => rfl)
    (decodeEncodeLenLe_bitVec 32)

private theorem decodeEncodeLenLe_bytes : DecodeEncodeLenLe Bytes :=
  decodeEncodeLenLe_list decodeEncodeLenLe_uint8

private theorem decodeEncodeLenLe_preKeyBundleInput : DecodeEncodeLenLe PreKeyBundleInput := by
  intro bs rem x h
  change (instBitCodecPreKeyBundleInput).decode bs = some (x, rem) at h
  unfold instBitCodecPreKeyBundleInput at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, ⟨_, _⟩, h5, ⟨_, _⟩, h6, ⟨_, _⟩, h7, ⟨_, _⟩, h8, rfl, rfl⟩
  have := decodeEncodeLenLe_bytes h1; have := decodeEncodeLenLe_uint32 h2; have := decodeEncodeLenLe_bytes h3
  have := decodeEncodeLenLe_bytes h4
  have := (decodeEncodeLenLe_option (decodeEncodeLenLe_prod decodeEncodeLenLe_uint32 decodeEncodeLenLe_bytes)) h5
  have := decodeEncodeLenLe_uint32 h6; have := decodeEncodeLenLe_bytes h7; have := decodeEncodeLenLe_bytes h8
  simp only [BitCodec.encode, enc, List.length_append] at *; omega

private theorem decodeEncodeLenLe_handshakeHdr : DecodeEncodeLenLe HandshakeHdr := by
  intro bs rem x h
  change (instBitCodecHandshakeHdr).decode bs = some (x, rem) at h
  unfold instBitCodecHandshakeHdr at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, ⟨_, _⟩, h5, ⟨_, _⟩, h6, rfl, rfl⟩
  have := decodeEncodeLenLe_bytes h1; have := decodeEncodeLenLe_bytes h2; have := decodeEncodeLenLe_uint32 h3
  have := (decodeEncodeLenLe_option decodeEncodeLenLe_uint32) h4
  have := decodeEncodeLenLe_uint32 h5; have := decodeEncodeLenLe_bytes h6
  simp only [BitCodec.encode, enc, List.length_append] at *; omega

private theorem decodeEncodeLenLe_sessionId (S : Setup) : DecodeEncodeLenLe (SessionId S) := by
  intro bs rem x h
  change (instBitCodecSessionId S).decode bs = some (x, rem) at h
  unfold instBitCodecSessionId at h; simp only [Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨t, r0⟩, ht, h⟩; have lt := decodeEncodeLenLe_nat ht
  rcases t with _ | _ | _ | _ | t <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_send_opk h2; simp only [BitCodec.encode, enc, List.length_append] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_send_no_opk h2; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_recv h2; have := decodeEncodeLenLe_fin S.N_opk h3; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_recv h2; have := decodeEncodeLenLe_fin S.N_no_opk h3; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · simp at h

theorem decodeEncodeLenLe_keyIndQuery (S : Setup) : DecodeEncodeLenLe (KeyIndQuery S) := by
  intro bs rem x h
  change (instBitCodecKeyIndQuery S).decode bs = some (x, rem) at h
  unfold instBitCodecKeyIndQuery at h; simp only [Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨t, r0⟩, ht, h⟩; have lt := decodeEncodeLenLe_nat ht
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first
    | (simp at h; done)
    | (rcases h with ⟨rfl, rfl⟩; exact lt)
    | (rcases h with ⟨⟨_, _⟩, h1, rfl, rfl⟩
       first | (have := decodeEncodeLenLe_fin _ h1) | (have := decodeEncodeLenLe_sessionId S h1) | (have := decodeEncodeLenLe_bytes h1)
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       first | (have := decodeEncodeLenLe_fin _ h3) | (have := decodeEncodeLenLe_preKeyBundleInput h3)
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       have := decodeEncodeLenLe_fin _ h3; have := decodeEncodeLenLe_handshakeHdr h4
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)

/-- 4-way partition of `KeyIndQuery S`: Send (`0`), Recv (`1`), RO (`2`), OtherOnline (`3`). -/
@[expose] def kiSubCls {S : Setup} : KeyIndQuery S → Fin 4
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => 0
  | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => 1
  | .roQuery _ => 2
  | _ => 3

private theorem and_eq_iff_testBit_lt {w0 M V K : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K) :
    w0 &&& M = V ↔ ∀ i : Fin K, (w0.testBit i.val && M.testBit i.val) = V.testBit i.val := by
  constructor
  · rintro rfl i; exact (Nat.testBit_and w0 M i.val).symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < K
    · rw [Nat.testBit_and]; exact h ⟨j, hj⟩
    · have hpow : 2 ^ K ≤ 2 ^ j := by bound_solve
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hV hpow), Bool.and_false]

private theorem testBit_mem_of_unpackWords_eq {w : ℕ} {mem : ℕ → ℕ} {addr len i : ℕ}
    {bs : List Bool} (hbs : unpackWords w mem addr len = bs) (hiw : i < w)
    (hil : i < bs.length) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hlen : (unpackWords w mem addr len).length = len := unpackWords_length hw0 mem addr len
  have hil' : i < len := by rw [← hlen, hbs]; exact hil
  have hget : (unpackWords w mem addr len)[i]'(by rw [hlen]; exact hil') = bs[i] := by simp [hbs]
  rw [unpackWords_getElem hw0 mem addr len i hil', Nat.div_eq_of_lt hiw, Nat.add_zero,
    Nat.mod_eq_of_lt hiw] at hget
  exact hget

private theorem mask_ne_of_bit_false {w0 M V K idx : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hidx : idx < K) (hb : w0.testBit idx = false) (hMV : V.testBit idx = true) :
    w0 &&& M ≠ V := by
  intro h; have ht := (and_eq_iff_testBit_lt hM hV).1 h ⟨idx, hidx⟩
  rw [hb, Bool.false_and, hMV] at ht; exact Bool.false_ne_true ht

private theorem mask_ne_of_bit_true {w0 M V K idx : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hidx : idx < K) (hb : w0.testBit idx = true) (hMb : M.testBit idx = true)
    (hVb : V.testBit idx = false) :
    w0 &&& M ≠ V := by
  intro h; have ht := (and_eq_iff_testBit_lt hM hV).1 h ⟨idx, hidx⟩
  rw [hb, hMb, Bool.and_self, hVb] at ht; exact Bool.noConfusion ht

private theorem mask_ne_of_pfx_mismatch {w addr len K M V : ℕ} {mem : ℕ → ℕ} {pfx rest : List Bool}
    (hLw : pfx.length ≤ w) (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hbs : unpackWords w mem addr len = pfx ++ rest)
    (hBad : ((List.range pfx.length).any fun i =>
      decide (i < K) && ((pfx[i]?.getD false && M.testBit i) != V.testBit i)) = true) :
    mem addr &&& M ≠ V := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hBad
  obtain ⟨i, hi, hiK, hne⟩ := hBad
  intro hEq
  have ht := (and_eq_iff_testBit_lt hM hV).1 hEq ⟨i, hiK⟩
  have htb := testBit_mem_of_unpackWords_eq hbs (i := i) (by omega) (by simp; omega)
  rw [List.getElem_append_left hi] at htb
  rw [List.getElem?_eq_getElem hi] at hne
  exact hne (by simpa [htb] using ht)

/-- Every canonical `true :: BitCodec.encode kq` (`11 ≤ w`) avoids both non-canonical frame masks. -/
theorem canon_ki_masks_ok {S : Setup} {w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 11 ≤ w) (kq : KeyIndQuery S)
    (hbs : unpackWords w mem addr len = true :: BitCodec.encode kq) :
    mem addr &&& 682 ≠ 682 ∧ mem addr &&& 426 ≠ 170 := by
  have hOne : ∀ (pfx rest : List Bool), pfx.length ≤ 11 →
      unpackWords w mem addr len = pfx ++ rest → ((List.range pfx.length).any fun i =>
        decide (i < 10) && ((pfx[i]?.getD false && (682 : ℕ).testBit i) != (682 : ℕ).testBit i)) = true →
      ((List.range pfx.length).any fun i =>
        decide (i < 9) && ((pfx[i]?.getD false && (426 : ℕ).testBit i) != (170 : ℕ).testBit i)) = true →
      mem addr &&& 682 ≠ 682 ∧ mem addr &&& 426 ≠ 170 := fun pfx rest hL hU h1 h2 =>
    ⟨mask_ne_of_pfx_mismatch (K := 10) (by omega) (by decide) (by decide) hU h1,
     mask_ne_of_pfx_mismatch (K := 9) (by omega) (by decide) (by decide) hU h2⟩
  cases kq with
  | initPrin _ => exact hOne [true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits] using hbs) rfl rfl
  | corruptIK _ => exact hOne [true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits] using hbs) rfl rfl
  | genSPK _ _ => exact hOne [true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | genOPK _ _ _ => exact hOne [true, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | initiateOPK _ _ _ => exact hOne [true, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | initiateNoOPK _ _ _ => exact hOne [true, true, true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | acceptOPK _ _ _ _ => exact hOne [true, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | acceptNoOPK _ _ _ _ => exact hOne [true, true, true, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | testSession _ => exact hOne [true, true, false, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | roQuery _ => exact hOne [true, true, true, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealDhSecrets => exact hOne [true, true, false, true, true, true, false, true, true, false, false] [] (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealSessionKey _ => exact hOne [true, true, true, true, true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | registerKey _ => exact hOne [true, true, false, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealSpkSk _ _ => exact hOne [true, true, true, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl

private theorem decodeFramedBits_shape :
    ∀ {rest tail bits : List Bool}, instBitCodecNat.decodeFramedBits rest = some (bits, tail) →
      rest = (bits.flatMap fun b => [true, b]) ++ [false, false] ++ tail
  | [], _, _, h => by simp [instBitCodecNat.decodeFramedBits] at h
  | [b], _, _, h => by cases b <;> simp [instBitCodecNat.decodeFramedBits] at h
  | false :: false :: r, tail, bits, h => by
      simp only [instBitCodecNat.decodeFramedBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | false :: true :: r, _, _, h => by simp [instBitCodecNat.decodeFramedBits] at h
  | true :: b :: r, tail, bits, h => by
      simp only [instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨acc, tl⟩, hsub, heq⟩ := h
      cases heq
      rw [decodeFramedBits_shape hsub]
      simp [List.append_assoc]

private theorem ki_decode_tag_eq {S : Setup} {rest rem : List Bool} {kq : KeyIndQuery S}
    (hDec : BitCodec.decode (α := KeyIndQuery S) rest = some (kq, rem)) :
    ∃ (bits tail : List Bool), instBitCodecNat.decodeFramedBits rest = some (bits, tail) ∧
      ((bitsToNat bits = 4 ∨ bitsToNat bits = 5) ↔ kiSubCls kq = 0) ∧
      ((bitsToNat bits = 6 ∨ bitsToNat bits = 7) ↔ kiSubCls kq = 1) ∧
      (bitsToNat bits = 9 ↔ kiSubCls kq = 2) := by
  change (instBitCodecKeyIndQuery S).decode rest = some (kq, rem) at hDec
  unfold instBitCodecKeyIndQuery at hDec; dsimp only [dec] at hDec
  rcases hNat : BitCodec.decode (α := Nat) rest with _ | ⟨t, r0⟩
  · rw [hNat] at hDec; simp at hDec
  · rw [hNat] at hDec
    simp only [BitCodec.decode, Option.map_eq_some_iff] at hNat
    obtain ⟨⟨bits, tail⟩, hfr, hteq⟩ := hNat
    injection hteq with hbt hr0
    refine ⟨bits, tail, hfr, ?_⟩
    rw [hbt]
    simp only [Bind.bind, Option.bind_eq_some_iff] at hDec
    rcases hDec with ⟨⟨t', r0'⟩, ht', hDec⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at ht'
    rcases ht' with ⟨rfl, rfl⟩
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hDec
    all_goals first
      | (exfalso; exact hDec)
      | (rcases hDec with ⟨rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])

private theorem ki_mask_short {addr idx : ℕ} {mem : ℕ → ℕ}
    (h1 : (mem addr).testBit idx = false) (hidx : idx < 9)
    (hRoT : (431 : ℕ).testBit idx = true) (hSeT : (107 : ℕ).testBit idx = true)
    (hReT : (123 : ℕ).testBit idx = true) {bits : List Bool} (hNoRo : bitsToNat bits ≠ 9)
    (hNoSe : ¬ (bitsToNat bits = 4 ∨ bitsToNat bits = 5))
    (hNoRe : ¬ (bitsToNat bits = 6 ∨ bitsToNat bits = 7)) :
    (mem addr &&& 2047 = 431 ↔ bitsToNat bits = 9) ∧
    (mem addr &&& 507 = 107 ↔ bitsToNat bits = 4 ∨ bitsToNat bits = 5) ∧
    (mem addr &&& 507 = 123 ↔ bitsToNat bits = 6 ∨ bitsToNat bits = 7) :=
  ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by omega) h1 hRoT), fun h => absurd h hNoRo⟩,
   ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) hidx h1 hSeT), fun h => absurd h hNoSe⟩,
   ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) hidx h1 hReT), fun h => absurd h hNoRe⟩⟩

/-- Exact `w ≥ 11` bit-mask classification for any decoded `.inr kq` buffer passing
`w0 &&& 682 ≠ 682` and `w0 &&& 426 ≠ 170`. -/
theorem ki_mask_classify {α : Type} [BitCodec α] {S : Setup} {w : ℕ} {mem : ℕ → ℕ}
    {addr len : ℕ} {kq : KeyIndQuery S} {rem : List Bool} (hw : 11 ≤ w)
    (hDec : BitCodec.decode (α := α ⊕ KeyIndQuery S) (unpackWords w mem addr len) =
      some (.inr kq, rem))
    (h682 : mem addr &&& 682 ≠ 682)
    (h426 : mem addr &&& 426 ≠ 170) :
    (mem addr &&& 2047 = 431 ↔ kiSubCls kq = 2) ∧ (mem addr &&& 507 = 107 ↔ kiSubCls kq = 0) ∧
    (mem addr &&& 507 = 123 ↔ kiSubCls kq = 1) := by
  rcases hbs : unpackWords w mem addr len with _ | ⟨b0, rest⟩
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  cases b0
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  rw [hbs] at hDec
  change ((BitCodec.decode (α := KeyIndQuery S) rest).map fun (b, tail) => (Sum.inr b, tail)) =
    some (.inr kq, rem) at hDec
  rw [Option.map_eq_some_iff] at hDec
  obtain ⟨⟨kq', rem'⟩, hSub, heq⟩ := hDec; cases heq
  obtain ⟨bits, tail, hfr, hSend, hRecv, hRo⟩ := ki_decode_tag_eq hSub
  have hshape := decodeFramedBits_shape hfr; subst hshape
  rw [← hRo, ← hSend, ← hRecv]
  have bitAt : ∀ (pfx : List Bool), pfx.length ≤ 11 → unpackWords w mem addr len = pfx ++ tail →
      ∀ (i : ℕ) (hi : i < pfx.length), (mem addr).testBit i = pfx[i]'hi := by
    intro pfx hL hU i hi
    have h := testBit_mem_of_unpackWords_eq hU (i := i) (by omega) (by simp; omega)
    rwa [List.getElem_append_left hi] at h
  have hMaskIff : ∀ (K M V : ℕ) (pfx : List Bool) (P : Prop) [Decidable P],
      M < 2 ^ K → V < 2 ^ K → (hKL : K ≤ pfx.length) → pfx.length ≤ 11 →
      unpackWords w mem addr len = pfx ++ tail →
      ((∀ i : Fin K, (pfx[i.val]'(lt_of_lt_of_le i.isLt hKL) && M.testBit i.val) = V.testBit i.val) ↔ P) →
      (mem addr &&& M = V ↔ P) := by
    intro K M V pfx P _ hM hV hKL hL hU hIff
    rw [and_eq_iff_testBit_lt hM hV, ← hIff]
    exact forall_congr' fun i => by rw [bitAt pfx hL hU i.val (lt_of_lt_of_le i.isLt hKL)]
  rcases bits with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, restB⟩⟩⟩⟩⟩
  · exact ki_mask_short (bitAt [true, false, false] (by simp) hbs 1 (by simp)) (by decide)
      rfl rfl rfl (by decide) (by decide) (by decide)
  · exact ki_mask_short (bitAt [true, true, c0, false, false] (by simp) hbs 3 (by simp)) (by decide)
      rfl rfl rfl (by cases c0 <;> decide) (by cases c0 <;> decide) (by cases c0 <;> decide)
  · exact ki_mask_short (bitAt [true, true, c0, true, c1, false, false] (by simp) hbs 5 (by simp))
      (by decide) rfl rfl rfl (by cases c0 <;> cases c1 <;> decide)
      (by cases c0 <;> cases c1 <;> decide) (by cases c0 <;> cases c1 <;> decide)
  · let pfx := [true, true, c0, true, c1, true, c2, false, false]
    have hU : unpackWords w mem addr len = pfx ++ tail := hbs
    have hb7 : (mem addr).testBit 7 = false := bitAt pfx (by simp [pfx]) hU 7 (by simp [pfx])
    exact ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by decide) hb7 (by decide)),
            fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩,
      hMaskIff 9 507 107 pfx _ (by decide) (by decide) (by simp [pfx]) (by simp [pfx]) hU
        (by cases c0 <;> cases c1 <;> cases c2 <;> decide),
      hMaskIff 9 507 123 pfx _ (by decide) (by decide) (by simp [pfx]) (by simp [pfx]) hU
        (by cases c0 <;> cases c1 <;> cases c2 <;> decide)⟩
  · let pfx := [true, true, c0, true, c1, true, c2, true, c3, false, false]
    have hU : unpackWords w mem addr len = pfx ++ tail := hbs
    have hc3 : c3 = true := by
      cases c3
      · exfalso; apply h426
        exact (hMaskIff 9 426 170 pfx True (by decide) (by decide) (by simp [pfx]) (by simp [pfx]) hU
          (by cases c0 <;> cases c1 <;> cases c2 <;> decide)).2 trivial
      · rfl
    subst hc3
    have hb7 : (mem addr).testBit 7 = true := bitAt pfx (by simp [pfx]) hU 7 (by simp [pfx])
    exact ⟨hMaskIff 11 2047 431 pfx _ (by decide) (by decide) (by simp [pfx]) (by simp [pfx]) hU
        (by cases c0 <;> cases c1 <;> cases c2 <;> decide),
      ⟨fun h => absurd h (mask_ne_of_bit_true (K := 9) (by decide) (by decide) (by decide) hb7 (by decide) (by decide)),
       fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩,
      ⟨fun h => absurd h (mask_ne_of_bit_true (K := 9) (by decide) (by decide) (by decide) hb7 (by decide) (by decide)),
       fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩⟩
  · exfalso; apply h682
    let pfx := [true, true, c0, true, c1, true, c2, true, c3, true, c4]
    have hU : unpackWords w mem addr len = pfx ++ ((restB.flatMap fun b => [true, b]) ++ [false, false] ++ tail) := by
      simpa [pfx, List.append_assoc] using hbs
    rw [and_eq_iff_testBit_lt (K := 10) (by decide) (by decide)]
    intro i
    have hi := testBit_mem_of_unpackWords_eq hU (i := i.val) (by omega) (by simp [pfx]; omega)
    rw [List.getElem_append_left (by simp [pfx]; omega)] at hi
    rw [hi]; fin_cases i <;> simp [pfx] <;> first | decide | (intro h; exact absurd h (by decide))

/-- Exact `w ≥ 12` bit-mask classification of `bhQueryKind gq = 1` on canonical `BhGA S ℓ` queries. -/
theorem bhQueryKind_mask_iff {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhGA S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 :=
  Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker.bhQueryKind_mask_iff hw gq hbs

end KeyIndQueryMasks

/-! ## §2. Bank-`0..3` Guard Registers, `relocR2Unit`, `FB3AParams`, & Tight Description Bits -/

section ProgramLayout

/-- Bank-`0..3` scratch geometry (`w ∈ [64, 192]`, `8 * slotWords ≤ bankSz w`). -/
structure FB3AGeom (w slotWords : ℕ) : Prop where
  hw_lo : 64 ≤ w
  hw_hi : w ≤ 192
  hSlot_lo : 4 ≤ slotWords
  hSlot_fit : 8 * slotWords ≤ bankSz w

theorem FB3AGeom.pow_eq {w slotWords : ℕ} (G : FB3AGeom w slotWords) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  have := G.hw_lo
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem FB3AGeom.bank_ge_32 {w slotWords : ℕ} (G : FB3AGeom w slotWords) :
    32 ≤ bankSz w := by
  have := G.hSlot_lo; have := G.hSlot_fit; omega

/-- Bank-`3` scratch slot addresses (all `< 4 * bankSz w = 4 * 2 ^ (w - 4)`). -/
@[expose] def fb3aSlot (w slotWords s : ℕ) : ℕ := 3 * bankSz w + s * slotWords
@[expose] def fb3aAdvQSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 0
@[expose] def fb3aR1QSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 1
@[expose] def fb3aR1AnsSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 2
@[expose] def fb3aAbortSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 4

abbrev fb3aJ0 : Fin 8 := 0
abbrev fb3aJ1 : Fin 8 := 1

/-- Dedicated Bank-`0..3` 6-cap and per-kind guard registers (`fR ⟨40..50⟩`, unused stage-2 control
slot, disjoint from `sysReg`, `capReg`, `fA`, `fR 0..39`, and `embStage` `128..2175`). -/
@[expose] def fbMaxKiLen {r_A : ℕ} : CReg r_A := fR ⟨40, by decide⟩
@[expose] def fbCapR1Mp  {r_A : ℕ} : CReg r_A := fR ⟨41, by decide⟩
@[expose] def fbCapR2Mp  {r_A : ℕ} : CReg r_A := fR ⟨42, by decide⟩
@[expose] def fbCapRo    {r_A : ℕ} : CReg r_A := fR ⟨43, by decide⟩
@[expose] def fbCapSend  {r_A : ℕ} : CReg r_A := fR ⟨44, by decide⟩
@[expose] def fbCapRecv  {r_A : ℕ} : CReg r_A := fR ⟨45, by decide⟩
@[expose] def fbCapOn    {r_A : ℕ} : CReg r_A := fR ⟨46, by decide⟩
@[expose] def fbCapTot   {r_A : ℕ} : CReg r_A := fR ⟨47, by decide⟩
@[expose] def fbBhTot    {r_A : ℕ} : CReg r_A := fR ⟨48, by decide⟩
@[expose] def fbKindCnt0 {r_A : ℕ} : CReg r_A := fR ⟨49, by decide⟩
@[expose] def fbKindCnt1 {r_A : ℕ} : CReg r_A := fR ⟨50, by decide⟩

/-- Registers protected against writes outside boot and the designated cap-decrement sites. -/
@[expose] def isGuardConstReg {r_A : ℕ} (rg : CReg r_A) : Bool :=
  decide (rg = regZero ∨ rg = regOne ∨ rg = regW ∨ rg = fbMaxKiLen)

@[expose] def isCapGuardReg {r_A : ℕ} (rg : CReg r_A) : Bool :=
  decide (rg = fbCapR1Mp ∨ rg = fbCapR2Mp ∨ rg = fbCapRo ∨ rg = fbCapSend ∨
    rg = fbCapRecv ∨ rg = fbCapOn ∨ rg = fbCapTot)

@[expose] def isAnyProtectedReg {r_A : ℕ} (rg : CReg r_A) : Bool :=
  isGuardConstReg rg || isCapGuardReg rg

theorem isAnyProtectedReg_false_of_val {r_A : ℕ} (rg : CReg r_A)
    (h : 3 ≤ rg.val ∧ (rg.val < 62 ∨ 70 ≤ rg.val)) : isAnyProtectedReg rg = false := by
  simp only [isAnyProtectedReg, isGuardConstReg, isCapGuardReg, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_or]
  have hne : ∀ (x : CReg r_A), x.val ≠ rg.val → rg ≠ x :=
    fun x hx hEq => hx (congrArg Fin.val hEq).symm
  refine ⟨⟨hne _ (by simp [regZero, sysReg]; omega), hne _ (by simp [regOne, sysReg]; omega),
    hne _ (by simp [regW, sysReg]; omega), hne _ (by simp [fbMaxKiLen, fR]; omega)⟩,
    hne _ (by simp [fbCapR1Mp, fR]; omega), hne _ (by simp [fbCapR2Mp, fR]; omega),
    hne _ (by simp [fbCapRo, fR]; omega), hne _ (by simp [fbCapSend, fR]; omega),
    hne _ (by simp [fbCapRecv, fR]; omega), hne _ (by simp [fbCapOn, fR]; omega),
    hne _ (by simp [fbCapTot, fR]; omega)⟩

theorem isAnyProtectedReg_fA {r_A : ℕ} (i : Fin r_A) :
    isAnyProtectedReg (fA (r_R := rChain) i) = false :=
  isAnyProtectedReg_false_of_val _ (by simp [fA, rChain]; omega)

theorem isAnyProtectedReg_fR_of_range {r_A : ℕ} (j : Fin rChain)
    (hj : j.val < 40 ∨ 48 ≤ j.val) :
    isAnyProtectedReg (fR (r_A := r_A) j) = false :=
  isAnyProtectedReg_false_of_val _ (by simp [fR]; omega)

theorem isAnyProtectedReg_sys_of_ge3 {r_A : ℕ} (k : ℕ) (hk : k < 22) (h3 : 3 ≤ k) :
    isAnyProtectedReg (sysReg (r_R := rChain) (r_A := r_A) k hk) = false :=
  isAnyProtectedReg_false_of_val _ (by simp [sysReg]; omega)

/-- Contiguous 7-instruction MPrimGA-only query guard + `.query` block (shared verbatim by
`r1MPrimHubSeg` with `capR = fbCapR1Mp` and `relocR2QueryCode` with `capR = fbCapR2Mp`). -/
@[expose] def mprimGuardQueryCode {r_A : ℕ} (rPtr rLen rOut rOutLen capR : CReg r_A)
    (abortPC elsePC : ℕ) : CProg r_A :=
  [ .branch (.eq rLen regZero) abortPC,          -- +0: empty → abort
    .load regCur rPtr,                           -- +1: w0 := mem[rPtr]
    .bin .and regTmp3 regCur regOne,             -- +2: bit0 := w0 &&& 1
    .branch (.eq regTmp3 regOne) elsePC,         -- +3: bit0 = 1 → elsePC (abort or KeyInd Hub)
    .branch (.eq capR regZero) abortPC,          -- +4: check MPrim cap > 0
    .bin .sub capR capR regOne,                  -- +5: decrement MPrim cap
    .query rPtr rLen rOut rOutLen ]              -- +6: MPrimGA-only `.query`!

@[simp] theorem mprimGuardQueryCode_length {r_A : ℕ}
    (rPtr rLen rOut rOutLen capR : CReg r_A) (abortPC elsePC : ℕ) :
    (mprimGuardQueryCode rPtr rLen rOut rOutLen capR abortPC elsePC).length = 7 := rfl

/-- Hybrid 21-instruction relocated `.query` block for `R₂` (Bank `2`):
* `MPrimGA` (`bit0 = 0`): inline fast path (`+13` steps over `2 * 1`, zero `binTreeAux` dispatch!).
* `KeyIndQuery S` (`bit0 = 1`): jumps to ONE shared 44-instruction `kiCapHubSeg` at `kiCapHubPC`. -/
@[expose] def relocR2QueryCode {r_A : ℕ} (rPtr rLen rOutR rOutLen : CReg r_A)
    (qIdx phIdx kiCapHubPC abortPC curPC : ℕ) : CProg r_A :=
  let dPC := curPC + 7
  queryAddrPre rPtr rLen rOutR curPC ++
  mprimGuardQueryCode regTmp1 rLen regTmp2 rOutLen fbCapR2Mp abortPC (dPC + 8) ++
  [ .jump (dPC + 14),                            -- dPC + 7: MPrim done → next original instr
    .copy regAPtr regTmp1,                       -- dPC + 8: KeyInd path
    .copy regALen rLen,                          -- dPC + 9
    .copy regAOut regTmp2,                       -- dPC + 10
    .const regRetIdx qIdx,                       -- dPC + 11
    .const (regHubCaller hrChain) phIdx,         -- dPC + 12
    .jump kiCapHubPC ]                           -- dPC + 13

@[simp] theorem relocR2QueryCode_length {r_A : ℕ} (rPtr rLen rOutR rOutLen : CReg r_A)
    (qIdx phIdx kiCapHubPC abortPC curPC : ℕ) :
    (relocR2QueryCode rPtr rLen rOutR rOutLen qIdx phIdx kiCapHubPC abortPC curPC).length = 21 := rfl

/-- Instruction length of a single relocated `R₂` instruction (`≤ 21`). -/
@[expose] def relocR2InstrLen {r₂ : ℕ} : RAMInstr r₂ → ℕ
  | .load _ _ => 2
  | .store _ _ => 2
  | .query _ _ _ _ => 21
  | .halt _ _ => 5
  | _ => 1

theorem relocR2InstrLen_pos {r₂ : ℕ} (instr : RAMInstr r₂) : 1 ≤ relocR2InstrLen instr := by
  cases instr <;> simp [relocR2InstrLen]

theorem relocR2InstrLen_le {r₂ : ℕ} (instr : RAMInstr r₂) : relocR2InstrLen instr ≤ 21 := by
  cases instr <;> simp [relocR2InstrLen]

@[expose] def relocR2Off {r₂ : ℕ} (p₂ : RAMProgram r₂) (pc : ℕ) : ℕ :=
  ((p₂.take pc).map relocR2InstrLen).sum

@[expose] def relocR2BodyLen {r₂ : ℕ} (p₂ : RAMProgram r₂) : ℕ := (p₂.map relocR2InstrLen).sum

@[simp] theorem relocR2Off_zero {r₂ : ℕ} (p₂ : RAMProgram r₂) : relocR2Off p₂ 0 = 0 := rfl

theorem relocR2Off_succ_of_lt {r₂ : ℕ} (p₂ : RAMProgram r₂) {pc : ℕ} (hpc : pc < p₂.length) :
    relocR2Off p₂ (pc + 1) = relocR2Off p₂ pc + relocR2InstrLen (p₂[pc]'hpc) := by
  unfold relocR2Off
  rw [List.take_succ_eq_append_getElem hpc, List.map_append, List.sum_append]
  simp

theorem relocR2Off_le_bodyLen {r₂ : ℕ} (p₂ : RAMProgram r₂) (pc : ℕ) :
    relocR2Off p₂ pc ≤ relocR2BodyLen p₂ := by
  unfold relocR2Off relocR2BodyLen
  have hsplit : p₂ = p₂.take pc ++ p₂.drop pc := (List.take_append_drop pc p₂).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  omega

@[expose] def relocR2Target {r₂ : ℕ} (p₂ : RAMProgram r₂) (basePC abortPC t : ℕ) : ℕ :=
  if t < p₂.length then basePC + relocR2Off p₂ t else abortPC

@[expose] def relocR2Instr {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ) :
    RAMInstr r₂ → CProg r_A
  | .const d v => [.const (fR (embStage fb3aJ1 hr₂ d)) v]
  | .copy d s => [.copy (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ s))]
  | .bin op d i j =>
      [.bin op (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ i)) (fR (embStage fb3aJ1 hr₂ j))]
  | .load d a =>
      [.bin .add regTmp1 (fR (embStage fb3aJ1 hr₂ a)) regBank,
       .load (fR (embStage fb3aJ1 hr₂ d)) regTmp1]
  | .store a s =>
      [.bin .add regTmp1 (fR (embStage fb3aJ1 hr₂ a)) regBank,
       .store regTmp1 (fR (embStage fb3aJ1 hr₂ s))]
  | .jump t => [.jump (relocR2Target p₂ basePC abortPC t)]
  | .branch cnd t => [.branch (mapCond (fun i => fR (embStage fb3aJ1 hr₂ i)) cnd)
      (relocR2Target p₂ basePC abortPC t)]
  | .rand d s => [.rand (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ s))]
  | .query ptr len outR outLen =>
      relocR2QueryCode (fR (embStage fb3aJ1 hr₂ ptr)) (fR (embStage fb3aJ1 hr₂ len))
        (fR (embStage fb3aJ1 hr₂ outR)) (fR (embStage fb3aJ1 hr₂ outLen))
        qIdx phIdx kiCapHubPC abortPC curPC
  | .macro id ptr len outR outLen =>
      [.macro id (fR (embStage fb3aJ1 hr₂ ptr)) (fR (embStage fb3aJ1 hr₂ len))
        (fR (embStage fb3aJ1 hr₂ outR)) (fR (embStage fb3aJ1 hr₂ outLen))]
  | .halt ptr len =>
      relocHaltCode (embStage fb3aJ1 hr₂ ptr) (embStage fb3aJ1 hr₂ len) exitPC curPC

@[simp] theorem relocR2Instr_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ) (instr : RAMInstr r₂) :
    (relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr).length =
      relocR2InstrLen instr := by
  cases instr <;> rfl

@[expose] def relocR2BodyAux {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) :
    ℕ → ℕ → RAMProgram r₂ → CProg r_A
  | _, _, [] => []
  | curPC, qIdx, instr :: rest =>
      let seg := relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr
      let qIdx' := match instr with | .query _ _ _ _ => qIdx + 1 | _ => qIdx
      seg ++ relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC (curPC + seg.length) qIdx' rest

theorem relocR2BodyAux_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      (relocR2BodyAux (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem).length =
        (rem.map relocR2InstrLen).sum
  | _, _, [] => rfl
  | curPC, qIdx, instr :: rest => by
      simp only [relocR2BodyAux, List.length_append, relocR2Instr_length,
        relocR2BodyAux_length, List.map_cons, List.sum_cons]

@[expose] def relocR2Body {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    CProg r_A :=
  relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC basePC 0 p₂

@[simp] theorem relocR2Body_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Body (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length =
      relocR2BodyLen p₂ :=
  relocR2BodyAux_length hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC basePC 0 p₂

/-- KeyInd return-dispatcher leaves for `R₂`: `(emb outLen, relocR2Target (pc + 1))`. -/
@[expose] def relocR2DispLeaves {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (basePC abortPC : ℕ) : List (CReg r_A × ℕ) :=
  (advQuerySitesAux 0 p₂).map fun site =>
    (fR (embStage fb3aJ1 hr₂ site.2.2.2.2), relocR2Target p₂ basePC abortPC (site.1 + 1))

@[simp] theorem relocR2DispLeaves_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (basePC abortPC : ℕ) :
    (relocR2DispLeaves (r_A := r_A) hr₂ p₂ basePC abortPC).length =
      (advQuerySitesAux 0 p₂).length := by
  simp [relocR2DispLeaves]

@[expose] def relocR2DispPC {r₂ : ℕ} (basePC : ℕ) (p₂ : RAMProgram r₂) : ℕ :=
  basePC + relocR2BodyLen p₂

@[expose] def relocR2Disp {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (basePC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    CProg r_A :=
  binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p₂).length) 0
    (relocR2DispPC basePC p₂) (relocR2DispLeaves hr₂ p₂ basePC abortPC)

/-- Complete hybrid relocated `R₂` phase unit (`relocR2Body ++ relocR2Disp`). -/
@[expose] def relocR2Unit {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    CProg r_A :=
  relocR2Body hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂ ++
  relocR2Disp hr₂ basePC abortPC p₂

@[expose] def relocR2UnitLen {r₂ : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂) : ℕ :=
  (relocR2Unit (r_A := 0) hr₂ 0 0 0 0 0 p₂).length

private theorem binTreeAux_length_cross {r₁ r₂ : ℕ}
    (ret₁ tmp₁ val₁ : Fin r₁) (ret₂ tmp₂ val₂ : Fin r₂) :
    ∀ (fuel i₁ i₂ b₁ b₂ : ℕ) (l₁ : List (Fin r₁ × ℕ)) (l₂ : List (Fin r₂ × ℕ)),
      l₁.length = l₂.length → (binTreeAux ret₁ tmp₁ val₁ fuel i₁ b₁ l₁).length =
        (binTreeAux ret₂ tmp₂ val₂ fuel i₂ b₂ l₂).length
  | 0, _, _, _, _, [], [], _ | _ + 1, _, _, _, _, [], [], _
  | 0, _, _, _, _, [_], [_], _ | _ + 1, _, _, _, _, [_], [_], _
  | 0, _, _, _, _, _ :: _ :: _, _ :: _ :: _, _ => rfl
  | fuel + 1, i₁, i₂, b₁, b₂, a₁ :: b₁' :: t₁, a₂ :: b₂' :: t₂, hlen => by
      let l₁ := a₁ :: b₁' :: t₁; let l₂ := a₂ :: b₂' :: t₂
      let r1 := binTreeAux ret₁ tmp₁ val₁ fuel (i₁ + l₁.length / 2) (b₁ + 2) (l₁.drop (l₁.length / 2))
      let r2 := binTreeAux ret₂ tmp₂ val₂ fuel (i₂ + l₂.length / 2) (b₂ + 2) (l₂.drop (l₂.length / 2))
      have hR : r1.length = r2.length := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        (i₁ + l₁.length / 2) (i₂ + l₂.length / 2) (b₁ + 2) (b₂ + 2)
        (l₁.drop (l₁.length / 2)) (l₂.drop (l₂.length / 2)) (by simp [l₁, l₂, hlen])
      have hL := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel i₁ i₂
        (b₁ + 2 + r1.length) (b₂ + 2 + r2.length)
        (l₁.take (l₁.length / 2)) (l₂.take (l₂.length / 2)) (by simp [l₁, l₂, hlen])
      simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil]
      change 2 + r1.length + (binTreeAux ret₁ tmp₁ val₁ fuel i₁ (b₁ + 2 + r1.length) (l₁.take (l₁.length / 2))).length =
        2 + r2.length + (binTreeAux ret₂ tmp₂ val₂ fuel i₂ (b₂ + 2 + r2.length) (l₂.take (l₂.length / 2))).length
      rw [hL, hR]
  | _, _, _, _, _, [], _ :: _, h | _, _, _, _, _, _ :: _, [], h
  | _, _, _, _, _, [_], _ :: _ :: _, h | _, _, _, _, _, _ :: _ :: _, [_], h => by simp at h

theorem ramInstrBits_len_le {r : ℕ} (xs : RAMProgram r) :
    6 * xs.length ≤ (xs.map ramInstrBits).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => have := ramInstrBits_ge_six x; simp; omega

theorem advSites_sum_le {r : ℕ} : ∀ (pc : ℕ) (xs : RAMProgram r),
    (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux, advHaltSitesAux]
  | pc, x :: xs => by
      have := advSites_sum_le (pc + 1) xs
      cases x <;> simp [advQuerySitesAux, advHaltSitesAux] <;> omega

theorem relocR2Unit_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length =
      relocR2UnitLen hr₂ p₂ := by
  unfold relocR2UnitLen relocR2Unit relocR2Disp
  simp only [List.length_append, relocR2Body_length]; congr 1
  exact binTreeAux_length_cross (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
    (regRetIdx (r_R := rChain) (r_A := 0)) regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p₂).length) 0 0
    (relocR2DispPC basePC p₂) (relocR2DispPC 0 p₂)
    (relocR2DispLeaves hr₂ p₂ basePC abortPC) (relocR2DispLeaves hr₂ p₂ 0 0)
    (by rw [relocR2DispLeaves_length, relocR2DispLeaves_length])

theorem relocR2Unit_length_le {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length ≤
      27 * p₂.length + 1 := by
  unfold relocR2Unit; rw [List.length_append, relocR2Body_length]
  have hBody : relocR2BodyLen p₂ ≤ 21 * p₂.length := by
    unfold relocR2BodyLen; induction p₂ with
    | nil => simp
    | cons x xs ih => have := relocR2InstrLen_le x; simp; omega
  have hDisp : (relocR2Disp (r_A := r_A) hr₂ basePC abortPC p₂).length ≤
      6 * (advQuerySitesAux 0 p₂).length + 1 := by
    have hB := binTreeAux_length_le (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 (relocR2DispPC basePC p₂)
      (relocR2DispLeaves hr₂ p₂ basePC abortPC)
    rwa [relocR2DispLeaves_length] at hB
  have := advSites_sum_le 0 p₂; omega

private theorem advQuerySitesAux_append {r : ℕ} :
    ∀ (pc₀ : ℕ) (ys zs : RAMProgram r), advQuerySitesAux pc₀ (ys ++ zs) =
        advQuerySitesAux pc₀ ys ++ advQuerySitesAux (pc₀ + ys.length) zs
  | _, [], _ => by simp [advQuerySitesAux]
  | pc₀, y :: ys', zs => by
      have hEq : pc₀ + 1 + ys'.length = pc₀ + (ys'.length + 1) := by omega
      cases y <;> simp [advQuerySitesAux, advQuerySitesAux_append (pc₀ + 1) ys' zs, hEq]

/-- Extract `ProgAt` for every relocated instruction `pc < p₂.length` in `relocR2Body`. -/
theorem relocR2Body_progAt_instr {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) {p : CProg r_A}
    (hBody : ProgAt p basePC (relocR2Body hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂))
    (pc : ℕ) (hpc : pc < p₂.length) :
    ProgAt p (basePC + relocR2Off p₂ pc)
      (relocR2Instr hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
        (basePC + relocR2Off p₂ pc) (advQuerySitesAux 0 (p₂.take pc)).length (p₂[pc]'hpc)) := by
  have go : ∀ (rem pref : RAMProgram r₂) (curPC qIdx k : ℕ) (hk : k < rem.length),
      p₂ = pref ++ rem → curPC = basePC + relocR2Off p₂ pref.length →
      qIdx = (advQuerySitesAux 0 pref).length →
      ProgAt p curPC (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem) →
      ProgAt p (basePC + relocR2Off p₂ (pref.length + k))
        (relocR2Instr hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
          (basePC + relocR2Off p₂ (pref.length + k))
          (advQuerySitesAux 0 (p₂.take (pref.length + k))).length (rem[k]'hk)) := by
    intro rem; induction rem with
    | nil => intro _ _ _ _ hk; simp at hk
    | cons x xs ih =>
        intro pref curPC qIdx k hk hEq hCur hQIdx hAt
        dsimp only [relocR2BodyAux] at hAt
        obtain ⟨hHead, hTail⟩ := ProgAt.split_append hAt
        rw [relocR2Instr_length] at hTail
        cases k with
        | zero =>
            have hTk : p₂.take pref.length = pref := by rw [hEq]; simp
            simpa only [Nat.add_zero, hCur, hQIdx, hTk, List.getElem_cons_zero] using hHead
        | succ k' =>
            have hltP : pref.length < p₂.length := by rw [hEq]; simp
            have hxEq : p₂[pref.length]'hltP = x := by simp [hEq]
            have hCur' : curPC + relocR2InstrLen x = basePC + relocR2Off p₂ (pref ++ [x]).length := by
              rw [List.length_append, List.length_singleton, relocR2Off_succ_of_lt p₂ hltP, hxEq, hCur]; omega
            let qN := match x with | .query _ _ _ _ => qIdx + 1 | _ => qIdx
            have hQ' : qN = (advQuerySitesAux 0 (pref ++ [x])).length := by
              rw [advQuerySitesAux_append, List.length_append, advQuerySitesAux_len_shift _ 0 [x], ← hQIdx]
              dsimp only [qN]; cases x <;> simp [advQuerySitesAux]
            have hRes := ih (pref ++ [x]) (curPC + relocR2InstrLen x) qN k' (by simp at hk; omega)
              (by simpa [List.append_assoc] using hEq) hCur' hQ' hTail
            have hK : (pref ++ [x]).length + k' = pref.length + (k' + 1) := by simp; omega
            have hGetEq : xs[k']'(by simp at hk; omega) = (x :: xs)[k' + 1]'hk := rfl
            simpa only [hK, hGetEq] using hRes
  simpa only [List.length_nil, Nat.zero_add] using
    go p₂ [] basePC 0 pc hpc rfl (by simp) rfl hBody

/-- Site-index bijection: for every `.query` instruction at `pc < p₂.length`,
`k := (advQuerySitesAux 0 (p₂.take pc)).length` is `< (advQuerySitesAux 0 p₂).length` and its
entry in `advQuerySitesAux 0 p₂` is `(pc, ptr, len, outR, outLen)`. -/
theorem advQuerySitesAux_getElem_of_query {r₂ : ℕ} (p₂ : RAMProgram r₂) {pc : ℕ}
    (hpc : pc < p₂.length) {ptr len outR outLen : Fin r₂}
    (hQ : p₂[pc]'hpc = .query ptr len outR outLen) :
    ∃ (hk : (advQuerySitesAux 0 (p₂.take pc)).length < (advQuerySitesAux 0 p₂).length),
      (advQuerySitesAux 0 p₂)[(advQuerySitesAux 0 (p₂.take pc)).length]'hk =
        (pc, ptr, len, outR, outLen) := by
  have hSplit : p₂ = p₂.take pc ++ (p₂[pc]'hpc :: p₂.drop (pc + 1)) := by
    rw [← List.drop_eq_getElem_cons hpc, List.take_append_drop]
  have hSitesEq : advQuerySitesAux 0 p₂ = advQuerySitesAux 0 (p₂.take pc) ++
        ((pc, ptr, len, outR, outLen) :: advQuerySitesAux (pc + 1) (p₂.drop (pc + 1))) := by
    conv_lhs => rw [hSplit, advQuerySitesAux_append, List.length_take_of_le (Nat.le_of_lt hpc), Nat.zero_add, hQ]
    rfl
  exact ⟨by rw [hSitesEq, List.length_append, List.length_cons]; omega, by simp [hSitesEq]⟩

/-! ### 2A. Parametric Description-Bit Bound for `relocR2Unit` (`< immCapC` & `< 2 ^ 25`) -/

private theorem natFieldBits_lt_immCapC {v : ℕ} (hv : v < immCapC) : natFieldBits v ≤ 392 := by
  unfold immCapC at hv
  exact le_trans (natFieldBits_le_of_lt_pow hv) (by decide)

private def r2ExtraBits {r₂ : ℕ} : RAMInstr r₂ → ℕ
  | .query _ _ _ _ => 3580
  | .halt _ _ => 1100
  | _ => 0

private theorem relocR2Instr_bits_le_param {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (pcCap pcB regB perInstr phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ)
    (instr : RAMInstr r₂)
    (hPcB : ∀ v, v < pcCap → natFieldBits v ≤ pcB) (hPcLe : pcB ≤ 392) (hPc14 : 14 ≤ pcB)
    (hRegB : ∀ i : Fin r₂, natFieldBits (fR (r_A := r_A) (embStage fb3aJ1 hr₂ i)).val ≤ regB)
    (hRegLe : regB ≤ 26)
    (hPer : 4 * regB ≤ perInstr + 8 ∧ 2 * regB + pcB ≤ perInstr + 6 ∧ 2 * regB + 36 ≤ perInstr ∧
      pcB ≤ perInstr + 2 ∧ 6 * pcB + 1400 ≤ perInstr + 3580)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64)
    (hEx : exitPC < pcCap) (hCur : curPC + relocR2InstrLen instr ≤ basePC + relocR2BodyLen p₂)
    (hQIdx : qIdx < pcCap) (hEnd : basePC + relocR2BodyLen p₂ < pcCap) :
    ((relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr).map
        ramInstrBits).sum ≤
      ramInstrBits instr + perInstr + r2ExtraBits instr := by
  have hSys : ∀ k (hk : k < 22), natFieldBits (sysReg (r_R := rChain) (r_A := r_A) k hk).val ≤ 26 :=
    fun _ hk => natFieldBits_of_regSmall (regSmall_sys hk)
  have hBk : natFieldBits (regBank (r_R := rChain) (r_A := r_A)).val ≤ 6 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 2) (by simp [regBank, sysReg])) (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := rChain) (r_A := r_A)).val ≤ 12 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 5) (by simp [regTmp1, sysReg])) (by decide)
  have hAbB : natFieldBits abortPC ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by omega)) (by decide)
  have hKiB : natFieldBits kiCapHubPC ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by omega)) (by decide)
  have hPhB : natFieldBits phIdx ≤ 6 := le_trans (natFieldBits_le_of_lt_pow (k := 2) (by omega)) (by decide)
  have hTgtB : ∀ t, natFieldBits (relocR2Target p₂ basePC abortPC t) ≤ pcB := fun t => by
    unfold relocR2Target; split_ifs with h
    · exact hPcB _ (lt_of_le_of_lt (Nat.add_le_add_left (relocR2Off_le_bodyLen p₂ t) basePC) hEnd)
    · omega
  cases instr with
  | const d _ =>
      have := hRegB d; have := natFieldBits_pos_two d.val; simp [relocR2Instr, r2ExtraBits, ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s =>
      have := hRegB d; have := hRegB s; have := natFieldBits_pos_two d.val; have := natFieldBits_pos_two s.val
      simp [relocR2Instr, r2ExtraBits, ramInstrBits]; omega
  | bin _ d i j =>
      have := hRegB d; have := hRegB i; have := hRegB j
      have := natFieldBits_pos_two d.val; have := natFieldBits_pos_two i.val; have := natFieldBits_pos_two j.val
      simp [relocR2Instr, r2ExtraBits, ramInstrBits]; omega
  | jump t =>
      have := hTgtB t; have := natFieldBits_pos_two t; simp [relocR2Instr, r2ExtraBits, ramInstrBits]; omega
  | «macro» _ a b c d =>
      have := hRegB a; have := hRegB b; have := hRegB c; have := hRegB d
      have := natFieldBits_pos_two a.val; have := natFieldBits_pos_two b.val
      have := natFieldBits_pos_two c.val; have := natFieldBits_pos_two d.val
      simp [relocR2Instr, r2ExtraBits, ramInstrBits]; omega
  | branch cnd t =>
      have ht := hTgtB t; have ht0 := natFieldBits_pos_two t
      cases cnd with
      | eq i j | lt i j =>
          have hi := hRegB i; have hj := hRegB j; have := natFieldBits_pos_two i.val; have := natFieldBits_pos_two j.val
          simp [relocR2Instr, r2ExtraBits, mapCond, ramInstrBits]; omega
  | halt ptr len =>
      have hP := hRegB ptr; have hL := hRegB len; have hExB := hPcB exitPC hEx
      have hC3 := hPcB (curPC + 3) (by simp only [relocR2InstrLen] at hCur; omega)
      have := hSys 0 (by decide); have := hSys 14 (by decide); have := hSys 15 (by decide)
      simp only [relocR2Instr, r2ExtraBits, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ramInstrBits, regZero, regOutPtr, regOutLen]; omega
  | query ptr len outR outLen =>
      have hP := hRegB ptr; have hL := hRegB len; have hO := hRegB outR; have hOL' := hRegB outLen
      have hCur21 : curPC + 21 < pcCap := by simp only [relocR2InstrLen] at hCur; omega
      have hC3 := hPcB (curPC + 3) (by omega); have hC6 := hPcB (curPC + 6) (by omega)
      have hC7 := hPcB (curPC + 7) (by omega); have hC15 := hPcB (curPC + 7 + 8) (by omega)
      have hC21 := hPcB (curPC + 7 + 14) (by omega); have hQIdxB := hPcB qIdx hQIdx
      have hCap2 : natFieldBits (fbCapR2Mp (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_fR_chain _)
      have hHubC : natFieldBits (regHubCaller (r_A := r_A) hrChain).val ≤ 26 := natFieldBits_of_regSmall (regSmall_fR_chain _)
      have hS := fun k (hk : k < 22) => hSys k hk
      have hPre : ((queryAddrPre (fR (r_A := r_A) (embStage fb3aJ1 hr₂ ptr))
          (fR (embStage fb3aJ1 hr₂ len)) (fR (embStage fb3aJ1 hr₂ outR)) curPC).map ramInstrBits).sum ≤ 3 * pcB + 430 := by
        have := hS 0 (by decide); have := hS 4 (by decide); have := hS 17 (by decide)
        simp only [queryAddrPre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits,
          regZero, regBankSz, regTmp2]; omega
      have hMp : ((mprimGuardQueryCode (r_A := r_A) regTmp1 (fR (embStage fb3aJ1 hr₂ len))
          regTmp2 (fR (embStage fb3aJ1 hr₂ outLen)) fbCapR2Mp abortPC (curPC + 7 + 8)).map ramInstrBits).sum ≤ pcB + 620 := by
        have := hS 0 (by decide); have := hS 1 (by decide); have := hS 17 (by decide)
        have := hS 18 (by decide); have := hS 19 (by decide)
        simp only [mprimGuardQueryCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits,
          regZero, regOne, regTmp2, regTmp3, regCur]; omega
      have hTailQ : (([RAMInstr.jump (curPC + 7 + 14),
          .copy regAPtr regTmp1, .copy regALen (fR (embStage fb3aJ1 hr₂ len)),
          .copy regAOut regTmp2, .const regRetIdx qIdx,
          .const (regHubCaller (r_A := r_A) hrChain) phIdx,
          .jump kiCapHubPC] : CProg r_A).map ramInstrBits).sum ≤ 2 * pcB + 350 := by
        have := hS 10 (by decide); have := hS 11 (by decide); have := hS 12 (by decide)
        have := hS 13 (by decide); have := hS 17 (by decide)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits,
          regAPtr, regALen, regAOut, regRetIdx, regTmp2]; omega
      dsimp only [relocR2Instr, r2ExtraBits, relocR2QueryCode]
      list_sum_solve

/-- **Parametric description-bit bound for `relocR2Unit`**: instantiates cleanly to both
`< immCapC` (`perInstr = 443`, `relocPhaseBitsTight`) and `< 2 ^ 25` (`perInstr = 90`,
`relocPhaseBitsLowPC`). -/
theorem relocR2Unit_instrSum_le_param {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (pcCap pcB regB perInstr phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂)
    (hPcB : ∀ v, v < pcCap → natFieldBits v ≤ pcB) (hPcLe : pcB ≤ 392) (hPc14 : 14 ≤ pcB)
    (hRegB : ∀ i : Fin r₂, natFieldBits (fR (r_A := r_A) (embStage fb3aJ1 hr₂ i)).val ≤ regB)
    (hRegLe : regB ≤ 26)
    (hPer : 4 * regB ≤ perInstr + 8 ∧ 2 * regB + pcB ≤ perInstr + 6 ∧ 2 * regB + 36 ≤ perInstr ∧
      pcB ≤ perInstr + 2 ∧ 6 * pcB + 1400 ≤ perInstr + 3580)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64) (hAbCap : abortPC < pcCap)
    (hEx : exitPC < pcCap)
    (hEnd : basePC + (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length <
      pcCap) :
    ((relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).map
        ramInstrBits).sum ≤
      ramProgramBits p₂ + perInstr * p₂.length +
        4929 * (advQuerySitesAux 0 p₂).length + 1100 * (advHaltSitesAux 0 p₂).length + 120 := by
  unfold relocR2Unit at hEnd ⊢
  rw [List.length_append, relocR2Body_length] at hEnd
  rw [List.map_append, List.sum_append]
  have hBodyEnd : basePC + relocR2BodyLen p₂ < pcCap := by omega
  have hBodySum : ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      curPC + (rem.map relocR2InstrLen).sum ≤ basePC + relocR2BodyLen p₂ →
      qIdx + (advQuerySitesAux 0 rem).length < pcCap →
      ((relocR2BodyAux (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
          curPC qIdx rem).map ramInstrBits).sum ≤
        (rem.map ramInstrBits).sum + perInstr * rem.length +
          3580 * (advQuerySitesAux 0 rem).length + 1100 * (advHaltSitesAux 0 rem).length := by
    intro curPC qIdx rem
    induction rem generalizing curPC qIdx with
    | nil => intro _ _; simp [relocR2BodyAux, advQuerySitesAux, advHaltSitesAux]
    | cons x xs ih =>
        intro hCurLe hQLt
        simp only [List.map_cons, List.sum_cons] at hCurLe
        have hSegLen := relocR2Instr_length (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC
          abortPC curPC qIdx x
        have hHead := relocR2Instr_bits_le_param hr₂ p₂ pcCap pcB regB perInstr phIdx basePC exitPC
          kiCapHubPC abortPC curPC qIdx x hPcB hPcLe hPc14 hRegB hRegLe hPer
          hPh hKi hAb hEx (by omega) (by omega) hBodyEnd
        have hTail := ih (curPC + relocR2InstrLen x)
          (match x with | .query _ _ _ _ => qIdx + 1 | _ => qIdx) (by omega)
          (by rw [advQuerySitesAux_len_shift 0 1 xs]; cases x <;> simp [advQuerySitesAux] at hQLt ⊢ <;> omega)
        simp only [relocR2BodyAux, List.map_append, List.sum_append, hSegLen,
          List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        rw [advQuerySitesAux_len_shift 0 1 xs, advHaltSitesAux_len_shift 0 1 xs] at hTail
        cases x <;>
          (simp only [r2ExtraBits, advQuerySitesAux, advHaltSitesAux, List.length_cons,
            Nat.zero_add] at hHead ⊢; dsimp only at hTail; omega)
  have hQLeBody : (advQuerySitesAux 0 p₂).length ≤ relocR2BodyLen p₂ := by
    unfold relocR2BodyLen
    have go : ∀ (pc : ℕ) (xs : RAMProgram r₂),
        (advQuerySitesAux pc xs).length ≤ (xs.map relocR2InstrLen).sum := by
      intro pc xs; induction xs generalizing pc with
      | nil => simp [advQuerySitesAux]
      | cons x xs ih => have := ih (pc + 1); cases x <;> simp [advQuerySitesAux, relocR2InstrLen] <;> omega
    exact go 0 p₂
  have hB := hBodySum basePC 0 p₂ le_rfl (by omega)
  have hD : ((relocR2Disp (r_A := r_A) hr₂ basePC abortPC p₂).map ramInstrBits).sum ≤
      1349 * (advQuerySitesAux 0 p₂).length + 120 := by
    have hRes := binTreeAux_instrSum_le_param
      (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
      (regSmall_sys (by decide)) (regSmall_sys (by decide)) (regSmall_sys (by decide))
      392 pcCap (fun v hv => le_trans (hPcB v hv) hPcLe)
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 (relocR2DispPC basePC p₂)
      (relocR2DispLeaves (r_A := r_A) hr₂ p₂ basePC abortPC)
      (by rw [Nat.zero_add, relocR2DispLeaves_length]; omega)
      (by unfold relocR2Disp at hEnd; unfold relocR2DispPC at hEnd ⊢; omega)
      (fun p hp => by
        simp only [relocR2DispLeaves, List.mem_map] at hp
        obtain ⟨site, _, rfl⟩ := hp
        refine ⟨regSmall_fR_chain _, le_trans (hPcB _ ?_) hPcLe⟩
        unfold relocR2Target; split_ifs with h
        · exact lt_of_le_of_lt (Nat.add_le_add_left (relocR2Off_le_bodyLen p₂ (site.1 + 1)) basePC) hBodyEnd
        · exact hAbCap)
    rw [relocR2DispLeaves_length] at hRes
    unfold relocR2Disp; omega
  have hSumLe : (p₂.map ramInstrBits).sum ≤ ramProgramBits p₂ := by unfold ramProgramBits; omega
  unfold relocR2Body
  omega

/-- **Tight `< immCapC` description-bit bound for `relocR2Unit`:** strictly dominated by
`RelocTight.relocPhaseBitsTight p₂` for ALL `p₂`! -/
theorem relocR2Unit_instrSum_le_tight {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64) (hEx : exitPC < immCapC)
    (hEnd : basePC + (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length <
      immCapC) :
    ((relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).map
        ramInstrBits).sum ≤
      relocPhaseBitsTight p₂ := by
  have h := relocR2Unit_instrSum_le_param hr₂ immCapC 392 26 443 phIdx basePC exitPC kiCapHubPC
    abortPC p₂ (fun _ hv => natFieldBits_lt_immCapC hv) le_rfl (by decide)
    (fun _ => natFieldBits_of_regSmall (regSmall_fR_chain _)) le_rfl (by decide)
    hPh hKi hAb (by unfold immCapC; omega) hEx hEnd
  unfold relocPhaseBitsTight; omega

theorem relocR2BodyLen_le_unitLen {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r) :
    relocR2BodyLen p ≤ relocR2UnitLen hr p := by
  unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega

/-! ### 2B. Glue Gadgets, `FB3AParams`, `FB3AParams.prog`, & `ProgAt` Segments -/

/-- Self-contained 37-instruction `KeyIndQuery` 5-cap + `n_ki` + frame-mask Hub core at `hPC`. -/
@[expose] def kiCapHubCore {r_A : ℕ} (abortPC hPC : ℕ) : CProg r_A :=
  [ .branch (.eq regALen regZero) abortPC,          -- +0: non-empty
    .load regCur regAPtr,                           -- +1: w0 := mem[regAPtr]
    .bin .and regTmp3 regCur regOne,                -- +2: bit0 := w0 &&& 1
    .branch (.eq regTmp3 regZero) abortPC,          -- +3: must be 1 (KeyIndQuery true :: _)
    .branch (.lt fbMaxKiLen regALen) abortPC,       -- +4: len ≤ min (n_ki + 1) (2^w - 1)
    .const regTmp3 682,                             -- +5
    .bin .and regSrcB regCur regTmp3,               -- +6
    .branch (.eq regSrcB regTmp3) abortPC,          -- +7: frame guard 682
    .const regTmp3 426,                             -- +8
    .bin .and regSrcB regCur regTmp3,               -- +9
    .const regTmp3 170,                             -- +10
    .branch (.eq regSrcB regTmp3) abortPC,          -- +11: frame guard 426/170
    .branch (.eq fbCapTot regZero) abortPC,         -- +12: total KeyInd cap
    .bin .sub fbCapTot fbCapTot regOne,             -- +13
    .const regTmp3 2047,                            -- +14: RO mask 2047 == 431
    .bin .and regSrcB regCur regTmp3,               -- +15
    .const regTmp3 431,                             -- +16
    .branch (.eq regSrcB regTmp3) (hPC + 33),       -- +17
    .branch (.eq fbCapOn regZero) abortPC,          -- +18: Online cap
    .bin .sub fbCapOn fbCapOn regOne,               -- +19
    .const regTmp3 507,                             -- +20: Send (107) / Recv (123)
    .bin .and regSrcB regCur regTmp3,               -- +21
    .const regTmp3 107,                             -- +22
    .branch (.eq regSrcB regTmp3) (hPC + 27),       -- +23
    .const regTmp3 123,                             -- +24
    .branch (.eq regSrcB regTmp3) (hPC + 30),       -- +25
    .jump (hPC + 36),                               -- +26: OtherOnline → .query
    .branch (.eq fbCapSend regZero) abortPC,        -- +27: Send leaf
    .bin .sub fbCapSend fbCapSend regOne,           -- +28
    .jump (hPC + 36),                               -- +29
    .branch (.eq fbCapRecv regZero) abortPC,        -- +30: Recv leaf
    .bin .sub fbCapRecv fbCapRecv regOne,           -- +31
    .jump (hPC + 36),                               -- +32
    .branch (.eq fbCapRo regZero) abortPC,          -- +33: RO leaf
    .bin .sub fbCapRo fbCapRo regOne,               -- +34
    .jump (hPC + 36),                               -- +35
    .query regAPtr regALen regAOut regOutLen ]      -- +36: THE ONE KeyIndQuery `.query`!

@[simp] theorem kiCapHubCore_length {r_A : ℕ} (abortPC hPC : ℕ) :
    (kiCapHubCore (r_A := r_A) abortPC hPC).length = 37 := rfl

/-- 12-instruction `BhG` total + per-kind (`bhQueryKind`, `4095/860`) guard at `kgPC`. -/
@[expose] def fbKindGuardCode {r_A : ℕ} (abortPC kgPC : ℕ) : CProg r_A :=
  [ .branch (.eq fbBhTot regZero) abortPC, .bin .sub fbBhTot fbBhTot regOne,
    .load regCur regStage, .const regTmp3 4095,
    .bin .and regTmp1 regCur regTmp3, .const regTmp3 860,
    .branch (.eq regTmp1 regTmp3) (kgPC + 10), .branch (.eq fbKindCnt0 regZero) abortPC,
    .bin .sub fbKindCnt0 fbKindCnt0 regOne, .jump (kgPC + 12),
    .branch (.eq fbKindCnt1 regZero) abortPC, .bin .sub fbKindCnt1 fbKindCnt1 regOne ]

@[simp] theorem fbKindGuardCode_length {r_A : ℕ} (abortPC kgPC : ℕ) :
    (fbKindGuardCode (r_A := r_A) abortPC kgPC).length = 12 := rfl

/-! Shared `ProgSmallC` segment lemmas reused by both `FB3AParams` and `FlatModel1Params`. -/

theorem fb3aSlot_lt_immCapC {w slotWords s : ℕ} (G : FB3AGeom w slotWords) (hs : s ≤ 5) :
    fb3aSlot w slotWords s < immCapC := by
  unfold fb3aSlot
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := by have := G.hw_hi; bound_solve
  have hMul : s * slotWords ≤ 5 * slotWords := by bound_solve
  have := G.hSlot_fit; have := G.pow_eq; unfold immCapC; omega

theorem mprimGuardQueryCode_progSmallC {r_A : ℕ}
    (rPtr rLen rOut rOutLen capR : CReg r_A) (abortPC elsePC : ℕ)
    (h1 : RegSmall rPtr = true) (h2 : RegSmall rLen = true) (h3 : RegSmall rOut = true)
    (h4 : RegSmall rOutLen = true) (h5 : RegSmall capR = true)
    (hAb : abortPC < immCapC) (hEl : elsePC < immCapC) :
    ProgSmallC (mprimGuardQueryCode rPtr rLen rOut rOutLen capR abortPC elsePC) := by
  have hRS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := r_A) k hk) = true :=
    fun _ hk => regSmall_sys hk
  simp [mprimGuardQueryCode, ProgSmallC, InstrSmallC, h1, h2, h3, h4, h5, hRS, hAb, hEl]

theorem kiCapHubCore_progSmallC {r_A : ℕ} {abortPC hPC : ℕ}
    (hAb : abortPC < immCapC) (hEnd : hPC + 36 < immCapC) :
    ProgSmallC (kiCapHubCore (r_A := r_A) abortPC hPC) := by
  have hRS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := r_A) k hk) = true :=
    fun _ hk => regSmall_sys hk
  have hRF : ∀ j : Fin rChain, RegSmall (fR (r_A := r_A) j) = true := regSmall_fR_chain
  simp only [kiCapHubCore, ProgSmallC, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, InstrSmallC, fbMaxKiLen, fbCapRo, fbCapSend, fbCapRecv,
    fbCapOn, fbCapTot, hRS, hRF, hAb, and_self, and_true, true_and]
  repeat' apply And.intro
  all_goals (unfold immCapC at hEnd ⊢; omega)

theorem fbKindGuardCode_progSmallC {r_A : ℕ} {abortPC kgPC : ℕ}
    (hAb : abortPC < immCapC) (hEnd : kgPC + 12 < immCapC) :
    ProgSmallC (fbKindGuardCode (r_A := r_A) abortPC kgPC) := by
  have hRS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := r_A) k hk) = true :=
    fun _ hk => regSmall_sys hk
  have hRF : ∀ j : Fin rChain, RegSmall (fR (r_A := r_A) j) = true := regSmall_fR_chain
  simp only [fbKindGuardCode, ProgSmallC, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, InstrSmallC, fbBhTot, fbKindCnt0, fbKindCnt1, hRS, hRF, hAb,
    and_self, and_true, true_and]
  repeat' apply And.intro
  all_goals (unfold immCapC at hEnd ⊢; omega)

theorem haltBridge_progSmallC {r_A : ℕ} (rBit : CReg r_A)
    (basePC bk tgt : ℕ) (hR : RegSmall rBit = true) (hB : basePC + 6 < immCapC)
    (hBk : bk < immCapC) (hT : tgt < immCapC) :
    ProgSmallC (extractBoolBitCode rBit basePC ++ [.const regBank bk] ++
      loadBoolAtBankCode rBit ++ [.jump tgt]) :=
  progSmallC_append (progSmallC_append (progSmallC_append
    (extractBoolBitCode_progSmallC _ _ hR hB)
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBk]))
    (loadBoolAtBankCode_progSmallC _ hR))
    (by simp [ProgSmallC, InstrSmallC, hT])

theorem bootSeg_progSmallC {r_A : ℕ} (consts : List (CReg r_A × ℕ)) (jumpPC : ℕ)
    (hConsts : ∀ kv ∈ consts, RegSmall kv.1 = true ∧ kv.2 < immCapC)
    (hJump : jumpPC < immCapC) :
    ProgSmallC ((consts.map fun kv => RAMInstr.const kv.1 kv.2) ++ [.jump jumpPC]) := by
  refine progSmallC_append ?_ (by simp [ProgSmallC, InstrSmallC, hJump])
  intro ins hMem
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hMem
  exact hConsts kv hkv

theorem abortSeg_progSmallC {r_A : ℕ} {slot : ℕ} (hSlot : slot < immCapC) :
    ProgSmallC ([.const (regAPtr (r_R := rChain) (r_A := r_A)) slot,
      .store regAPtr regZero, .halt regAPtr regOne] : CProg r_A) := by
  simp [ProgSmallC, InstrSmallC, regSmall_sys, hSlot]

theorem finalHaltSeg_progSmallC {r_A : ℕ} {abortPC : ℕ} (hAb : abortPC < immCapC) :
    ProgSmallC ([.branch (.eq (regOutLen (r_R := rChain) (r_A := r_A)) regZero) abortPC,
      .halt regOutPtr regOne] : CProg r_A) := by
  simp [ProgSmallC, InstrSmallC, regSmall_sys, hAb]

theorem idxTable3_progSmallC {r_A : ℕ} (rg : CReg r_A) (ts : List ℕ)
    (abortPC : ℕ) (hR : RegSmall rg = true) (hL : ts.length = 3) (hAb : abortPC < immCapC)
    (hT : ∀ t ∈ ts, t < immCapC) :
    ProgSmallC (idxTableCode rg regTmp1 0 ts abortPC) :=
  idxTableCode_progSmallC rg regTmp1 hR (regSmall_sys (by decide)) 0 ts abortPC
    (by rw [hL]; unfold immCapC; decide) hAb hT

/-- Full parameter bundle for the Catch-C abort-aware Bank-`0..3` flat 2-stage linked machine. -/
structure FB3AParams where
  w : ℕ
  slotWords : ℕ
  n_ki : ℕ
  n0 : ℕ
  nAns0 : ℕ
  nIO : ℕ
  nAns1 : ℕ
  qFuel1 : ℕ
  c_R1_cap : ℕ
  c_R2_cap : ℕ
  q_ro_cap : ℕ
  q_send_cap : ℕ
  q_recv_cap : ℕ
  q_on_cap : ℕ
  q_tot_cap : ℕ
  qTot_bh_cap : ℕ
  cnt0_cap : ℕ
  cnt1_cap : ℕ
  r_A : ℕ
  p_A : RAMProgram r_A
  R₁ : OracleRAMTransducer
  hr₁ : R₁.r ≤ 256
  R₂ : OracleRAMTransducer
  hr₂ : R₂.r ≤ 256

namespace FB3AParams

abbrev regs (P : FB3AParams) : ℕ := linkRegs rChain P.r_A

-- Fixed PC table (all `R₂`, `R₁`, and glue segments sit BEFORE `advBasePC`!).
abbrev abortPC (_ : FB3AParams) : ℕ := 19
abbrev r1MPrimHubPC (_ : FB3AParams) : ℕ := 22
abbrev kiCapHubPC (_ : FB3AParams) : ℕ := 36
abbrev r2InitPC (_ : FB3AParams) : ℕ := 80
@[expose] def u2Init (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.initP
@[expose] def u2Handle (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.handleP
@[expose] def u2Fin (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.finishP
@[expose] def u1Init (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.initP).length
@[expose] def u1Handle (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.handleP).length
@[expose] def u1Fin (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.finishP).length

abbrev r2HandlePC (P : FB3AParams) : ℕ := P.r2InitPC + P.u2Init
abbrev r2FinPC (P : FB3AParams) : ℕ := P.r2HandlePC + P.u2Handle
abbrev r1InitPC (P : FB3AParams) : ℕ := P.r2FinPC + P.u2Fin
abbrev r1HandlePC (P : FB3AParams) : ℕ := P.r1InitPC + P.u1Init
abbrev r1FinPC (P : FB3AParams) : ℕ := P.r1HandlePC + P.u1Handle
abbrev advQPC (P : FB3AParams) : ℕ := P.r1FinPC + P.u1Fin
abbrev advQRetPC (P : FB3AParams) : ℕ := P.advQPC + 56
abbrev advHaltPC (P : FB3AParams) : ℕ := P.advQRetPC + 54
abbrev r1HaltPC (P : FB3AParams) : ℕ := P.advHaltPC + 10
abbrev r1QPC (P : FB3AParams) : ℕ := P.r1HaltPC + 10
abbrev r1InitQPC (P : FB3AParams) : ℕ := P.r1QPC
abbrev r1HandleQPC (P : FB3AParams) : ℕ := P.r1QPC + 6
abbrev r1FinQPC (P : FB3AParams) : ℕ := P.r1QPC + 12
abbrev r1GameQPC (P : FB3AParams) : ℕ := P.r1QPC + 18
abbrev r1GameRetPC (P : FB3AParams) : ℕ := P.r1GameQPC + 71
abbrev finalHaltPC (P : FB3AParams) : ℕ := P.r1GameRetPC + 90
abbrev advBasePC (P : FB3AParams) : ℕ := P.finalHaltPC + 2

abbrev r2InitDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2InitPC P.R₂.initP
abbrev r2HandleDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2HandlePC P.R₂.handleP
abbrev r2FinDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2FinPC P.R₂.finishP
abbrev r1InitDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1InitPC P.R₁.initP
abbrev r1HandleDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1HandlePC P.R₁.handleP
abbrev r1FinDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1FinPC P.R₁.finishP
abbrev advDispPC (P : FB3AParams) : ℕ := advDispBasePC P.advBasePC P.p_A

/-- 18-entry boot constant table (reused verbatim by `bootSeg`, `fb3aCapLayout`, and `bootSeg_det`). -/
@[expose] def bootConsts (P : FB3AParams) : List (Fin P.regs × ℕ) :=
  let m := 2 ^ P.w - 1
  [ (regZero, 0), (regOne, 1), (regW, P.w), (regBank, 2 * bankSz P.w), (regBankSz, bankSz P.w),
    (sBank fb3aJ0, bankSz P.w), (sFuel1 fb3aJ0, min P.qFuel1 m),
    (fbMaxKiLen, min (P.n_ki + 1) m),
    (fbCapR1Mp, min P.c_R1_cap m), (fbCapR2Mp, min P.c_R2_cap m),
    (fbCapRo, min P.q_ro_cap m), (fbCapSend, min P.q_send_cap m),
    (fbCapRecv, min P.q_recv_cap m), (fbCapOn, min P.q_on_cap m),
    (fbCapTot, min P.q_tot_cap m), (fbBhTot, min P.qTot_bh_cap m),
    (fbKindCnt0, min P.cnt0_cap m), (fbKindCnt1, min P.cnt1_cap m) ]

/-- 19-instruction boot segment (`PC 0..18`). -/
@[expose] def bootSeg (P : FB3AParams) : RAMProgram P.regs :=
  (P.bootConsts.map fun kv => RAMInstr.const kv.1 kv.2) ++ [.jump P.r2InitPC]

/-- 3-instruction abort segment (`PC 19..21`), outputting `[false]`. -/
@[expose] def abortSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .const regAPtr (fb3aAbortSlot P.w P.slotWords), .store regAPtr regZero,
    .halt regAPtr regOne ]

/-- 14-instruction `R₁` MPrimGA-only Hub (`PC 22..35`, `.query` at `PC 28`). -/
@[expose] def r1MPrimHubSeg (P : FB3AParams) : RAMProgram P.regs :=
  mprimGuardQueryCode regAPtr regALen regAOut regOutLen fbCapR1Mp P.abortPC P.abortPC ++
  idxTableCode (regHubCaller hrChain) regTmp1 0
    [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC

/-- 44-instruction `R₂` `KeyIndQuery` 5-cap Hub (`PC 36..79`, `.query` at `PC 72`). -/
@[expose] def kiCapHubSeg (P : FB3AParams) : RAMProgram P.regs :=
  kiCapHubCore P.abortPC P.kiCapHubPC ++
  idxTableCode (regHubCaller hrChain) regTmp1 0
    [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp] P.abortPC

@[expose] def r2InitSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 0 P.r2InitPC P.r1InitPC P.kiCapHubPC P.abortPC P.R₂.initP

@[expose] def r2HandleSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 1 P.r2HandlePC P.r1GameRetPC P.kiCapHubPC P.abortPC P.R₂.handleP

@[expose] def r2FinSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 2 P.r2FinPC P.finalHaltPC P.kiCapHubPC P.abortPC P.R₂.finishP

@[expose] def r1InitSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1InitPC P.r1InitQPC P.advBasePC P.abortPC P.R₁.initP

@[expose] def r1HandleSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1HandlePC P.r1HandleQPC P.advQRetPC P.abortPC P.R₁.handleP

@[expose] def r1FinSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1FinPC P.r1FinQPC P.r1HaltPC P.abortPC P.R₁.finishP

/-- 56-instruction `A → R₁.handleP` query bridge at `advQPC`. -/
@[expose] def advQSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC,
    .bin .sub (sFuel1 fb3aJ0) (sFuel1 fb3aJ0) regOne, .copy regAdvSaveOut regAOut,
    .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen,
    .const regOutPtr (fb3aAdvQSlot P.w P.slotWords), .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (P.advQPC + 7) ++
  [ .const regBank (bankSz P.w) ] ++
  ramLoadAtBankCode regOutPtr regAdvSaveQLen (P.advQPC + 30) ++
  [ .jump P.r1HandlePC ]

/-- 54-instruction `R₁.handleP → A` answer bridge with `nAns0` length guard at `advQRetPC`. -/
@[expose] def advQRetSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .const regTmp1 (min P.nAns0 (2 ^ P.w - 1)), .branch (.lt regTmp1 regALen) P.abortPC,
    .copy regOutPtr regAPtr, .copy regOutLen regALen,
    .const regStage (fb3aAdvQSlot P.w P.slotWords), .copy regALen regAdvSaveQLen,
    .copy regAOut regAdvSaveOut ] ++
  concatPackToACode (P.advQRetPC + 7) ++
  [ .copy regRetIdx regAdvSaveRet, .jump P.advDispPC ]

/-- 10-instruction `A → R₁.finishP` halt bridge at `advHaltPC`. -/
@[expose] def advHaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  extractBoolBitCode (sBit fb3aJ0) P.advHaltPC ++
  [ .const regBank (bankSz P.w) ] ++
  loadBoolAtBankCode (sBit fb3aJ0) ++
  [ .jump P.r1FinPC ]

/-- 10-instruction `R₁.finishP → R₂.finishP` halt bridge at `r1HaltPC`. -/
@[expose] def r1HaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  extractBoolBitCode (sBit fb3aJ1) P.r1HaltPC ++
  [ .const regBank (2 * bankSz P.w) ] ++
  loadBoolAtBankCode (sBit fb3aJ1) ++
  [ .jump P.r2FinPC ]

/-- 18-instruction `R₁` 3-phase query router (`false :: _` → `r1MPrimHubPC`, `true :: _` → `r1GameQPC`). -/
@[expose] def r1QSeg (P : FB3AParams) : RAMProgram P.regs :=
  stagePhaseRouterCode fb3aJ0 0 0 P.r1MPrimHubPC P.r1GameQPC ++
  stagePhaseRouterCode fb3aJ0 1 1 P.r1MPrimHubPC P.r1GameQPC ++
  stagePhaseRouterCode fb3aJ0 2 2 P.r1MPrimHubPC P.r1GameQPC

/-- 71-instruction `R₁ → R₂.handleP` `BhGA` query bridge with `nIO` + `fbKindGuardCode` at `r1GameQPC`. -/
@[expose] def r1GameQSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .copy (sSaveOut fb3aJ0) regAOut, .copy (sSaveRet fb3aJ0) regRetIdx, .copy regOutPtr regAPtr,
    .copy regOutLen regALen, .const regStage (fb3aR1QSlot P.w P.slotWords) ] ++
  wordShiftRight1PackCode (P.r1GameQPC + 5) ++
  [ .copy (sSaveQLen fb3aJ0) regSrcB, .const regTmp1 (min P.nIO (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regSrcB) P.abortPC ] ++
  fbKindGuardCode P.abortPC (P.r1GameQPC + 32) ++
  [ .const regBank (2 * bankSz P.w) ] ++
  ramLoadAtBankCode regStage (sSaveQLen fb3aJ0) (P.r1GameQPC + 45) ++
  [ .jump P.r2HandlePC ]

/-- 90-instruction `R₂.handleP → R₁` answer bridge with Catch-C `outBits = []` early-abort and
`nAns1` length guard at `r1GameRetPC`. -/
@[expose] def r1GameRetSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq regOutLen regZero) P.abortPC, .const regTmp1 (min P.nAns1 (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regOutLen) P.abortPC, .const regStage (fb3aR1QSlot P.w P.slotWords),
    .copy regALen (sSaveQLen fb3aJ0), .const regAOut (fb3aR1AnsSlot P.w P.slotWords) ] ++
  concatPackToACode (P.r1GameRetPC + 6) ++
  [ .const regOutPtr (fb3aR1AnsSlot P.w P.slotWords), .copy regOutLen regSrcB,
    .copy regStage (sSaveOut fb3aJ0), .const regPaused 1 ] ++
  wordShiftLeft1Code (P.r1GameRetPC + 55) ++
  [ .copy regOutLen regSrcB, .copy regRetIdx (sSaveRet fb3aJ0) ] ++
  idxTableCode (sSavePh fb3aJ0) regTmp1 0 [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC

/-- 2-instruction `R₂.finishP` canonical `Bool` exit at `finalHaltPC`. -/
@[expose] def finalHaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq regOutLen regZero) P.abortPC, .halt regOutPtr regOne ]

/-- Compiled Bank-`0` adversary `p_A` placed LAST at `advBasePC`. -/
@[expose] def advSeg (P : FB3AParams) : RAMProgram P.regs :=
  compileAdvUnit (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A

/-- Complete Bank-`0..3` Catch-C abort-aware 6-cap flat 2-stage linked program `P.prog`.
Right-associated so WHNF inspection of `P.prog` is `O(1)` instead of `O(2^18)`. -/
@[expose] def prog (P : FB3AParams) : RAMProgram P.regs :=
  P.bootSeg ++ (P.abortSeg ++ (P.r1MPrimHubSeg ++ (P.kiCapHubSeg ++
  (P.r2InitSeg ++ (P.r2HandleSeg ++ (P.r2FinSeg ++
  (P.r1InitSeg ++ (P.r1HandleSeg ++ (P.r1FinSeg ++
  (P.advQSeg ++ (P.advQRetSeg ++ (P.advHaltSeg ++ (P.r1HaltSeg ++
  (P.r1QSeg ++ (P.r1GameQSeg ++ (P.r1GameRetSeg ++ (P.finalHaltSeg ++
  P.advSeg)))))))))))))))))

@[simp] theorem bootSeg_length (P : FB3AParams) : P.bootSeg.length = 19 := rfl
@[simp] theorem abortSeg_length (P : FB3AParams) : P.abortSeg.length = 3 := rfl
@[simp] theorem r1MPrimHubSeg_length (P : FB3AParams) : P.r1MPrimHubSeg.length = 14 := by
  simp [r1MPrimHubSeg]
@[simp] theorem kiCapHubSeg_length (P : FB3AParams) : P.kiCapHubSeg.length = 44 := by
  simp [kiCapHubSeg]
@[simp] theorem r2InitSeg_length (P : FB3AParams) : P.r2InitSeg.length = P.u2Init :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r2HandleSeg_length (P : FB3AParams) : P.r2HandleSeg.length = P.u2Handle :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r2FinSeg_length (P : FB3AParams) : P.r2FinSeg.length = P.u2Fin :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r1InitSeg_length (P : FB3AParams) : P.r1InitSeg.length = P.u1Init :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem r1HandleSeg_length (P : FB3AParams) : P.r1HandleSeg.length = P.u1Handle :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem r1FinSeg_length (P : FB3AParams) : P.r1FinSeg.length = P.u1Fin :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem advQSeg_length (P : FB3AParams) : P.advQSeg.length = 56 := by simp [advQSeg]
@[simp] theorem advQRetSeg_length (P : FB3AParams) : P.advQRetSeg.length = 54 := by simp [advQRetSeg]
@[simp] theorem advHaltSeg_length (P : FB3AParams) : P.advHaltSeg.length = 10 := by simp [advHaltSeg]
@[simp] theorem r1HaltSeg_length (P : FB3AParams) : P.r1HaltSeg.length = 10 := by simp [r1HaltSeg]
@[simp] theorem r1QSeg_length (P : FB3AParams) : P.r1QSeg.length = 18 := by simp [r1QSeg]
@[simp] theorem r1GameQSeg_length (P : FB3AParams) : P.r1GameQSeg.length = 71 := by simp [r1GameQSeg]
@[simp] theorem r1GameRetSeg_length (P : FB3AParams) : P.r1GameRetSeg.length = 90 := by simp [r1GameRetSeg]
@[simp] theorem finalHaltSeg_length (P : FB3AParams) : P.finalHaltSeg.length = 2 := rfl

theorem pcEqs (P : FB3AParams) :
    P.abortPC = 19 ∧ P.r1MPrimHubPC = 22 ∧ P.kiCapHubPC = 36 ∧ P.r2InitPC = 80 ∧
    P.r2HandlePC = P.r2InitPC + P.u2Init ∧ P.r2FinPC = P.r2HandlePC + P.u2Handle ∧
    P.r1InitPC = P.r2FinPC + P.u2Fin ∧ P.r1HandlePC = P.r1InitPC + P.u1Init ∧
    P.r1FinPC = P.r1HandlePC + P.u1Handle ∧ P.advQPC = P.r1FinPC + P.u1Fin ∧
    P.advQRetPC = P.advQPC + 56 ∧ P.advHaltPC = P.advQRetPC + 54 ∧
    P.r1HaltPC = P.advHaltPC + 10 ∧ P.r1QPC = P.r1HaltPC + 10 ∧
    P.r1InitQPC = P.r1QPC ∧ P.r1HandleQPC = P.r1QPC + 6 ∧ P.r1FinQPC = P.r1QPC + 12 ∧
    P.r1GameQPC = P.r1QPC + 18 ∧ P.r1GameRetPC = P.r1GameQPC + 71 ∧
    P.finalHaltPC = P.r1GameRetPC + 90 ∧ P.advBasePC = P.finalHaltPC + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_segments (P : FB3AParams) :
    ProgAt P.prog 0 P.bootSeg ∧ ProgAt P.prog P.abortPC P.abortSeg ∧
    ProgAt P.prog P.r1MPrimHubPC P.r1MPrimHubSeg ∧ ProgAt P.prog P.kiCapHubPC P.kiCapHubSeg ∧
    ProgAt P.prog P.r2InitPC P.r2InitSeg ∧ ProgAt P.prog P.r2HandlePC P.r2HandleSeg ∧
    ProgAt P.prog P.r2FinPC P.r2FinSeg ∧ ProgAt P.prog P.r1InitPC P.r1InitSeg ∧
    ProgAt P.prog P.r1HandlePC P.r1HandleSeg ∧ ProgAt P.prog P.r1FinPC P.r1FinSeg ∧
    ProgAt P.prog P.advQPC P.advQSeg ∧ ProgAt P.prog P.advQRetPC P.advQRetSeg ∧
    ProgAt P.prog P.advHaltPC P.advHaltSeg ∧ ProgAt P.prog P.r1HaltPC P.r1HaltSeg ∧
    ProgAt P.prog P.r1QPC P.r1QSeg ∧ ProgAt P.prog P.r1GameQPC P.r1GameQSeg ∧
    ProgAt P.prog P.r1GameRetPC P.r1GameRetSeg ∧ ProgAt P.prog P.finalHaltPC P.finalHaltSeg ∧
    ProgAt P.prog P.advBasePC P.advSeg := by
  have splitOff (b : ℕ) {a : ℕ} {xs ys : RAMProgram P.regs}
      (h : ProgAt P.prog a (xs ++ ys)) (heq : a + xs.length = b) :
      ProgAt P.prog a xs ∧ ProgAt P.prog b ys :=
    ⟨(ProgAt.split_append h).1, heq ▸ (ProgAt.split_append h).2⟩
  have hAll : ProgAt P.prog 0 P.prog := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  dsimp only [prog] at hAll
  obtain ⟨p0, t⟩ := splitOff P.abortPC hAll rfl
  obtain ⟨p1, t⟩ := splitOff P.r1MPrimHubPC t rfl
  obtain ⟨p2, t⟩ := splitOff P.kiCapHubPC t (by simp)
  obtain ⟨p3, t⟩ := splitOff P.r2InitPC t (by simp)
  obtain ⟨p4, t⟩ := splitOff P.r2HandlePC t (by simp)
  obtain ⟨p5, t⟩ := splitOff P.r2FinPC t (by simp)
  obtain ⟨p6, t⟩ := splitOff P.r1InitPC t (by simp)
  obtain ⟨p7, t⟩ := splitOff P.r1HandlePC t (by simp)
  obtain ⟨p8, t⟩ := splitOff P.r1FinPC t (by simp)
  obtain ⟨p9, t⟩ := splitOff P.advQPC t (by simp)
  obtain ⟨p10, t⟩ := splitOff P.advQRetPC t (by simp)
  obtain ⟨p11, t⟩ := splitOff P.advHaltPC t (by simp)
  obtain ⟨p12, t⟩ := splitOff P.r1HaltPC t (by simp)
  obtain ⟨p13, t⟩ := splitOff P.r1QPC t (by simp)
  obtain ⟨p14, t⟩ := splitOff P.r1GameQPC t (by simp)
  obtain ⟨p15, t⟩ := splitOff P.r1GameRetPC t (by simp)
  obtain ⟨p16, t⟩ := splitOff P.finalHaltPC t (by simp)
  obtain ⟨p17, p18⟩ := splitOff P.advBasePC t (by simp)
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩

theorem prog_length_eq (P : FB3AParams) : P.prog.length = P.advBasePC + P.advSeg.length := by
  have hPC := P.pcEqs
  simp only [prog, List.length_append, bootSeg_length, abortSeg_length, r1MPrimHubSeg_length,
    kiCapHubSeg_length, r2InitSeg_length, r2HandleSeg_length, r2FinSeg_length,
    r1InitSeg_length, r1HandleSeg_length, r1FinSeg_length, advQSeg_length, advQRetSeg_length,
    advHaltSeg_length, r1HaltSeg_length, r1QSeg_length, r1GameQSeg_length, r1GameRetSeg_length,
    finalHaltSeg_length]
  omega

private theorem glueSegs_progSmallC (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hTotLt : P.prog.length < immCapC) (hAdvDispLt : P.advDispPC < immCapC) :
    ProgSmallC (P.bootSeg ++ P.abortSeg ++ P.r1MPrimHubSeg ++ P.kiCapHubSeg ++
      P.advQSeg ++ P.advQRetSeg ++ P.advHaltSeg ++ P.r1HaltSeg ++ P.r1QSeg ++
      P.r1GameQSeg ++ P.r1GameRetSeg ++ P.finalHaltSeg) := by
  have hPC := P.pcEqs; have hLenProg := P.prog_length_eq
  have hPow192 : 2 ^ P.w ≤ 2 ^ 192 := by have := G.hw_hi; bound_solve
  have h2wImm : 2 ^ P.w < immCapC := by unfold immCapC; omega
  have hBkLt : bankSz P.w < immCapC := by have := G.pow_eq; omega
  have h2BkLt : 2 * bankSz P.w < immCapC := by have := G.pow_eq; omega
  have hMinLt : ∀ v, min v (2 ^ P.w - 1) < immCapC := fun v => lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hRS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := P.r_A) k hk) = true := fun _ hk => regSmall_sys hk
  have hRF : ∀ j : Fin rChain, RegSmall (fR (r_A := P.r_A) j) = true := regSmall_fR_chain
  have hC0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hC1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hCAb : P.abortPC < immCapC := by unfold immCapC; omega
  have hWLt : P.w < immCapC := by have := G.hw_hi; unfold immCapC; omega
  have hR1DispsLt : ∀ t ∈ [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp], t < immCapC := by
    have hDispLe : ∀ (basePC qPC exPC : ℕ) (p : RAMProgram P.R₁.r), relocCallDispPC2 basePC p ≤
          basePC + (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
            (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p).length := fun _ _ _ _ => by
      dsimp only [relocCallUnit2, relocCallDispPC2]
      simp only [List.length_append,
        Computational.Proofs.WordRAM.Link.RelocCallUnit2.compileCallBodyAux2_length,
        Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallQStubsAux_length,
        Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallHStubsAux_length]; omega
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have := hDispLe P.r1InitPC P.r1InitQPC P.advBasePC P.R₁.initP
      change P.r1InitDisp ≤ P.r1InitPC + P.r1InitSeg.length at this; rw [P.r1InitSeg_length] at this; omega
    · have := hDispLe P.r1HandlePC P.r1HandleQPC P.advQRetPC P.R₁.handleP
      change P.r1HandleDisp ≤ P.r1HandlePC + P.r1HandleSeg.length at this; rw [P.r1HandleSeg_length] at this; omega
    · have := hDispLe P.r1FinPC P.r1FinQPC P.r1HaltPC P.R₁.finishP
      change P.r1FinDisp ≤ P.r1FinPC + P.r1FinSeg.length at this; rw [P.r1FinSeg_length] at this; omega
  have hR2DispsLt : ∀ t ∈ [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp], t < immCapC := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
    have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
    have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
    rcases ht with rfl | rfl | rfl <;>
      (dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC, u2Init, u2Handle, u2Fin] at *; omega)
  have hApp : ∀ {a b : RAMProgram P.regs}, ProgSmallC a → ProgSmallC b → ProgSmallC (a ++ b) := progSmallC_append
  have hList : ∀ {xs : RAMProgram P.regs}, (∀ ins ∈ xs, InstrSmallC ins) → ProgSmallC xs := id
  have hBoot : ProgSmallC P.bootSeg := bootSeg_progSmallC P.bootConsts P.r2InitPC
    (by simp [bootConsts, sBank, sFuel1, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend,
      fbCapRecv, fbCapOn, fbCapTot, fbBhTot, fbKindCnt0, fbKindCnt1, hRS, hRF, hC0, hC1, hWLt,
      hBkLt, h2BkLt, hMinLt]) (by omega)
  have hR1Q : ProgSmallC P.r1QSeg := by
    have hSR : ∀ k, k < immCapC → ProgSmallC (stagePhaseRouterCode (r_A := P.r_A) fb3aJ0 k k P.r1MPrimHubPC P.r1GameQPC) :=
      fun k hk => stagePhaseRouterCode_progSmallC fb3aJ0 k k P.r1MPrimHubPC P.r1GameQPC hk hk (by unfold immCapC; omega) (by omega)
    exact hApp (hApp (hSR 0 hC0) (hSR 1 hC1)) (hSR 2 (by unfold immCapC; decide))
  have hAdvQ : ProgSmallC P.advQSeg :=
    hApp (hApp (hApp (hApp
      (by simp [ProgSmallC, InstrSmallC, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
        fb3aAdvQSlot, hRS, hRF, hCAb, hC0, fb3aSlot_lt_immCapC G (s := 0) (by decide)])
      (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ _
        (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (by omega)))
      (by simp [ProgSmallC, InstrSmallC, hRS, hBkLt]))
      (ramLoadAtBankCode_progSmallC _ _ _ (hRS _ _) (hRF _) (by omega)))
      (by simp [ProgSmallC, InstrSmallC]; omega)
  have hAdvQRet : ProgSmallC P.advQRetSeg :=
    hApp (hApp
      (by simp [ProgSmallC, InstrSmallC, fb3aAdvQSlot, regAdvSaveQLen, regAdvSaveOut, hRS, hRF,
        hMinLt, hCAb, fb3aSlot_lt_immCapC G (s := 0) (by decide)])
      (concatPackToACode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, regAdvSaveRet, hRS, hRF, hAdvDispLt])
  have hR1GQ : ProgSmallC P.r1GameQSeg :=
    hApp (hApp (hApp (hApp (hApp (hApp
      (by simp [ProgSmallC, InstrSmallC, fb3aR1QSlot, sSaveOut, sSaveRet, hRS, hRF,
        fb3aSlot_lt_immCapC G (s := 1) (by decide)])
      (wordShiftRight1PackCode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, sSaveQLen, hRS, hRF, hMinLt, hCAb]))
      (fbKindGuardCode_progSmallC hCAb (by omega)))
      (by simp [ProgSmallC, InstrSmallC, hRS, h2BkLt]))
      (ramLoadAtBankCode_progSmallC _ _ _ (hRS _ _) (hRF _) (by omega)))
      (by simp [ProgSmallC, InstrSmallC]; omega)
  have hR1GRet : ProgSmallC P.r1GameRetSeg :=
    hApp (hApp (hApp (hApp (hApp
      (by simp [ProgSmallC, InstrSmallC, fb3aR1QSlot, fb3aR1AnsSlot, sSaveQLen, hRS, hRF, hMinLt,
        hCAb, fb3aSlot_lt_immCapC G (s := 1) (by decide), fb3aSlot_lt_immCapC G (s := 2) (by decide)])
      (concatPackToACode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, fb3aR1AnsSlot, sSaveOut, hRS, hRF, hC1,
        fb3aSlot_lt_immCapC G (s := 2) (by decide)]))
      (wordShiftLeft1Code_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, sSaveRet, hRS, hRF]))
      (idxTable3_progSmallC (sSavePh fb3aJ0) _ _ (hRF _) rfl hCAb hR1DispsLt)
  exact hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp hBoot
    (abortSeg_progSmallC (fb3aSlot_lt_immCapC G (s := 4) (by decide))))
    (hApp (mprimGuardQueryCode_progSmallC _ _ _ _ _ _ _ (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRF _) hCAb hCAb)
      (idxTable3_progSmallC (regHubCaller hrChain) _ _ (hRF _) rfl hCAb hR1DispsLt)))
    (hApp (kiCapHubCore_progSmallC hCAb (by omega))
      (idxTable3_progSmallC (regHubCaller hrChain) _ _ (hRF _) rfl hCAb hR2DispsLt)))
    hAdvQ) hAdvQRet)
    (haltBridge_progSmallC _ _ _ _ (hRF _) (by omega) hBkLt (by omega)))
    (haltBridge_progSmallC _ _ _ _ (hRF _) (by omega) h2BkLt (by omega)))
    hR1Q) hR1GQ) hR1GRet) (finalHaltSeg_progSmallC hCAb)

/-- **Tight flat 2-stage description-bit bound:**
`ramProgramBits P.prog + 1 ≤ 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000`. -/
theorem ramProgramBits_prog_le (P : FB3AParams) {D_A : ℕ} (G : FB3AGeom P.w P.slotWords)
    (hpA : ramProgramBits P.p_A ≤ D_A)
    (hPCImm : 28 * (P.R₁.initP.length + P.R₁.handleP.length + P.R₁.finishP.length +
        P.R₂.initP.length + P.R₂.handleP.length + P.R₂.finishP.length) + 12 * D_A + 2000 < immCapC) :
    ramProgramBits P.prog + (BitCodec.encode false).length ≤
      512 * D_A + relocTransducer1BitsTight P.R₁ + relocTransducer1BitsTight P.R₂ + 200000 := by
  have hPC := P.pcEqs
  have hPow192 : 2 ^ P.w ≤ 2 ^ 192 := by have := G.hw_hi; bound_solve
  have h2wImm : 2 ^ P.w < immCapC := by unfold immCapC; omega
  have hBkLt : bankSz P.w < immCapC := by have := G.pow_eq; omega
  have hpALen : P.p_A.length ≤ D_A := by have := ramInstrBits_len_le P.p_A; unfold ramProgramBits at hpA; omega
  have hu2I : P.u2Init ≤ 27 * P.R₂.initP.length + 1 := P.r2InitSeg_length ▸ relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hu2H : P.u2Handle ≤ 27 * P.R₂.handleP.length + 1 := P.r2HandleSeg_length ▸ relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hu2F : P.u2Fin ≤ 27 * P.R₂.finishP.length + 1 := P.r2FinSeg_length ▸ relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hU1Le : ∀ (basePC qPC exPC : ℕ) (p : RAMProgram P.R₁.r),
      (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p).length ≤ 24 * p.length + 2 :=
    fun basePC qPC exPC p => by
      have h1 := relocCallUnit2_length_le (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p
      have h2 := advSites_sum_le 0 p; omega
  have hu1I : P.u1Init ≤ 24 * P.R₁.initP.length + 2 := P.r1InitSeg_length ▸ hU1Le _ _ _ _
  have hu1H : P.u1Handle ≤ 24 * P.R₁.handleP.length + 2 := P.r1HandleSeg_length ▸ hU1Le _ _ _ _
  have hu1F : P.u1Fin ≤ 24 * P.R₁.finishP.length + 2 := P.r1FinSeg_length ▸ hU1Le _ _ _ _
  have hAdvLen : P.advSeg.length ≤ 12 * P.p_A.length + 2 := by
    have h1 := compileAdvUnit_length_le (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A
    have h2 := advSites_sum_le 0 P.p_A; change (compileAdvUnit _ _ _ _ _ _ _ _ _ _ _ P.p_A).length ≤ _; omega
  have hTotLt : P.prog.length < immCapC := by rw [P.prog_length_eq]; omega
  have hAdvBaseLt : P.advBasePC < immCapC := by omega
  have hAdvDispLt : P.advDispPC < immCapC := by unfold advDispPC advDispBasePC; have := advSites_sum_le 0 P.p_A; omega
  have hR1Bits : ∀ (basePC qPC exPC : ℕ) (p : RAMProgram P.R₁.r),
      basePC + (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p).length < immCapC →
      qPC < immCapC → exPC < immCapC →
      ((relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p).map ramInstrBits).sum ≤
        relocPhaseBitsTight p :=
    fun basePC qPC exPC p hEnd hQ hEx =>
      relocCallUnit2_instrSum_le_sites_immCapC (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p
        (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBkLt hBkLt hEnd hQ hEx (by unfold immCapC; omega)
  have hR2I : (P.r2InitSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.initP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 0 _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
      (by change P.r2InitPC + P.r2InitSeg.length < immCapC; rw [P.r2InitSeg_length]; omega)
  have hR2H : (P.r2HandleSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.handleP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 1 _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
      (by change P.r2HandlePC + P.r2HandleSeg.length < immCapC; rw [P.r2HandleSeg_length]; omega)
  have hR2F : (P.r2FinSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.finishP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 2 _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
      (by change P.r2FinPC + P.r2FinSeg.length < immCapC; rw [P.r2FinSeg_length]; omega)
  have hR1I : (P.r1InitSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.initP :=
    hR1Bits _ _ _ _ (by change P.r1InitPC + P.r1InitSeg.length < immCapC; rw [P.r1InitSeg_length]; omega) (by omega) (by omega)
  have hR1H : (P.r1HandleSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.handleP :=
    hR1Bits _ _ _ _ (by change P.r1HandlePC + P.r1HandleSeg.length < immCapC; rw [P.r1HandleSeg_length]; omega) (by omega) (by omega)
  have hR1F : (P.r1FinSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.finishP :=
    hR1Bits _ _ _ _ (by change P.r1FinPC + P.r1FinSeg.length < immCapC; rw [P.r1FinSeg_length]; omega) (by omega) (by omega)
  have hAdvBits : (P.advSeg.map ramInstrBits).sum ≤ 512 * (P.p_A.map ramInstrBits).sum + 456 :=
    Computational.Proofs.WordRAM.Link.BankedChainStep.compileAdvUnit_instrSum_le_chain
      P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A
      (by change P.advBasePC + P.advSeg.length ≤ 2 ^ 198; rw [← P.prog_length_eq]; unfold immCapC at hTotLt; omega)
      (by unfold immCapC at hAdvBaseLt; omega) (by unfold immCapC at hAdvBaseLt; omega) (by omega)
  have hGlueSum := ramInstrBits_sum_le_of_progSmallC (P.glueSegs_progSmallC G hTotLt hAdvDispLt)
  simp only [List.length_append, List.map_append, List.sum_append,
    bootSeg_length, abortSeg_length, r1MPrimHubSeg_length, kiCapHubSeg_length,
    advQSeg_length, advQRetSeg_length, advHaltSeg_length, r1HaltSeg_length,
    r1QSeg_length, r1GameQSeg_length, r1GameRetSeg_length, finalHaltSeg_length] at hGlueSum
  have hLenBits : natFieldBits P.prog.length ≤ 392 := natFieldBits_lt_immCapC hTotLt
  have hRegBits : natFieldBits P.regs ≤ 28 + natFieldBits P.r_A :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.natFieldBits_linkRegs_rChain_le P.r_A
  have hSumProg : (P.prog.map ramInstrBits).sum ≤
      512 * (P.p_A.map ramInstrBits).sum + relocTransducer1BitsTight P.R₁ +
        relocTransducer1BitsTight P.R₂ + 195956 := by
    have hR1 : (P.r1InitSeg.map ramInstrBits).sum + (P.r1HandleSeg.map ramInstrBits).sum +
        (P.r1FinSeg.map ramInstrBits).sum ≤ relocTransducer1BitsTight P.R₁ := by
      unfold relocTransducer1BitsTight; bound_solve
    have hR2 : (P.r2InitSeg.map ramInstrBits).sum + (P.r2HandleSeg.map ramInstrBits).sum +
        (P.r2FinSeg.map ramInstrBits).sum ≤ relocTransducer1BitsTight P.R₂ := by
      unfold relocTransducer1BitsTight; bound_solve
    have hG : ((P.bootSeg.map ramInstrBits).sum + (P.abortSeg.map ramInstrBits).sum +
        (P.r1MPrimHubSeg.map ramInstrBits).sum + (P.kiCapHubSeg.map ramInstrBits).sum) +
        ((P.advQSeg.map ramInstrBits).sum + (P.advQRetSeg.map ramInstrBits).sum +
        (P.advHaltSeg.map ramInstrBits).sum + (P.r1HaltSeg.map ramInstrBits).sum +
        (P.r1QSeg.map ramInstrBits).sum + (P.r1GameQSeg.map ramInstrBits).sum +
        (P.r1GameRetSeg.map ramInstrBits).sum + (P.finalHaltSeg.map ramInstrBits).sum) ≤ 195500 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] using hGlueSum
    simp only [prog, List.map_append, List.sum_append]
    have h1 : ∀ a b c d x : ℕ, a + (b + (c + (d + x))) = (a + b + c + d) + x := by intros; omega
    have h2 : ∀ a b c x : ℕ, a + (b + (c + x)) = (a + b + c) + x := by intros; omega
    have h3 : ∀ a b c d e f g h x : ℕ, a + (b + (c + (d + (e + (f + (g + (h + x))))))) =
          (a + b + c + d + e + f + g + h) + x := by intros; omega
    rw [h1, h2, h2, h3]
    clear * - hG hR1 hR2 hAdvBits
    omega
  clear * - hpA hLenBits hRegBits hSumProg
  unfold ramProgramBits at hpA ⊢
  rw [show (BitCodec.encode false).length = 1 from rfl]
  omega

end FB3AParams

end ProgramLayout

/-! ## §3. Unconditional Syntactic 6-Cap `QueryBounded` & `AllQueriesFit n_ki` -/

section SyntacticSixCaps

/-- The 6 syntactic query classes enforced by `FB3AParams.prog`. -/
inductive FB3ACapCls where
  | mp | tot | ro | send | recv | on
  deriving DecidableEq

/-- Oracle-query predicate on `(WKI ℓ Pt S).Domain` for each cap class. -/
@[expose] def fb3aCapPred (S : Setup) (ℓ : ℕ) (Pt : Type) (cls : FB3ACapCls) :
    (WKI ℓ Pt S).Domain → Bool
  | .inl _ => cls == .mp
  | .inr kq =>
      match cls with
      | .mp => false
      | .tot => true
      | .ro => decide (kiSubCls kq = 2)
      | .send => decide (kiSubCls kq = 0)
      | .recv => decide (kiSubCls kq = 1)
      | .on => decide (kiSubCls kq ≠ 2)

/-- List of all `R₂` inline MPrimGA 7-instruction block start PCs `(dPC, rLen, rOutLen)` inside
a single `relocR2Body`. -/
@[expose] def r2MPrimBlocksAux {r₂ : ℕ} : ℕ → RAMProgram r₂ → List (ℕ × Fin r₂ × Fin r₂)
  | _, [] => []
  | curPC, instr :: rest =>
      let tail := r2MPrimBlocksAux (curPC + relocR2InstrLen instr) rest
      match instr with
      | .query _ len _ outLen => (curPC + 7, len, outLen) :: tail
      | _ => tail

theorem r2MPrimBlocksAux_mem_bounds {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b : ℕ × Fin r₂ × Fin r₂),
      b ∈ r2MPrimBlocksAux curPC rem →
      curPC + 7 ≤ b.1 ∧ b.1 + 14 ≤ curPC + (rem.map relocR2InstrLen).sum := by
  intro curPC rem b hb
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at hb
  | cons x xs ih =>
      have hpos := relocR2InstrLen_pos x
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at hb
          rcases hb with rfl | htl
          · simp [relocR2InstrLen]; omega
          · have := ih (curPC + 21) htl; simp [relocR2InstrLen]; omega
      | _ =>
          have := ih (curPC + relocR2InstrLen _) hb
          simp only [List.map_cons, List.sum_cons]; omega

theorem r2MPrimBlocksAux_disjoint {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b₁ b₂ : ℕ × Fin r₂ × Fin r₂),
      b₁ ∈ r2MPrimBlocksAux curPC rem → b₂ ∈ r2MPrimBlocksAux curPC rem →
      b₁.1 ≤ b₂.1 + 6 → b₂.1 ≤ b₁.1 + 6 → b₁ = b₂ := by
  intro curPC rem b₁ b₂ h1 h2 hle1 hle2
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at h1
  | cons x xs ih =>
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at h1 h2
          rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
          · rfl
          · have := r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₂ h2'; omega
          · have := r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₁ h1'; omega
          · exact ih (curPC + 21) h1' h2'
      | _ => exact ih (curPC + relocR2InstrLen _) h1 h2

theorem r2MPrimBlocksAux_gap {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b₁ b₂ : ℕ × Fin r₂ × Fin r₂),
      b₁ ∈ r2MPrimBlocksAux curPC rem → b₂ ∈ r2MPrimBlocksAux curPC rem →
      b₁.1 = b₂.1 ∨ b₁.1 + 21 ≤ b₂.1 ∨ b₂.1 + 21 ≤ b₁.1 := by
  intro curPC rem b₁ b₂ h1 h2
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at h1
  | cons x xs ih =>
      cases x with
      | query _ _ _ _ =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at h1 h2
          rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
          · exact Or.inl rfl
          · have := (r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₂ h2').1; right; left; omega
          · have := (r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₁ h1').1; right; right; omega
          · exact ih (curPC + 21) h1' h2'
      | _ => exact ih (curPC + relocR2InstrLen _) h1 h2

theorem r2MPrimBlocksAux_ne_off {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b : ℕ × Fin r₂ × Fin r₂) (k : ℕ),
      b ∈ r2MPrimBlocksAux curPC rem → k < rem.length →
      ¬ (b.1 + 1 ≤ curPC + ((rem.take k).map relocR2InstrLen).sum ∧
         curPC + ((rem.take k).map relocR2InstrLen).sum ≤ b.1 + 6) := by
  intro curPC rem b k hb hk
  induction rem generalizing curPC k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero =>
          have := r2MPrimBlocksAux_mem_bounds curPC (x :: xs) b hb
          simp; omega
      | succ k' =>
          cases x with
          | query ptr len outR outLen =>
              simp only [r2MPrimBlocksAux, List.mem_cons] at hb
              rcases hb with rfl | htl
              · simp [relocR2InstrLen]; omega
              · have := ih (curPC + 21) k' htl (by simp at hk; omega)
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons, relocR2InstrLen]
                omega
          | _ =>
              have := ih (curPC + relocR2InstrLen _) k' hb (by simp at hk; omega)
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
              omega

theorem relocR2Body_mprimBlock_progAt {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ)
    {prog : CProg r_A} :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      ProgAt prog curPC (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem) →
      ∀ b ∈ r2MPrimBlocksAux curPC rem, ProgAt prog b.1
          (mprimGuardQueryCode regTmp1 (fR (embStage fb3aJ1 hr₂ b.2.1)) regTmp2
            (fR (embStage fb3aJ1 hr₂ b.2.2)) fbCapR2Mp abortPC (b.1 + 8)) := by
  intro curPC qIdx rem hAt b hb
  induction rem generalizing curPC qIdx with
  | nil => simp [r2MPrimBlocksAux] at hb
  | cons x xs ih =>
      dsimp only [relocR2BodyAux] at hAt
      obtain ⟨hHead, hTail⟩ := ProgAt.split_append hAt
      rw [relocR2Instr_length] at hTail
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at hb
          rcases hb with rfl | htl
          · dsimp only [relocR2Instr, relocR2QueryCode] at hHead
            obtain ⟨h12, _⟩ := ProgAt.split_append hHead
            obtain ⟨_, hM⟩ := ProgAt.split_append h12
            simpa only [queryAddrPre_length] using hM
          · exact ih (curPC + 21) (qIdx + 1) hTail htl
      | _ => exact ih (curPC + relocR2InstrLen _) qIdx hTail hb

/-- Unified descriptor for EVERY MPrimGA 7-instruction block in `P.prog`:
`r1MPrimHubSeg` (at `PC 22`, `capR = fbCapR1Mp`) plus all `R₂` inline MPrim blocks
(at `dPC`, `capR = fbCapR2Mp`). -/
structure MPrimBlock (r_A : ℕ) where
  startPC : ℕ
  rPtr : CReg r_A
  rLen : CReg r_A
  rOut : CReg r_A
  rOutLen : CReg r_A
  capR : CReg r_A
  elsePC : ℕ

/-- Shared constructor for an inline `R₂` MPrimGA 7-instruction block (used by both
`FB3AParams` and `FlatModel1Params`). -/
@[expose] def r2MPrimBlock {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (x : ℕ × Fin r₂ × Fin r₂) : MPrimBlock r_A :=
  ⟨x.1, regTmp1, fR (embStage fb3aJ1 hr₂ x.2.1), regTmp2,
    fR (embStage fb3aJ1 hr₂ x.2.2), fbCapR2Mp, x.1 + 8⟩

/-- Shared 3-phase list of all `R₂` inline MPrimGA blocks (`initP`, `handleP`, `finishP`). -/
@[expose] def r2ThreeBlocks {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (b0 b1 b2 : ℕ) (p0 p1 p2 : RAMProgram r₂) : List (MPrimBlock r_A) :=
  (r2MPrimBlocksAux b0 p0).map (r2MPrimBlock hr₂) ++
  (r2MPrimBlocksAux b1 p1).map (r2MPrimBlock hr₂) ++
  (r2MPrimBlocksAux b2 p2).map (r2MPrimBlock hr₂)

/-- Register distinctness and `ProgAt` certificate shared by EVERY `r2MPrimBlock` across
both `FB3AParams` and `FlatModel1Params`. -/
theorem r2MPrimBlock_core_ok {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) {prog : CProg r_A}
    {phIdx basePC exitPC kiCapHubPC abortPC : ℕ} {p₂ : RAMProgram r₂}
    (hUnit : ProgAt prog basePC
      (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂))
    {x : ℕ × Fin r₂ × Fin r₂} (hx : x ∈ r2MPrimBlocksAux basePC p₂) :
    let b := r2MPrimBlock (r_A := r_A) hr₂ x
    ProgAt prog b.startPC
      (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR abortPC b.elsePC) ∧
    (b.capR = fbCapR1Mp ∨ b.capR = fbCapR2Mp) ∧
    b.rPtr ≠ regZero ∧ b.rPtr ≠ regOne ∧ b.rPtr ≠ regCur ∧ b.rPtr ≠ regTmp3 ∧
    b.rPtr ≠ fbCapR1Mp ∧ b.rPtr ≠ fbCapR2Mp ∧
    b.rLen ≠ regZero ∧ b.rLen ≠ regOne ∧ b.rLen ≠ regCur ∧ b.rLen ≠ regTmp3 ∧
    b.rLen ≠ fbCapR1Mp ∧ b.rLen ≠ fbCapR2Mp ∧
    b.rOutLen ≠ regZero ∧ b.rOutLen ≠ regOne ∧ b.rOutLen ≠ regW ∧ b.rOutLen ≠ fbMaxKiLen ∧
    isAnyProtectedReg b.rOutLen = false := by
  unfold relocR2Unit at hUnit
  obtain ⟨hBody, _⟩ := ProgAt.split_append hUnit
  have hNe : ∀ (j : Fin r₂) (k : ℕ) (hk : k < rChain), k < 128 →
      fR (r_A := r_A) (embStage fb3aJ1 hr₂ j) ≠ fR ⟨k, hk⟩ := fun j k hk hlt h => by
    have := congrArg Fin.val (fR_injective h); simp [embStage, fb3aJ1] at this; omega
  exact ⟨relocR2Body_mprimBlock_progAt hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
      basePC 0 p₂ hBody x hx,
    Or.inr rfl, sysReg_ne (ha := by decide) (hb := by decide) (by decide),
    sysReg_ne (ha := by decide) (hb := by decide) (by decide),
    sysReg_ne (ha := by decide) (hb := by decide) (by decide),
    sysReg_ne (ha := by decide) (hb := by decide) (by decide),
    sysReg_ne_fR 16 (by decide) _, sysReg_ne_fR 16 (by decide) _,
    (sysReg_ne_fR 0 (by decide) _).symm, (sysReg_ne_fR 1 (by decide) _).symm,
    (sysReg_ne_fR 19 (by decide) _).symm, (sysReg_ne_fR 18 (by decide) _).symm,
    hNe x.2.1 41 (by decide) (by decide), hNe x.2.1 42 (by decide) (by decide),
    (sysReg_ne_fR 0 (by decide) _).symm, (sysReg_ne_fR 1 (by decide) _).symm,
    (sysReg_ne_fR 2 (by decide) _).symm, hNe x.2.2 40 (by decide) (by decide),
    isAnyProtectedReg_fR_of_range _ (Or.inr (by simp [embStage, fb3aJ1]; omega))⟩

theorem r2ThreeBlocks_mem_cases {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    {b0 b1 b2 : ℕ} {p0 p1 p2 : RAMProgram r₂} {b : MPrimBlock r_A}
    (hb : b ∈ r2ThreeBlocks hr₂ b0 b1 b2 p0 p1 p2) :
    (b0 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b0 + relocR2BodyLen p0) ∨
    (b1 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b1 + relocR2BodyLen p1) ∨
    (b2 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b2 + relocR2BodyLen p2) := by
  simp only [r2ThreeBlocks, List.mem_append, List.mem_map] at hb
  rcases hb with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · exact Or.inl (r2MPrimBlocksAux_mem_bounds _ _ _ hx)
  · exact Or.inr (Or.inl (r2MPrimBlocksAux_mem_bounds _ _ _ hx))
  · exact Or.inr (Or.inr (r2MPrimBlocksAux_mem_bounds _ _ _ hx))

theorem r2ThreeBlocks_gap_eq {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    {b0 b1 b2 : ℕ} {p0 p1 p2 : RAMProgram r₂}
    (h01 : b0 + relocR2BodyLen p0 ≤ b1) (h12 : b1 + relocR2BodyLen p1 ≤ b2)
    {blk₁ blk₂ : MPrimBlock r_A} (h1 : blk₁ ∈ r2ThreeBlocks hr₂ b0 b1 b2 p0 p1 p2)
    (h2 : blk₂ ∈ r2ThreeBlocks hr₂ b0 b1 b2 p0 p1 p2) :
    blk₁ = blk₂ ∨ blk₁.startPC + 14 ≤ blk₂.startPC ∨ blk₂.startPC + 14 ≤ blk₁.startPC := by
  have hSame : ∀ (base : ℕ) (p : RAMProgram r₂) (x1 x2 : ℕ × Fin r₂ × Fin r₂),
      x1 ∈ r2MPrimBlocksAux base p → x2 ∈ r2MPrimBlocksAux base p →
      r2MPrimBlock (r_A := r_A) hr₂ x1 = r2MPrimBlock hr₂ x2 ∨
        x1.1 + 14 ≤ x2.1 ∨ x2.1 + 14 ≤ x1.1 := fun base p x1 x2 hx1 hx2 => by
    rcases r2MPrimBlocksAux_gap base p x1 x2 hx1 hx2 with h | h | h
    · exact Or.inl (congrArg _ (r2MPrimBlocksAux_disjoint base p x1 x2 hx1 hx2 (by omega) (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  simp only [r2ThreeBlocks, List.mem_append, List.mem_map] at h1 h2
  rcases h1 with (⟨x1, hx1, rfl⟩ | ⟨x1, hx1, rfl⟩) | ⟨x1, hx1, rfl⟩ <;>
    rcases h2 with (⟨x2, hx2, rfl⟩ | ⟨x2, hx2, rfl⟩) | ⟨x2, hx2, rfl⟩
  all_goals first
    | exact hSame _ _ _ _ hx1 hx2
    | (have := r2MPrimBlocksAux_mem_bounds _ _ _ hx1
       have := r2MPrimBlocksAux_mem_bounds _ _ _ hx2
       dsimp only [r2MPrimBlock, relocR2BodyLen] at *
       first | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (by omega)))

theorem r2ThreeBlocks_split {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    {b0 b1 b2 : ℕ} {p0 p1 p2 : RAMProgram r₂}
    (h01 : b0 + relocR2BodyLen p0 ≤ b1) (h12 : b1 + relocR2BodyLen p1 ≤ b2) :
    (∀ b ∈ r2ThreeBlocks (r_A := r_A) hr₂ b0 b1 b2 p0 p1 p2,
      b.startPC + 6 < b0 ∨ b0 + relocR2BodyLen p0 ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux b0 p0, b.startPC = x.1) ∧
    (∀ b ∈ r2ThreeBlocks (r_A := r_A) hr₂ b0 b1 b2 p0 p1 p2,
      b.startPC + 6 < b1 ∨ b1 + relocR2BodyLen p1 ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux b1 p1, b.startPC = x.1) ∧
    (∀ b ∈ r2ThreeBlocks (r_A := r_A) hr₂ b0 b1 b2 p0 p1 p2,
      b.startPC + 6 < b2 ∨ b2 + relocR2BodyLen p2 ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux b2 p2, b.startPC = x.1) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;> (
    simp only [r2ThreeBlocks, List.mem_append, List.mem_map] at hb
    rcases hb with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    all_goals first
      | exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      | (have := r2MPrimBlocksAux_mem_bounds _ _ _ hx
         dsimp only [r2MPrimBlock, relocR2BodyLen] at *
         first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega))))

namespace FB3AParams

@[expose] def allMPrimBlocks (P : FB3AParams) : List (MPrimBlock P.r_A) :=
  ⟨P.r1MPrimHubPC, regAPtr, regALen, regAOut, regOutLen, fbCapR1Mp, P.abortPC⟩ ::
    r2ThreeBlocks P.hr₂ P.r2InitPC P.r2HandlePC P.r2FinPC P.R₂.initP P.R₂.handleP P.R₂.finishP

theorem allMPrimBlocks_mem_cases (P : FB3AParams) {b : MPrimBlock P.r_A}
    (hb : b ∈ P.allMPrimBlocks) :
    b.startPC = 22 ∨
    (P.r2InitPC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2InitPC + relocR2BodyLen P.R₂.initP) ∨
    (P.r2HandlePC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2HandlePC + relocR2BodyLen P.R₂.handleP) ∨
    (P.r2FinPC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2FinPC + relocR2BodyLen P.R₂.finishP) := by
  rcases List.mem_cons.1 hb with rfl | hR2
  · exact Or.inl rfl
  · exact Or.inr (r2ThreeBlocks_mem_cases P.hr₂ hR2)

end FB3AParams

end SyntacticSixCaps

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
