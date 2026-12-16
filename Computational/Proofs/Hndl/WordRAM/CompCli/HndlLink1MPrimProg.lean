/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At -- proof-setup: allow-public-import hndlAnsCapFallbackCode, hndlAnsCapFallback_spec appear in public defs/signatures
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import RawStats1, countQuery, countHalt appear in HndlMPrimCert1
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import kiKindGuardCode, regKiFuel, regKiRem0, regKiRem1, regKiSavePh appear in public defs
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2 appear in public defs
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Single-Stage HNDL `MPrim` Passthrough Linker: Program, Syntactic Caps, & Bit Bounds (`HndlLink1MPrimProg`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Defines the concrete macro-free Word-RAM program `hndlMPrim1Prog` linking:
* an arbitrary flat `MPrimGA ℓ Pt + keyIndSpec S` adversary `p_B : RAMProgram r_B` running in
  Banks `0..3` (`[0, 4 * 2 ^ (w - 4))`), and
* a single-stage compiled `primSpec + C` HNDL transducer `R : OracleRAMTransducer` (`R.r = numRegs`)
  running in Bank `4` (`[4 * 2 ^ (w - 4), 5 * 2 ^ (w - 4))`),
into a single native Word-RAM program targeting `MPrimGA ℓ Pt + C` (`C ∈ {kemCcaSpec, hkdfPrfSpec}`):

1. **8-Bank Memory Map, Registers, & Program Layout (§1):**
   `HndlMPrim1Layout`, `dispatch3Left` (the **sole** `.query` block in the entire program,
   3 `.query` sites covering `primSpec`, `sessPrimSpec`, and `C`), and `hndlMPrim1Prog`
   placing all three `relocCallUnit2` units of `R` at low PCs (`< 2 ^ 35`) before `compileAdvUnit p_B`.
2. **Syntactic 3-Class `CfgQueryBudget` Proof (§2):**
   `hndlMPrim1Prog_queryBound` proves `IsQueryBoundP` for `primSpec` (`≤ q_prim + cAdvK`),
   `sessPrimSpec` (`≤ cAdvK`), and `C` (`≤ q_chal`) directly from `NativeRelocCap.CfgQueryBudget`.
3. **Tight Description-Bit Bound (§3):**
   `HndlMPrimCert1` + `hndlMPrim1Prog_ramProgramBits_le` prove
   `ramProgramBits (hndlMPrim1Prog ...) + 1 ≤ pqxdhDescH D_tight D_B` via
   `RelocTight.relocCallUnit2_instrSum_le_param` (at `pcB = 82`) and
   `TransducerLink2.compileAdvUnit_instrSum_le_gen`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData
  RAMInstr RAMMacros RAMProgram RAMStep RAMWordWindow evalOracleRAM natFieldBits ramComposeD
  ramInstrBits ramInstrPreCost ramLinkFactor ramProgramBits ramStep ramStepWithin unpackWords
  wordsFor)
open _root_.SignalPqxdh.Security.Abstract (pqxdhDescH)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 countHalt countMacro
  countQuery)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt
  isQueryBoundP_evalOracleRAM_of_cfgBudget isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow natFieldBits_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (concatPackToACode
  concatPackToACode_length fA fR linkRegs natFieldBits_pos_two ramInstrBits_ge_six
  ramLoadAtBankCode ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz
  regCap0 regCap1 regCap2 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (boolLoadAtBankCode
  boolLoadAtBankCode_length embA1 zeroWordsCode zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advHaltSitesAux advQuerySitesAux compileAdvUnit compileAdvUnit_instrSum_le_gen
  compileAdvUnit_length_le compileAdvUnit_progAllowed copyWordsCode copyWordsCode_length
  progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (advHaltSitesAux_len_le
  advQuerySitesAux_len_le wordShiftLeft1Code wordShiftLeft1Code_length
  wordShiftLeft1Code_progAllowed wordShiftRight1PackCode wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz rChain regSmall_fR_chain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.BankedChainStep (natFieldBits_add_2198_le)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2
  relocCallUnit2_length_le relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (kiKindGuardCode
  kiKindGuardCode_length regKiFuel regKiRem0 regKiRem1 regKiSavePh)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (natFieldBits_of_regSmall
  relocCallUnit2_instrSum_le_param)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (hndlAnsCapFallbackCode)

/-! ## §1. Registers, 8-Bank Memory Addresses, & Program Layout -/

section ProgramLayout

/-- Linker register type for linking `R` (`rChain`) with `p_B : RAMProgram r_B`. -/
abbrev HMReg (r_B : ℕ) := Fin (linkRegs rChain (r_B + 1))

/-- Linker program type. -/
abbrev HMProg (r_B : ℕ) := RAMProgram (linkRegs rChain (r_B + 1))

/-- Linker configuration type. -/
abbrev HMCfg (r_B : ℕ) := RAMCfg (linkRegs rChain (r_B + 1))

/-- Embed `R`'s registers `i : Fin r₀` (`r₀ ≤ 20`) into `Fin rChain`. -/
@[expose] def embHM {r₀ : ℕ} (hr₀ : r₀ ≤ 20) (i : Fin r₀) : Fin rChain :=
  ⟨i.val, by unfold rChain; omega⟩

theorem embHM_injective {r₀ : ℕ} (hr₀ : r₀ ≤ 20) : Function.Injective (embHM hr₀) :=
  fun _ _ h => Fin.ext (by simpa [embHM, Fin.ext_iff] using h)

@[expose] def regBSaveOut {r_B : ℕ} : HMReg r_B := fR ⟨103, by decide⟩
@[expose] def regBSaveRet {r_B : ℕ} : HMReg r_B := fR ⟨104, by decide⟩
@[expose] def regBSaveQL  {r_B : ℕ} : HMReg r_B := fR ⟨105, by decide⟩
@[expose] def regSaveOP   {r_B : ℕ} : HMReg r_B := fR ⟨106, by decide⟩
@[expose] def regSaveOL   {r_B : ℕ} : HMReg r_B := fR ⟨108, by decide⟩
@[expose] def regRCaller  {r_B : ℕ} : HMReg r_B := fR ⟨109, by decide⟩

/-- Bank 4 (`[4 * bankSz w, 5 * bankSz w)`): `R`'s memory bank. -/
@[expose] def hmBankBase (w : ℕ) : ℕ := 4 * bankSz w

/-- Bank 5 (`[5 * bankSz w, 6 * bankSz w)`): stripped `keyIndSpec` query bits. -/
@[expose] def hmStageBase (w : ℕ) : ℕ := 5 * bankSz w

/-- Bank 6 (`[6 * bankSz w, 7 * bankSz w)`): scratch buffer for `R` `primSpec` 1-bit shifts
and `true :: BitCodec.encode kq` prefixing. -/
@[expose] def hmPrimBufBase (w : ℕ) : ℕ := 6 * bankSz w

/-- Bank 7 word 0: 1-word fallback buffer for `hndlAnsCapFallbackCode`. -/
@[expose] def hmDfltBase (w : ℕ) : ℕ := 7 * bankSz w

/-- Bank 7 word 1: 1-word abort output buffer (`[false]`). -/
@[expose] def hmAbortOutBase (w : ℕ) : ℕ := 7 * bankSz w + 1

/-- 18-instruction 3-class dispatcher for `(primSpec + sessPrimSpec) + C` (the **sole** `.query`
block in `hndlMPrim1Prog`):
* `bit0 = 1` (`C`): checks/decrements `regCap2`, executes `.query` at `dPC + 5`.
* `bit0 = 0, bit1 = 1` (`sessPrimSpec`): checks/decrements `regCap1`, executes `.query` at `dPC + 12`.
* `bit0 = 0, bit1 = 0` (`primSpec`): checks/decrements `regCap0`, executes `.query` at `dPC + 16`. -/
@[expose] def dispatch3Left {r_B : ℕ} (abortPC dPC : ℕ) : HMProg r_B :=
  let donePC := dPC + 18
  [ .load regCur regTmp1,
    .bin .and regTmp3 regCur regOne,
    .branch (.eq regTmp3 regZero) (dPC + 7),
    .branch (.eq regCap2 regZero) abortPC,
    .bin .sub regCap2 regCap2 regOne,
    .query regTmp1 regSrcB regTmp2 regOutLen,
    .jump donePC,
    .const regTmp3 2,
    .bin .and regTmp3 regCur regTmp3,
    .branch (.eq regTmp3 regZero) (dPC + 14),
    .branch (.eq regCap1 regZero) abortPC,
    .bin .sub regCap1 regCap1 regOne,
    .query regTmp1 regSrcB regTmp2 regOutLen,
    .jump donePC,
    .branch (.eq regCap0 regZero) abortPC,
    .bin .sub regCap0 regCap0 regOne,
    .query regTmp1 regSrcB regTmp2 regOutLen,
    .jump donePC ]

@[simp] theorem dispatch3Left_length {r_B : ℕ} (abortPC dPC : ℕ) :
    (dispatch3Left (r_B := r_B) abortPC dPC).length = 18 := rfl

/-- Static PC map for `hndlMPrim1Prog`. All three `relocCallUnit2` units of `R` are placed
before `advBasePC` so their PCs remain `< 2 ^ 35` independent of `p_B`'s size. -/
structure HndlMPrim1Layout (r_B w bankSize : ℕ) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20)
    (p_B : RAMProgram r_B) where
  dPC : ℕ := 14
  dRetPC : ℕ := 32
  abortPC : ℕ := 35
  bootBodyPC : ℕ := 39
  rQCallPC : ℕ := 55
  rPrimUnshiftPC : ℕ := 97
  rPhaseRetPC : ℕ := 125
  initUnitPC : ℕ := 128
  initUnitLen : ℕ :=
    (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize 128 55 0 35
      R.initP).length
  initExitPC : ℕ := initUnitPC + initUnitLen
  hdlUnitPC : ℕ := initExitPC + 2
  hdlUnitLen : ℕ :=
    (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize hdlUnitPC 55 0 35
      R.handleP).length
  hdlExitPC : ℕ := hdlUnitPC + hdlUnitLen
  finUnitPC : ℕ := hdlExitPC + 111
  finUnitLen : ℕ :=
    (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize finUnitPC 55 0 35
      R.finishP).length
  finExitPC : ℕ := finUnitPC + finUnitLen
  advMPrimRetPC : ℕ := finExitPC + 1
  advQHandlerPC : ℕ := advMPrimRetPC + 2
  advHHandlerPC : ℕ := advQHandlerPC + 76
  advBasePC : ℕ := advHHandlerPC + 7
  advDispPC : ℕ := advDispBasePC advBasePC p_B

private theorem relocCallUnit2_length_indep {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A)) (bankBase bankSize basePC qCallPC ex₁ ex₂ faultPC : ℕ)
    (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC ex₁ faultPC p).length =
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC ex₂ faultPC p).length := by
  dsimp only [relocCallUnit2]
  simp only [List.length_append,
    Computational.Proofs.WordRAM.Link.RelocCallUnit2.compileCallBodyAux2_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallQStubsAux_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallHStubsAux_length]

/-- Boot header (`14` instructions at PC `0`): the **sole** code writing `regZero`, `regOne`,
and initializing `regCap0`, `regCap1`, `regCap2`. -/
@[expose] def hmBootHeader {r_B : ℕ} (w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1
    bootBodyPC : ℕ) : HMProg r_B :=
  [ .const regZero 0,
    .const regOne 1,
    .const regW w,
    .const regBank (hmBankBase w),
    .const regBankSz bankSize,
    .const regStage (hmStageBase w),
    .const regCap0 (min (qPrimR + cAdvK) (2 ^ w - 1)),
    .const regCap1 (min cAdvK (2 ^ w - 1)),
    .const regCap2 (min qChalR (2 ^ w - 1)),
    .const regKiFuel (min qFuel (2 ^ w - 1)),
    .const regKiRem0 (min cnt0 (2 ^ w - 1)),
    .const regKiRem1 (min cnt1 (2 ^ w - 1)),
    .const regKiSavePh 0,
    .jump bootBodyPC ]

@[simp] theorem hmBootHeader_length {r_B : ℕ} (w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1
    bootBodyPC : ℕ) :
    (hmBootHeader (r_B := r_B) w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 bootBodyPC).length =
      14 := rfl

/-- Dispatch return router (`3` instructions at `dRetPC = 32`). -/
@[expose] def hmDispatchRet {r_B : ℕ} (advMPrimRetPC rPhaseRetPC rPrimUnshiftPC : ℕ) : HMProg r_B :=
  [ .branch (.eq regRCaller regZero) advMPrimRetPC,
    .branch (.eq regRCaller regOne) rPhaseRetPC,
    .jump rPrimUnshiftPC ]

@[simp] theorem hmDispatchRet_length {r_B : ℕ} (a b c : ℕ) :
    (hmDispatchRet (r_B := r_B) a b c).length = 3 := rfl

/-- Abort stub (`4` instructions at `abortPC = 35`): writes `[false]` at `hmAbortOutBase w` and halts. -/
@[expose] def hmAbortCode {r_B : ℕ} (w : ℕ) : HMProg r_B :=
  [ .const regTmp1 (hmAbortOutBase w),
    .store regTmp1 regZero,
    .const regTmp2 1,
    .halt regTmp1 regTmp2 ]

@[simp] theorem hmAbortCode_length {r_B : ℕ} (w : ℕ) : (hmAbortCode (r_B := r_B) w).length = 4 := rfl

/-- Boot body (`16` instructions at `bootBodyPC = 39`): copies `inWords + 1` words from `0` to
`hmBankBase w`, zeroes `[0, inWords + 1)`, and jumps to `initUnitPC`. -/
@[expose] def hmBootBody {r_B : ℕ} (w inWords bootBodyPC initUnitPC : ℕ) : HMProg r_B :=
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 (hmBankBase w) (inWords + 1) bootBodyPC ++
  zeroWordsCode (bootBodyPC + 9) (inWords + 1) ++
  [.jump initUnitPC]

@[simp] theorem hmBootBody_length {r_B : ℕ} (w inWords bootBodyPC initUnitPC : ℕ) :
    (hmBootBody (r_B := r_B) w inWords bootBodyPC initUnitPC).length = 16 := by
  simp [hmBootBody, copyWordsCode_length, zeroWordsCode_length]

/-- `R` query handler (`70` instructions at `rQCallPC = 55`):
* `bit0 = 1` (`C`): forwards directly to `dispatch3Left` (`regRCaller := 1 → rPhaseRetPC`).
* `bit0 = 0` (`primSpec`): shifts left by 1 (`false`) into `hmPrimBufBase w`, calls `dispatch3Left`
  (`regRCaller := 2 → rPrimUnshiftPC`), shifts answer right by 1 into `regAOut`, restores `regStage`. -/
@[expose] def hmRQueryHandler {r_B : ℕ} (w dPC rQCallPC : ℕ) : HMProg r_B :=
  [ .load regTmp3 regAPtr,
    .bin .and regTmp3 regTmp3 regOne,
    .branch (.eq regTmp3 regZero) (rQCallPC + 8),
    .copy regTmp1 regAPtr,
    .copy regTmp2 regAOut,
    .copy regSrcB regALen,
    .copy regRCaller regOne,
    .jump dPC,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (hmPrimBufBase w),
    .copy regPaused regZero ] ++
  wordShiftLeft1Code (rQCallPC + 12) ++
  [ .const regTmp1 (hmPrimBufBase w),
    .const regTmp2 (hmPrimBufBase w),
    .const regRCaller 2,
    .jump dPC,
    .const regOutPtr (hmPrimBufBase w),
    .copy regStage regAOut ] ++
  wordShiftRight1PackCode (rQCallPC + 44) ++
  [ .copy regOutLen regSrcB,
    .const regStage (hmStageBase w) ]

@[simp] theorem hmRQueryHandler_length {r_B : ℕ} (w dPC rQCallPC : ℕ) :
    (hmRQueryHandler (r_B := r_B) w dPC rQCallPC).length = 70 := by
  simp [hmRQueryHandler, wordShiftLeft1Code_length, wordShiftRight1PackCode_length]

/-- `R` phase return router (`3` instructions at `rPhaseRetPC = 125`). -/
@[expose] def hmRPhaseRet {r_B : ℕ} (initDispPC hdlDispPC finDispPC : ℕ) : HMProg r_B :=
  [ .branch (.eq regKiSavePh regZero) initDispPC,
    .branch (.eq regKiSavePh regOne) hdlDispPC,
    .jump finDispPC ]

@[simp] theorem hmRPhaseRet_length {r_B : ℕ} (a b c : ℕ) :
    (hmRPhaseRet (r_B := r_B) a b c).length = 3 := rfl

/-- `R.handleP` exit handler (`111` instructions at `hdlExitPC`): runs `2 ^ 10` fast-path +
`hndlAnsCapFallbackCode` at `maxAns`, prepends `true` to `stageBase` into `hmPrimBufBase w`,
packs `(true :: kqBits) ++ respBits` into `regBSaveOut` via `concatPackToACode`, restores
`regStage` / `regRetIdx`, and jumps to `advDispPC`. -/
@[expose] def hmHdlExit {r_B : ℕ} (w maxAns hdlExitPC advDispPC : ℕ) : HMProg r_B :=
  [ .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .copy regALen regBSaveQL,
    .const regTmp1 (2 ^ 10),
    .branch (.lt regTmp1 regOutLen) (hdlExitPC + 6),
    .jump (hdlExitPC + 27) ] ++
  hndlAnsCapFallbackCode w (hmDfltBase w) maxAns (hdlExitPC + 6) ++
  [ .copy regSaveOP regOutPtr,
    .copy regSaveOL regOutLen,
    .copy regOutPtr regStage,
    .copy regOutLen regBSaveQL,
    .const regStage (hmPrimBufBase w),
    .copy regPaused regOne ] ++
  wordShiftLeft1Code (hdlExitPC + 33) ++
  [ .copy regOutPtr regSaveOP,
    .copy regOutLen regSaveOL,
    .copy regALen regSrcB,
    .copy regAOut regBSaveOut ] ++
  concatPackToACode (hdlExitPC + 63) ++
  [ .const regStage (hmStageBase w),
    .copy regRetIdx regBSaveRet,
    .jump advDispPC ]

@[simp] theorem hmHdlExit_length {r_B : ℕ} (w maxAns hdlExitPC advDispPC : ℕ) :
    (hmHdlExit (r_B := r_B) w maxAns hdlExitPC advDispPC).length = 111 := by
  simp [hmHdlExit, hndlAnsCapFallbackCode, wordShiftLeft1Code_length, concatPackToACode_length]

/-- `p_B` query handler (`76` instructions at `advQHandlerPC`):
* `bit0 = 0` (`MPrimGA`): in-place zero-copy passthrough to `dispatch3Left` (`regRCaller := 0`).
* `bit0 = 1` (`keyIndSpec`): checks/decrements `regKiFuel`, shifts right by 1 into `hmStageBase w`,
  enforces per-kind budget via `kiKindGuardCode`, loads into `hmBankBase w` via `ramLoadAtBankCode`,
  and jumps to `hdlUnitPC`. -/
@[expose] def hmAdvQHandler {r_B : ℕ} (w dPC abortPC advQHandlerPC hdlUnitPC : ℕ) : HMProg r_B :=
  [ .load regTmp3 regAPtr,
    .bin .and regTmp3 regTmp3 regOne,
    .branch (.eq regTmp3 regOne) (advQHandlerPC + 8),
    .copy regTmp1 regAPtr,
    .copy regTmp2 regAOut,
    .copy regSrcB regALen,
    .copy regRCaller regZero,
    .jump dPC,
    .copy regBSaveOut regAOut,
    .copy regBSaveRet regRetIdx,
    .branch (.eq regKiFuel regZero) abortPC,
    .bin .sub regKiFuel regKiFuel regOne,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen ] ++
  wordShiftRight1PackCode (advQHandlerPC + 14) ++
  [ .copy regBSaveQL regSrcB ] ++
  kiKindGuardCode (hmStageBase w) abortPC (advQHandlerPC + 39) ++
  ramLoadAtBankCode regStage regBSaveQL (advQHandlerPC + 50) ++
  [ .jump hdlUnitPC ]

@[simp] theorem hmAdvQHandler_length {r_B : ℕ} (w dPC abortPC advQHandlerPC hdlUnitPC : ℕ) :
    (hmAdvQHandler (r_B := r_B) w dPC abortPC advQHandlerPC hdlUnitPC).length = 76 := by
  simp [hmAdvQHandler, wordShiftRight1PackCode_length, kiKindGuardCode_length,
    ramLoadAtBankCode_length]

/-- `p_B` halt handler (`7` instructions at `advHHandlerPC`). -/
@[expose] def hmAdvHHandler {r_B : ℕ} (finUnitPC : ℕ) : HMProg r_B :=
  boolLoadAtBankCode ++ [.const regKiSavePh 2, .jump finUnitPC]

@[simp] theorem hmAdvHHandler_length {r_B : ℕ} (finUnitPC : ℕ) :
    (hmAdvHHandler (r_B := r_B) finUnitPC).length = 7 := by
  simp [hmAdvHHandler, boolLoadAtBankCode_length]

/-- Complete linked 1-stage `MPrimGA ℓ Pt` passthrough Word-RAM program (`hndlMPrim1Prog`). -/
@[expose] def hndlMPrim1Prog {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) : HMProg r_B :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  hmBootHeader w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC ++
  (dispatch3Left L.abortPC L.dPC ++
  (hmDispatchRet L.advMPrimRetPC L.rPhaseRetPC L.rPrimUnshiftPC ++
  (hmAbortCode w ++
  (hmBootBody w inWords L.bootBodyPC L.initUnitPC ++
  (hmRQueryHandler w L.dPC L.rQCallPC ++
  (hmRPhaseRet (relocCallDispPC2 L.initUnitPC R.initP)
    (relocCallDispPC2 L.hdlUnitPC R.handleP) (relocCallDispPC2 L.finUnitPC R.finishP) ++
  (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.initUnitPC L.rQCallPC
    L.initExitPC L.abortPC R.initP ++
  ([.copy regKiSavePh regOne, .jump L.advBasePC] ++
  (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.hdlUnitPC L.rQCallPC
    L.hdlExitPC L.abortPC R.handleP ++
  (hmHdlExit w maxAns L.hdlExitPC L.advDispPC ++
  (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.finUnitPC L.rQCallPC
    L.finExitPC L.abortPC R.finishP ++
  ([.halt regAPtr regALen] ++
  ([.copy regSrcB regOutLen, .jump L.advDispPC] ++
  (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC ++
  (hmAdvHHandler L.finUnitPC ++
  compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx
    regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B)))))))))))))))

private theorem hndlMPrim1Prog_length {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
      R hr₀ p_B).length = L.advBasePC +
      (compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx
        regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B).length := by
  intro L
  unfold hndlMPrim1Prog
  dsimp only
  simp only [List.length_append, hmBootHeader_length, dispatch3Left_length, hmDispatchRet_length,
    hmAbortCode_length, hmBootBody_length, hmRQueryHandler_length, hmRPhaseRet_length,
    hmHdlExit_length, hmAdvQHandler_length, hmAdvHHandler_length, List.length_cons, List.length_nil]
  have h1 := relocCallUnit2_length_indep (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w)
    bankSize L.initUnitPC L.rQCallPC L.initExitPC 0 L.abortPC R.initP
  have h2 := relocCallUnit2_length_indep (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w)
    bankSize L.hdlUnitPC L.rQCallPC L.hdlExitPC 0 L.abortPC R.handleP
  have h3 := relocCallUnit2_length_indep (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w)
    bankSize L.finUnitPC L.rQCallPC L.finExitPC 0 L.abortPC R.finishP
  change _ = L.advBasePC + _
  rw [h1, h2, h3]
  dsimp only [L]
  omega

/-- Helper decomposing `hndlMPrim1Prog` into its 17 segments with exact `ProgAt` offsets. -/
theorem hndlMPrim1Prog_parts {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ProgAt p 0 (hmBootHeader w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC) ∧
    ProgAt p L.dPC (dispatch3Left L.abortPC L.dPC) ∧
    ProgAt p L.dRetPC (hmDispatchRet L.advMPrimRetPC L.rPhaseRetPC L.rPrimUnshiftPC) ∧
    ProgAt p L.abortPC (hmAbortCode w) ∧
    ProgAt p L.bootBodyPC (hmBootBody w inWords L.bootBodyPC L.initUnitPC) ∧
    ProgAt p L.rQCallPC (hmRQueryHandler w L.dPC L.rQCallPC) ∧
    ProgAt p L.rPhaseRetPC (hmRPhaseRet (relocCallDispPC2 L.initUnitPC R.initP)
      (relocCallDispPC2 L.hdlUnitPC R.handleP) (relocCallDispPC2 L.finUnitPC R.finishP)) ∧
    ProgAt p L.initUnitPC (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize
      L.initUnitPC L.rQCallPC L.initExitPC L.abortPC R.initP) ∧
    ProgAt p L.initExitPC [.copy regKiSavePh regOne, .jump L.advBasePC] ∧
    ProgAt p L.hdlUnitPC (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize
      L.hdlUnitPC L.rQCallPC L.hdlExitPC L.abortPC R.handleP) ∧
    ProgAt p L.hdlExitPC (hmHdlExit w maxAns L.hdlExitPC L.advDispPC) ∧
    ProgAt p L.finUnitPC (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize
      L.finUnitPC L.rQCallPC L.finExitPC L.abortPC R.finishP) ∧
    ProgAt p L.finExitPC [.halt regAPtr regALen] ∧
    ProgAt p L.advMPrimRetPC [.copy regSrcB regOutLen, .jump L.advDispPC] ∧
    ProgAt p L.advQHandlerPC (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC) ∧
    ProgAt p L.advHHandlerPC (hmAdvHHandler L.finUnitPC) ∧
    ProgAt p L.advBasePC (compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen
      regAOut regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B) := by
  intro L p
  have h0 : ProgAt p 0 p := fun i hi => by simp [List.getElem?_eq_getElem hi]
  have hL1 : (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize
      L.initUnitPC L.rQCallPC L.initExitPC L.abortPC R.initP).length = L.initUnitLen :=
    relocCallUnit2_length_indep _ _ _ _ _ _ _ _ _ _
  have hL2 : (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize
      L.hdlUnitPC L.rQCallPC L.hdlExitPC L.abortPC R.handleP).length = L.hdlUnitLen :=
    relocCallUnit2_length_indep _ _ _ _ _ _ _ _ _ _
  have hL3 : (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize
      L.finUnitPC L.rQCallPC L.finExitPC L.abortPC R.finishP).length = L.finUnitLen :=
    relocCallUnit2_length_indep _ _ _ _ _ _ _ _ _ _
  change ProgAt p 0 (hmBootHeader w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC ++ _) at h0
  obtain ⟨s0, r0⟩ := ProgAt.split_append h0; rw [hmBootHeader_length] at r0
  obtain ⟨s1, r1⟩ := ProgAt.split_append r0; rw [dispatch3Left_length] at r1
  obtain ⟨s2, r2⟩ := ProgAt.split_append r1; rw [hmDispatchRet_length] at r2
  obtain ⟨s3, r3⟩ := ProgAt.split_append r2; rw [hmAbortCode_length] at r3
  obtain ⟨s4, r4⟩ := ProgAt.split_append r3; rw [hmBootBody_length] at r4
  obtain ⟨s5, r5⟩ := ProgAt.split_append r4; rw [hmRQueryHandler_length] at r5
  obtain ⟨s6, r6⟩ := ProgAt.split_append r5; rw [hmRPhaseRet_length] at r6
  obtain ⟨s7, r7⟩ := ProgAt.split_append r6; rw [hL1] at r7
  obtain ⟨s8, r8⟩ := ProgAt.split_append r7; rw [show ([.copy regKiSavePh regOne, .jump L.advBasePC] : HMProg r_B).length = 2 from rfl] at r8
  obtain ⟨s9, r9⟩ := ProgAt.split_append r8; rw [hL2] at r9
  obtain ⟨s10, r10⟩ := ProgAt.split_append r9; rw [hmHdlExit_length] at r10
  obtain ⟨s11, r11⟩ := ProgAt.split_append r10; rw [hL3] at r11
  obtain ⟨s12, r12⟩ := ProgAt.split_append r11; rw [show ([.halt regAPtr regALen] : HMProg r_B).length = 1 from rfl] at r12
  obtain ⟨s13, r13⟩ := ProgAt.split_append r12; rw [show ([.copy regSrcB regOutLen, .jump L.advDispPC] : HMProg r_B).length = 2 from rfl] at r13
  obtain ⟨s14, r14⟩ := ProgAt.split_append r13; rw [hmAdvQHandler_length] at r14
  obtain ⟨s15, s16⟩ := ProgAt.split_append r14; rw [hmAdvHHandler_length] at s16
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩

end ProgramLayout

/-! ## §2. Syntactic 3-Class `CfgQueryBudget` Proof (`hndlMPrim1Prog_queryBound`) -/

section SyntacticQueryBounds

/-- Three-class predicate family on `MPrimGA ℓ Pt + C = (primSpec + sessPrimSpec) + C`:
* `0 ↦ .inl (.inl _)` (`primSpec`)
* `1 ↦ .inl (.inr _)` (`sessPrimSpec`)
* `2 ↦ .inr _` (`C`). -/
@[expose] def clsPredThreeLeft {ι₀ ι₁ ι₂ : Type} : Fin 3 → ((ι₀ ⊕ ι₁) ⊕ ι₂) → Bool
  | ⟨0, _⟩, .inl (.inl _) => true
  | ⟨1, _⟩, .inl (.inr _) => true
  | ⟨2, _⟩, .inr _ => true
  | _, _ => false

private def isProtectedHM {r_B : ℕ} (rg : HMReg r_B) : Bool :=
  rg == regZero || rg == regOne || rg == regCap0 || rg == regCap1 || rg == regCap2

private def hmTgtOK (t : ℕ) : Prop :=
  t = 14 ∨ 32 ≤ t

private theorem hmNotProt_of_val {r_B : ℕ} {rg : HMReg r_B}
    (h0 : rg.val ≠ 0) (h1 : rg.val ≠ 1) (h6 : rg.val ≠ 6) (h7 : rg.val ≠ 7) (h8 : rg.val ≠ 8) :
    (!isProtectedHM rg) = true := by
  have hf : isProtectedHM rg = false := by
    simp [isProtectedHM, regZero, regOne, regCap0, regCap1, regCap2, sysReg, Fin.ext_iff,
      h0, h1, h6, h7, h8]
  rw [hf]; rfl

private theorem hmNotProt_of_beq {r_B : ℕ} {rg : HMReg r_B}
    (h : (rg.val == 0 || rg.val == 1 || rg.val == 6 || rg.val == 7 || rg.val == 8) = false) :
    (!isProtectedHM rg) = true := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact hmNotProt_of_val h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

private theorem hmNotProt_embA1 {r_B : ℕ} (j : Fin r_B) :
    (!isProtectedHM (embA1 (r_R := rChain) j)) = true :=
  have hVal : (embA1 (r_R := rChain) j).val = 22 + rChain + j.val := rfl
  hmNotProt_of_val (by unfold rChain at hVal; omega) (by unfold rChain at hVal; omega)
    (by unfold rChain at hVal; omega) (by unfold rChain at hVal; omega) (by unfold rChain at hVal; omega)

private theorem progAllowed_weaken_hm {r_B : ℕ} {p : HMProg r_B} {tgt₁ tgt₂ : ℕ → Prop}
    (hT : ∀ t, tgt₁ t → tgt₂ t)
    (h : ProgAllowed (fun rg : HMReg r_B => !Computational.Proofs.WordRAM.Link.NativePhaseReloc.isProtectedCapReg rg) tgt₁ p) :
    ProgAllowed (fun rg : HMReg r_B => !isProtectedHM rg) tgt₂ p := fun instr hi => by
  have h1 := h instr hi
  have hReg : ∀ rg : HMReg r_B,
      (!Computational.Proofs.WordRAM.Link.NativePhaseReloc.isProtectedCapReg rg) = true →
      (!isProtectedHM rg) = true := fun rg hrg => by
    have hF : Computational.Proofs.WordRAM.Link.NativePhaseReloc.isProtectedCapReg rg = false := by
      cases hC : Computational.Proofs.WordRAM.Link.NativePhaseReloc.isProtectedCapReg rg <;> simp_all
    simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.isProtectedCapReg,
      decide_eq_false_iff_not, not_or] at hF
    simp [isProtectedHM, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1]
  cases instr with
  | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ => exact hReg d h1
  | store _ _ | halt _ _ => trivial
  | jump t | branch _ t => exact hT t h1
  | query _ _ _ _ | «macro» _ _ _ _ _ => exact h1

local macro "hm_allow" : tactic =>
  `(tactic| (
    simp only [ProgAllowed, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals first | exact hmNotProt_of_beq rfl | exact Or.inr (by omega) | exact Or.inl rfl | trivial))

private theorem hndlMPrim1Prog_tail_allowed {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ∀ pc instr, 32 ≤ pc → p[pc]? = some instr →
      InstrAllowed (fun rg : HMReg r_B => !isProtectedHM rg) hmTgtOK instr := by
  intro p
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hTail : ProgAllowed (fun rg : HMReg r_B => !isProtectedHM rg) hmTgtOK (p.drop 32) := by
    have hEq : p.drop 32 =
        hmDispatchRet L.advMPrimRetPC L.rPhaseRetPC L.rPrimUnshiftPC ++
        (hmAbortCode w ++ (hmBootBody w inWords L.bootBodyPC L.initUnitPC ++
        (hmRQueryHandler w L.dPC L.rQCallPC ++
        (hmRPhaseRet (relocCallDispPC2 L.initUnitPC R.initP)
          (relocCallDispPC2 L.hdlUnitPC R.handleP) (relocCallDispPC2 L.finUnitPC R.finishP) ++
        (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.initUnitPC L.rQCallPC
          L.initExitPC L.abortPC R.initP ++
        ([.copy regKiSavePh regOne, .jump L.advBasePC] ++
        (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.hdlUnitPC L.rQCallPC
          L.hdlExitPC L.abortPC R.handleP ++
        (hmHdlExit w maxAns L.hdlExitPC L.advDispPC ++
        (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize L.finUnitPC L.rQCallPC
          L.finExitPC L.abortPC R.finishP ++
        ([.halt regAPtr regALen] ++ ([.copy regSrcB regOutLen, .jump L.advDispPC] ++
        (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC ++
        (hmAdvHHandler L.finUnitPC ++
        compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx
          regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B))))))))))))) := by
      change (hmBootHeader w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC ++
        (dispatch3Left L.abortPC L.dPC ++ _)).drop 32 = _
      have hL1 : (hmBootHeader (r_B := r_B) w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC).length = 14 :=
        hmBootHeader_length ..
      have hL2 : (dispatch3Left (r_B := r_B) L.abortPC L.dPC).length = 18 := dispatch3Left_length ..
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL1,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL2]; rfl
    rw [hEq]
    have hGe : ∀ t, 32 ≤ t → hmTgtOK t := fun _ ht => Or.inr ht
    have hDisp_ge : L.advBasePC ≤ L.advDispPC := by dsimp only [L, advDispBasePC]; omega
    have hBaseGe : 128 ≤ L.initExitPC ∧ 128 ≤ L.hdlUnitPC ∧ 128 ≤ L.hdlExitPC ∧
        128 ≤ L.finUnitPC ∧ 128 ≤ L.finExitPC ∧ 128 ≤ L.advMPrimRetPC ∧
        128 ≤ L.advQHandlerPC ∧ 128 ≤ L.advHHandlerPC ∧ 128 ≤ L.advBasePC ∧ 128 ≤ L.advDispPC := by
      dsimp only [L] at hDisp_ge ⊢; omega
    have hLconst : L.dPC = 14 ∧ L.abortPC = 35 ∧ L.bootBodyPC = 39 ∧ L.rQCallPC = 55 ∧
        L.rPhaseRetPC = 125 ∧ L.rPrimUnshiftPC = 97 ∧ L.initUnitPC = 128 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hRelocAl : ∀ base ex (q : RAMProgram R.r), 32 ≤ base → 32 ≤ ex →
        ProgAllowed (fun rg : HMReg r_B => !isProtectedHM rg) hmTgtOK
          (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize base L.rQCallPC ex L.abortPC q) :=
      fun base ex q hb hex => progAllowed_weaken_hm (fun _ ht => hGe _ ht)
        (relocCallUnit2_progAllowed (embHM hr₀) regBank (hmBankBase w) bankSize base
          L.rQCallPC ex L.abortPC q (by omega) hex (by omega) (fun _ ht => by omega))
    refine progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
      (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
      (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
      (progAllowed_append ?_ (progAllowed_append ?_ ?_)))))))))))))
    · unfold hmDispatchRet; hm_allow
    · unfold hmAbortCode; hm_allow
    · unfold hmBootBody copyWordsCode Computational.Proofs.WordRAM.Link.TransducerLink2.copyWordsLoop
        zeroWordsCode; hm_allow
    · unfold hmRQueryHandler
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_
      · hm_allow
      · exact progAllowed_weaken_hm (fun _ h => h)
          (wordShiftLeft1Code_progAllowed (L.rQCallPC + 12) (hGe _ (by omega)) (hGe _ (by omega)) (hGe _ (by omega)))
      · hm_allow
      · exact progAllowed_weaken_hm (fun _ h => h)
          (wordShiftRight1PackCode_progAllowed (L.rQCallPC + 44) (hGe _ (by omega)) (hGe _ (by omega)) (hGe _ (by omega)))
      · hm_allow
    · have : 32 ≤ relocCallDispPC2 L.initUnitPC R.initP ∧ 32 ≤ relocCallDispPC2 L.hdlUnitPC R.handleP ∧
          32 ≤ relocCallDispPC2 L.finUnitPC R.finishP := by unfold relocCallDispPC2; omega
      unfold hmRPhaseRet; hm_allow
    · exact hRelocAl _ _ _ (by omega) (by omega)
    · hm_allow
    · exact hRelocAl _ _ _ (by omega) (by omega)
    · unfold hmHdlExit
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · hm_allow
      · unfold hndlAnsCapFallbackCode; hm_allow
      · hm_allow
      · exact progAllowed_weaken_hm (fun _ h => h)
          (wordShiftLeft1Code_progAllowed (L.hdlExitPC + 33) (hGe _ (by omega)) (hGe _ (by omega)) (hGe _ (by omega)))
      · hm_allow
      · unfold concatPackToACode Computational.Proofs.WordRAM.Link.NativePhaseReloc.streamAppendCode; hm_allow
      · hm_allow
    · exact hRelocAl _ _ _ (by omega) (by omega)
    · hm_allow
    · hm_allow
    · unfold hmAdvQHandler
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_
      · hm_allow
      · exact progAllowed_weaken_hm (fun _ h => h)
          (wordShiftRight1PackCode_progAllowed (L.advQHandlerPC + 14) (hGe _ (by omega)) (hGe _ (by omega)) (hGe _ (by omega)))
      · hm_allow
      · unfold kiKindGuardCode; hm_allow
      · unfold ramLoadAtBankCode Computational.Proofs.WordRAM.Link.NativePhaseReloc.streamAppendCode; hm_allow
      · hm_allow
    · unfold hmAdvHHandler boolLoadAtBankCode; hm_allow
    · exact compileAdvUnit_progAllowed (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen
        regAOut regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B
        hmNotProt_embA1 (hmNotProt_of_beq rfl) (hmNotProt_of_beq rfl) (hmNotProt_of_beq rfl)
        (hmNotProt_of_beq rfl) (hmNotProt_of_beq rfl) (hGe _ (by omega)) (hGe _ (by omega))
        (hGe _ (by omega)) (fun _ ht => hGe _ (by omega))
  intro pc instr hpc32 hp
  exact hTail instr (List.mem_of_getElem? (by rw [List.getElem?_drop, show 32 + (pc - 32) = pc by omega]; exact hp))

theorem decode_threeLeft_bits {ι₀ ι₁ ι₂ : Type}
    {S₀ : OracleSpec ι₀} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {q : ((S₀ + S₁) + S₂).Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := ((S₀ + S₁) + S₂).Domain) (unpackWords w mem addr len) = some (q, rem)) :
    match q with
    | .inl (.inl _) => (mem addr).testBit 0 = false ∧ (mem addr).testBit 1 = false
    | .inl (.inr _) => (mem addr).testBit 0 = false ∧ (mem addr).testBit 1 = true
    | .inr _ => (mem addr).testBit 0 = true := by
  have hBit : ∀ (i : ℕ) (hi : i < len) (hiw : i < w),
      (unpackWords w mem addr len)[i]'(by rw [unpackWords_length (by omega)]; exact hi) =
        (mem addr).testBit i := fun i hi hiw => by
    rw [unpackWords_getElem (by omega) mem addr len i hi,
      Nat.div_eq_of_lt hiw, Nat.mod_eq_of_lt hiw, Nat.add_zero]
  obtain ⟨bs, hU⟩ : ∃ bs, unpackWords w mem addr len = bs := ⟨_, rfl⟩
  rw [hU] at hDec
  cases bs with
  | nil => simp [BitCodec.decode] at hDec
  | cons b0 rest =>
      have hLen1 : 1 ≤ len := by
        have := congrArg List.length hU; rw [unpackWords_length (by omega)] at this; simp at this; omega
      have hb0 : (mem addr).testBit 0 = b0 := by
        have := hBit 0 (by omega) (by omega); simp only [hU, List.getElem_cons_zero] at this; exact this.symm
      cases b0
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨q01, r'⟩, hq01, hEq⟩ := hDec
        injection hEq with hq _; subst hq
        cases rest with
        | nil => simp at hq01
        | cons b1 rest' =>
            have hLen2 : 2 ≤ len := by
              have := congrArg List.length hU; rw [unpackWords_length (by omega)] at this; simp at this; omega
            have hb1 : (mem addr).testBit 1 = b1 := by
              have := hBit 1 (by omega) (by omega)
              simp only [hU, List.getElem_cons_succ, List.getElem_cons_zero] at this; exact this.symm
            cases b1 <;>
              (simp only [Option.map_eq_some_iff] at hq01
               obtain ⟨⟨_, _⟩, _, hEq'⟩ := hq01; injection hEq' with hq' _; subst hq'
               exact ⟨hb0, hb1⟩)
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨q2, r'⟩, _, hEq⟩ := hDec
        injection hEq with hq _; subst hq
        exact hb0

private theorem hm_step_next_extract {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ instr, p[c.pc]? = some instr ∧
      RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) := by
  unfold ramStepWithin at h
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h
  · simp only [hp] at h; split_ifs at h with hpre
    · rw [mem_support_bind_iff] at h; obtain ⟨st, hst, hc'⟩ := h
      cases st with
      | next c₁ =>
          dsimp only at hc'; split_ifs at hc'
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hc'
            subst hc'; exact ⟨instr, rfl, hst⟩
          · simp at hc'
      | halt _ _ => dsimp only at hc'; split_ifs at hc' <;> simp at hc'
      | fault => simp at hc'
    · simp at h

theorem testBit_of_and_two_pow (k : ℕ) {x : ℕ} :
    ((x &&& 2 ^ k) = 0 → x.testBit k = false) ∧ ((x &&& 2 ^ k) ≠ 0 → x.testBit k = true) := by
  constructor
  · intro h
    have h1 := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_self] at h1
    simpa using h1
  · intro h
    cases hb : x.testBit k
    · exfalso; apply h; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; simp [hb]
      · simp [hi]
    · rfl

private def hmCapVal (w qPrimR cAdvK qChalR : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => min (qPrimR + cAdvK) (2 ^ w - 1)
  | ⟨1, _⟩ => min cAdvK (2 ^ w - 1)
  | ⟨2, _⟩ => min qChalR (2 ^ w - 1)

private def hmCapReg {r_B : ℕ} : Fin 3 → HMReg r_B
  | ⟨0, _⟩ => regCap0
  | ⟨1, _⟩ => regCap1
  | ⟨2, _⟩ => regCap2

private def hmQPC : Fin 3 → ℕ
  | ⟨0, _⟩ => 30
  | ⟨1, _⟩ => 26
  | ⟨2, _⟩ => 19

private def hmQDispInv {r_B : ℕ} (pc : ℕ) (d : RAMData (linkRegs rChain (r_B + 1))) : Prop :=
  let w0 := d.mem (d.regs regTmp1)
  match pc with
  | 15 => d.regs regCur = w0
  | 16 => d.regs regCur = w0 ∧ d.regs regTmp3 = (d.regs regCur &&& 1)
  | 17 => w0.testBit 0 = true
  | 18 => w0.testBit 0 = true ∧ 0 < d.regs regCap2
  | 19 => w0.testBit 0 = true
  | 21 => d.regs regCur = w0 ∧ w0.testBit 0 = false
  | 22 => d.regs regCur = w0 ∧ w0.testBit 0 = false ∧ d.regs regTmp3 = 2
  | 23 => d.regs regCur = w0 ∧ w0.testBit 0 = false ∧ d.regs regTmp3 = (d.regs regCur &&& 2)
  | 24 => w0.testBit 0 = false ∧ w0.testBit 1 = true
  | 25 => w0.testBit 0 = false ∧ w0.testBit 1 = true ∧ 0 < d.regs regCap1
  | 26 => w0.testBit 0 = false ∧ w0.testBit 1 = true
  | 28 => w0.testBit 0 = false ∧ w0.testBit 1 = false
  | 29 => w0.testBit 0 = false ∧ w0.testBit 1 = false ∧ 0 < d.regs regCap0
  | 30 => w0.testBit 0 = false ∧ w0.testBit 1 = false
  | _ => True

private def hmQInv {r_B : ℕ} (w qPrimR cAdvK qChalR : ℕ) (c : HMCfg r_B) : Prop :=
  (c.pc ≤ 13 →
    (1 ≤ c.pc → c.data.regs regZero = 0) ∧
    (2 ≤ c.pc → c.data.regs regOne = 1) ∧
    (7 ≤ c.pc → c.data.regs regCap0 = hmCapVal w qPrimR cAdvK qChalR 0) ∧
    (8 ≤ c.pc → c.data.regs regCap1 = hmCapVal w qPrimR cAdvK qChalR 1) ∧
    (9 ≤ c.pc → c.data.regs regCap2 = hmCapVal w qPrimR cAdvK qChalR 2)) ∧
  (14 ≤ c.pc →
    c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 ∧ hmQDispInv c.pc c.data)

private def hmQBudget {r_B : ℕ} (w qPrimR cAdvK qChalR : ℕ) (cls : Fin 3) (c : HMCfg r_B) : ℕ :=
  if c.pc ≤ 13 then hmCapVal w qPrimR cAdvK qChalR cls
  else c.data.regs (hmCapReg cls) + if c.pc = hmQPC cls then 1 else 0

private theorem hmSetSelf {r_B : ℕ} (d : RAMData (linkRegs rChain (r_B + 1))) (a : HMReg r_B)
    (v : ℕ) : (d.set a v).regs a = v := by simp [RAMData.set]

private theorem hmSetNe {r_B : ℕ} (d : RAMData (linkRegs rChain (r_B + 1))) (a b : HMReg r_B)
    (v : ℕ) (h : (b.val == a.val) = false) : (d.set a v).regs b = d.regs b := by
  simp [RAMData.set, show b ≠ a from fun hEq => by subst hEq; simp at h]

private theorem hmUpdNe {r_B : ℕ} (f : HMReg r_B → ℕ) (a b : HMReg r_B) (v : ℕ)
    (h : (b.val == a.val) = false) : Function.update f a v b = f b :=
  Function.update_of_ne (fun hEq => by subst hEq; simp at h) v f

private theorem hmCapUpd {r_B : ℕ} (cls : Fin 3) (d : HMReg r_B)
    (h : ((regCap0 (r_R := rChain) (r_A := r_B + 1)).val == d.val ||
          (regCap1 (r_R := rChain) (r_A := r_B + 1)).val == d.val ||
          (regCap2 (r_R := rChain) (r_A := r_B + 1)).val == d.val) = false)
    (f : HMReg r_B → ℕ) (v : ℕ) : Function.update f d v (hmCapReg cls) = f (hmCapReg cls) := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  fin_cases cls
  · exact Function.update_of_ne (fun hEq => h.1.1 (congrArg Fin.val hEq)) v f
  · exact Function.update_of_ne (fun hEq => h.1.2 (congrArg Fin.val hEq)) v f
  · exact Function.update_of_ne (fun hEq => h.2 (congrArg Fin.val hEq)) v f

private theorem hmCapSet {r_B : ℕ} (cls : Fin 3) (data : RAMData (linkRegs rChain (r_B + 1)))
    (d : HMReg r_B)
    (h : ((regCap0 (r_R := rChain) (r_A := r_B + 1)).val == d.val ||
          (regCap1 (r_R := rChain) (r_A := r_B + 1)).val == d.val ||
          (regCap2 (r_R := rChain) (r_A := r_B + 1)).val == d.val) = false)
    (v : ℕ) : (data.set d v).regs (hmCapReg cls) = data.regs (hmCapReg cls) :=
  hmCapUpd cls d h data.regs v

private theorem hmQInv_ge14 {r_B : ℕ} {w qPrimR cAdvK qChalR pc t q : ℕ}
    {d : RAMData (linkRegs rChain (r_B + 1))} {tc : Finset ℕ}
    (h14 : 14 ≤ pc) (hZ : d.regs regZero = 0) (hO : d.regs regOne = 1)
    (hD : hmQDispInv pc d) : hmQInv w qPrimR cAdvK qChalR ⟨pc, d, t, q, tc⟩ :=
  ⟨fun h => by dsimp only at h; omega, fun _ => ⟨hZ, hO, hD⟩⟩

private abbrev hmQStepPost {r_B : ℕ} (w qPrimR cAdvK qChalR : ℕ) (cls : Fin 3)
    (c c' : HMCfg r_B) : Prop :=
  hmQInv w qPrimR cAdvK qChalR c' ∧
  hmQBudget w qPrimR cAdvK qChalR cls c' ≤ hmQBudget w qPrimR cAdvK qChalR cls c ∧
  (c.pc = hmQPC cls →
    hmQBudget w qPrimR cAdvK qChalR cls c' + 1 ≤ hmQBudget w qPrimR cAdvK qChalR cls c)

private theorem hmQueryStep_boot {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {cls : Fin 3} {c c' : HMCfg r_B} {instr : RAMInstr (linkRegs rChain (r_B + 1))}
    (hpc14 : c.pc < 14)
    (hp : (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)[c.pc]? = some instr)
    (hStep : RAMStep.next c' ∈ support (ramStep (spec := MPrimGA ℓ Pt + C) w RAMMacros.none
      (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B) c))
    (hInv : hmQInv w qPrimR cAdvK qChalR c) :
    hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hInstEq : some instr = (hmBootHeader (r_B := r_B) w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC)[c.pc]? := by
    have h := hParts.1 c.pc (by rw [hmBootHeader_length]; exact hpc14)
    rw [Nat.zero_add, hp] at h
    exact h.trans (List.getElem?_eq_getElem (by rw [hmBootHeader_length]; exact hpc14)).symm
  have hBB_eq : L.bootBodyPC = 39 := rfl
  have hBoot := hInv.1 (by omega)
  have hBootConst : ∀ (d : HMReg r_B) (v : ℕ), c.pc ≤ 12 → c'.pc = c.pc + 1 → c'.data = c.data.set d v →
      ((1 ≤ c.pc + 1 → (c.data.set d v).regs regZero = 0) ∧
       (2 ≤ c.pc + 1 → (c.data.set d v).regs regOne = 1) ∧
       (7 ≤ c.pc + 1 → (c.data.set d v).regs regCap0 = hmCapVal w qPrimR cAdvK qChalR 0) ∧
       (8 ≤ c.pc + 1 → (c.data.set d v).regs regCap1 = hmCapVal w qPrimR cAdvK qChalR 1) ∧
       (9 ≤ c.pc + 1 → (c.data.set d v).regs regCap2 = hmCapVal w qPrimR cAdvK qChalR 2)) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := fun d v h12 hpc' hdata h5 =>
    ⟨⟨fun _ => by rw [hpc', hdata]; exact h5, fun h => by omega⟩,
     by dsimp only [hmQBudget]; simp only [show c'.pc ≤ 13 by omega, show c.pc ≤ 13 by omega, ↓reduceIte, le_rfl],
     fun hq => by fin_cases cls <;> dsimp [hmQPC] at hq <;> omega⟩
  by_cases hpc13 : c.pc = 13
  · rw [hpc13] at hInstEq
    dsimp only [hmBootHeader, List.getElem?_cons_zero, List.getElem?_cons_succ] at hInstEq
    injection hInstEq with hIEq; subst hIEq
    simp only [ramStep, hp, hBB_eq, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep; subst hStep
    refine ⟨hmQInv_ge14 (by decide) (hBoot.1 (by omega)) (hBoot.2.1 (by omega)) trivial, ?_,
      fun hq => by fin_cases cls <;> dsimp [hmQPC] at hq <;> omega⟩
    dsimp only [hmQBudget]; simp only [show ¬ 39 ≤ 13 by decide, show c.pc ≤ 13 by omega, ↓reduceIte]
    fin_cases cls <;> (dsimp [hmCapReg, hmQPC]; first | rw [hBoot.2.2.1 (by omega)] | rw [hBoot.2.2.2.1 (by omega)] | rw [hBoot.2.2.2.2 (by omega)])
  · have hpc13' : c.pc < 13 := by omega
    interval_cases hpc : c.pc
    all_goals
      dsimp only [hmBootHeader, List.getElem?_cons_zero, List.getElem?_cons_succ] at hInstEq
      injection hInstEq with hIEq; subst hIEq
      simp only [ramStep, hpc, hp] at hStep
      split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep
      subst hStep
      refine hBootConst _ _ (by omega) rfl rfl ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; first | exact hmSetSelf _ _ _ | exact (hmSetNe _ _ _ _ rfl).trans (hBoot.1 (by omega))
      · intro h; first | exact hmSetSelf _ _ _ | exact (hmSetNe _ _ _ _ rfl).trans (hBoot.2.1 (by omega))
      · intro h; first | exact hmSetSelf _ _ _ | exact (hmSetNe _ _ _ _ rfl).trans (hBoot.2.2.1 (by omega))
      · intro h; first | exact hmSetSelf _ _ _ | exact (hmSetNe _ _ _ _ rfl).trans (hBoot.2.2.2.1 (by omega))
      · intro h; first | exact hmSetSelf _ _ _ | exact (hmSetNe _ _ _ _ rfl).trans (hBoot.2.2.2.2 (by omega))

private theorem hmQueryStep_disp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {cls : Fin 3} {c c' : HMCfg r_B} {instr : RAMInstr (linkRegs rChain (r_B + 1))}
    (h14 : 14 ≤ c.pc) (h32 : c.pc < 32)
    (hp : (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)[c.pc]? = some instr)
    (hStep : RAMStep.next c' ∈ support (ramStep (spec := MPrimGA ℓ Pt + C) w RAMMacros.none
      (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B) c))
    (hInv : hmQInv w qPrimR cAdvK qChalR c) :
    hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hDPC_eq : L.dPC = 14 := rfl; have hAb_eq : L.abortPC = 35 := rfl
  have hInstEq : some instr = (dispatch3Left (r_B := r_B) L.abortPC L.dPC)[c.pc - 14]? := by
    have h := hParts.2.1 (c.pc - 14) (by rw [dispatch3Left_length]; omega)
    rw [hDPC_eq, show 14 + (c.pc - 14) = c.pc by omega, hp] at h
    exact h.trans (List.getElem?_eq_getElem (by rw [dispatch3Left_length]; omega)).symm
  obtain ⟨hZ, hO, hDisp⟩ := hInv.2 h14
  have hNoQ : ∀ pc0, c.pc = pc0 → pc0 ≠ 19 → pc0 ≠ 26 → pc0 ≠ 30 →
      c.pc ≠ hmQPC cls := fun _ hpc h1 h2 h3 => by fin_cases cls <;> dsimp [hmQPC] <;> omega
  have hCapBr : ∀ (arm : Fin 3), c.pc = hmQPC arm - 2 →
      instr = .branch (.eq (hmCapReg arm) regZero) L.abortPC →
      (0 < c.data.regs (hmCapReg arm) → hmQDispInv (c.pc + 1) c.data) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro arm hpc hI hNextD; subst hI
    have hNe : c.pc ≠ hmQPC cls := by fin_cases arm <;> fin_cases cls <;> dsimp [hmQPC] at hpc ⊢ <;> omega
    simp only [ramStep, hp] at hStep
    split_ifs at hStep with hCond <;>
      simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep <;>
      (subst hStep; dsimp only [hmQStepPost, hmQBudget])
    · exact ⟨hmQInv_ge14 (by omega) hZ hO (by rw [hAb_eq]; trivial),
        by fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC, hAb_eq], fun hq => absurd hq hNe⟩
    · simp only [decide_eq_true_eq] at hCond
      exact ⟨hmQInv_ge14 (by omega) hZ hO (hNextD (by omega)),
        by fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC], fun hq => absurd hq hNe⟩
  have hCapSub : ∀ (arm : Fin 3), c.pc = hmQPC arm - 1 →
      instr = .bin .sub (hmCapReg arm) (hmCapReg arm) regOne →
      0 < c.data.regs (hmCapReg arm) →
      hmQDispInv (hmQPC arm) (c.data.set (hmCapReg arm) (c.data.regs (hmCapReg arm) - 1)) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro arm hpc hI hPos hNextD; subst hI
    have hNe : c.pc ≠ hmQPC cls := by fin_cases arm <;> fin_cases cls <;> dsimp [hmQPC] at hpc ⊢ <;> omega
    simp only [ramStep, hp] at hStep
    split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep
    subst hStep; dsimp only [hmQStepPost, hmQBudget]
    have hPC' : c.pc + 1 = hmQPC arm := by fin_cases arm <;> dsimp [hmQPC] at hpc ⊢ <;> omega
    refine ⟨hmQInv_ge14 (by omega)
        (by fin_cases arm <;> exact (hmSetNe _ _ _ _ rfl).trans hZ)
        (by fin_cases arm <;> exact (hmSetNe _ _ _ _ rfl).trans hO)
        (by rw [hPC']; simpa [RAMBinOp.eval, hO] using hNextD), ?_, fun hq => absurd hq hNe⟩
    fin_cases arm <;> fin_cases cls <;>
      simp only [hmCapReg, hmQPC, RAMBinOp.eval, hO, hpc] at hPos ⊢
    all_goals first
      | (rw [hmSetSelf]; simp; omega)
      | (rw [hmSetNe _ _ _ _ rfl]; simp)
  have hQStep : ∀ (arm : Fin 3), c.pc = hmQPC arm → instr = .query regTmp1 regSrcB regTmp2 regOutLen →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro arm hpc hI; subst hI; simp only [ramStep, hp] at hStep
    split_ifs at hStep
    · split at hStep
      · simp at hStep
      · rw [mem_support_bind_iff] at hStep; obtain ⟨_, -, hans⟩ := hStep
        split_ifs at hans <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hans
        subst hans; dsimp only [hmQStepPost, hmQBudget]
        exact ⟨hmQInv_ge14 (by omega) (by dsimp only; exact (hmUpdNe _ _ _ _ rfl).trans hZ)
            (by dsimp only; exact (hmUpdNe _ _ _ _ rfl).trans hO)
            (by fin_cases arm <;> dsimp [hmQPC] at hpc <;> rw [hpc] <;> trivial),
          by rw [hmCapUpd cls _ rfl]; fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC],
          fun hq => by rw [hmCapUpd cls _ rfl]; fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC] at hq ⊢⟩
    · simp at hStep
  have hJumpStep : ∀ (arm : Fin 3), c.pc = hmQPC arm + 1 → instr = .jump (L.dPC + 18) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro arm hpc hI; subst hI
    simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep; subst hStep
    dsimp only [hmQStepPost, hmQBudget]
    exact ⟨hmQInv_ge14 (by omega) hZ hO (by rw [hDPC_eq]; trivial),
      by fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC, hDPC_eq],
      fun hq => by fin_cases arm <;> fin_cases cls <;> simp [hpc, hmQPC] at hq⟩
  have hNonCap : ∀ (d : HMReg r_B) (v : ℕ), c.pc ≠ 19 → c.pc ≠ 26 → c.pc ≠ 30 →
      c.pc + 1 ≠ 19 → c.pc + 1 ≠ 26 → c.pc + 1 ≠ 30 →
      (d = regCur ∨ d = regTmp3) → c'.pc = c.pc + 1 → c'.data = c.data.set d v →
      hmQDispInv (c.pc + 1) (c.data.set d v) → hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro d v h1 h2 h3 h1' h2' h3' hd hpc' hdata hD'
    have hNe := hNoQ c.pc rfl h1 h2 h3
    refine ⟨hmQInv_ge14 (by omega) (by rw [hdata]; rcases hd with rfl | rfl <;> exact (hmSetNe _ _ _ _ rfl).trans hZ)
        (by rw [hdata]; rcases hd with rfl | rfl <;> exact (hmSetNe _ _ _ _ rfl).trans hO) (by rw [hpc', hdata]; exact hD'),
      ?_, fun hq => absurd hq hNe⟩
    dsimp only [hmQBudget]; rw [hpc', hdata]
    have hCapEq : (c.data.set d v).regs (hmCapReg cls) = c.data.regs (hmCapReg cls) := by
      rcases hd with rfl | rfl <;> exact hmCapSet cls _ _ rfl v
    rw [hCapEq]
    fin_cases cls <;> simp [hmQPC, show ¬ c.pc ≤ 13 by omega, show ¬ c.pc + 1 ≤ 13 by omega,
      h1, h2, h3, h1', h2', h3']
  interval_cases hpc : c.pc
  all_goals
    dsimp only [dispatch3Left, Nat.sub_self, Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hInstEq
    injection hInstEq with hIEq
  · subst hIEq; simp only [ramStep, hpc, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep; subst hStep
    exact hNonCap regCur _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) rfl rfl
      (by dsimp only [hmQDispInv]; rw [hmSetSelf, hmSetNe _ _ _ _ rfl]; rfl)
  · subst hIEq; simp only [ramStep, hpc, hp] at hStep
    split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep; subst hStep
    dsimp only [hmQDispInv] at hDisp
    exact hNonCap regTmp3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) rfl rfl
      (by dsimp only [hmQDispInv]; exact ⟨by rw [hmSetNe _ _ _ _ rfl, hmSetNe _ _ _ _ rfl]; exact hDisp,
        by rw [hmSetSelf, hmSetNe _ _ _ _ rfl]; simp [RAMBinOp.eval, hO]⟩)
  · subst hIEq; obtain ⟨hCur, hT3⟩ := hDisp; simp only [ramStep, hpc, hp] at hStep
    split_ifs at hStep with hCond <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep <;>
      (subst hStep; simp only [decide_eq_true_eq] at hCond; dsimp only [hmQStepPost, hmQBudget])
    · exact ⟨hmQInv_ge14 (by omega) hZ hO (by rw [hDPC_eq]; exact ⟨hCur, (testBit_of_and_two_pow 0).1 (by simpa [hCur, hT3, hZ] using hCond)⟩),
        by fin_cases cls <;> simp [hpc, hmQPC, hDPC_eq], fun hq => by fin_cases cls <;> simp [hpc, hmQPC] at hq⟩
    · exact ⟨hmQInv_ge14 (by omega) hZ hO ((testBit_of_and_two_pow 0).2 (by simpa [hCur, hT3, hZ] using hCond)),
        by fin_cases cls <;> simp [hpc, hmQPC], fun hq => by fin_cases cls <;> simp [hpc, hmQPC] at hq⟩
  · exact hCapBr 2 rfl hIEq (fun hPos => ⟨hDisp, hPos⟩)
  · exact hCapSub 2 rfl hIEq hDisp.2 (by dsimp only [hmQPC, hmCapReg, hmQDispInv]; rw [hmSetNe _ _ _ _ rfl]; exact hDisp.1)
  · exact hQStep 2 rfl hIEq
  · exact hJumpStep 2 rfl hIEq
  · subst hIEq; obtain ⟨hCur, hb0⟩ := hDisp; simp only [ramStep, hpc, hp] at hStep
    split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep; subst hStep
    exact hNonCap regTmp3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) rfl rfl
      (by dsimp only [hmQDispInv]; exact ⟨by rw [hmSetNe _ _ _ _ rfl, hmSetNe _ _ _ _ rfl]; exact hCur,
        by rw [hmSetNe _ _ _ _ rfl]; exact hb0, hmSetSelf _ _ _⟩)
  · subst hIEq; obtain ⟨hCur, hb0, hT3⟩ := hDisp; simp only [ramStep, hpc, hp] at hStep
    split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep; subst hStep
    exact hNonCap regTmp3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) rfl rfl
      (by dsimp only [hmQDispInv]; exact ⟨by rw [hmSetNe _ _ _ _ rfl, hmSetNe _ _ _ _ rfl]; exact hCur,
        by rw [hmSetNe _ _ _ _ rfl]; exact hb0, by rw [hmSetSelf, hmSetNe _ _ _ _ rfl]; simp [RAMBinOp.eval, hT3]⟩)
  · subst hIEq; obtain ⟨hCur, hb0, hT3⟩ := hDisp; simp only [ramStep, hpc, hp] at hStep
    split_ifs at hStep with hCond <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep <;>
      (subst hStep; simp only [decide_eq_true_eq] at hCond; dsimp only [hmQStepPost, hmQBudget])
    · exact ⟨hmQInv_ge14 (by omega) hZ hO (by rw [hDPC_eq]; exact ⟨hb0, (testBit_of_and_two_pow 1).1 (by simpa [hCur, hT3, hZ] using hCond)⟩),
        by fin_cases cls <;> simp [hpc, hmQPC, hDPC_eq], fun hq => by fin_cases cls <;> simp [hpc, hmQPC] at hq⟩
    · exact ⟨hmQInv_ge14 (by omega) hZ hO ⟨hb0, (testBit_of_and_two_pow 1).2 (by simpa [hCur, hT3, hZ] using hCond)⟩,
        by fin_cases cls <;> simp [hpc, hmQPC], fun hq => by fin_cases cls <;> simp [hpc, hmQPC] at hq⟩
  · exact hCapBr 1 rfl hIEq (fun hPos => ⟨hDisp.1, hDisp.2, hPos⟩)
  · exact hCapSub 1 rfl hIEq hDisp.2.2
      (by dsimp only [hmQPC, hmCapReg, hmQDispInv]; exact ⟨by rw [hmSetNe _ _ _ _ rfl]; exact hDisp.1, by rw [hmSetNe _ _ _ _ rfl]; exact hDisp.2.1⟩)
  · exact hQStep 1 rfl hIEq
  · exact hJumpStep 1 rfl hIEq
  · exact hCapBr 0 rfl hIEq (fun hPos => ⟨hDisp.1, hDisp.2, hPos⟩)
  · exact hCapSub 0 rfl hIEq hDisp.2.2
      (by dsimp only [hmQPC, hmCapReg, hmQDispInv]; exact ⟨by rw [hmSetNe _ _ _ _ rfl]; exact hDisp.1, by rw [hmSetNe _ _ _ _ rfl]; exact hDisp.2.1⟩)
  · exact hQStep 0 rfl hIEq
  · exact hJumpStep 0 rfl hIEq

private theorem hmQueryStep_tail {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {cls : Fin 3} {c c' : HMCfg r_B} {instr : RAMInstr (linkRegs rChain (r_B + 1))}
    (h32 : 32 ≤ c.pc)
    (hp : (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)[c.pc]? = some instr)
    (hStep : RAMStep.next c' ∈ support (ramStep (spec := MPrimGA ℓ Pt + C) w RAMMacros.none
      (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B) c))
    (hInv : hmQInv w qPrimR cAdvK qChalR c) :
    hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
  have hAl := hndlMPrim1Prog_tail_allowed w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel
    cnt0 cnt1 R hr₀ p_B c.pc instr h32 hp
  obtain ⟨hZ, hO, _⟩ := hInv.2 (by omega)
  have hPCNotQ : c.pc ≠ hmQPC cls := by fin_cases cls <;> dsimp [hmQPC] <;> omega
  have hFinish : ∀ (pc' : ℕ), hmTgtOK pc' → c'.pc = pc' → c'.data.regs regZero = 0 →
      c'.data.regs regOne = 1 → c'.data.regs (hmCapReg cls) = c.data.regs (hmCapReg cls) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := fun pc' hT hpc' hZ' hO' hCap' => by
    have hGe14 : 14 ≤ pc' := by rcases hT with rfl | h <;> omega
    have hNeQ : pc' ≠ hmQPC cls := by rcases hT with rfl | h <;> fin_cases cls <;> dsimp [hmQPC] <;> omega
    have hD' : hmQDispInv c'.pc c'.data := by
      rw [hpc']; rcases hT with rfl | ht
      · trivial
      · dsimp only [hmQDispInv]; split <;> first | omega | trivial
    exact ⟨⟨fun h => by omega, fun _ => ⟨hZ', hO', hD'⟩⟩,
      by dsimp only [hmQBudget]; simp [show ¬ c'.pc ≤ 13 by omega, show ¬ c.pc ≤ 13 by omega, hpc' ▸ hNeQ, hPCNotQ, hCap'],
      fun hq => absurd hq hPCNotQ⟩
  have hSetFinish : ∀ (d : HMReg r_B) (v : ℕ), (!isProtectedHM d) = true →
      c'.pc = c.pc + 1 → c'.data = c.data.set d v → hmQStepPost w qPrimR cAdvK qChalR cls c c' := by
    intro d v hd hpc' hdata
    have hF : isProtectedHM d = false := by cases hC : isProtectedHM d <;> simp_all
    simp only [isProtectedHM, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hF
    refine hFinish (c.pc + 1) (Or.inr (by omega)) hpc' (by rw [hdata]; simp [RAMData.set, hF.1.1.1.1.symm, hZ])
      (by rw [hdata]; simp [RAMData.set, hF.1.1.1.2.symm, hO]) ?_
    rw [hdata]; fin_cases cls <;> simp [hmCapReg, RAMData.set, hF.1.1.2.symm, hF.1.2.symm, hF.2.symm]
  cases instr with
  | const d _ | bin _ d _ _ =>
      simp only [ramStep, hp] at hStep
      split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hStep
      subst hStep; exact hSetFinish d _ hAl rfl rfl
  | copy d _ | load d _ =>
      simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep
      subst hStep; exact hSetFinish d _ hAl rfl rfl
  | store _ _ =>
      simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep
      subst hStep; exact hFinish (c.pc + 1) (Or.inr (by omega)) rfl hZ hO rfl
  | jump t =>
      simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep
      subst hStep; exact hFinish t hAl rfl hZ hO rfl
  | branch _ t =>
      simp only [ramStep, hp] at hStep
      split_ifs at hStep <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hStep <;> subst hStep
      · exact hFinish t hAl rfl hZ hO rfl
      · exact hFinish (c.pc + 1) (Or.inr (by omega)) rfl hZ hO rfl
  | rand d _ =>
      simp only [ramStep, hp, mem_support_bind_iff] at hStep; obtain ⟨_, -, hv⟩ := hStep
      split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hv
      subst hv; exact hSetFinish d _ hAl rfl rfl
  | halt _ _ => simp only [ramStep, hp] at hStep; split_ifs at hStep <;> simp at hStep
  | query _ _ _ _ => exact False.elim hAl
  | «macro» _ _ _ _ _ => simp only [ramStep, hp, RAMMacros.none] at hStep; simp at hStep

/-- **Syntactic 3-class query bound for `hndlMPrim1Prog`** over `MPrimGA ℓ Pt + C`:
* Class `0` (`primSpec`): `≤ qPrimR + cAdvK`
* Class `1` (`sessPrimSpec ℓ Pt`): `≤ cAdvK`
* Class `2` (`C`): `≤ qChalR`. -/
theorem hndlMPrim1Prog_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_B : ℕ} (w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 T : ℕ)
    (hw : 2 ≤ w) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B)
    (cls : Fin 3) (dOut : Out) (x : In) :
    IsQueryBoundP
      (evalOracleRAM (spec := MPrimGA ℓ Pt + C) w RAMMacros.none
        (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B)
        dOut T x)
      (fun t => liftPred (clsPredThreeLeft cls) t = true)
      ((![qPrimR + cAdvK, cAdvK, qChalR] : Fin 3 → ℕ) cls) := by
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hTail := hndlMPrim1Prog_tail_allowed w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hDPC_eq : L.dPC = 14 := rfl
  have hStepInvAndB : ∀ {c c' : HMCfg r_B}, hmQInv w qPrimR cAdvK qChalR c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + C) w RAMMacros.none T p c) →
      hmQStepPost w qPrimR cAdvK qChalR cls c c' := fun {c c'} hInv hNext => by
    obtain ⟨_, hp, hStep⟩ := hm_step_next_extract hNext
    by_cases hpc14 : c.pc < 14
    · exact hmQueryStep_boot hpc14 hp hStep hInv
    · by_cases hpc32 : c.pc < 32
      · exact hmQueryStep_disp (by omega) hpc32 hp hStep hInv
      · exact hmQueryStep_tail (by omega) hp hStep hInv
  have hCfgB : CfgQueryBudget (MPrimGA ℓ Pt + C) w p T (clsPredThreeLeft cls)
      (hmQInv w qPrimR cAdvK qChalR) (hmQBudget w qPrimR cAdvK qChalR cls) :=
    { inv_next := fun hInv hNext => (hStepInvAndB hInv hNext).1
      budget_mono := fun hInv hNext => (hStepInvAndB hInv hNext).2.1
      query_dec := fun {c ptr len outR outLen q rem} hInv hp _ _ hDec hP => by
        have hBits := decode_threeLeft_bits hw hDec
        by_cases hpc14 : c.pc < 14
        · have hI : some (.query ptr len outR outLen) =
              (hmBootHeader (r_B := r_B) w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC)[c.pc]? := by
            have h := hParts.1 c.pc (by rw [hmBootHeader_length]; exact hpc14)
            rw [Nat.zero_add, hp] at h
            exact h.trans (List.getElem?_eq_getElem (by rw [hmBootHeader_length]; exact hpc14)).symm
          interval_cases hpc : c.pc <;>
            (dsimp only [hmBootHeader, List.getElem?_cons_zero, List.getElem?_cons_succ] at hI; cases hI)
        · by_cases hpc32 : c.pc < 32
          · have hI : some (.query ptr len outR outLen) = (dispatch3Left (r_B := r_B) L.abortPC L.dPC)[c.pc - 14]? := by
              have h := hParts.2.1 (c.pc - 14) (by rw [dispatch3Left_length]; omega)
              rw [hDPC_eq, show 14 + (c.pc - 14) = c.pc by omega, hp] at h
              exact h.trans (List.getElem?_eq_getElem (by rw [dispatch3Left_length]; omega)).symm
            have hDisp := (hInv.2 (by omega)).2.2
            have h14 : 14 ≤ c.pc := by omega
            interval_cases hpc : c.pc
            all_goals
              dsimp only [dispatch3Left, Nat.sub_self, Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hI
              try cases hI
            all_goals
              dsimp only [hmQDispInv] at hDisp
              have hClsEq : c.pc = hmQPC cls := by
                fin_cases cls <;> rcases q with (_ | _) | _ <;> simp_all [clsPredThreeLeft, hmQPC]
              refine ⟨by dsimp only [hmQBudget]; rw [ite_eq_right_iff.2 (fun h => by omega),
                    ite_eq_left_iff.2 (fun h => absurd hClsEq h)]; omega,
                fun hNext => (hStepInvAndB hInv hNext).2.2 hClsEq⟩
          · exact False.elim (hTail c.pc _ (by omega) hp) }
  have hQ0 := isQueryBoundP_evalOracleRAM_of_cfgBudget (spec := MPrimGA ℓ Pt + C)
    (P := clsPredThreeLeft cls) (Inv := hmQInv w qPrimR cAdvK qChalR)
    (B := hmQBudget w qPrimR cAdvK qChalR cls) (cap := hmCapVal w qPrimR cAdvK qChalR cls)
    (dOut := dOut) (x := x) hCfgB (fun c₀ hc₀ => by
      have hpc0 : c₀.pc = 0 := by
        unfold MainSecurity.ramLoad at hc₀; dsimp at hc₀; split_ifs at hc₀; cases hc₀; rfl
      exact ⟨⟨fun _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega⟩, fun h => by omega⟩,
        by dsimp only [hmQBudget]; simp [hpc0]⟩)
  refine isQueryBoundP_mono_nat hQ0 (by fin_cases cls <;> simp [hmCapVal])

end SyntacticQueryBounds

/-! ## §3. Tight Description-Bit Certificate & `ramProgramBits` Bound -/

section BitBounds

/-- Tight low-PC `relocCallUnit2` description-bit certificate for a compiled 1-stage transducer `R`
(`r = numRegs`, `0` macros, all PCs `< 2 ^ 35`, total `relocCallUnit2` + raw bits `≤ D_tight`). -/
@[expose] def HndlMPrimCert1 (D_tight : ℕ) (R : OracleRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ L1 L2 L3 W_sum Q_cnt H_cnt,
    RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R ∧
    15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧
    2 * (L1 + L2 + L3) + 17 * Q_cnt + 5 * H_cnt + 500 < 2 ^ 35 ∧
    (max 52 (29 + nfbN₀) + 136) * (L1 + L2 + L3) + W_sum +
      2431 * Q_cnt + 783 * H_cnt + 588 ≤ D_tight

private theorem raw_ramInstrBits_sum_le {r N₀ : ℕ} (hr : r ≤ 20) (hN₀ : 15 ≤ N₀) :
    ∀ p : RAMProgram r, countMacro p = 0 →
      (p.map ramInstrBits).sum ≤ max 52 (29 + natFieldBits N₀) * p.length + wideSum N₀ p
  | [], _ => by simp [wideSum]
  | instr :: rest, hM => by
      have hReg : ∀ i : Fin r, natFieldBits i.val ≤ 12 := fun i =>
        le_trans (natFieldBits_le_of_lt_pow (show i.val < 2 ^ 5 by have := i.isLt; omega)) (by decide)
      have hM0 : countMacro rest = 0 := by cases instr <;> simp [countMacro] at hM ⊢ <;> omega
      have ih := raw_ramInstrBits_sum_le hr hN₀ rest hM0
      simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.mul_succ]
      cases instr with
      | const d v =>
          have := hReg d
          by_cases h : max d.val v ≤ N₀
          · have := natFieldBits_mono (le_trans (le_max_right d.val v) h)
            simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
          · have := natFieldBits_mono (le_max_right d.val v)
            simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
      | copy d s | load d s | store d s | rand d s | halt d s =>
          have := hReg d; have := hReg s; simp only [ramInstrBits, wideBits]; omega
      | bin _ d i1 i2 =>
          have := hReg d; have := hReg i1; have := hReg i2; simp only [ramInstrBits, wideBits]; omega
      | jump t =>
          by_cases h : t ≤ N₀
          · have := natFieldBits_mono h
            simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
          · simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
      | branch cnd t =>
          cases cnd with | eq i1 i2 | lt i1 i2 =>
            have := hReg i1; have := hReg i2
            by_cases h : max i1.val (max i2.val t) ≤ N₀
            · have := natFieldBits_mono (le_trans (le_trans (le_max_right i2.val t) (le_max_right i1.val _)) h)
              simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
            · have := natFieldBits_mono (le_trans (le_max_right i2.val t) (le_max_right i1.val _))
              simp only [ramInstrBits, wideBits, Computational.Proofs.WordRAM.Compile.CodeSize.fmax, h, ↓reduceIte]; omega
      | query a b c d =>
          have := hReg a; have := hReg b; have := hReg c; have := hReg d; simp only [ramInstrBits, wideBits]; omega
      | «macro» _ _ _ _ _ => simp [countMacro] at hM

private theorem advQuerySites_eq_countQuery {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = countQuery p
  | _, [] => rfl
  | pc, instr :: rest => by cases instr <;> simp [advQuerySitesAux, countQuery, advQuerySites_eq_countQuery (pc + 1) rest]

private theorem advHaltSites_eq_countHalt {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = countHalt p
  | _, [] => rfl
  | pc, instr :: rest => by cases instr <;> simp [advHaltSitesAux, countHalt, advHaltSites_eq_countHalt (pc + 1) rest]

private theorem instrBits_le_of_const_lt {r_B : ℕ} (instr : RAMInstr (linkRegs rChain (r_B + 1)))
    (hSmallReg : match instr with
      | .const d _ => RegSmall d = true
      | .copy d s | .load d s | .store d s | .rand d s | .halt d s => RegSmall d = true ∧ RegSmall s = true
      | .bin _ d i j => RegSmall d = true ∧ RegSmall i = true ∧ RegSmall j = true
      | .branch (.eq i j) _ | .branch (.lt i j) _ => RegSmall i = true ∧ RegSmall j = true
      | .query a b c d => RegSmall a = true ∧ RegSmall b = true ∧ RegSmall c = true ∧ RegSmall d = true
      | _ => True)
    (hConst : match instr with
      | .const _ v => v < 2 ^ 198 | .jump t | .branch _ t => t < 2 ^ 198 | .macro _ _ _ _ _ => False | _ => True) :
    ramInstrBits instr ≤ 460 := by
  have h198 : ∀ v < 2 ^ 198, natFieldBits v ≤ 398 := fun _ hv => le_trans (natFieldBits_le_of_lt_pow hv) (by decide)
  cases instr with
  | const d v => have := natFieldBits_of_regSmall hSmallReg; have := h198 v hConst; simp only [ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s | halt d s =>
      have := natFieldBits_of_regSmall hSmallReg.1; have := natFieldBits_of_regSmall hSmallReg.2; simp only [ramInstrBits]; omega
  | bin _ d i j =>
      have := natFieldBits_of_regSmall hSmallReg.1; have := natFieldBits_of_regSmall hSmallReg.2.1
      have := natFieldBits_of_regSmall hSmallReg.2.2; simp only [ramInstrBits]; omega
  | jump t => have := h198 t hConst; simp only [ramInstrBits]; omega
  | branch cnd t =>
      have := h198 t hConst
      cases cnd with | eq i j | lt i j =>
        have := natFieldBits_of_regSmall hSmallReg.1; have := natFieldBits_of_regSmall hSmallReg.2; simp only [ramInstrBits]; omega
  | query a b c d =>
      have := natFieldBits_of_regSmall hSmallReg.1; have := natFieldBits_of_regSmall hSmallReg.2.1
      have := natFieldBits_of_regSmall hSmallReg.2.2.1; have := natFieldBits_of_regSmall hSmallReg.2.2.2; simp only [ramInstrBits]; omega
  | «macro» _ _ _ _ _ => exact False.elim hConst

private theorem sum_bits_le_460_mul_len {r_B : ℕ} :
    ∀ xs : HMProg r_B, (∀ instr ∈ xs, ramInstrBits instr ≤ 460) → (xs.map ramInstrBits).sum ≤ 460 * xs.length
  | [], _ => by simp
  | hd :: tl, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have := h hd (by simp); have := sum_bits_le_460_mul_len tl (fun i hi => h i (by simp [hi])); omega

local macro "hm_bits_460" : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq]
    repeat' apply And.intro
    all_goals
      refine instrBits_le_of_const_lt _ ?_ ?_
      · repeat' apply And.intro
        all_goals first | exact True.intro | exact regSmall_sys _ | exact regSmall_fR_chain _
      · first | exact True.intro | exact lt_of_le_of_lt (Nat.min_le_right _ _) (by omega) | omega))

private theorem relocCallDispPC2_le_end {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A)) (bankBase bankSize basePC qCallPC ex faultPC : ℕ) (p : RAMProgram r₀) :
    relocCallDispPC2 basePC p ≤
      basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC ex faultPC p).length := by
  dsimp only [relocCallUnit2, relocCallDispPC2]
  simp only [List.length_append,
    Computational.Proofs.WordRAM.Link.RelocCallUnit2.compileCallBodyAux2_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallQStubsAux_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallHStubsAux_length]
  omega

/-- **Tight description-bit bound for `hndlMPrim1Prog`** (`≤ pqxdhDescH D_tight D_B`). -/
theorem hndlMPrim1Prog_ramProgramBits_le {r_B : ℕ} {w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 D_tight D_B : ℕ}
    (hw : RAMWordWindow w) (hBankSz : bankSize < 2 ^ w) (hInW : inWords + 1 < 2 ^ w)
    (hMaxAns : maxAns < 2 ^ w) (hD_B : Fits w D_B)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20)
    (hCert : HndlMPrimCert1 D_tight R)
    (p_B : RAMProgram r_B) (hBitsB : ramProgramBits p_B ≤ D_B) :
    ramProgramBits (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
        R hr₀ p_B) + 1 ≤
      pqxdhDescH D_tight D_B := by
  obtain ⟨N₀, nfbN₀, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hLen35, hDT⟩ := hCert
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw.2
  have hPowSub : 16 * bankSz w = 2 ^ w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by have := hw.1; omega]
  have hBases192 : hmBankBase w < 2 ^ 192 ∧ hmStageBase w < 2 ^ 192 ∧ hmPrimBufBase w < 2 ^ 192 ∧
      hmDfltBase w < 2 ^ 192 ∧ hmAbortOutBase w < 2 ^ 192 := by
    unfold hmBankBase hmStageBase hmPrimBufBase hmDfltBase hmAbortOutBase
    have := Nat.two_pow_pos (w - 4); unfold bankSz at *; omega
  have hUnitLen : ∀ base (q : RAMProgram R.r),
      (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base 55 0 35 q).length ≤
        2 * q.length + 17 * countQuery q + 5 * countHalt q + 2 := fun base q => by
    simpa [advQuerySites_eq_countQuery, advHaltSites_eq_countHalt] using
      relocCallUnit2_length_le (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base 55 0 35 q
  have hU1 := hUnitLen 128 R.initP; have hU2 := hUnitLen L.hdlUnitPC R.handleP; have hU3 := hUnitLen L.finUnitPC R.finishP
  have hRawL1 := hRaw.len1_le; have hRawL2 := hRaw.len2_le; have hRawL3 := hRaw.len3_le
  have hRawQ := hRaw.qrys_le; have hRawH := hRaw.hlts_le
  have hAdvBase35 : L.advBasePC < 2 ^ 35 := by dsimp only [L] at hU1 hU2 hU3 ⊢; omega
  have hLenB_le_bits : p_B.length ≤ (p_B.map ramInstrBits).sum := by
    clear * -; induction p_B with
    | nil => simp
    | cons hd tl ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hBitsSumB : (p_B.map ramInstrBits).sum ≤ D_B := by unfold ramProgramBits at hBitsB; omega
  have hAdvUnitLen : (compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B).length ≤
      15 * p_B.length + 2 := by
    have := compileAdvUnit_length_le (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B
    have := advQuerySitesAux_len_le 0 p_B; have := advHaltSitesAux_len_le 0 p_B; omega
  have hAdvEnd198 : L.advBasePC + (compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen
      regAOut regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B).length ≤
      2 ^ 198 := by unfold Fits at hD_B; omega
  have hAdvDisp198 : L.advDispPC < 2 ^ 198 := by
    have := advQuerySitesAux_len_le 0 p_B; have := advHaltSitesAux_len_le 0 p_B
    have hDispEq : L.advDispPC = advDispBasePC L.advBasePC p_B := rfl
    unfold advDispBasePC at hDispEq; unfold Fits at hD_B; omega
  have hImmBank : natFieldBits (hmBankBase w) ≤ 386 := le_trans (natFieldBits_le_of_lt_pow hBases192.1) (by decide)
  have hImmSz : natFieldBits bankSize ≤ 386 := le_trans (natFieldBits_le_of_lt_pow (lt_of_lt_of_le hBankSz hPow192)) (by decide)
  have hPC82 : ∀ t < 2 ^ 35, natFieldBits t ≤ 82 := fun _ ht =>
    le_trans (natFieldBits_le_of_lt_pow (lt_trans ht (by decide : 2 ^ 35 < 2 ^ 40))) (by decide)
  have hRelocBound : ∀ base ex (q : RAMProgram R.r),
      base + (relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base 55 0 35 q).length < 2 ^ 35 →
      ex < 2 ^ 35 →
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base L.rQCallPC ex L.abortPC q).map
          ramInstrBits).sum ≤
        (q.map ramInstrBits).sum + 136 * q.length + 2431 * countQuery q + 783 * countHalt q + 196 := fun base ex q hEnd hEx => by
    have hEq := relocCallUnit2_length_indep (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base L.rQCallPC ex 0 L.abortPC q
    have h := relocCallUnit2_instrSum_le_param (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize base
      L.rQCallPC ex L.abortPC 386 82 (2 ^ 35) q (fun _ => regSmall_fR_chain _) (regSmall_sys (by decide))
      hImmBank hImmSz (by rw [hEq]; exact le_of_lt hEnd) (hPC82 _ (by dsimp [L]; omega)) (hPC82 _ hEx)
      (hPC82 _ (by dsimp [L]; omega)) hPC82
    rwa [advQuerySites_eq_countQuery, advHaltSites_eq_countHalt, show max 136 (51 + 82) = 136 by decide] at h
  have hReloc1 := hRelocBound L.initUnitPC L.initExitPC R.initP (by dsimp [L] at hAdvBase35 ⊢; omega) (by dsimp [L] at hAdvBase35 ⊢; omega)
  have hReloc2 := hRelocBound L.hdlUnitPC L.hdlExitPC R.handleP (by dsimp [L] at hAdvBase35 ⊢; omega) (by dsimp [L] at hAdvBase35 ⊢; omega)
  have hReloc3 := hRelocBound L.finUnitPC L.finExitPC R.finishP (by dsimp [L] at hAdvBase35 ⊢; omega) (by dsimp [L] at hAdvBase35 ⊢; omega)
  have hRawBits : (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ max 52 (29 + nfbN₀) * (L1 + L2 + L3) + W_sum := by
    have hM := hRaw.macs_le; have hW := hRaw.wide_le
    have := raw_ramInstrBits_sum_le hr₀ hN₀ R.initP (by omega)
    have := raw_ramInstrBits_sum_le hr₀ hN₀ R.handleP (by omega)
    have := raw_ramInstrBits_sum_le hr₀ hN₀ R.finishP (by omega)
    have hMax : max 52 (29 + natFieldBits N₀) ≤ max 52 (29 + nfbN₀) :=
      Nat.max_le.2 ⟨Nat.le_max_left _ _, le_trans (Nat.add_le_add_left hnfb 29) (Nat.le_max_right _ _)⟩
    have hMul := Nat.mul_le_mul hMax (show R.initP.length + R.handleP.length + R.finishP.length ≤ L1 + L2 + L3 by omega)
    rw [Nat.mul_add, Nat.mul_add] at hMul; omega
  have hAdvBits : ((compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B).map
      ramInstrBits).sum ≤ 512 * (p_B.map ramInstrBits).sum + 456 :=
    compileAdvUnit_instrSum_le_gen (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC 198 p_B le_rfl
      (by simp [regAPtr, regALen, regAOut, regRetIdx, regTmp1, regSrcB, sysReg])
      (fun j => (natFieldBits_add_2198_le j.val).trans (by omega))
      hAdvEnd198 (by dsimp [L] at hAdvBase35 ⊢; omega) (by dsimp [L] at hAdvBase35 ⊢; omega)
      (by dsimp [L] at hAdvBase35 ⊢; omega)
  let glueSeg : HMProg r_B :=
    hmBootHeader w bankSize qPrimR cAdvK qChalR qFuel cnt0 cnt1 L.bootBodyPC ++
    (dispatch3Left L.abortPC L.dPC ++ (hmDispatchRet L.advMPrimRetPC L.rPhaseRetPC L.rPrimUnshiftPC ++
    (hmAbortCode w ++ (hmBootBody w inWords L.bootBodyPC L.initUnitPC ++
    (hmRQueryHandler w L.dPC L.rQCallPC ++
    (hmRPhaseRet (relocCallDispPC2 L.initUnitPC R.initP)
      (relocCallDispPC2 L.hdlUnitPC R.handleP) (relocCallDispPC2 L.finUnitPC R.finishP) ++
    ([.copy regKiSavePh regOne, .jump L.advBasePC] ++ (hmHdlExit w maxAns L.hdlExitPC L.advDispPC ++
    ([.halt regAPtr regALen] ++ ([.copy regSrcB regOutLen, .jump L.advDispPC] ++
    (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC ++ hmAdvHHandler L.finUnitPC)))))))))))
  have hGlueSum : (glueSeg.map ramInstrBits).sum ≤ 460 * 327 := by
    have hD1 := lt_of_le_of_lt (relocCallDispPC2_le_end (r_A := r_B + 1) (embHM hr₀) regBank
      (hmBankBase w) bankSize L.initUnitPC 55 0 35 R.initP) (by dsimp [L] at hAdvBase35 ⊢; omega : _ < 2 ^ 198)
    have hD2 := lt_of_le_of_lt (relocCallDispPC2_le_end (r_A := r_B + 1) (embHM hr₀) regBank
      (hmBankBase w) bankSize L.hdlUnitPC 55 0 35 R.handleP) (by dsimp [L] at hAdvBase35 ⊢; omega : _ < 2 ^ 198)
    have hD3 := lt_of_le_of_lt (relocCallDispPC2_le_end (r_A := r_B + 1) (embHM hr₀) regBank
      (hmBankBase w) bankSize L.finUnitPC 55 0 35 R.finishP) (by dsimp [L] at hAdvBase35 ⊢; omega : _ < 2 ^ 198)
    have hPcsLt : L.dPC < 2 ^ 35 ∧ L.abortPC < 2 ^ 35 ∧ L.bootBodyPC < 2 ^ 35 ∧ L.rQCallPC < 2 ^ 35 ∧
        L.rPhaseRetPC < 2 ^ 35 ∧ L.rPrimUnshiftPC < 2 ^ 35 ∧ L.initUnitPC < 2 ^ 35 ∧ L.hdlUnitPC < 2 ^ 35 ∧
        L.hdlExitPC < 2 ^ 35 ∧ L.finUnitPC < 2 ^ 35 ∧ L.advMPrimRetPC < 2 ^ 35 ∧ L.advQHandlerPC < 2 ^ 35 ∧
        L.advBasePC < 2 ^ 35 := by dsimp [L] at hAdvBase35 ⊢; omega
    have hGlueLen : glueSeg.length = 327 := by
      dsimp only [glueSeg]
      simp only [List.length_append, hmBootHeader_length, dispatch3Left_length, hmDispatchRet_length,
        hmAbortCode_length, hmBootBody_length, hmRQueryHandler_length, hmRPhaseRet_length,
        hmHdlExit_length, hmAdvQHandler_length, hmAdvHHandler_length, List.length_cons, List.length_nil]
    have hMax192 : maxAns < 2 ^ 192 := lt_of_lt_of_le hMaxAns hPow192
    have hW192 := hw.2
    rw [← hGlueLen]; refine sum_bits_le_460_mul_len glueSeg ?_
    have hApp : ∀ {xs ys : HMProg r_B}, (∀ i ∈ xs, ramInstrBits i ≤ 460) →
        (∀ i ∈ ys, ramInstrBits i ≤ 460) → ∀ i ∈ xs ++ ys, ramInstrBits i ≤ 460 := fun h1 h2 i hi =>
      (List.mem_append.1 hi).elim (h1 i) (h2 i)
    dsimp only [glueSeg]; repeat (refine hApp ?_ ?_)
    all_goals
      dsimp only [hmBootHeader, dispatch3Left, hmDispatchRet, hmAbortCode, hmBootBody, hmRPhaseRet,
        copyWordsCode, Computational.Proofs.WordRAM.Link.TransducerLink2.copyWordsLoop, zeroWordsCode,
        hmRQueryHandler, hmHdlExit, hmAdvQHandler, hmAdvHHandler, hndlAnsCapFallbackCode,
        wordShiftLeft1Code, wordShiftRight1PackCode, concatPackToACode, kiKindGuardCode,
        ramLoadAtBankCode, boolLoadAtBankCode,
        Computational.Proofs.WordRAM.Link.NativePhaseReloc.streamAppendCode]
      hm_bits_460
  have hProgSum : ((hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
      R hr₀ p_B).map ramInstrBits).sum =
      (glueSeg.map ramInstrBits).sum +
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.initUnitPC L.rQCallPC
        L.initExitPC L.abortPC R.initP).map ramInstrBits).sum +
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.hdlUnitPC L.rQCallPC
        L.hdlExitPC L.abortPC R.handleP).map ramInstrBits).sum +
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.finUnitPC L.rQCallPC
        L.finExitPC L.abortPC R.finishP).map ramInstrBits).sum +
      ((compileAdvUnit (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx
        regTmp1 regSrcB L.advBasePC L.advQHandlerPC L.advHHandlerPC L.abortPC p_B).map ramInstrBits).sum := by
    dsimp only [glueSeg]; simp only [hndlMPrim1Prog, List.map_append, List.sum_append]; ring
  have hRelocTot :
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.initUnitPC L.rQCallPC
        L.initExitPC L.abortPC R.initP).map ramInstrBits).sum +
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.hdlUnitPC L.rQCallPC
        L.hdlExitPC L.abortPC R.handleP).map ramInstrBits).sum +
      ((relocCallUnit2 (r_A := r_B + 1) (embHM hr₀) regBank (hmBankBase w) bankSize L.finUnitPC L.rQCallPC
        L.finExitPC L.abortPC R.finishP).map ramInstrBits).sum ≤ D_tight := by
    have := Nat.mul_le_mul_left 2431 hRawQ; have := Nat.mul_le_mul_left 783 hRawH
    have := Nat.mul_le_mul_left 136 (show R.initP.length + R.handleP.length + R.finishP.length ≤ L1 + L2 + L3 by omega)
    have hDist := Nat.add_mul (max 52 (29 + nfbN₀)) 136 (L1 + L2 + L3)
    clear hGlueSum hProgSum hAdvBits hAdvEnd198 hAdvDisp198 hAdvUnitLen hRaw hPC82 hImmBank hImmSz hRelocBound hUnitLen
    omega
  have hProgLen := hndlMPrim1Prog_length w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hLenBits : natFieldBits (hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B).length ≤ 400 :=
    le_trans (natFieldBits_le_of_lt_pow (by rw [hProgLen]; exact lt_of_le_of_lt hAdvEnd198 (by decide) : _ < 2 ^ 199)) (by decide)
  have hRegB : natFieldBits (linkRegs rChain (r_B + 1)) ≤ 512 * natFieldBits r_B + 64 := by
    have := natFieldBits_linkRegs_rChain_le (r_B + 1)
    have : natFieldBits (r_B + 1) ≤ 24 + natFieldBits r_B :=
      le_trans (natFieldBits_mono (by omega : r_B + 1 ≤ 2198 + r_B)) (natFieldBits_add_2198_le r_B)
    omega
  unfold ramProgramBits at hBitsB ⊢; unfold pqxdhDescH ramLinkFactor ramComposeD
  clear hReloc1 hReloc2 hReloc3 hAdvEnd198 hAdvDisp198 hAdvUnitLen hRaw hPC82 hImmBank hImmSz hRelocBound hUnitLen hProgLen
  omega

end BitBounds

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg
