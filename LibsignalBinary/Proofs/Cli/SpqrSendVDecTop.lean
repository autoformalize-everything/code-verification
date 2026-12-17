/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPanic -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.WP
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
import LibsignalBinary.Proofs.Cli.SpqrSendVDecChain

/-!
# Top-Level VDec Prologue, 11-Arm Dispatch, & ABI Lifting for `spqr::send::<Coins>` (`Cli.SpqrSendVDecTop`)

Verifies `B0..B6`, `B13`, `B14`, connects all 11 `States::send` arms to `b50_chain_ok` /
`b50_chain_panic`, and lifts via `liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16`
to prove `spqr_send_coins_vdec_ok` and `spqr_send_coins_vdec_panic` (`0-sorry`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecTop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow
  CodeAtomLoaded emp regsOwn ptsTo ptsToU16 ptsToU64 ptsToUninit Reaches
  pers_dup sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full bupd_intro)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (AllocaId Val IRReaches)
open VDec.Lift (liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem VersionNegotiationPB ChainPB V1State
  PqRatchetState States V1Send PolyEncoder spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  spqrDecodeState send sendAfterStates pqRatchetStateToPb sendPanicsPureB)
open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Generated.Cli (cst32_off0Atom libsignal_cli_ratchet_cst16_off20Atom
  libsignal_cli_ratchet_cst16_off30Atom)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrSendCoinsJtAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx ro_alias_ratchet_cst16_off30 roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrOptByteVecOwn
  OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn StatesOwn StatesResultOwn
  SendResultOwn SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter
  spqrDecodeStateSpec statesFromPbSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SpqrSendMlKemOk spqrSendNextPtrAfter spqrSendCoinsSpec
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (sckaKeyInfoAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (add_ofNat_bound relocatable_ptsTo relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  relocatable_statesBodyOwn statesOwn_iff_tag_and_body relocatable_optPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (send_of_decodeState_error send_of_inner_none
  send_of_statesFromPb_err not_statesFromPb_panic_of_no_panic topStateTight_v1Pb_exists_tight
  topStateTight_st0_tight statesSend_ok_of_no_panic sendAfterStates_no_panic
  spqrPolyApi_next_chunk_eq_ok bokTight_after_statesSend bokTight_auth_rootKey_len_headerReceived
  sampleNttTerminates_keysUnsampled sampleNttTerminates_headerReceived)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (spqrDecodeState_chain_max_malloc
  spqrSend_fst_ok_state_le_1360000 sendChainPhysNeed_le_uniform sendChainSlotsNeed_le_uniform
  topStateTight_send_panics_c4 spqrChainIntoPbMaxPhys)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainPhysNeed sendChainSlotsNeed sendChainCalleeStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots
  keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmPhys headerReceivedArmSlots
  headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
  mallocPhysCost_le_spqrEncodeMaxPhysNeed mallocSlotsCost_le_spqrEncodeMaxSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (spqrErrorOwn_to_chunks
  pack_err_sendResultOwn OptVnRest optVnOwn_to_split optVnOwn_of_split optVnRest_drop_of_slt
  optVnRest_dealloc_of_not_slt v1StatePBOwn_peek_head statesTagWord_ne_minus1)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees cliSpqrSendCalleesFor
  cliSpqrSendCalleesFor_ok irReaches_cliSpqrSend_to_for irReaches_cliSpqrSendWithMlKem_to_for
  b102_ret_ok b100_drop_chain_ok ptsToUninit_split_at ptsToUninit_join2 ptsTo_split2 ptsTo_join2
  q16_roundtrip w64_roundtrip)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (b15_arm_ekSentCt1Received_ok
  b16_arm_ct1Acknowledged_ok b21_arm_noHeaderReceived_ok b20_arm_keysSampled_ok
  b17_arm_headerSent_ok b18_arm_ct1Received_ok b19_arm_ct1Sampled_ok
  b36_arm_ekReceivedCt1Sampled_ok b35_arm_ct2Sampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU (b7_arm_keysUnsampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR (b23_arm_headerReceived_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecChain (b50_chain_ok b50_chain_panic)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendMachCFG cliSpqrSendHints cliSpqrSendIR
  cliSpqrSend_decompiled cliSpqrSend_all64)

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv

/-! ## 1. Persistent `.rodata` + `MaxLogOff` Context & Pure Layout Helpers -/

private def spqrSendPersExtra (pl : LinkPlacement) : SepProp :=
  ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64 ∧
    (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64 ∧
    (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 64⌝ ∗
  ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
  ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
  ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
  ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
  ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
  ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64

private instance instSepPersistentSpqrSendPersExtra (pl : LinkPlacement) :
    SepPersistent (spqrSendPersExtra pl) := by
  unfold spqrSendPersExtra ptsToU64; infer_instance

private theorem pers_pair {P A B : SepProp} [SepPersistent P] (hA : P ⊢ A) (hB : P ⊢ B) : P ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup P)) (sepConj_mono hA hB)

private theorem ctx_entails_spqrSendPersExtra {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} {callocStack hookStack : Nat} {abortPre : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem) :
    ctx ⊢ spqrSendPersExtra pl := by
  have hc30 : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded
      libsignal_cli_ratchet_cst16_off30Atom.bytes :=
    Entails.trans (Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (ro_alias_ratchet_cst16_off30 hpl))
      (AtomSep.roDataAtomLoaded_noRelocs (atom := libsignal_cli_ratchet_cst16_off30Atom) (pl := pl) (by decide))
  have hjt_b : ctx ⊢ ⌜(pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 ∧
      (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (roDataAtomLoaded_ptsTo_bounds (atom := spqrSendCoinsJtAtom) (pl := pl) (by rfl) (by decide))
  have hc20 : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded
      libsignal_cli_ratchet_cst16_off20Atom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (AtomSep.roDataAtomLoaded_noRelocs (atom := libsignal_cli_ratchet_cst16_off20Atom) (pl := pl) (by decide))
  have hscka_b : ctx ⊢ ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes :=
    Entails.trans pdeps.arms_extra.ctx_scka_info
      (roDataAtomLoaded_ptsTo_bounds (atom := sckaKeyInfoAtom) (pl := pl) (by rfl) (by decide))
  have hz32_b : ctx ⊢ ⌜(pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (roDataAtomLoaded_ptsTo_bounds (atom := cst32_off0Atom) (pl := pl) (by rfl) (by decide))
  have hlog : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := deps.ctx_max_log
  have hall := pers_pair hc30 (pers_pair hjt_b (pers_pair hc20 (pers_pair hscka_b (pers_pair hz32_b hlog))))
  refine Entails.trans hall ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 ∧
      (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48⌝ ∗
    (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
      ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
      ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64)) ?_
  apply pure_sepConj_elim_left; intro ⟨_, hjt48⟩
  apply pure_sepConj_elim_left; intro ⟨_, hscka48⟩
  apply pure_sepConj_elim_left; intro ⟨_, hz3248⟩
  unfold spqrSendPersExtra
  refine pure_sepConj_intro_left ⟨?_, ?_, Nat.le_trans hjt48 (by decide)⟩ (by sep_perm)
  · rw [show sckaKeyInfoAtom.bytes.length = sckaKeyInfoAtom.size by decide]; exact Nat.le_trans hscka48 (by decide)
  · rw [← show cst32_off0Atom.size = 32 by decide]; exact Nat.le_trans hz3248 (by decide)

private theorem cliSpqrSendCalleesFor_symAddr_61 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) :
    (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem).symAddr 61 =
      pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id := by
  simp [cliSpqrSendCalleesFor, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    cliSpqrSendMachCFG, libsignal_cli_ratchet_cst16_off30Atom]

private theorem cliSpqrSendCalleesFor_symAddr_62 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) :
    (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem).symAddr 62 =
      pl.atomAddr spqrSendCoinsJtAtom.id := by
  simp [cliSpqrSendCalleesFor, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    cliSpqrSendMachCFG, spqrSendCoinsJtAtom,
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rINvCs9vWyNfiRYgx_4spqr4sendNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEBsAtom]

private theorem ptsToU64_word64_eq (p : BitVec 64) {c : List (BitVec 8)} (h : c.length = 8) :
    ptsToU64 p .full (word64OfBytesLE c 0) = ptsTo p .full c := by
  unfold ptsToU64; rw [w64_roundtrip h]

private theorem jt_extract_u16 (addr : BitVec 64) (i : Nat)
    (hbd : addr.toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 64) (hi : i < 11) :
    ptsTo addr .discarded spqrSendCoinsJtAtom.bytes ⊢
      ptsTo addr .discarded spqrSendCoinsJtAtom.bytes ∗
      ptsToU16 (addr + BitVec.ofNat 64 (2 * i)) .discarded (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * i)) := by
  have hlen : spqrSendCoinsJtAtom.bytes.length = spqrSendCoinsJtAtom.size := by decide
  have hge22 : 22 ≤ spqrSendCoinsJtAtom.size := by decide
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  have h1 := ptsTo_append (addr := addr) (dq := .discarded)
    (bs1 := spqrSendCoinsJtAtom.bytes.take (2 * i)) (bs2 := spqrSendCoinsJtAtom.bytes.drop (2 * i))
    (by simp [hlen]; omega)
  rw [List.take_append_drop, show (spqrSendCoinsJtAtom.bytes.take (2 * i)).length = 2 * i by simp [hlen]; omega] at h1
  have h2 := ptsTo_append (addr := addr + BitVec.ofNat 64 (2 * i)) (dq := .discarded)
    (bs1 := (spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2) (bs2 := (spqrSendCoinsJtAtom.bytes.drop (2 * i)).drop 2)
    (by simp [hlen]; omega)
  rw [List.take_append_drop, show ((spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2).length = 2 by simp [hlen]; omega] at h2
  have hle16 : (spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2 =
      leBytes16 (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * i)) := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
  rw [h1, h2, hle16]; unfold ptsToU16; sep_cancel

private theorem wpSwitch_skip {onJump env v P k tgt args rest}
    (hne : v ≠ k) (hrest : VDec.IR.wpSwitch onJump env v P rest) :
    VDec.IR.wpSwitch onJump env v P ((k, tgt, args) :: rest) :=
  ⟨fun h => absurd h hne, fun _ => hrest⟩

private theorem wpSwitch_hit {onJump env v P k tgt args rest}
    (heq : v = k) (htgt : onJump tgt (VDec.IR.envGetList env args) P) :
    VDec.IR.wpSwitch onJump env v P ((k, tgt, args) :: rest) :=
  ⟨fun _ => htgt, fun h => absurd heq h⟩

private theorem empty_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block p .full [] := by
  unfold SpqrByteVecOwn RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64); simp only [↓reduceIte, List.length_nil]
  sep_cancel; exact ⟨hp, Nat.zero_le _, by decide, by decide, by decide⟩

private theorem ptsTo_stp_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rwa [show (leBytes64 a).length = 8 from rfl] at h

private theorem pack_empty_sendResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tail16 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (htail16 : tail16.length = 16) :
    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
      ptsToU64 (sretPtr + 0x10#64) .full 0#64 ∗ ptsToU64 (sretPtr + 0x18#64) .full 0#64 ∗
      ptsToU64 (sretPtr + 0x20#64) .full 1#64 ∗
      ptsTo (sretPtr + 0x28#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
    SendResultOwn block sretPtr .full (.ok { state := [], msg := [], key := none }) := by
  have hv1 := empty_spqrByteVecOwn block sretPtr (by omega)
  have hv2 := empty_spqrByteVecOwn block (sretPtr + 0x18#64) (add_ofNat_bound (n1 := 0x18) (n2 := 24) (by omega))
  rw [show (sretPtr + 0x18#64) + 8#64 = sretPtr + 0x20#64 by bv_omega,
    show (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 by bv_omega] at hv2
  have hv3 : (ptsToU64 (sretPtr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
      SpqrOptByteVecOwn block (sretPtr + 0x30#64) .full none := by
    unfold SpqrOptByteVecOwn OptVecU8Own; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [show (sretPtr + 0x30#64) + 8#64 = sretPtr + 0x38#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 0x30) (n2 := 24) hsret_bnd, htail16⟩ Entails.rfl
  unfold SendResultOwn; dsimp only; sep_rw [ptsTo_stp_pair]
  simp only [BitVec.add_assoc]; sep_rw [hv1, hv2, hv3]; exact pure_sepConj_intro_left hsret_bnd (by sep_cancel)

/-! ## 2. Shared `B14` (Free VN) -> `B100` (Drop Chain) -> `B102` Cleanup -/

private theorem b100_chain_ret_join {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 100 []
      (ptsToUninit (ab 0) 0x60 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) := by
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b100_drop_chain_ok pl m F K B abortPre callocStack ab retQ optCh pa sa _ ?_)
  refine Entails.trans (by
    have j1 := ptsToUninit_join2 (ab 0) (ab 0 + 0x60#64) 0x60 0x50 rfl (by decide)
    have j2 := ptsToUninit_join2 (ab 0) (ab 0 + 0xb0#64) 0xb0 (0x1f20 - 0xb0) rfl (by decide)
    sep_rw [j1, j2]; sep_perm) hret

private theorem b14_drop_vn_to_b100 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (pa sa : Nat)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hge : w0.slt 1#64 = false) (_hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 14 [.i64 w0]
      (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
       ptsTo (ab 0 + 0x38#64) .full v0 ∗ ptsTo (ab 0 + 0x48#64) .full v1 ∗ ptsTo (ab 0 + 0x50#64) .full v2 ∗
       OptVnRest m.Block optVn w0 v0 v1 v2 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [optVnRest_dealloc_of_not_slt m optVn w0 v0 v1 v2 hge]
  ir_exists cap; ir_exists bufPtr; ir_pure_left ⟨_, _, hw0_eq, hne, hv0_w⟩; ir_bupd
  have hv0_split : ptsTo (ab 0 + 0x38#64) .full v0 =
      (ptsToU64 (ab 0 + 0x38#64) .full bufPtr ∗ ptsTo (ab 0 + 0x40#64) .full (v0.drop 8)) := by
    have h := SpqrSendReloc.ptsTo_split_8 (ab 0 + 0x38#64) .full v0 (by omega) (by bv_omega)
    rwa [hv0_w, show (ab 0 + 0x38#64) + 8#64 = ab 0 + 0x40#64 by bv_omega] at h
  ir_sep_rw [hv0_split]; ir_enter; ir_steps
  ir_call (freeBlockNoRefundSpec m.Heap m.Block bufPtr cap pa sa m.freeStackNeed)
  · ir_alloca_reclaim (ab 0), 0x60; ir_steps
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (b100_chain_ret_join pl m F K B abortPre callocStack ab retQ optCh pa sa R hret)
  · exact ⟨bufPtr, cap, pa, sa, rfl⟩

private theorem b100_drop_vn_slt_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (pa sa : Nat)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hslt : w0.slt 1#64 = true) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 100 []
      (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
       ptsTo (ab 0 + 0x38#64) .full v0 ∗ ptsTo (ab 0 + 0x48#64) .full v1 ∗ ptsTo (ab 0 + 0x50#64) .full v2 ∗
       OptVnRest m.Block optVn w0 v0 v1 v2 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [optVnRest_drop_of_slt m.Block optVn w0 v0 v1 v2 hslt]
  ir_alloca_reclaim (ab 0), 0x60
  exact VDec.IR.IRReaches.conseq (by sep_perm)
    (b100_chain_ret_join pl m F K B abortPre callocStack ab retQ optCh pa sa R hret)

/-! ## 3. Shared `B6` Jump-Table Switch & 11-Arm Dispatch (`B6 -> B50`) -/

local macro "unpack_next_chunk" fn:ident "," encExpr:term "," hst:ident : tactic =>
  `(tactic| (
    unfold States.send $fn at $hst:ident
    dsimp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
      CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Except.mapError] at $hst:ident
    cases hnc : spqrPolyApi.next_chunk $encExpr with
    | error _ => rw [hnc] at $hst:ident; cases $hst:ident
    | ok pair =>
      rcases pair with ⟨enc', chunk⟩; rw [hnc] at $hst:ident; dsimp only at $hst:ident
      injection $hst:ident with h; injection h with h1 h2
      exact ⟨enc', chunk, spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩
  ))

private theorem states_send_simple_unpack {F : ShaCompress} {K : MlKem}
    (st0 : States spqrPolyApi (spqrAuthApi F)) (padded : List (BitVec 8))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
    (hst : st0.send K padded = .ok (sOut, tape')) :
    match st0 with
    | .ekSentCt1Received s =>
        sOut = { state := .ekSentCt1Received s, msg := { epoch := s.uc.epoch, payload := .ct1Ack true }, key := none } ∧ tape' = padded
    | .ct1Acknowledged s =>
        sOut = { state := .ct1Acknowledged s, msg := { epoch := s.uc.epoch, payload := .none }, key := none } ∧ tape' = padded
    | .noHeaderReceived s =>
        sOut = { state := .noHeaderReceived s, msg := { epoch := s.uc.epoch, payload := .none }, key := none } ∧ tape' = padded
    | .keysSampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_hdr = .ok (enc', chunk) ∧
          sOut = { state := .keysSampled { uc := s.uc, sending_hdr := enc' }, msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none } ∧ tape' = padded
    | .headerSent s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk) ∧
          sOut = { state := .headerSent { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }, msg := { epoch := s.uc.epoch, payload := .ek chunk }, key := none } ∧ tape' = padded
    | .ct1Received s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk) ∧
          sOut = { state := .ct1Received { uc := s.uc, sending_ek := enc' }, msg := { epoch := s.uc.epoch, payload := .ekCt1Ack chunk }, key := none } ∧ tape' = padded
    | .ct1Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk) ∧
          sOut = { state := .ct1Sampled { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := none } ∧ tape' = padded
    | .ekReceivedCt1Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk) ∧
          sOut = { state := .ekReceivedCt1Sampled { uc := s.uc, sending_ct1 := enc' }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := none } ∧ tape' = padded
    | .ct2Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct2 = .ok (enc', chunk) ∧
          sOut = { state := .ct2Sampled { uc := s.uc, sending_ct2 := enc' }, msg := { epoch := s.uc.epoch, payload := .ct2 chunk }, key := none } ∧ tape' = padded
    | .keysUnsampled _ | .headerReceived _ => True := by
  cases st0 with
  | keysUnsampled _ | headerReceived _ => trivial
  | ekSentCt1Received _ | ct1Acknowledged _ | noHeaderReceived _ =>
    all_goals unfold States.send at hst; injection hst with h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩
  | keysSampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk, s.sending_hdr, hst
  | headerSent s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk, s.sending_ek, hst
  | ct1Received s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk, s.sending_ek, hst
  | ct1Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk, s.sending_ct1, hst
  | ekReceivedCt1Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk, s.sending_ct1, hst
  | ct2Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk, s.sending_ct2, hst

private theorem states_send_headerReceived_unpack_gen {F : ShaCompress} {K : MlKem}
    {tape : List (BitVec 8)} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {tape' : List (BitVec 8)}
    (hst : (States.headerReceived s).send K (coinsTapePad tape) = .ok (sOut, tape')) :
    let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
    ∃ (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
      (ssVec : List.Vector (BitVec 8) 32) (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk),
      K.encaps1 s.uc.hdr rand = some (ct1Vec, esVec, ssVec) ∧
      let info := CryptoVerification.LibsignalSpqrV1.sckaKeyInfoPrefix ++ CryptoVerification.LibsignalSpqrV1.u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      PolyEncoder.encodeBytes ct1Vec.toList = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      sOut = { state := .ct1Sampled { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := esVec.toList, ct1 := ct1Vec.toList }, sending_ct1 := enc1, receiving_ek := s.receiving_ek }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := some { epoch := s.uc.epoch, secret := secret } } ∧
      tape' = (coinsTapePad tape).drop 32 := by
  dsimp only
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1] at hst
  rw [SpqrSendPureBridge.encaps1_coinsTapePad_eq K s.uc.hdr tape] at hst
  dsimp only [spqrAuthApi, CryptoVerification.LibsignalSpqrV1.hkdfToVec,
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
  cases hkem : K.encaps1 s.uc.hdr rand with
  | none => rw [hkem] at hst; cases hst
  | some triple =>
    rcases triple with ⟨ct1Vec, esVec, ssVec⟩
    rw [hkem] at hst; dsimp only at hst
    rw [CryptoVerification.LibsignalSpqrV1.hkdfToSlice_of_le F _ _ _ (by decide)] at hst; dsimp only at hst
    cases henc : CryptoVerification.LibsignalSpqrV1.expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:131" ct1Vec.toList with
    | error _ => rw [henc] at hst; cases hst
    | ok enc0 =>
      rw [henc] at hst; dsimp only at hst
      cases hnc : spqrPolyApi.next_chunk enc0 with
      | error _ => rw [hnc] at hst; cases hst
      | ok pair =>
        rcases pair with ⟨enc1, chunk⟩; rw [hnc] at hst; dsimp only at hst
        injection hst with h; injection h with h1 h2
        exact ⟨ct1Vec, esVec, ssVec, enc0, enc1, chunk, rfl,
          SpqrSendPureBridge.expectEncodeBytes_spqrPolyApi_eq_ok henc,
          spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩

private theorem states_send_keysUnsampled_unpack_gen {F : ShaCompress} {K : MlKem}
    {tape : List (BitVec 8)} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {tape' : List (BitVec 8)}
    (hst : (States.keysUnsampled s).send K (coinsTapePad tape) = .ok (sOut, tape')) :
    let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    ∃ (mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk),
      s.uc.auth.macHdr F s.uc.epoch (K.fromSeed seed).1.toList = .ok mac ∧ mac.length = 32 ∧
      PolyEncoder.encodeBytes ((K.fromSeed seed).1.toList ++ mac) = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      sOut = { state := .keysSampled { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList }, sending_hdr := enc1 }, msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none } ∧
      tape' = (coinsTapePad tape).drop 64 := by
  dsimp only
  let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  unfold States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header at hst
  rw [SpqrSendPureBridge.generate_coinsTapePad_eq K tape] at hst
  dsimp only [spqrAuthApi, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Except.mapError, Bind.bind, Except.bind,
    CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
  cases hmac : CryptoVerification.LibsignalSpqrV1.Authenticator.macHdr F s.uc.auth s.uc.epoch (K.fromSeed seed).1.toList with
  | error _ => rw [hmac] at hst; cases hst
  | ok mac =>
    rw [hmac] at hst; dsimp only at hst
    cases henc : CryptoVerification.LibsignalSpqrV1.expectEncodeBytes spqrPolyApi "v1/chunked/send_ek.rs:63" ((K.fromSeed seed).1.toList ++ mac) with
    | error _ => rw [henc] at hst; cases hst
    | ok enc0 =>
      rw [henc] at hst; dsimp only at hst
      cases hnc : spqrPolyApi.next_chunk enc0 with
      | error _ => rw [hnc] at hst; cases hst
      | ok pair =>
        rcases pair with ⟨enc1, chunk⟩; rw [hnc] at hst; dsimp only at hst
        injection hst with h; injection h with h1 h2
        exact ⟨mac, enc0, enc1, chunk, rfl, SpqrSendKemHelpers.macHdr_length_eq_32 hmac,
          SpqrSendPureBridge.expectEncodeBytes_spqrPolyApi_eq_ok henc,
          spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩

private theorem split_0b0_to_950 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0xb0#64) (0x950 - 0xb0) =
      (ptsToUninit (ab0 + 0xb0#64) (0x550 - 0xb0) ∗ ptsToUninit (ab0 + 0x550#64) 38 ∗
       ptsToUninit (ab0 + 0x576#64) 10 ∗ ptsToUninit (ab0 + 0x580#64) 16 ∗
       ptsToUninit (ab0 + 0x590#64) 0x398 ∗ ptsToUninit (ab0 + 0x928#64) 0x28) := by
  have s1 := ptsToUninit_split_at (ab0 + 0xb0#64) (ab0 + 0x550#64) (0x550 - 0xb0) (0x950 - 0x550) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s2 := ptsToUninit_split_at (ab0 + 0x550#64) (ab0 + 0x576#64) 38 (0x950 - 0x576) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s3 := ptsToUninit_split_at (ab0 + 0x576#64) (ab0 + 0x580#64) 10 (0x950 - 0x580) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s4 := ptsToUninit_split_at (ab0 + 0x580#64) (ab0 + 0x590#64) 16 (0x950 - 0x590) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s5 := ptsToUninit_split_at (ab0 + 0x590#64) (ab0 + 0x928#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)
  change ptsToUninit (ab0 + 0xb0#64) ((0x550 - 0xb0) + (0x950 - 0x550)) = _
  rw [s1, show (0x950 - 0x550 : Nat) = 38 + (0x950 - 0x576) from rfl, s2,
      show (0x950 - 0x576 : Nat) = 10 + (0x950 - 0x580) from rfl, s3,
      show (0x950 - 0x580 : Nat) = 16 + (0x950 - 0x590) from rfl, s4,
      show (0x950 - 0x590 : Nat) = 0x398 + 0x28 from rfl, s5]

private theorem merge_928_950_cf0 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 0x928#64) 0x28 ∗ ptsToUninit (ab0 + 0x950#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0xcf0#64) (0x1f20 - 0xcf0)) = ptsToUninit (ab0 + 0x928#64) (0x1f20 - 0x928) := by
  have j1 := ptsToUninit_join2 (ab0 + 0x928#64) (ab0 + 0x950#64) 0x28 0x3a0 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j2 := ptsToUninit_join2 (ab0 + 0x928#64) (ab0 + 0xcf0#64) (0x28 + 0x3a0) (0x1f20 - 0xcf0) (by rw [BitVec.add_assoc]; rfl) (by decide)
  rw [← sepConj_assoc, j1, j2]

private theorem split_cf0_for_enc (ab0 : BitVec 64) (sz : Nat) (hsz : sz ≤ 0x1f20 - 0x1260) :
    ptsToUninit (ab0 + 0xcf0#64) (0x1f20 - 0xcf0) =
      (ptsToUninit (ab0 + 0xcf0#64) (0x1260 - 0xcf0) ∗ ptsToUninit (ab0 + 0x1260#64) sz ∗
       ptsToUninit (ab0 + BitVec.ofNat 64 (0x1260 + sz)) (0x1f20 - 0x1260 - sz)) := by
  have s1 := ptsToUninit_split_at (ab0 + 0xcf0#64) (ab0 + 0x1260#64) (0x1260 - 0xcf0) (0x1f20 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s2 := ptsToUninit_split_at (ab0 + 0x1260#64) (ab0 + BitVec.ofNat 64 (0x1260 + sz)) sz (0x1f20 - 0x1260 - sz)
    (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) (by omega)
  have h1 : (0x1f20 - 0x1260 : Nat) = sz + (0x1f20 - 0x1260 - sz) := by omega
  conv_lhs => rw [show (0x1f20 - 0xcf0 : Nat) = (0x1260 - 0xcf0) + (0x1f20 - 0x1260) from rfl, s1, h1, s2]

private def statesJtIdx {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → Nat
  | .keysUnsampled _ => 0 | .keysSampled _ => 1 | .headerSent _ => 2 | .ct1Received _ => 3
  | .ekSentCt1Received _ => 4 | .noHeaderReceived _ => 5 | .headerReceived _ => 6
  | .ct1Sampled _ => 7 | .ekReceivedCt1Sampled _ => 8 | .ct1Acknowledged _ => 9 | .ct2Sampled _ => 10

private def statesJtVal {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 64
  | .keysUnsampled _ => 0x0#64 | .keysSampled _ => 0xd1#64 | .headerSent _ => 0x93#64
  | .ct1Received _ => 0xa7#64 | .ekSentCt1Received _ => 0x8a#64 | .noHeaderReceived _ => 0xe4#64
  | .headerReceived _ => 0xeb#64 | .ct1Sampled _ => 0xbd#64 | .ekReceivedCt1Sampled _ => 0x20a#64
  | .ct1Acknowledged _ => 0x91#64 | .ct2Sampled _ => 0x1f4#64

private theorem statesJtIdx_lt {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    statesJtIdx st0 < 11 := by cases st0 <;> simp [statesJtIdx]

private theorem b6_jt_off_eq {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    ((if Arm64.ConditionHolds .HI (AtomSep.subPState (statesTagWord st0) 1#64) then statesTagWord st0 - 2#64
      else BitVec.zeroExtend 64 7#32) <<< (1 % 64)) = BitVec.ofNat 64 (2 * statesJtIdx st0) := by
  cases st0 with
  | ct1Sampled s => rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp [statesTagWord, statesJtIdx, AtomSep.conditionHolds_HI_subPState]
  | _ => simp [statesTagWord, statesJtIdx, AtomSep.conditionHolds_HI_subPState]

private theorem b6_jt_val_eq {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * statesJtIdx st0))) =
      statesJtVal st0 := by cases st0 <;> dsimp only [statesJtIdx, statesJtVal] <;> decide

local macro "wp_switch_find" : tactic =>
  `(tactic| (
    dsimp only [statesJtVal]
    repeat (refine wpSwitch_skip (by decide) ?_)
    refine wpSwitch_hit (by decide) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
  ))

set_option hygiene false in
local macro "dispatch_enc_arm" sz:term "," tag:term "," armCall:term : tactic =>
  `(tactic| (
    wp_switch_find
    obtain ⟨enc', chunk, hnc, hsOut_eq, htape'_eq⟩ := hsimple
    subst hsOut_eq
    ir_sep_rw [split_cf0_for_enc (ab 0) $sz (by decide)]
    refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
      (VDec.IR.IRReaches.conseq (by sep_perm) ($armCall fun pa3 sa3 x27 hpa3 hsa3 => ?_))
    refine VDec.IR.IRReaches.conseq ?_
      (hk_b50 pa3 sa3 $tag vecNoneNicheWord x27 0 (hpa_nc_sub pa3 hpa3) (hsa_nc_sub sa3 hsa3) (by decide) (by simpa using htape'_eq))
    have h0 : nextPtr + BitVec.ofNat 64 (min tape.length 0) = nextPtr := by simp
    have hj := (split_cf0_for_enc (ab 0) $sz (by decide)).symm
    rw [h0, Nat.min_zero, List.drop_zero]; sep_rw [hj, merge_928_950_cf0 (ab 0), hpers_repack]; sep_cancel
  ))

set_option hygiene false in
local macro "dispatch_noop_arm" tag:term "," armCall:term : tactic =>
  `(tactic| (
    wp_switch_find
    obtain ⟨hsOut_eq, htape'_eq⟩ := hsimple
    subst hsOut_eq
    refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
      (VDec.IR.IRReaches.conseq (by sep_perm) ($armCall fun x27 => ?_))
    refine VDec.IR.IRReaches.conseq ?_
      (hk_b50 pa2 sa2 $tag vecNoneNicheWord x27 0 (Nat.sub_le _ _) (Nat.sub_le _ _) (by decide) (by simpa using htape'_eq))
    have h0 : nextPtr + BitVec.ofNat 64 (min tape.length 0) = nextPtr := by simp
    rw [h0, Nat.min_zero, List.drop_zero]; sep_rw [merge_928_950_cf0 (ab 0), hpers_repack]; sep_cancel
  ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Shared `B6` jump-table switch & 11-arm dispatch (`B6 -> B50`), parametric over `hk_b50`
so both the terminating `AbiCallOk` proof and the panic proof reuse it verbatim. -/
private theorem b6_dispatch_to_b50 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqTape : Dfrac) (sretPtr nextPtr w0 : BitVec 64) (stateBs tape : List (BitVec 8))
    (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
    (bs920 : List (BitVec 8)) (H920 : SepProp) (pa2 sa2 : Nat)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (hbs920 : bs920.length = 0x398)
    (hrec920 : ∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st0)
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0)
    (hbok0 : BOkTight st0)
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hpa2 : Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa2)
    (hsa2 : Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa2)
    (useMlKem : Bool)
    (hmlkem : useMlKem = true ∨ (∀ s, st0 ≠ .keysUnsampled s) ∧ (∀ s, st0 ≠ .headerReceived s))
    (R : SepProp)
    (hk_b50 : ∀ (pa3 sa3 : Nat) (msgTag esCap x27 : BitVec 64) (consumed : Nat),
      pa2 - Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa3 →
      sa2 - Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa3 →
      consumed ≤ 64 → tape' = (coinsTapePad tape).drop consumed →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
        (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
         SpqrSendCutPoints.MsgSlotAt0c00 (ab 0) sOut.msg.epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
         SpqrSendCutPoints.OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
         spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem) ab retQ 6
      [.i64 (statesTagWord st0), .i64 sretPtr, .i64 w0]
      (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) 0x880 ∗
       ptsTo (ab 0 + 0x930#64) .full (bs920.take 16) ∗ ptsTo (ab 0 + 0x940#64) .full ((bs920.drop 16).take 8) ∗
       ptsToUninit (ab 0 + 0x948#64) (0x1260 - 0x948) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
       ptsTo (ab 0 + 0x1280#64) .full ((bs920.drop 16).drop 8) ∗ H920 ∗
       ptsToUninit (ab 0 + 0x1600#64) 0x920 ∗ CoinsState pl dqTape nextPtr tape ∗
       spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗ R) := by
  have h950_bnd : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
  have h550_bnd : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64 := by bv_omega
  have h590_bnd : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64 := by bv_omega
  have h1db0_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64 := by omega
  have hb0_len : (bs920.take 16).length = 16 := by simp [hbs920]
  have hb1_len : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
  have hb2_len : ((bs920.drop 16).drop 8).length = 0x380 := by simp [hbs920]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x948#64) 0x918)]
  ir_alloca_split (ab 0 + 0x948#64), [8, 8, 16, 8, 0x380, 0x570]
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full ((bs920.drop 16).drop 8))
  · ir_pure_left _; ir_steps
    rw [cliSpqrSendCalleesFor_symAddr_62, show ab 0 + BitVec.ofInt 64 2137 + 0xff#64 = ab 0 + 0x958#64 by rw [BitVec.add_assoc]; rfl]
    have hpack_st : (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord st0) ∗
        ptsTo (ab 0 + 0x958#64) .full (leBytes128 (word128OfBytesLE (bs920.take 16) 0)) ∗
        ptsToU64 (ab 0 + 0x968#64) .full (word64OfBytesLE ((bs920.drop 16).take 8) 0) ∗
        ptsTo (ab 0 + 0x970#64) .full ((bs920.drop 16).drop 8) ∗ H920) ⊢
        StatesOwn m.Block (ab 0 + 0x950#64) .full st0 := by
      unfold ptsToU64; rw [q16_roundtrip hb0_len, w64_roundtrip hb1_len]
      have j1 := ptsTo_join2 (ab 0 + 0x968#64) (ab 0 + 0x970#64) ((bs920.drop 16).take 8) ((bs920.drop 16).drop 8)
        8 0x380 (by rw [BitVec.add_assoc]; rfl) hb1_len hb2_len (by bv_omega)
      rw [List.take_append_drop] at j1
      have j2 := ptsTo_join2 (ab 0 + 0x958#64) (ab 0 + 0x968#64) (bs920.take 16) (bs920.drop 16)
        16 0x388 (by rw [BitVec.add_assoc]; rfl) hb0_len (by simp [hbs920]) (by bv_omega)
      rw [List.take_append_drop] at j2
      have hbody := hrec920 (ab 0 + 0x958#64) (by bv_omega)
      have hiff := (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x950#64) .full st0 h950_bnd).2
      rw [show ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 by bv_omega] at hiff
      sep_rw [j1, j2, hbody]; exact Entails.trans (by sep_perm) hiff
    ir_sep_rw [hpack_st]
    ir_alloca_reclaim (ab 0 + 0xb0#64), 0x8a0
    ir_alloca_reclaim (ab 0 + 0xcf0#64), 0x1230
    unfold spqrSendPersExtra; ir_pure_left ⟨hscka_bd, hz32_bd, hjt_bd⟩
    have hpers_repack :
        (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
         ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
         ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
         ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64) ⊢ spqrSendPersExtra pl :=
      pure_sepConj_intro_left ⟨hscka_bd, hz32_bd, hjt_bd⟩ Entails.rfl
    have hpa_nc : B.nextChunkPhys ≤ pa2 := by unfold keysUnsampledArmPhys at hpa2; simp only [Nat.max_eq_max] at hpa2; omega
    have hsa_nc : B.nextChunkSlots ≤ sa2 := by unfold keysUnsampledArmSlots at hsa2; simp only [Nat.max_eq_max] at hsa2; omega
    have hpa_nc_sub : ∀ pa', pa2 - B.nextChunkPhys ≤ pa' → pa2 - Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa' := by
      intro pa' _; unfold keysUnsampledArmPhys; simp only [Nat.max_eq_max]; omega
    have hsa_nc_sub : ∀ sa', sa2 - B.nextChunkSlots ≤ sa' → sa2 - Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa' := by
      intro sa' _; unfold keysUnsampledArmSlots; simp only [Nat.max_eq_max]; omega
    have hsimple := states_send_simple_unpack st0 (coinsTapePad tape) sOut tape' hst
    ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0xb0#64) (0x950 - 0xb0)), split_0b0_to_950 (ab 0),
      Entails.refl (ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0)),
      jt_extract_u16 (pl.atomAddr spqrSendCoinsJtAtom.id) (statesJtIdx st0) hjt_bd (statesJtIdx_lt st0)]
    rw [b6_jt_off_eq st0]; ir_steps; rw [b6_jt_val_eq st0]
    cases st0 with
    | keysUnsampled s =>
      have htrue : useMlKem = true := hmlkem.resolve_right (fun h => h.1 s rfl); subst htrue
      wp_switch_find
      have hterm_ku := sampleNttTerminates_keysUnsampled hterm hdec hinner hfpb
      obtain ⟨mac, enc0, enc1, chunk, hmac, hmac_len, henc, hnc, hsOut_eq, htape'_eq⟩ := states_send_keysUnsampled_unpack_gen hst
      subst hsOut_eq
      have hpa_ku : keysUnsampledArmPhys B ≤ pa2 := by simp only [Nat.max_eq_max] at hpa2; omega
      have hsa_ku : keysUnsampledArmSlots B ≤ sa2 := by simp only [Nat.max_eq_max] at hsa2; omega
      refine irReaches_cliSpqrSendWithMlKem_to_for pl m F K B abortPre callocStack
        (VDec.IR.IRReaches.conseq (by sep_perm)
          (b7_arm_keysUnsampled_ok pl m F K B abortPre callocStack ab retQ dqTape .discarded .discarded
            nextPtr tape s ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ rfl hterm_ku
            mac enc0 enc1 chunk hmac hmac_len henc hnc pa2 sa2 hpa_ku hsa_ku sretPtr hab_al hab_bnd _
            fun pa3 sa3 x27 hpa3 hsa3 => ?_))
      refine VDec.IR.IRReaches.conseq ?_
        (hk_b50 pa3 sa3 1#64 vecNoneNicheWord x27 64 (by simp only [Nat.max_eq_max]; omega) (by simp only [Nat.max_eq_max]; omega) (by decide) htape'_eq)
      have hj := ptsToUninit_join2 (ab 0 + 0x928#64) (ab 0 + 0x950#64) 0x28 (0x1f20 - 0x950) (by rw [BitVec.add_assoc]; rfl) (by decide)
      sep_rw [hj, hpers_repack]; sep_cancel
    | headerReceived s =>
      have htrue : useMlKem = true := hmlkem.resolve_right (fun h => h.2 s rfl); subst htrue
      wp_switch_find
      have hterm_hr := sampleNttTerminates_headerReceived hterm hdec hinner hfpb
      have hhdr_len : s.uc.hdr.length = 64 := SpqrSendKemHelpers.headerReceived_hdr_length hfpb
      have hauth_rk : s.uc.auth.rootKey.length = 32 := bokTight_auth_rootKey_len_headerReceived hbok0
      obtain ⟨ct1Vec, esVec, ssVec, enc0, enc1, chunk, henc1, henc, hnc, hsOut_eq, htape'_eq⟩ := states_send_headerReceived_unpack_gen hst
      subst hsOut_eq
      have hpa_hr : headerReceivedArmPhys B ≤ pa2 := by simp only [Nat.max_eq_max] at hpa2; omega
      have hsa_hr : headerReceivedArmSlots B ≤ sa2 := by simp only [Nat.max_eq_max] at hsa2; omega
      ir_sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x20#64) 0x20 16 rfl (by decide),
        ptsToUninit_split_at (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 0xe0 (0x550 - 0x190) (by rw [BitVec.add_assoc]; rfl) (by decide),
        ptsToUninit_split_at (ab 0 + 0x190#64) (ab 0 + 0x528#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      refine irReaches_cliSpqrSendWithMlKem_to_for pl m F K B abortPre callocStack
        (VDec.IR.IRReaches.conseq (by sep_perm)
          (b23_arm_headerReceived_ok pl m F K B abortPre callocStack ab retQ dqTape .discarded .discarded .discarded
            nextPtr tape s hhdr_len hauth_rk ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ rfl hterm_hr
            ct1Vec esVec ssVec henc1 enc0 enc1 chunk henc hnc hscka_bd hz32_bd pa2 sa2 hpa_hr hsa_hr sretPtr w0 hab_al hab_bnd _
            fun pa3 sa3 esCap esPtr' hpa3 hsa3 => ?_))
      refine VDec.IR.IRReaches.conseq ?_
        (hk_b50 pa3 sa3 5#64 esCap esPtr' 32 (by simp only [Nat.max_eq_max]; omega) (by simp only [Nat.max_eq_max]; omega) (by decide) htape'_eq)
      have j0 := ptsToUninit_join2 (ab 0) (ab 0 + 0x20#64) 0x20 16 rfl (by decide)
      have j1 := ptsToUninit_join2 (ab 0 + 0x190#64) (ab 0 + 0x528#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)
      have j2 := ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 0xe0 (0x398 + 0x28) (by rw [BitVec.add_assoc]; rfl) (by decide)
      have j3 := ptsToUninit_join2 (ab 0 + 0x928#64) (ab 0 + 0x950#64) 0x28 (0x1f20 - 0x950) (by rw [BitVec.add_assoc]; rfl) (by decide)
      sep_rw [j0, j1, j2, j3, hpers_repack]; sep_cancel
    | keysSampled s =>
      dispatch_enc_arm (0x1f8 + 0x22), 1#64,
        (b20_arm_keysSampled_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
    | headerSent s =>
      dispatch_enc_arm (0x370 + 0x22), 2#64,
        (b17_arm_headerSent_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
    | ct1Received s =>
      dispatch_enc_arm (0x1f8 + 0x22), 3#64,
        (b18_arm_ct1Received_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
    | ekSentCt1Received s =>
      dispatch_noop_arm 4#64,
        (b15_arm_ekSentCt1Received_ok pl m F K B abortPre callocStack ab retQ s sretPtr h590_bnd h950_bnd _)
    | noHeaderReceived s =>
      dispatch_noop_arm 0#64,
        (b21_arm_noHeaderReceived_ok pl m F K B abortPre callocStack ab retQ s sretPtr h590_bnd h950_bnd _)
    | ct1Sampled s =>
      dispatch_enc_arm (0x3a0 + 0x22), 5#64,
        (b19_arm_ct1Sampled_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr w0 hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
    | ekReceivedCt1Sampled s =>
      dispatch_enc_arm (0x210 + 0x22), 5#64,
        (b36_arm_ekReceivedCt1Sampled_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
    | ct1Acknowledged s =>
      dispatch_noop_arm 0#64,
        (b16_arm_ct1Acknowledged_ok pl m F K B abortPre callocStack ab retQ s sretPtr h590_bnd h950_bnd _)
    | ct2Sampled s =>
      dispatch_enc_arm (0x1c8 + 0x22), 6#64,
        (b35_arm_ct2Sampled_ok pl m F K B abortPre callocStack ab retQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab_al h1db0_bnd h550_bnd h590_bnd (by bv_omega) _)
  · exact ⟨.full, (bs920.drop 16).drop 8, rfl⟩
  · exact ⟨hb2_len, by bv_omega, by bv_omega⟩

/-! ## 4. Shared Prologue `B0..B5` (`decode_state`, `inner`, `States::from_pb`, `B1`/`B3`/`B13`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem b0_prologue_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqState dqTape : Dfrac) (sretPtr stateHdrPtr nextPtr : BitVec 64) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpa_dec : B.decodeStatePhys stateBs.length + B.statesFromPbPhys +
      Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ physAvail)
    (hsa_dec : B.decodeStateSlots stateBs.length + B.statesFromPbSlots +
      Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ slotsAvail)
    (useMlKem : Bool) (hmlkem : SpqrSendMlKemOk F (useMlKem = true) stateBs) (R : SepProp)
    (h_early_ret : ∀ pa' sa' : Nat,
      physAvail - (B.decodeStatePhys stateBs.length + B.statesFromPbPhys) ≤ pa' →
      slotsAvail - (B.decodeStateSlots stateBs.length + B.statesFromPbSlots) ≤ sa' →
      (SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
       CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
       ptsToUninit (ab 0) 0x1f20 ∗ spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R) ⊢ |==> retQ [])
    (h_from_pb_panic : ∀ stPb v1Pb p,
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .error (.panic p) → False)
    (h_states_send_ok : ∀ stPb v1Pb st0,
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 →
      ∃ sOut tape', st0.send K (coinsTapePad tape) = .ok (sOut, tape') ∧
        send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
          (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state, tape'))
    (hk_b50 : ∀ (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
      (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
      (pa3 sa3 : Nat) (msgTag esCap x27 : BitVec 64) (consumed : Nat),
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 →
      st0.send K (coinsTapePad tape) = .ok (sOut, tape') →
      send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
        (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state, tape') →
      BOkTight sOut.state →
      physAvail - (B.decodeStatePhys stateBs.length + B.statesFromPbPhys +
        Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B)) ≤ pa3 →
      slotsAvail - (B.decodeStateSlots stateBs.length + B.statesFromPbSlots +
        Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B)) ≤ sa3 →
      consumed ≤ 64 → tape' = (coinsTapePad tape).drop consumed →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
        (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
         SpqrSendCutPoints.MsgSlotAt0c00 (ab 0) sOut.msg.epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
         SpqrSendCutPoints.OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
         RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
         spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem) ab retQ 0
      [.i64 sretPtr, .i64 stateHdrPtr]
      (ptsToUninit (ab 0) 0x1f20 ∗ ptsToUninit sretPtr 0x48 ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
       spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap physAvail slotsAvail ∗ R) := by
  have hab_1260_al : (ab 0 + 0x1260#64).toNat % 8 = 0 := by bv_omega
  have hab_1260_160 : (ab 0 + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 := by bv_omega
  have hab_1260_3a0 : (ab 0 + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
  have hab_b0_al : (ab 0 + 0xb0#64).toNat % 8 = 0 := by bv_omega
  have hab_b0_e0 : (ab 0 + 0xb0#64).toNat + 0xe0 ≤ 2 ^ 64 := by bv_omega
  have hab_50_320 : (ab 0 + 0x50#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  have hab_1280_320 : (ab 0 + 0x1280#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  ir_alloca_split (ab 0), [8, 0xf18, 8, 0x338, 0x160, 0xb60]
  ir_enter; ir_steps
  ir_alloca_reclaim (ab 0), 0x1260
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (spqrDecodeStateSpec m.Heap m.Block stateHdrPtr (ab 0 + 0x1260#64)
    dqState stateBs physAvail slotsAvail (B.decodeStatePhys stateBs.length) (B.decodeStateSlots stateBs.length) B.decodeStateStack))
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    ir_alloca_split (ab 0), [0x190, 16, 8, 0x10b8]
    cases hdec : spqrDecodeState stateBs with
    | error err =>
      dsimp only [PqRatchetStateResultOwn]; ir_exists tail320; ir_pure_left ⟨_, htail320⟩
      ir_sep_rw [spqrErrorOwn_to_chunks ((ab 0 + 0x1260#64) + 8#64) err]
      ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1⟩
      ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full c0 = ptsTo (ab 0 + 0x1268#64) .full c0 by rw [BitVec.add_assoc]; rfl,
        show ptsTo (ab 0 + 0x1260#64 + 8#64 + 16#64) .full c1 = ptsTo (ab 0 + 0x1278#64) .full c1 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail320 = ptsTo (ab 0 + 0x1280#64) .full tail320 by rw [BitVec.add_assoc]; rfl]
      ir_steps; ir_branch_bv hbr
      · exfalso; simp [nicheMinus2Word] at hbr
      · ir_alloca_split sretPtr, [8, 16, 8, 40]
        ir_enter; ir_steps
        ir_materialize_uninit (sretPtr + 32#64), r3, hr3
        rw [q16_roundtrip hc0, q16_roundtrip hc0]
        ir_sep_rw [ptsToU64_word64_eq (sretPtr + 24#64) hc1,
          show ptsToU64 sretPtr .full 0xffffffffffffffff#64 = ptsToU64 sretPtr .full vecNoneNicheWord from rfl,
          pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3]
        ir_alloca_reclaim (ab 0), 0x1f20
        obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_decodeState_error F K (tape := tape) hdec
        refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem (b102_ret_ok _ _ _ _ ?_)
        have hret' := h_early_ret pa1 sa1 (by omega) (by omega)
        rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
        exact Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret'
    | ok stPb =>
      dsimp only [PqRatchetStateResultOwn, PqRatchetStatePBOwn]; ir_pure_left _
      ir_sep_rw [optVnOwn_to_split m.Block (ab 0 + 0x1260#64) stPb.versionNegotiation (by omega)]
      ir_exists w0; ir_exists v0; ir_exists v1; ir_exists v2; ir_pure_left ⟨hw0_ne, hv0, hv1, hv2⟩
      have hrel320 := ((relocatable_ptsTo v2 hv2).seq
        ((relocatable_optChainPBOwn m.Block stPb.chain).seq (relocatable_optPqRatchetInnerPBOwn m.Block stPb.inner)))
        (ab 0 + 0x1280#64) hab_1280_320
      dsimp only at hrel320
      ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full v0 = ptsTo (ab 0 + 0x1268#64) .full v0 by rw [BitVec.add_assoc]; rfl,
        show ptsTo (ab 0 + 0x1260#64 + 24#64) .full v1 = ptsTo (ab 0 + 0x1278#64) .full v1 by rw [BitVec.add_assoc]; rfl,
        show ptsTo (ab 0 + 0x1260#64 + 32#64) .full v2 = ptsTo (ab 0 + 0x1280#64) .full v2 by rw [BitVec.add_assoc]; rfl,
        show OptChainPBOwn m.Block (ab 0 + 0x1260#64 + 0x30#64) .full stPb.chain =
          OptChainPBOwn m.Block (ab 0 + 0x1280#64 + BitVec.ofNat 64 16) .full stPb.chain by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x1260#64 + 0x80#64) .full stPb.inner =
          OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x1280#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 80) .full stPb.inner by
            rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl,
        hrel320]
      ir_exists bs320; ir_exists H320; ir_pure_left ⟨hbs320, hrec320⟩
      ir_steps; ir_branch_bv hbr2
      · ir_alloca_split (ab 0), [0x30, 8, 16, 8, 0x140]
        ir_enter; ir_call (memcpyUninitSpec .full bs320)
        · ir_pure_left _
          ir_sep_rw [hrec320 (ab 0 + 0x50#64) hab_50_320,
            show OptChainPBOwn m.Block (ab 0 + 0x50#64 + BitVec.ofNat 64 16) .full stPb.chain =
              OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain by rw [BitVec.add_assoc]; rfl,
            show OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x50#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 80) .full stPb.inner =
              OptPqRatchetInnerPBOwn m.Block (ab 0 + 0xb0#64) .full stPb.inner by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
            ptsTo_uninit_of_full (ab 0 + 0x1280#64) bs320]
          rw [show bs320.length = 320 by simpa using hbs320, q16_roundtrip hv0]
          ir_alloca_reclaim (ab 0 + 0x1a8#64), 0x1d78
          ir_sep_rw [ptsToU64_word64_eq (ab 0 + 0x1a0#64) hv1]
          cases hinner : stPb.inner with
          | none =>
            dsimp only [OptPqRatchetInnerPBOwn]; ir_exists tail216; ir_pure_left ⟨_, htail216⟩
            ir_steps; ir_branch_bv hbr3
            · exfalso; simp [nicheMinus3Word] at hbr3
            · ir_alloca_split sretPtr, [16, 16, 8, 16, 16]
              unfold spqrSendPersExtra; ir_pure_left ⟨hscka_bd, hz32_bd, hjt_bd⟩
              have hpers_back :
                  (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
                   ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
                   ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
                   ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
                   ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64) ⊢ spqrSendPersExtra pl :=
                pure_sepConj_intro_left ⟨hscka_bd, hz32_bd, hjt_bd⟩ Entails.rfl
              ir_materialize_uninit (sretPtr + 56#64), q4b, hq4b
              ir_enter; rw [cliSpqrSendCalleesFor_symAddr_61]; ir_steps
              have hcst_eq : leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_off30Atom.bytes 0) =
                  leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
              obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_inner_none F K (tape := tape) hdec hinner
              have hret' := h_early_ret pa1 sa1 (by omega) (by omega)
              rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
              ir_branch_bv hge
              · rw [hcst_eq, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, q16_roundtrip hv0]
                ir_sep_rw [ptsToU64_word64_eq (ab 0 + 0x48#64) hv1, pack_empty_sendResultOwn m.Block sretPtr q4b hsret_bnd hq4b, hpers_back]
                ir_alloca_reclaim (ab 0 + 0xb0#64), 0x1e70
                have hslt_f : w0.slt 1#64 = false := by simp [BitVec.sle, BitVec.slt] at hge ⊢; omega
                refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
                  (VDec.IR.IRReaches.conseq (by sep_perm)
                    (b14_drop_vn_to_b100 pl m F K B abortPre callocStack ab retQ
                      stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa1 sa1 hv0 hv1 hv2 hslt_f hab_bnd _
                      (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret')))
              · rw [hcst_eq, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, q16_roundtrip hv0]
                ir_sep_rw [ptsToU64_word64_eq (ab 0 + 0x48#64) hv1, pack_empty_sendResultOwn m.Block sretPtr q4b hsret_bnd hq4b, hpers_back]
                ir_alloca_reclaim (ab 0 + 0xb0#64), 0x1e70
                have hslt_t : w0.slt 1#64 = true := by simp [BitVec.sle, BitVec.slt] at hge ⊢; omega
                ir_enter
                refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
                  (VDec.IR.IRReaches.conseq (by sep_perm)
                    (b100_drop_vn_slt_ok pl m F K B abortPre callocStack ab retQ
                      stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa1 sa1 hv0 hv1 hv2 hslt_t _
                      (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret')))
          | some innerPb =>
            cases innerPb with
            | v1 v1Pb =>
              dsimp only [OptPqRatchetInnerPBOwn]
              ir_sep_rw [v1StatePBOwn_peek_head m.Block (ab 0 + 0xb0#64) v1Pb]
              ir_exists wInner; ir_exists Rv1; ir_pure_left ⟨hwInner_ne, hrec_v1⟩
              ir_steps; ir_branch_bv hbr3
              · ir_sep_rw [hrec_v1]
                ir_alloca_reclaim (ab 0 + 0x190#64), 0x1d90
                ir_alloca_split (ab 0 + 0x190#64), [0x7a0, 16, 8, 0x918, 0x3a0, 0x920]
                ir_enter; rw [q16_roundtrip hv0]
                ir_sep_rw [ptsToU64_word64_eq (ab 0 + 0x48#64) hv1]
                ir_call (VDec.Lift.abiCallSpecSret 1 0 (statesFromPbSpec F m.Heap m.Block (ab 0 + 0xb0#64) (ab 0 + 0x1260#64)
                  v1Pb pa1 sa1 B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack))
                · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                  ir_alloca_reclaim (ab 0 + 0xb0#64), 0x880
                  cases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with
                  | error sErr =>
                    cases sErr with
                    | panic p => exact False.elim (h_from_pb_panic stPb v1Pb p hdec hinner hfpb)
                    | err err =>
                      dsimp only [StatesResultOwn]; ir_exists tail896; ir_pure_left ⟨_, htail896⟩
                      ir_sep_rw [spqrErrorOwn_to_chunks ((ab 0 + 0x1260#64) + 8#64) err]
                      ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1⟩
                      ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full c0 = ptsTo (ab 0 + 0x1268#64) .full c0 by rw [BitVec.add_assoc]; rfl,
                        show ptsTo (ab 0 + 0x1260#64 + 8#64 + 16#64) .full c1 = ptsTo (ab 0 + 0x1278#64) .full c1 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
                        show ptsTo (ab 0 + 0x1260#64 + 0x20#64) .full tail896 = ptsTo (ab 0 + 0x1280#64) .full tail896 by rw [BitVec.add_assoc]; rfl]
                      ir_steps; ir_branch_bv hbr4
                      · ir_alloca_split sretPtr, [8, 16, 8, 40]
                        ir_materialize_uninit (sretPtr + 32#64), r3, hr3
                        ir_enter; ir_steps
                        obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_statesFromPb_err F K (tape := tape) hdec hinner hfpb
                        have hret' := h_early_ret pa2 sa2 (by omega) (by omega)
                        rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
                        ir_branch_bv hlt
                        · rw [q16_roundtrip hc0, q16_roundtrip hc0]
                          ir_sep_rw [ptsToU64_word64_eq (sretPtr + 24#64) hc1,
                            show ptsToU64 sretPtr .full 0xffffffffffffffff#64 = ptsToU64 sretPtr .full vecNoneNicheWord from rfl,
                            pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3]
                          ir_alloca_reclaim (ab 0 + 0xb0#64), 0x1e70
                          have hslt_t : w0.slt 1#64 = true := by simpa [AtomSep.conditionHolds_LT_subPState] using hlt
                          refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
                            (VDec.IR.IRReaches.conseq (by sep_perm)
                              (b100_drop_vn_slt_ok pl m F K B abortPre callocStack ab retQ
                                stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa2 sa2 hv0 hv1 hv2 hslt_t _
                                (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret')))
                        · rw [q16_roundtrip hc0, q16_roundtrip hc0]
                          ir_sep_rw [ptsToU64_word64_eq (sretPtr + 24#64) hc1,
                            show ptsToU64 sretPtr .full 0xffffffffffffffff#64 = ptsToU64 sretPtr .full vecNoneNicheWord from rfl,
                            pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3]
                          ir_alloca_reclaim (ab 0 + 0xb0#64), 0x1e70
                          have hslt_f : w0.slt 1#64 = false := by simpa [AtomSep.conditionHolds_LT_subPState] using hlt
                          refine irReaches_cliSpqrSend_to_for pl m F K B abortPre callocStack useMlKem
                            (VDec.IR.IRReaches.conseq (by sep_perm)
                              (b14_drop_vn_to_b100 pl m F K B abortPre callocStack ab retQ
                                stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa2 sa2 hv0 hv1 hv2 hslt_f hab_bnd _
                                (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret')))
                      · exfalso; simp [vecNoneNicheWord] at hbr4
                  | ok st0 =>
                    dsimp only [StatesResultOwn]
                    have hpack_vn := optVnOwn_of_split m.Block (ab 0 + 0x30#64) stPb.versionNegotiation
                      w0 v0 v1 v2 (by bv_omega) hv0 hv1 hv2
                    rw [show ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 by bv_omega,
                        show ab 0 + 0x30#64 + 24#64 = ab 0 + 0x48#64 by bv_omega,
                        show ab 0 + 0x30#64 + 32#64 = ab 0 + 0x50#64 by bv_omega] at hpack_vn
                    ir_sep_rw [hpack_vn, Entails.trans ((statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full st0 hab_1260_3a0).1)
                      (sepConj_mono_right _ (relocatable_statesBodyOwn m.Block st0 ((ab 0 + 0x1260#64) + 8#64) (by bv_omega)))]
                    ir_exists bs920; ir_exists H920; ir_pure_left ⟨hbs920, hrec920⟩
                    ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full bs920 =
                      (ptsTo (ab 0 + 0x1268#64) .full (bs920.take 16) ∗
                       ptsTo (ab 0 + 0x1278#64) .full ((bs920.drop 16).take 8) ∗
                       ptsTo (ab 0 + 0x1280#64) .full ((bs920.drop 16).drop 8)) by
                      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
                          ptsTo_split2 (ab 0 + 0x1268#64) bs920 16 904 hbs920 (by bv_omega),
                          show ab 0 + 0x1268#64 + BitVec.ofNat 64 16 = ab 0 + 0x1278#64 by bv_omega,
                          ptsTo_split2 (ab 0 + 0x1278#64) (bs920.drop 16) 8 896 (by simp [hbs920]) (by bv_omega),
                          show ab 0 + 0x1278#64 + BitVec.ofNat 64 8 = ab 0 + 0x1280#64 by bv_omega]]
                    ir_steps; ir_branch_bv hbr4
                    · exfalso
                      have hsum : statesTagWord st0 + 1#64 ≠ 0#64 := by
                        intro h; apply statesTagWord_ne_minus1 st0; unfold vecNoneNicheWord; bv_omega
                      exact hsum (of_decide_eq_true (by simpa using hbr4))
                    · have hlen16 : (bs920.take 16).length = 16 := by simp [hbs920]
                      have hlen8 : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
                      rw [q16_roundtrip hlen16]
                      ir_sep_rw [ptsToU64_word64_eq (ab 0 + 0x940#64) hlen8]
                      ir_alloca_reclaim (ab 0 + 0x1260#64), 0x20
                      have hbok0 : BOkTight st0 := topStateTight_st0_tight htight hdec hinner hfpb
                      obtain ⟨sOut, tape', hst, hsend_eq⟩ := h_states_send_ok stPb v1Pb st0 hdec hinner hfpb
                      have hbok_out : BOkTight sOut.state := bokTight_after_statesSend hbok0 hst
                      have hml0 : useMlKem = true ∨ (∀ s, st0 ≠ .keysUnsampled s) ∧ (∀ s, st0 ≠ .headerReceived s) :=
                        hmlkem.elim Or.inl (fun hno => Or.inr (hno stPb v1Pb st0 hdec hinner hfpb))
                      refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                        (b6_dispatch_to_b50 pl m F K B abortPre callocStack ab retQ dqTape sretPtr nextPtr w0
                          stateBs tape stPb v1Pb st0 sOut tape' bs920 H920 pa2 sa2 hab_al hab_bnd hbs920 hrec920
                          hdec hinner hfpb hbok0 hterm hst (by omega) (by omega) useMlKem hml0 _
                          fun pa3 sa3 msgTag esCap x27 consumed hpa3 hsa3 hcons htape'_eq => ?_)
                      exact VDec.IR.IRReaches.conseq (by sep_perm)
                        (hk_b50 stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 consumed
                          hdec hinner hfpb hst hsend_eq hbok_out (by omega) (by omega) hcons htape'_eq)
                · exact ⟨ab 0 + 0xb0#64, ab 0 + 0x1260#64, v1Pb, pa1, sa1,
                    topStateTight_v1Pb_exists_tight htight hdec hinner, rfl⟩
                · exact ⟨rfl, rfl, hab_b0_e0, hab_b0_al, hab_1260_3a0, hab_1260_al, by omega, by omega⟩
              · exfalso
                have hsum : wInner + 3#64 ≠ 0#64 := by intro h; apply hwInner_ne; unfold nicheMinus3Word; bv_omega
                exact hsum (of_decide_eq_true (by simpa using hbr3))
        · exact ⟨.full, bs320, rfl⟩
      · exfalso
        have hsum : w0 + 2#64 ≠ 0#64 := by intro h; apply hw0_ne; unfold nicheMinus2Word; bv_omega
        exact hsum (of_decide_eq_true (by simpa using hbr2))
  · exact ⟨stateHdrPtr, ab 0 + 0x1260#64, dqState, stateBs, physAvail, slotsAvail, hlen, htight, rfl⟩
  · exact ⟨rfl, rfl, hhdr_bnd, hhdr_al, hab_1260_160, hab_1260_al, by omega, by omega, by omega⟩

/-! ## 5. Headline VDec `AbiCallOk` & Panic Theorems -/

private theorem ctx_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem spqrSend_calleeStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets} {callocStack hookStack calleeStack : Nat}
    (h : Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ calleeStack) :
    B.decodeStateStack ≤ calleeStack ∧ B.statesFromPbStack ≤ calleeStack ∧ 64 + B.nextChunkStack ≤ calleeStack ∧
    keysUnsampledArmStack m B ≤ calleeStack ∧ headerReceivedArmStack m B callocStack ≤ calleeStack ∧
    sendChainCalleeStack m B ≤ calleeStack ∧ m.mallocStackNeed ≤ calleeStack ∧ 176 ≤ calleeStack := by
  simp only [Nat.max_le] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem spqrSend_allocas_eq (ab : AllocaId → BitVec 64) :
    VDec.IR.allocasUninit ab cliSpqrSendIR.allocas 0 = ptsToUninit (ab 0) 0x1f20 := by
  simp [cliSpqrSendIR, VDec.IR.allocasUninit, sepConj_emp]

set_option maxRecDepth 100000 in
private theorem cliSpqrSendIR_noTailCall :
    cliSpqrSendIR.blocks.all VDec.IR.BasicBlock.noTailCall = true := by decide

private theorem packArgsAux_eq_some_2 (args : List Val) (rb : MachineRegs)
    (h : VDec.Lift.packArgsAux {} 0 2 args = some rb) :
    ∃ v0 v1, args = [.i64 v0, .i64 v1] ∧ rb.x0 = v0 ∧ rb.x1 = v1 := by
  cases args with | nil => simp [VDec.Lift.packArgsAux] at h | cons a0 r0 =>
  cases a0 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r0 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a1 r1 =>
  cases a1 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r1 with | cons _ _ => simp [VDec.Lift.packArgsAux] at h | nil =>
  rename_i v0 v1; simp only [VDec.Lift.packArgsAux, Option.some.injEq] at h; subst h
  refine ⟨v0, v1, rfl, ?_, ?_⟩ <;> simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]

set_option maxRecDepth 100000 in
private theorem spqr_send_coins_lift_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} (callocStack hookStack calleeStack : Nat) (abortPre : SepProp)
    (useMlKem : Bool) (hml : useMlKem = true → allowMlKem)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hcs : Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ calleeStack)
    (spec : AbiSpec) (hstack : spec.stackNeed = 0x1f80 + calleeStack)
    (honly : VDec.Lift.OnlyArgsRets 2 0 (AbiSpec.withPersCtx (spqrSendPersExtra pl) spec))
    (hbody : ∀ (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 64) (rb0 : MachineRegs),
      (ab 0).toNat % 16 = 0 → (ab 0).toNat + 0x1f20 ≤ 2 ^ 64 → rb0.x0 = v0 → rb0.x1 = v1 →
      IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem) ab
        (fun rets => VDec.Lift.abiCallPost (AbiSpec.withPersCtx (spqrSendPersExtra pl) spec) [.i64 v0, .i64 v1] 0 rets ∗
          ptsToUninit (ab 0) 0x1f20)
        0 [.i64 v0, .i64 v1]
        ((AbiSpec.withPersCtx (spqrSendPersExtra pl) spec).pre rb0 ∗ ptsToUninit (ab 0) 0x1f20)) :
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx spec := by
  obtain ⟨hs_dec, hs_fpb, hs_nc, hs_ku, hs_hr, hs_ch, hs_mal, hs_176⟩ := spqrSend_calleeStack_bounds hcs
  refine AbiCallOk.mono_ctx
    (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (ctx_entails_spqrSendPersExtra hpl hctx deps pdeps)))
    (AbiCallOk.absorb_pers_ctx ?_)
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    spqrSendCoinsAtom cliSpqrSendMachCFG cliSpqrSendHints cliSpqrSendIR
    (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem)
    (AbiSpec.withPersCtx (spqrSendPersExtra pl) spec) 2 0 calleeStack
    (ctx_send_code hctx) cliSpqrSend_decompiled cliSpqrSend_all64
    rfl rfl rfl hstack honly
    (cliSpqrSendCalleesFor_ok m F K B callocStack hookStack calleeStack abortPre useMlKem
      hpl hctx hrt_ctx hm_ctx deps pdeps hml hs_dec hs_fpb hs_nc hs_ku hs_hr hs_ch hs_mal hs_176)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab; rw [spqrSend_allocas_eq]
  cases hpk : VDec.Lift.packArgsAux {} 0 2 args with
  | none =>
    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb0 =>
    rcases packArgsAux_eq_some_2 args rb0 hpk with ⟨v0, v1, rfl, rx0, rx1⟩
    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    have hab_al0 : (ab 0).toNat % 16 = 0 := by
      have h0 := hab.mod16 (i := 0) (off := cliSpqrSendHints.layout.allocaOffs.head!) (by decide)
      have hm : cliSpqrSendHints.layout.allocaOffs.head! % 16 = 0 := by decide
      omega
    have hab_bnd0 : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64 :=
      Nat.le_trans (hab.vaBound (i := 0) (sz := 0x1f20) (by decide)) (by decide)
    rw [show cliSpqrSendIR.entry = 0 from rfl]
    exact VDec.IR.IRReaches.change_tailPost_of_noTailCall (hnoTail := cliSpqrSendIR_noTailCall)
      (hbody ab v0 v1 rb0 hab_al0 hab_bnd0 rx0 rx1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
private theorem spqr_send_coins_vdec_ok_for {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (useMlKem : Bool) (hml : useMlKem = true → allowMlKem)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hmlkem_use : SpqrSendMlKemOk F (useMlKem = true) stateBs) :
    let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
    let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
    let physNeed := decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
    let slotsNeed := decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
    let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
      (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack) allowMlKem) := by
  intro chainMaxP chainMaxS physNeed slotsNeed calleeStack
  refine spqr_send_coins_lift_abi m F K B callocStack hookStack calleeStack abortPre useMlKem hml
    hpl hctx hrt_ctx hm_ctx deps pdeps (Nat.le_refl _) _ rfl {} fun ab v0 v1 rb0 hab_al0 hab_bnd0 rx0 rx1 => ?_
  dsimp only [AbiSpec.withPersCtx, spqrSendCoinsSpec]
  ir_pure_left ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hnp, _, hpa_le, hsa_le⟩
  rw [← rx0, ← rx1, hx0, hx1]
  have hdp := hdec_p stateBs.length hlen; have hds := hdec_s stateBs.length hlen
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b0_prologue_core pl m F K B abortPre callocStack ab _ dqState dqTape sretPtr stateHdrPtr nextPtr
      stateBs tape physAvail slotsAvail hab_al0 hab_bnd0 hsret_al hsret_bnd hhdr_al hhdr_bnd
      hlen htight hterm (by dsimp [physNeed] at hpa_le; omega) (by dsimp [slotsNeed] at hsa_le; omega)
      useMlKem hmlkem_use emp
      (fun pa' sa' hpa' hsa' => ?_)
      (fun stPb v1Pb p hdec hinner hfpb => not_statesFromPb_panic_of_no_panic hdec hinner hnp hfpb)
      (fun stPb v1Pb st0 hdec hinner hfpb => statesSend_ok_of_no_panic hdec hinner hfpb hnp)
      (fun stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 consumed hdec hinner hfpb hst hsend_eq hbok_out hpa3 hsa3 hcons htape'_eq => ?_))
  · dsimp only [VDec.Lift.abiCallPost, AbiSpec.withPersCtx, spqrSendCoinsSpec]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm : _ ⊢
      (SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
       CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ spqrSendPersExtra pl) ∗ ptsToUninit (ab 0) 0x1f20) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by dsimp [physNeed]; omega, by dsimp [slotsNeed]; omega⟩ (by sep_cancel)
  · have hcp := sendChainPhysNeed_le_uniform B (encodePhysNeed := spqrEncodeMaxPhysNeed) sOut hlen hdec hadd_p
    have hcs := sendChainSlotsNeed_le_uniform B (encodeSlotsNeed := spqrEncodeMaxSlotsNeed) sOut hlen hdec hadd_s
    have hsend_fst : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state := by rw [hsend_eq]
    have hsend_rem : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).2 = (coinsTapePad tape).drop consumed := by
      rw [hsend_eq]; exact htape'_eq
    have htape_after := SpqrSendExtSpqrSpecs.spqrSendTapeAfter_eq_drop_of_rem hcons hsend_rem
    have hnext_after := SpqrSendPureBridge.spqrSendNextPtrAfter_of_tape_drop (nextPtr := nextPtr) htape_after
    have hdrop_min := SpqrSendKemHelpers.drop_min_eq_drop tape consumed
    unfold spqrSendPersExtra; ir_pure_left ⟨hscka_bd, hz32_bd, hjt_bd⟩
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (b50_chain_ok pl m F K B abortPre callocStack ab _ .discarded hab_al0 hab_bnd0
        sretPtr hsret_al hsret_bnd stPb sOut hbok_out sOut.msg.epoch msgTag esCap x27
        pa3 sa3 spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
        (by dsimp [physNeed, chainMaxP] at hpa_le hpa3 hcp ⊢; omega)
        (by dsimp [slotsNeed, chainMaxS] at hsa_le hsa3 hcs ⊢; omega)
        (sendAfterStates_no_panic hsend_eq hnp)
        (fun cPb ch0 hch hfp => by have := (spqrDecodeState_chain_max_malloc hlen hdec cPb ch0 hch hfp).2; omega)
        (fun s hok => spqrSend_fst_ok_state_le_1360000 hlen (hsend_fst.trans hok))
        (fun _ hle => mallocPhysCost_le_spqrEncodeMaxPhysNeed hle)
        (fun _ _ => mallocSlotsCost_le_spqrEncodeMaxSlotsNeed _) _
        fun pa4 sa4 hpa4 hsa4 => ?_)
    dsimp only [VDec.Lift.abiCallPost, AbiSpec.withPersCtx, spqrSendCoinsSpec]
    refine Entails.trans ?_ (bupd_intro _)
    rw [hsend_fst, htape_after, hdrop_min, hnext_after]
    refine Entails.trans (by sep_perm : _ ⊢
      (SendResultOwn m.Block sretPtr .full (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state) ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop consumed) ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa4 sa4 ∗
       ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
       ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64) ∗ ptsToUninit (ab 0) 0x1f20) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa4); refine Entails.trans ?_ (sepExists_intro _ sa4)
    exact pure_sepConj_intro_left ⟨by dsimp [physNeed, chainMaxP] at hcp ⊢; omega, by dsimp [slotsNeed, chainMaxS] at hcs ⊢; omega⟩ (by sep_cancel)

/-- VDec-verified headline `AbiCallOk` contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_vdec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
    let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
    let physNeed := decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
    let slotsNeed := decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
    let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
      (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack) allowMlKem) := by
  intro chainMaxP chainMaxS physNeed slotsNeed calleeStack
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.assert_pure (φ := SpqrSendMlKemOk F allowMlKem stateBs) ?_ (fun hmlkem => ?_)
  · dsimp only [spqrSendCoinsSpec]
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (AtomSep.sepConj_elim_left _ _)
        (AtomSep.pure_elim fun h => AtomSep.pure_intro h.2.2.2.2.2.2.2.2.2.2.1))))
  · rcases hmlkem with ha | hno
    · exact spqr_send_coins_vdec_ok_for m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
        callocStack hookStack abortPre true (fun _ => ha) hpl hctx hrt_ctx hm_ctx deps pdeps
        hdec_p hdec_s hadd_p hadd_s sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail (Or.inl rfl)
        rb0 _ hsp0 (Nat.le_refl _)
    · exact spqr_send_coins_vdec_ok_for m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
        callocStack hookStack abortPre false (fun h => by cases h) hpl hctx hrt_ctx hm_ctx deps pdeps
        hdec_p hdec_s hadd_p hadd_s sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail (Or.inr hno)
        rb0 _ hsp0 (Nat.le_refl _)

private def spqrSendCoinsPanicAbiSpec (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (pa0 sa0 physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
      SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true ∧
      physNeed ≤ pa0 ∧ slotsNeed ≤ sa0⌝ ∗
    ptsToUninit sretPtr 0x48 ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗ heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre
  post := fun _ _ => ⌜False⌝

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
/-- VDec-verified panic (`⌜False⌝`) contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_vdec_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 0x1f80 + Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs) (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpan : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true)
    (hpa : decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) +
      (B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed) ≤ pa0)
    (hsa : decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) +
      (B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed) ≤ sa0)
    (hmlkem : SpqrSendMlKemOk F allowMlKem stateBs := by exact Or.inl trivial) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
  let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
  let physNeed := decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
  let slotsNeed := decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
  let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
    (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
  suffices hfor : ∀ (useMlKem : Bool), (useMlKem = true → allowMlKem) →
      SpqrSendMlKemOk F (useMlKem = true) stateBs →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
          m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
        (fun _ => ⌜False⌝) by
    rcases hmlkem with ha | hno
    · exact hfor true (fun _ => ha) (Or.inl rfl)
    · exact hfor false (fun h => by cases h) (Or.inr hno)
  intro useMlKem hml hmlkem_use
  have habi : AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsPanicAbiSpec pl F K m.Heap m.Block abortPre sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape pa0 sa0 physNeed slotsNeed (0x1f80 + calleeStack)) := by
    refine spqr_send_coins_lift_abi m F K B callocStack hookStack calleeStack abortPre useMlKem hml
      hpl hctx hrt_ctx hm_ctx deps pdeps (Nat.le_refl _) _ rfl {} fun ab v0 v1 rb0 hab_al0 hab_bnd0 rx0 rx1 => ?_
    dsimp only [AbiSpec.withPersCtx, spqrSendCoinsPanicAbiSpec]
    ir_pure_left ⟨hx0', hx1', hsret_al', hsret_bnd', hhdr_al', hhdr_bnd', hlen', htight', hterm', hpan', hpa', hsa'⟩
    rw [← rx0, ← rx1, hx0', hx1']
    obtain ⟨stPb0, v1Pb0, st00, sOut0, tape'0, ch0, ch1, hdec0, hinner0, hfpb0, hst0, hc0, hadd_ok, hep_ne, hsk_err⟩ :=
      topStateTight_send_panics_c4 hK htight' hpan'
    have hdp := hdec_p stateBs.length hlen'; have hds := hdec_s stateBs.length hlen'
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (b0_prologue_core pl m F K B abortPre callocStack ab _ dqState dqTape sretPtr stateHdrPtr nextPtr
        stateBs tape pa0 sa0 hab_al0 hab_bnd0 hsret_al' hsret_bnd' hhdr_al' hhdr_bnd'
        hlen' htight' hterm' (by dsimp [physNeed] at hpa'; omega) (by dsimp [slotsNeed] at hsa'; omega)
        useMlKem hmlkem_use abortPre
        (fun pa' sa' _ _ => ?_)
        (fun stPb v1Pb p hdec hinner hfpb => by
          rw [hdec0] at hdec; injection hdec with h1; subst h1
          rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
          rw [hfpb0] at hfpb; cases hfpb)
        (fun stPb v1Pb st0 hdec hinner hfpb => by
          rw [hdec0] at hdec; injection hdec with h1; subst h1
          rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
          rw [hfpb0] at hfpb; injection hfpb with h3; subst h3
          have hin : (pqRatchetStateToPb stPb0).inner = some v1Pb0 := by simp [pqRatchetStateToPb, hinner0]
          have hfpbD : (spqrDeps F K).statesFromPb v1Pb0 = .ok st00 := by
            simp [spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult, hfpb0]
          have hD_send : (spqrDeps F K).statesSend st00 (coinsTapePad tape) =
              (.ok (sOut0.msg, sOut0.key, sOut0.state), tape'0) := by simp [spqrDeps, hst0]
          refine ⟨sOut0, tape'0, hst0, ?_⟩
          unfold send; rw [SpqrSendPureBridge.decodeState_spqrDeps_eq, hdec0]
          simp only [Functor.map, Except.map, hin, hfpbD, hD_send])
        (fun stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 _ hdec hinner hfpb hst _ _ hpa3 hsa3 _ _ => ?_))
    · unfold sendPanicsPureB at hpan'
      cases hsend1 : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 with
      | ok _ => rw [hsend1] at hpan'; cases hpan'
      | error e =>
        cases e with
        | err _ => rw [hsend1] at hpan'; cases hpan'
        | panic _ =>
          dsimp only [SendResultOwn]
          exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    · rw [hdec0] at hdec; injection hdec with h1; subst h1
      rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
      rw [hfpb0] at hfpb; injection hfpb with h3; subst h3
      rw [hst0] at hst; injection hst with h4; injection h4 with h4 _; subst h4
      have hch_len : ch0.links.length ≤ 300000 := by
        rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨_, vn0, _, _, hcv0⟩
        · exact (spqrDecodeState_chain_max_malloc hlen' hdec0 cPb ch0 hch hfp).1
        · have := SpqrSendChainPure.chainFromVn_links_len hcv0; omega
      have hpa_add := hadd_p ch0.links.length hch_len; have hsa_add := hadd_s ch0.links.length hch_len
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b50_chain_panic pl m F K B abortPre callocStack ab _ hab_al0 hab_bnd0 sretPtr stPb0 sOut0
          ch0 ch1 sOut0.msg.epoch msgTag esCap x27 pa3 sa3 hc0
          (by cases hs : sOut0.key <;> rw [hs] at hadd_ok <;> exact hadd_ok) hep_ne hsk_err
          (fun cPb ch hch hfp => by have := (spqrDecodeState_chain_max_malloc hlen' hdec0 cPb ch hch hfp).2; omega)
          (by cases sOut0.key <;> dsimp [physNeed, chainMaxP] at hpa' hpa3 ⊢ <;> omega)
          (by cases sOut0.key <;> dsimp [slotsNeed, chainMaxS] at hsa' hsa3 ⊢ <;> omega) _)
  have hcall := habi rb cap hsp hcap
  dsimp only [spqrSendCoinsPanicAbiSpec] at hcall
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · apply pure_sepConj_elim_left; intro _; apply sepExists_elim; intro rb'
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
  · have hpure : rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
        stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
        SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
        sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true ∧
        physNeed ≤ pa0 ∧ slotsNeed ≤ sa0 :=
      ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hpan, hpa, hsa⟩
    exact Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Cli.SpqrSendVDecTop
