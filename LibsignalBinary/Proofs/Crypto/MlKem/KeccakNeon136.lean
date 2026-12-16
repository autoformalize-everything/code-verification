/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlkemKeccak2_136_06Decomp
import GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

/-!
# Dual-Lane NEON `keccak2<136, {0x06, 0x1f}>` (`SHA3-256` & `SHAKE-256`) V2 Proofs (`KeccakNeon136`)

Unified `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` proofs for both `keccak2_136_06Atom`
(`SHA3-256`) and `keccak2_136_1fAtom` (`SHAKE-256`, `outLen ∈ {32, 128}`), sharing the
block-absorption loop (`B0–B7`) across both variants via `KeccakNeonPermute` and
`KeccakNeonBlockSim` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId BasicBlock Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_136_06Decomp (
  mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
  mlkemKeccak2_136_06_decompiled mlkemKeccak2_136_06_ir_2 mlkemKeccak2_136_06_ir_4
  mlkemKeccak2_136_06_ir_6 mlkemKeccak2_136_06_ir_8
)
open GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp (
  mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
  mlkemKeccak2_136_1f_decompiled mlkemKeccak2_136_1f_ir_2 mlkemKeccak2_136_1f_ir_4
  mlkemKeccak2_136_1f_ir_6 mlkemKeccak2_136_1f_ir_8
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb sha3_256List shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full ptsTo_to_uninit_exact
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccak2_136_06Atom keccak2_136_1fAtom keccakRcAtom
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakXorBlock packDualState packDualState_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorbPrefix_zero keccakAbsorbPrefix_succ keccakAbsorb_eq_final
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs loopSlotsProp
  checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes leBytes128_zero_eq leBytes64_zero_eq packDualState_zero
  zeroChunks ptsTo_zeroChunks_eq padPreLast replicate_split_at pad_pre_strb
  pad_after_strb_merge pad0_split_last pad0_merge_last truncate8_or32_0x80
  ptsTo_split_drop ptsTo_split_block136 single_of_dual_136_06 single_of_dual_136_1f
  umulh_lsr7_magic_eq_div136 condHolds_CC_lt136_iff condHolds_HI_self_false
  condHolds_NE_sub_eq_decide bv64_sub_of_le_nat rem136_src_bound
  loadBlock136CallSpec fnSpecAt_loadBlock136
  squeeze2_136_CallSpec fnSpecAt_squeeze2_136 extract_sha3_256_eq extract_shake256_eq
  argsMatch_c3 argsMatch_c5
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (
  ipm_cut wpOps_append uninitChunks ptsToUninit_eq_chunks BBase BVal BSlot BSemCtx
  bSlotsProp bSlotsProp_append scratchChain bSlotsProp_scratch_eq
  uninit16s_elim_scratchChain scratchChain_bupd_uninit16 packDualState_to_scratchChain
  checkKeccakBlockOps wpOps_jump_of_check wpBlock_ret_of_check wpBlock_condBrNE_of_check
  wpOps_prefix_of_check dualSlotsList scratchSlotsList uninit16SlotsList loopSlotsList
  blkSlotsList pad1PreSlotsList sqzSlotsList
  ptsTo_packDualState_eq_bSlots loopSlotsProp_eq_bSlots ptsTo_blk_eq_bSlots
  ptsTo_pad1Pre_eq_bSlots ptsToUninit16s_eq_bSlots bSlots_sqz_eq_extract
  loopParamsBVal loopExitBVal map_loopParamsBVal map_loopExitBVal
)

/-! ## 1. Variant Dispatch, Loop Specs, & Reflective Block Checkers -/

private def mkCtx136 (ds : BitVec 8) (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (msg0 msg1 : List (BitVec 8)) (pass64 : List (BitVec 64)) : BSemCtx :=
  ⟨17, ds, ab0, s0, s1, msg0, msg1, pass64⟩

private def cfg136 (pl : LinkPlacement) (is1f : Bool) : CallCfg :=
  if is1f then CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv
  else CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv

private def ir136 (is1f : Bool) : VDec.IR.IRFn :=
  if is1f then mlkemKeccak2_136_1fIR else mlkemKeccak2_136_06IR

private def ds136 (is1f : Bool) : BitVec 8 := if is1f then 0x1f#8 else 0x06#8
private def ds64_136 (is1f : Bool) : BitVec 64 := if is1f then 31#64 else 6#64
private def ir2_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_2 else mlkemKeccak2_136_06_ir_2
private def ir4_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_4 else mlkemKeccak2_136_06_ir_4
private def ir6_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_6 else mlkemKeccak2_136_06_ir_6

private theorem ds136_and_80 (is1f : Bool) : ds136 is1f &&& 0x80#8 = 0#8 := by
  cases is1f <;> decide

private def spec06_L1 : KeccakLoopSpec := {
  params := [.lane 11, .lane 23, .lane 16, .lane 9, .lane 19, .lane 18, .lane 4, .lane 12,
             .lane 17, .lane 6, .lane 1, .lane 24, .lane 13, .lane 2, .rcBase, .rcOff,
             .lane 5, .lane 0, .lane 3, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 7), (144#64, some 8), (160#64, some 14)]
  exitArgs := [.pass 0, .pass 1, .lane 0, .lane 1, .lane 2, .lane 3, .lane 4, .lane 5,
               .lane 24, .lane 6, .lane 9, .lane 10, .lane 11, .lane 12, .lane 13, .lane 15,
               .lane 16, .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23,
               .pass 2, .pass 3, .rcBase, .pass 4, .pass 5]
}

private def spec06_L2 : KeccakLoopSpec := {
  params := [.lane 12, .lane 18, .lane 11, .lane 16, .lane 14, .lane 19, .lane 24, .lane 23,
             .lane 1, .lane 2, .lane 17, .lane 13, .lane 5, .lane 0, .lane 3, .rcBase, .rcOff,
             .lane 21, .lane 22, .lane 10, .lane 15, .lane 20, .pass 0, .pass 1, .pass 2]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, some 7), (112#64, some 6),
            (128#64, some 9), (144#64, some 8), (160#64, some 4)]
  exitArgs := [.lane 0, .lane 1, .lane 24, .lane 2, .lane 3, .lane 5, .lane 20, .lane 21,
               .lane 22, .lane 23, .pass 0, .pass 1, .pass 2]
}

private def spec1f_L1 : KeccakLoopSpec :=
  { spec06_L1 with
    params := spec06_L1.params ++ [.pass 6, .pass 7]
    exitArgs := spec06_L1.exitArgs ++ [.pass 6, .pass 7] }

private def spec1f_L2 : KeccakLoopSpec := {
  params := [.lane 11, .lane 16, .lane 12, .lane 18, .lane 7, .lane 23, .lane 24, .lane 1,
             .lane 19, .lane 17, .lane 9, .lane 14, .rcBase, .rcOff, .lane 13, .lane 8,
             .lane 5, .lane 0, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none),
            (112#64, some 2), (128#64, some 3), (144#64, some 6), (160#64, some 4)]
  exitArgs := [.pass 0, .pass 1, .pass 2, .pass 3,
               .lane 24, .lane 0, .lane 1, .lane 8, .lane 9, .lane 10, .lane 11,
               .lane 5, .lane 7, .lane 12, .lane 13, .lane 14, .lane 15, .lane 16,
               .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23]
}

private def specL1 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L1 else spec06_L1
private def specL2 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L2 else spec06_L2

private theorem specL1_chk (is1f : Bool) : checkKeccakLoop (ir136 is1f) 3 4 (specL1 is1f) = true := by
  cases is1f <;> decide +kernel
private theorem specL2_chk (is1f : Bool) : checkKeccakLoop (ir136 is1f) 7 8 (specL2 is1f) = true := by
  cases is1f <;> decide +kernel

private theorem chkShape_06 :
    checkFnCallSpecShape mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
      (CallSig.c 3 1 1040).argLocs (CallSig.c 3 1 1040).retLocs = true := by decide +kernel
private theorem chkShape_1f :
    checkFnCallSpecShape mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
      (CallSig.c 5 1 1136).argLocs (CallSig.c 5 1 1136).retLocs = true := by decide +kernel

-- Straight-line reflective checks (`B2`, `B4`, `B6`, `B8`) for both `0x06` and `0x1f`
private def b2Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.ptr .ab0 176#64, .pass 9, .pass 2, .const64 0#64, .pass 10, .pass 11,
     .pass 8, .pass 7, .pass 6, .pass 5, .pass 3, .pass 1, .pass 4, .pass 2, .pass 0]
  else
    [.ptr .ab0 176#64, .pass 7, .pass 2, .const64 0#64, .pass 8, .pass 9,
     .pass 6, .pass 5, .pass 3, .pass 1, .pass 4, .pass 2, .pass 0]
private def b2PassBVs (is1f : Bool) : List BVal :=
  [.pass 0, .pass 1, .pass 2, .pass 3, .pass 5, .pass 6] ++ if is1f then [.pass 7, .pass 8] else []
private def b2Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal false (.pass 4) (.const64 0#64) (b2PassBVs is1f) (specL1 is1f).params
private def b2Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [29, 16, 24, 34, 13, 14, 2, 20, 23, 8, 10, 32, 19, 5, 55, 37,
                1, 11, 4, 26, 17, 30, 40, 27, 57, 54, 56, 53, 52, 51, 50, 49]
  else [51, 28, 42, 60, 23, 24, 4, 34, 41, 14, 18, 56, 33, 9, 83, 65,
        3, 19, 8, 46, 29, 52, 68, 47, 85, 82, 84, 81, 80, 79]
private theorem chkB2_136 (is1f : Bool) :
    checkKeccakBlockOps 17 ((ir2_136 is1f).ops.drop 7) (b2Env136 is1f)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11)
      (dualSlotsList .ab0 176 false ++ loopSlotsList (specL1 is1f).slots false)
      [(b2Idxs136 is1f, b2Exp136 is1f)] = true := by cases is1f <;> decide +kernel

private def b4In136 (is1f : Bool) : List BVal :=
  loopExitBVal (.pass 4) (b2PassBVs is1f) (specL1 is1f).exitArgs
private def b4T136 (is1f : Bool) : List BVal :=
  [.passAdd 0 1#64, .pass 2, .pass 4, .pass 1, .pass 3, .pass 5, .pass 6] ++
  if is1f then [.pass 7, .pass 8] else []
private def b4F136 (is1f : Bool) : List BVal :=
  [.pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6] ++
  if is1f then [.pass 7, .pass 8] else []
private def b4CIdx136 (is1f : Bool) : Nat := if is1f then 15 else 43
private def b4TIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [17, 28, 26, 51, 27, 25, 24, 23, 22] else [45, 56, 54, 79, 55, 53, 52]
private def b4FIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [51, 28, 27, 26, 25, 24, 23, 22] else [79, 56, 55, 54, 53, 52]
private theorem chkB4_136 (is1f : Bool) :
    checkKeccakBlockOps 17 (ir4_136 is1f).ops (b4In136 is1f).reverse
      (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL1 is1f).slots false)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11)
      [([b4CIdx136 is1f], [.flagsSub 0 1#64 1]), (b4TIdxs136 is1f, b4T136 is1f),
       (b4FIdxs136 is1f, b4F136 is1f)] = true := by cases is1f <;> decide +kernel

private def b6Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.const32 31#32, .pass 9, .ptr .ab0 720#64, .ptr .ab0 720#64, .ptr .ab0 720#64,
     .pass 10, .pass 7, .const64 0#64, .pass 6, .pass 11, .const64 16#64,
     .pass 3, .pass 2, .pass 1, .pass 0, .pass 4, .const64 31#64, .pass 8, .pass 7, .pass 5]
  else
    [.const32 6#32, .pass 7, .ptr .ab0 720#64, .ptr .ab0 720#64, .ptr .ab0 720#64,
     .pass 8, .pass 5, .const64 0#64, .pass 4, .pass 9, .const64 16#64,
     .pass 1, .pass 0, .pass 2, .const64 6#64, .pass 6, .pass 5, .pass 3]
private def b6RcPass (is1f : Bool) : BVal := if is1f then .pass 4 else .pass 2
private def b6PassBVs (is1f : Bool) : List BVal :=
  if is1f then [.pass 0, .pass 1, .pass 2, .pass 3] else [.pass 0, .pass 1, .ptr .ab0 720#64]
private def b6Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal true (b6RcPass is1f) (.const64 0#64) (b6PassBVs is1f) (specL2 is1f).params
private def b6Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [31, 9, 18, 96, 58, 11, 10, 64, 36, 97, 49, 13, 141, 19, 14, 50,
                1, 65, 111, 110, 48, 5, 35, 140, 139, 138, 137]
  else [32, 21, 54, 18, 25, 20, 13, 14, 8, 110, 27, 26, 3, 9, 109, 197,
        168, 142, 141, 55, 19, 126, 196, 195, 187]
private theorem chkB6_136 (is1f : Bool) :
    checkKeccakBlockOps 17 ((ir6_136 is1f).ops.drop 12) (b6Env136 is1f)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11 ++
       blkSlotsList .ab0 576 8 false ++ pad1PreSlotsList .ab0 720 8)
      (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL2 is1f).slots true ++
       blkSlotsList .ab0 576 8 false ++ blkSlotsList .ab0 720 8 true)
      [(b6Idxs136 is1f, b6Exp136 is1f)] = true := by cases is1f <;> decide +kernel

private def b8In06 : List BVal :=
  loopExitBVal (.pass 2) [.ptr (.pass 0) 0#64, .ptr (.pass 1) 0#64, .ptr .ab0 720#64] spec06_L2.exitArgs
private theorem chk06_b8 :
    checkKeccakBlockOps 17 mlkemKeccak2_136_06_ir_8.ops b8In06.reverse
      (loopSlotsList spec06_L2.slots false ++ scratchSlotsList .ab0 176 25 ++
       uninit16SlotsList (.pass 0) 0 2 ++ uninit16SlotsList (.pass 1) 0 2)
      (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
       sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true)
      [([36], [.ptr .ab0 720#64])] = true := by decide +kernel

private def b8In1f : List BVal :=
  loopExitBVal (.pass 4) [.pass 0, .pass 1, .pass 2, .pass 3] spec1f_L2.exitArgs
private def b8CallArgs1f : List BVal :=
  [.ptr .ab0 176#64, .pass 1, .pass 2, .pass 3, .pass 0, .pass 2]
private theorem chk1f_b8 :
    checkKeccakBlockOps 17 (mlkemKeccak2_136_1f_ir_8.ops.take 39) b8In1f.reverse
      (loopSlotsList spec1f_L2.slots false ++ scratchSlotsList .ab0 176 25)
      (scratchSlotsList .ab0 0 11 ++ dualSlotsList .ab0 176 false)
      [([0, 23, 21, 19, 52, 17], b8CallArgs1f)] = true := by decide +kernel

/-! ## 2. Stack Splitting, `B0`/`B5` Helpers, & Unified `B1–B7` Proofs -/

private theorem split_uninit_864 (ab0 : BitVec 64) :
    ptsToUninit ab0 864 =
      (ptsToUninit ab0 176 ∗ ptsToUninit (ab0 + 176#64) 400 ∗
       ptsToUninit (ab0 + 576#64) 136 ∗ ptsToUninit (ab0 + 712#64) 8 ∗
       ptsToUninit (ab0 + 720#64) 136 ∗ ptsToUninit (ab0 + 856#64) 8) := by
  have h := ptsToUninit_eq_chunks ab0 0 [176, 400, 136, 8, 136, 8] (by decide) (by decide)
  simpa [uninitChunks] using h

private theorem split_uninit_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsToUninit (ab0 + BitVec.ofNat 64 off) 136 = uninitChunks ab0 off [32, 32, 32, 32, 8] :=
  ptsToUninit_eq_chunks ab0 off [32, 32, 32, 32, 8] (by decide) (by decide)

private theorem merge_zero_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (List.replicate 136 0#8) =
      zeroChunks ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] :=
  ptsTo_zeroChunks_eq ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] (by decide) (by decide)

private theorem list_eq_2 {α : Type} {xs : List α} (h : xs.length = 2) :
    ∃ a b, xs = [a, b] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h; exact ⟨a, b, rfl⟩

private theorem list_eq_4 {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h; exact ⟨a, b, c, d, rfl⟩

local macro "rcases_extra" hex:term : tactic => `(tactic| (
  first
  | (rcases list_eq_2 $hex with ⟨_, _, _hEx⟩; subst _hEx)
  | (rcases list_eq_4 $hex with ⟨_, _, _, _, _hEx⟩; subst _hEx)))

private abbrev q136 (m : List (BitVec 8)) : Nat := m.length / 136
private abbrev r136 (m : List (BitVec 8)) : Nat := m.length % 136
private abbrev tail136 (m : List (BitVec 8)) : List (BitVec 8) := m.drop (136 * q136 m)
private abbrev rcAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr keccakRcAtom.id
private abbrev slicePts (desc : BitVec 64) (dq : Dfrac) (p0 p1 : BitVec 64)
    (m0 m1 : List (BitVec 8)) : SepProp :=
  ptsTo desc dq (keccakSlicePairBytes p0 m0.length p1 m1.length)
private abbrev wp136 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (is1f : Bool)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bid : Nat) (args : List Val) (tailPost : List Val → SepProp) : SepProp :=
  wpBlock onExit (cfg136 pl is1f) (ir136 is1f) ab post bid args tailPost

local macro "dsimp_mc" : tactic => `(tactic|
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64])

private abbrev B0Spec136 (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (dqDesc : Dfrac) (desc : BitVec 64) (len : Nat)
    (post tailPost : List Val → SepProp) (is1f : Bool) (extraIn extraOut : List (BitVec 64)) : Prop :=
  ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗ ptsToUninit (ab 0 + 176#64) 400) ∗
   ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
     ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
    (if len < 136 then
      wp136 onExit pl is1f ab post 5
        ([.i64 (BitVec.ofNat 64 (len / 136)), .i64 desc, .i64 (BitVec.ofNat 64 len),
          .i64 (rcAddr pl)] ++ extraOut.map .i64) tailPost
     else
      wp136 onExit pl is1f ab post 1
        ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 (len / 136)),
          .i64 (BitVec.ofNat 64 len)] ++ extraOut.map .i64) tailPost))) ⊢
  wp136 onExit pl is1f ab post 0 (.i64 desc :: extraIn.map .i64) tailPost

local macro "prove_b0_136" ab:term:max hlt32:term:max mcfg:ident upat:ipat : tactic => `(tactic| (
  have hrcId : Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_29AtomId = keccakRcAtom.id := rfl
  dsimp only [B0Spec136, wp136, cfg136, ir136, rcAddr, List.map, List.cons_append, List.nil_append]
  try simp only [Bool.false_eq_true]
  simp only [↓reduceIte]
  iStart as [[hd1 hu400] hcont]
  have hsp := ptsToUninit_eq_chunks ($ab 0) 176
    [16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32] (by decide) (by decide)
  simp only [uninitChunks, Nat.reduceAdd] at hsp
  iDestruct (Entails.of_eq hsp) with [hu400] as $upat
  wp_steps
  wp_branch hbr0 <;> (
    rw [condHolds_CC_lt136_iff $hlt32] at hbr0
    try (rw [decide_eq_true_eq] at hbr0)
    try (rw [decide_eq_false_iff_not] at hbr0)
    simp only [hbr0, ↓reduceIte, umulh_lsr7_magic_eq_div136 $hlt32, $mcfg:ident,
      List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [packDualState_zero,
      show ptsTo ($ab 0 + 176#64) .full (List.replicate 400 0#8) =
          zeroChunks ($ab 0) 176 (List.replicate 25 16) from
        ptsTo_zeroChunks_eq ($ab 0) 176 (List.replicate 25 16) (by decide) (by decide)]
    simp only [zeroChunks, List.replicate, Nat.reduceAdd, leBytes128_zero_eq]; iFrame)))

private theorem b0_zero_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc e0 e1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost false [e0, e1] [e0, e1] := by
  prove_b0_136 ab hlt32 mlkemKeccak2_136_06MachCFG [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]

private theorem b0_zero_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc o0 l0 o1 l1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost true [o0, l0, o1, l1] [l1, o0, l0, o1] := by
  prove_b0_136 ab hlt32 mlkemKeccak2_136_1fMachCFG [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]

private theorem b0_zero_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extraIn extraOut : List (BitVec 64))
    (hex : extraOut.length = if is1f then 4 else 2)
    (hin : if is1f then ∃ o0 l0 o1 l1, extraIn = [o0, l0, o1, l1] ∧ extraOut = [l1, o0, l0, o1]
           else extraIn = extraOut)
    (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost is1f extraIn extraOut := by
  cases is1f
  · simp only [Bool.false_eq_true, ↓reduceIte] at hin hex; subst hin
    rcases list_eq_2 hex with ⟨e0, e1, rfl⟩; exact b0_zero_136_06 hlt32
  · simp only [↓reduceIte] at hin; rcases hin with ⟨o0, l0, o1, l1, rfl, rfl⟩
    exact b0_zero_136_1f hlt32

private structure B5Facts (ab0 p0 : BitVec 64) (ds : BitVec 8) (dq0 : Dfrac) (m : List (BitVec 8)) where
  rem0_len : (tail136 m).length = r136 m
  rem0_lt : (tail136 m).length < 136
  rem0_eq : tail136 m = m.drop (q136 m * 136)
  mul_q : ((BitVec.ofNat 64 (q136 m) + (BitVec.ofNat 64 (q136 m) <<< 4)) <<< 3) =
    BitVec.ofNat 64 (136 * q136 m)
  sub_q : BitVec.ofNat 64 m.length - BitVec.ofNat 64 (136 * q136 m) = BitVec.ofNat 64 (r136 m)
  mc0_dst : (ab0 + 576#64).toNat + r136 m ≤ 2 ^ 64
  mc0_src : (p0 + BitVec.ofNat 64 (136 * q136 m)).toNat + r136 m ≤ 2 ^ 64
  sp_msg0 : ptsTo p0 dq0 m =
    (ptsTo p0 dq0 (m.take (136 * q136 m)) ∗ ptsTo (p0 + BitVec.ofNat 64 (136 * q136 m)) dq0 (tail136 m))
  sp0_strb : ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full (List.replicate (136 - r136 m) 0#8) =
    (ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full [0#8] ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + (r136 m + 1))) .full (List.replicate (136 - 1 - r136 m) 0#8))
  hm0_strb : (ptsTo (ab0 + 576#64) .full (tail136 m) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full [ds] ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + (r136 m + 1))) .full (List.replicate (136 - 1 - r136 m) 0#8)) =
    ptsTo (ab0 + 576#64) .full (padPreLast 136 ds (tail136 m))
  hsp0_last : ptsTo (ab0 + 576#64) .full (padPreLast 136 ds (tail136 m)) =
    (ptsTo (ab0 + 576#64) .full ((padPreLast 136 ds (tail136 m)).take 135) ∗
     ptsTo (ab0 + 711#64) .full [(padPreLast 136 ds (tail136 m)).getD 135 0#8])
  hm0_last : (ptsTo (ab0 + 576#64) .full ((padPreLast 136 ds (m.drop (q136 m * 136))).take 135) ∗
     ptsTo (ab0 + 711#64) .full [(padPreLast 136 ds (m.drop (q136 m * 136))).getD 135 0#8 ||| 0x80#8]) =
    ptsTo (ab0 + 576#64) .full (keccakLastBlock 136 ds m)

private theorem mkB5Facts (ab0 p0 : BitVec 64) (ds : BitVec 8) (dq0 : Dfrac) (msg0 : List (BitVec 8))
    (hds80 : ds &&& 0x80#8 = 0#8) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hpad0_bnd : (ab0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Facts ab0 p0 ds dq0 msg0 := by
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : (msg0.length / 136) * 136 ≤ msg0.length := by omega
  have hrem_len : (msg0.drop (136 * (msg0.length / 136))).length = msg0.length % 136 := by simp; omega
  have hrem_lt : (msg0.drop (136 * (msg0.length / 136))).length < 136 := by
    rw [hrem_len]; exact Nat.mod_lt _ (by decide)
  refine ⟨hrem_len, hrem_lt, by rw [Nat.mul_comm], add_lsl4_lsl3_eq_mul136 _, ?_,
    by dsimp only [r136]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_sub_of_le_nat (by dsimp only [q136]; omega) (by omega)]
    congr 1; dsimp only [q136, r136]; omega
  · have := rem136_src_bound (p := p0) (len := msg0.length) (q := msg0.length / 136) hle0 hp0_bnd
    rwa [show msg0.length - (msg0.length / 136) * 136 = msg0.length % 136 by omega] at this
  · have h := ptsTo_split_drop p0 dq0 msg0 ((msg0.length / 136) * 136) hle0 (by omega)
    rwa [Nat.mul_comm] at h
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad_pre_strb (ab0 + 576#64) (rateBytes := 136) (remLen := msg0.length % 136) (by omega) (by decide)
  · have h := pad_after_strb_merge (ab0 + 576#64) (rateBytes := 136) ds
      (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
    rw [hrem_len] at h; simpa only [AtomSep.atomAddr_add_off_add] using h
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_split_last (ab0 + 576#64) (rateBytes := 136) (by decide) ds
        (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_merge_last (ab0 + 576#64) (rateBytes := 136) (by decide) (ds := ds) hds80 msg0 (by decide)

private abbrev B5Spec136 (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (dqDesc dq0 : Dfrac) (desc p0 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (post tailPost : List Val → SepProp)
    (is1f : Bool) (extra : List (BitVec 64)) : Prop :=
  ((CodeAtomLoaded memcpyAtom pl ∗ ptsTo desc dqDesc (leBytes64 p0) ∗
    ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
    ptsTo p0 dq0 msg0 ∗ ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 720#64) 136) ∗
   ((ptsTo desc dqDesc (leBytes64 p0) ∗
     ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
     ptsTo p0 dq0 msg0 ∗ ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
     ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) -∗
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 (r136 msg0)),
        .i64 (BitVec.ofNat 64 (136 * q136 msg0)), .i64 (ds64_136 is1f),
        .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)) ⊢
  wp136 onExit pl is1f ab post 5
    ([.i64 (BitVec.ofNat 64 (q136 msg0)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
      .i64 (rcAddr pl)] ++ extra.map .i64) tailPost

local macro "prove_b5_136" pl:term:max hpl:term:max onExit:term:max ab:term:max
    dq0:term:max p0:term:max msg0:term:max hlen_eq:ident hlt32:term:max
    hp0_bnd:term:max hpad0_bnd:term:max ds:term:max upat:ipat vpat:ipat : tactic => `(tactic| (
  have bf := mkB5Facts ($ab 0) $p0 $ds $dq0 $msg0 (by decide) $hlt32 $hp0_bnd $hpad0_bnd
  have hrep := replicate_split_at ($ab 0 + 576#64) (rateBytes := 136) (remLen := r136 $msg0)
    (Nat.le_of_lt (Nat.mod_lt ($msg0).length (show 0 < 136 by decide))) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hrep
  dsimp only [B5Spec136, wp136, cfg136, ir136, ds136, ds64_136, List.map, List.cons_append, List.nil_append]
  try simp only [Bool.false_eq_true]
  simp only [↓reduceIte]
  iStart as [[#hmc hd0 hd3 hm0 hupad0 hupad1] hcont]
  have hsp0 := split_uninit_136_pad ($ab 0) 576; simp only [uninitChunks, Nat.reduceAdd] at hsp0
  iDestruct (Entails.of_eq hsp0) with [hupad0] as $upat
  wp_steps
  iApply (ipm_cut (ptsTo ($ab 0 + 576#64) .full (List.replicate 136 0#8)))
  iSplitR [hd0 hd3 hm0 hupad1 hcont]
  · rw [merge_zero_136_pad]; simp only [zeroChunks, Nat.reduceAdd, leBytes128_zero_eq, leBytes64_zero_eq]; iFrame
  iIntros hpad0; rw [bf.mul_q, bf.sub_q]
  iDestruct (Entails.of_eq hrep) with [hpad0] as [hpad0_pre hpad0_tail]
  iDestruct (Entails.of_eq bf.sp_msg0) with [hm0] as [hm0_pre hm0_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := $onExit) (entry := ($pl).symAddr "memcpy")
    (dq := $dq0) (dstBs := List.replicate (r136 $msg0) 0#8)
    (srcBs := tail136 $msg0) (n := r136 $msg0) (stackNeed := 0)
    (memcpy_sym_ok $dq0 _ _ ($hpl).sym_memcpy) (hn := by dsimp only [r136]; omega)) with [#hmc] as #hmc0
  wp_call (memcpyFullCallSpec $dq0 (List.replicate (r136 $msg0) 0#8) (tail136 $msg0) (r136 $msg0) 0)
  iSplitL [hpad0_pre hm0_rem]
  · dsimp_mc; iSplitL []
    · iPureIntro; exact ⟨by simp, bf.rem0_len, rfl, bf.mc0_dst, bf.mc0_src⟩
    · iFrame
  dsimp_mc; iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0_rem]
  iDestruct (Entails.of_eq bf.sp_msg0.symm) with [hm0_pre hm0_rem] as hm0
  iDestruct (Entails.of_eq bf.sp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
  wp_steps
  iDestruct (Entails.of_eq bf.hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
  iDestruct (Entails.of_eq bf.hsp0_last) with [hpad0_prelast] as [hpad0_135 hpad0_last]
  have hsp1 := split_uninit_136_pad ($ab 0) 720; simp only [uninitChunks, Nat.reduceAdd] at hsp1
  iDestruct (Entails.of_eq hsp1) with [hupad1] as $vpat
  wp_steps
  rw [truncate8_or32_0x80, leBytes128_zero_eq, leBytes64_zero_eq, bf.rem0_eq]
  iDestruct (Entails.of_eq bf.hm0_last) with [hpad0_135 hpad0_last] as hpad0
  iApply (ipm_cut (ptsTo ($ab 0 + 720#64) .full (List.replicate 136 0#8)))
  iSplitR [hd0 hd3 hm0 hpad0 hcont]
  · rw [merge_zero_136_pad]; simp only [zeroChunks, Nat.reduceAdd]; iFrame
  iIntros hpad1
  wp_branch hbr5
  · rw [$hlen_eq:ident, condHolds_HI_self_false] at hbr5; cases hbr5
  · try rw [show BitVec.zeroExtend 64 6#32 = 6#64 from rfl]
    try rw [show BitVec.zeroExtend 64 0x1f#32 = 31#64 from rfl]
    iApply hcont; iFrame))

private theorem b5_pad_136_06 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 e0 e1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost false [e0, e1] := by
  prove_b5_136 pl hpl onExit ab dq0 p0 msg0 hlen_eq hlt32 hp0_bnd hpad0_bnd 0x06#8 [u0 u1 u2 u3 u4] [v0 v1 v2 v3 v4]

private theorem b5_pad_136_1f {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 e0 e1 e2 e3 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost true [e0, e1, e2, e3] := by
  prove_b5_136 pl hpl onExit ab dq0 p0 msg0 hlen_eq hlt32 hp0_bnd hpad0_bnd 0x1f#8 [u0 u1 u2 u3 u4] [v0 v1 v2 v3 v4]

private theorem b5_pad_136 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost is1f extra := by
  cases is1f
  · rcases list_eq_2 hex with ⟨e0, e1, rfl⟩
    exact b5_pad_136_06 hpl hlen_eq hlt32 hp0_bnd hpad0_bnd
  · rcases list_eq_4 hex with ⟨e0, e1, e2, e3, rfl⟩
    exact b5_pad_136_1f hpl hlen_eq hlt32 hp0_bnd hpad0_bnd

private theorem b2_prefix_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 dq1 : Dfrac}
    {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (k : Nat) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hk1_le : (k + 1) * 136 ≤ msg0.length) :
    let q := msg0.length / 136
    let blk0 := (msg0.drop (k * 136)).take 136
    let blk1 := (msg1.drop (k * 136)).take 136
    let s0 := keccakAbsorbPrefix 17 msg0 k
    let s1 := keccakAbsorbPrefix 17 msg1 k
    let s0x := keccakXorBlock 17 s0 blk0
    let s1x := keccakXorBlock 17 s1 blk1
    let c2 := mkCtx136 (ds136 is1f) (ab 0) s0x s1x msg0 msg1
      ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
        rcAddr pl] ++ extra ++
       [((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3),
        BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4), BitVec.ofNat 64 k <<< 4])
    ((CodeAtomLoaded loadBlock136Atom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState s0 s1)) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full (packDualState s0x s1x)) -∗
      wpOps onExit (cfg136 pl is1f) ab ((ir2_136 is1f).ops.drop 7) ((b2Env136 is1f).map (BVal.denote c2))
        (fun env => VDec.V2.wpTerm onExit (cfg136 pl is1f)
          (fun bid args => wp136 onExit pl is1f ab post bid args tailPost)
          post (ir2_136 is1f).term env (ir136 is1f).allocas ab tailPost))) ⊢
    wp136 onExit pl is1f ab post 2
      ([.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (rcAddr pl),
        .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136
  set blk0 := (msg0.drop (k * 136)).take 136; set blk1 := (msg1.drop (k * 136)).take 136
  set s0 := keccakAbsorbPrefix 17 msg0 k; set s1 := keccakAbsorbPrefix 17 msg1 k
  have hlbId :
      Generated.Crypto.rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
      loadBlock136Atom.id := rfl
  cases is1f <;>
    (rcases_extra hex
     simp only [wp136, cfg136, ir136, ir2_136, b2Env136, ds136, mkCtx136, Bool.false_eq_true, ↓reduceIte,
       List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
     iStart as [[#hlb hdesc hm0 hm1 hst] hcont]
     iApply (VDec.V2.wpBlock_step (by rfl))
     conv =>
       arg 3
       first
         | (rw [← List.take_append_drop 7 mlkemKeccak2_136_06_ir_2.ops]
            dsimp only [mlkemKeccak2_136_06_ir_2, List.take, List.cons_append, List.nil_append])
         | (rw [← List.take_append_drop 7 mlkemKeccak2_136_1f_ir_2.ops]
            dsimp only [mlkemKeccak2_136_1f_ir_2, List.take, List.cons_append, List.nil_append])
     wp_steps
     iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega))) with [hm0] as [hm0_pre hm0_blk hm0_post]
     iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega))) with [hm1] as [hm1_pre hm1_blk hm1_post]
     iDestruct (fnSpecAt_loadBlock136 (pl := pl) (onExit := onExit) (dqDesc := dqDesc)
       (dq0 := dq0) (dq1 := dq1) (p0 := p0) (len0 := msg0.length) (p1 := p1) (len1 := msg1.length)
       (off := 136 * k) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)) with [#hlb] as #hlbFn
     wp_call (loadBlock136CallSpec dqDesc dq0 dq1 p0 msg0.length p1 msg1.length (136 * k) s0 s1 blk0 blk1)
     iSplitL []; · rw [hlbId]; iExact hlbFn
     iSplitL [hst hdesc hm0_blk hm1_blk]
     · simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
         List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
       iSplitL []; · iPureIntro; exact ⟨add_lsl4_lsl3_eq_mul136 k, by simp [blk0]; omega, by simp [blk1]; omega,
         by omega, by omega, hlt32, by omega, by omega, by omega⟩
       · iFrame
     simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
     iIntros [hst hdesc hm0_blk hm1_blk]
     iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)).symm) with [hm0_pre hm0_blk hm0_post] as hm0
     iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)).symm) with [hm1_pre hm1_blk hm1_post] as hm1
     dsimp only [mlkemKeccak2_136_06_ir_2, mlkemKeccak2_136_1f_ir_2]
     iApply hcont; iFrame)

private theorem keccak136_block_loop {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} (dqDesc dq0 dq1 : Dfrac)
    {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hge136 : 136 ≤ msg0.length) :
    ((CodeAtomLoaded loadBlock136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState) ∗
      scratchChain (ab 0) 0 11) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full
         (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
           (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
       scratchChain (ab 0) 0 11) -∗
      wp136 onExit pl is1f ab post 5
        ([.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
          .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)) ⊢
    wp136 onExit pl is1f ab post 1
      ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 (msg0.length / 136)),
        .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
  set q := msg0.length / 136
  have hq_pos : 0 < q := Nat.div_pos hge136 (by decide)
  have hq_lt : q < 2 ^ 64 := by omega
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hir2_term : (ir2_136 is1f).term = .jump 3 (b2Idxs136 is1f) := by cases is1f <;> rfl
  have hir4_blk : (ir136 is1f).blocks[4]? = some (ir4_136 is1f) := by cases is1f <;> rfl
  have hir4_term : (ir4_136 is1f).term = .condBr (.flags .NE (b4CIdx136 is1f)) 2 (b4TIdxs136 is1f) 5 (b4FIdxs136 is1f) := by
    cases is1f <;> rfl
  let Inv : Nat → VDec.IR.BlockId → List Val → SepProp := fun rem bid args =>
    ∃ₛ k : Nat,
      ⌜bid = 2 ∧ k < q ∧ rem = q - k ∧
        args = [.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (rcAddr pl),
                .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64⌝ ∗
      CodeAtomLoaded loadBlock136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
      scratchChain (ab 0) 0 11 ∗
      ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
        scratchChain (ab 0) 0 11) -∗
       wp136 onExit pl is1f ab post 5
         ([.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
           .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)
  have hloop := VDec.V2.wpBlock_nat_loop (onExit := onExit) (cfg := cfg136 pl is1f) (fn := ir136 is1f)
    (allocaBase := ab) (post := post) (tailPost := tailPost) Inv (by
      intro rem bid args ih; dsimp only [Inv]
      iStart as ⟨k, %hp, #hlb, #hrc, hdesc, hm0, hm1, hst, hscr, hcont⟩
      rcases hp with ⟨rfl, hk_lt, hrem_eq, rfl⟩
      have hk1_le : (k + 1) * 136 ≤ msg0.length := by omega
      set blk0 := (msg0.drop (k * 136)).take 136; set blk1 := (msg1.drop (k * 136)).take 136
      set s0 := keccakAbsorbPrefix 17 msg0 k; set s1 := keccakAbsorbPrefix 17 msg1 k
      set s0x := keccakXorBlock 17 s0 blk0; set s1x := keccakXorBlock 17 s1 blk1
      let c2 := mkCtx136 (ds136 is1f) (ab 0) s0x s1x msg0 msg1
        ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
          rcAddr pl] ++ extra ++
         [((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3),
          BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4), BitVec.ofNat 64 k <<< 4])
      iApply (b2_prefix_136 (dqDesc := dqDesc) (dq0 := dq0) (dq1 := dq1) is1f k extra hex hlen_eq hlt32 hp0_bnd hp1_bnd hk1_le)
      iSplitL [hdesc hm0 hm1 hst]; · iFrame
      iIntros [hdesc hm0 hm1 hst]
      rw [hir2_term]
      iApply (wpOps_jump_of_check c2 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) (chkB2_136 is1f))
      iSplitL [hst hscr]
      · rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 176 false,
          bSlotsProp_scratch_eq c2 .ab0 0 11]
        dsimp only [BBase.denote, c2, mkCtx136]; iFrame
      iIntros hsl2
      have hsl2_eq : bSlotsProp c2 (dualSlotsList .ab0 176 false ++ loopSlotsList (specL1 is1f).slots false) =
          (ptsTo (ab 0 + 176#64) .full (packDualState s0x s1x) ∗ loopSlotsProp (ab 0) s0x s1x (specL1 is1f).slots) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 176 false, ← loopSlotsProp_eq_bSlots c2 _ false]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c2, mkCtx136]
      iDestruct (Entails.of_eq hsl2_eq) with [hsl2] as [hst hslots]
      have hpass2 : (b2PassBVs is1f).map (BVal.denote c2) =
          [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length)] ++
          extra.map .i64 := by cases is1f <;> (rcases_extra hex; rfl)
      dsimp only [b2Exp136]
      rw [map_loopParamsBVal c2 false (.pass 4) (.const64 0#64) (rcAddr pl) 0#64 _ _ rfl rfl, hpass2]
      iApply (wpBlock_keccak24_of_check (specL1 is1f) (specL1_chk is1f) s0x s1x _)
      iSplitL []; · iExact hrc
      iSplitL [hslots]; · iExact hslots
      iIntros [_hrc hslots]
      let c4 := mkCtx136 (ds136 is1f) (ab 0) (keccakF1600 s0x) (keccakF1600 s1x) msg0 msg1
        ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
          rcAddr pl] ++ extra)
      have hb4 : evalLoopExitArgs (keccakF1600 s0x) (keccakF1600 s1x) (rcAddr pl)
          ([.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length)] ++
            extra.map .i64) (specL1 is1f).exitArgs = (b4In136 is1f).map (BVal.denote c4) := by
        dsimp only [b4In136]
        rw [map_loopExitBVal c4 (.pass 4) (rcAddr pl) _ _ rfl]
        congr 1; cases is1f <;> (rcases_extra hex; rfl)
      rw [hb4]
      iApply (wpBlock_condBrNE_of_check c4 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) hir4_blk hir4_term (chkB4_136 is1f))
      iDestruct (packDualState_to_scratchChain (ab 0) 176 s0x s1x) with [hst] as hstScr
      iSplitL [hstScr hslots]
      · rw [bSlotsProp_append, bSlotsProp_scratch_eq c4 .ab0 176 25, ← loopSlotsProp_eq_bSlots c4 _ false]
        dsimp only [BBase.denote, c4, mkCtx136]; iFrame
      iIntros hsl4
      have hsl4_eq : bSlotsProp c4 (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11) =
          (ptsTo (ab 0 + 176#64) .full (packDualState (keccakF1600 s0x) (keccakF1600 s1x)) ∗
           scratchChain (ab 0) 0 11) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c4 .ab0 176 false, bSlotsProp_scratch_eq c4 .ab0 0 11]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c4, mkCtx136]
      iDestruct (Entails.of_eq hsl4_eq) with [hsl4] as [hst hscr]
      have hb4T : (b4T136 is1f).map (BVal.denote c4) =
          [.i64 (BitVec.ofNat 64 k + 1#64), .i64 desc, .i64 (rcAddr pl),
           .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64 := by
        cases is1f <;> (rcases_extra hex; rfl)
      have hb4F : (b4F136 is1f).map (BVal.denote c4) =
          [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
           .i64 (rcAddr pl)] ++ extra.map .i64 := by
        cases is1f <;> (rcases_extra hex; rfl)
      rw [hb4T, hb4F]
      simp only [BVal.denote, Val.asFlags, c4, mkCtx136,
        List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by simp [BitVec.ofNat_add],
        condHolds_NE_sub_eq_decide (by omega) hq_lt,
        ← keccakAbsorbPrefix_succ 17 msg0 k, ← keccakAbsorbPrefix_succ 17 msg1 k]
      by_cases hne : k + 1 ≠ q
      · rw [decide_eq_true hne]; simp only [↓reduceIte]
        iApply (ih (q - (k + 1)) (by omega) 2 _); dsimp only [Inv]; iExists (k + 1)
        iSplitL []; · iPureIntro; exact ⟨rfl, by omega, rfl, rfl⟩
        iFrame
      · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show k + 1 = q from Classical.byContradiction hne]; iApply hcont; iFrame)
  have hb1 : wp136 onExit pl is1f ab post 2
        ([.i64 0#64, .i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 q),
          .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost ⊢
      wp136 onExit pl is1f ab post 1
        ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 q),
          .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
    cases is1f <;> (
      rcases_extra hex
      dsimp only [wp136, cfg136, ir136, List.map, List.cons_append, List.nil_append]
      try simp only [Bool.false_eq_true]
      simp only [↓reduceIte]
      iStart as h; wp_steps; wp_jump; iExact h)
  iStart as [[#hlb #hrc hdesc hm0 hm1 hst hscr] hcont]
  iApply (hb1)
  rw [show packDualState keccakZeroState keccakZeroState =
      packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) by
    rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
  iApply (hloop q 2 _); dsimp only [Inv]; iExists 0
  iSplitL []; · iPureIntro; exact ⟨rfl, hq_pos, by omega, rfl⟩
  iFrame

private def l2PassArgs (is1f : Bool) (ab0 : BitVec 64) (extra : List (BitVec 64)) : List Val :=
  if is1f then extra.map .i64 else extra.map .i64 ++ [.i64 (ab0 + 720#64)]

private theorem b6_prefix_136 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq1 : Dfrac} {desc p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    let q := msg0.length / 136
    let remLen := msg0.length % 136
    let rem1 := msg1.drop ((msg1.length / 136) * 136)
    let c6 := mkCtx136 (ds136 is1f) (ab 0) (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q) msg0 msg1
      (extra ++ [rcAddr pl, desc, p1, BitVec.ofNat 64 remLen,
        BitVec.ofNat 64 (136 * q), ab 0 + BitVec.ofNat 64 (720 + remLen),
        p1 + BitVec.ofNat 64 (136 * q), desc + 16#64])
    ((CodeAtomLoaded memcpyAtom pl ∗ ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
      ptsTo p1 dq1 msg1 ∗ ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 720#64) .full ((padPreLast 136 (ds136 is1f) rem1).take 135) ∗
       ptsTo (ab 0 + 855#64) .full [(padPreLast 136 (ds136 is1f) rem1).getD 135 0#8]) -∗
      wpOps onExit (cfg136 pl is1f) ab ((ir6_136 is1f).ops.drop 12) ((b6Env136 is1f).map (BVal.denote c6))
        (fun env => VDec.V2.wpTerm onExit (cfg136 pl is1f)
          (fun bid args => wp136 onExit pl is1f ab post bid args tailPost)
          post (ir6_136 is1f).term env (ir136 is1f).allocas ab tailPost))) ⊢
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 remLen), .i64 (BitVec.ofNat 64 (136 * q)),
        .i64 (ds64_136 is1f), .i64 (rcAddr pl)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136; set remLen := msg0.length % 136; set rem1 := msg1.drop (136 * q)
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hdiv1 := Nat.div_add_mod msg1.length 136
  have hle1 : q * 136 ≤ msg1.length := by omega
  have hrem1_len : rem1.length = remLen := by simp [rem1, remLen]; omega
  have hrem1_lt : rem1.length < 136 := by rw [hrem1_len]; exact Nat.mod_lt _ (by decide)
  have hrem1_eq : rem1 = msg1.drop ((msg1.length / 136) * 136) := by simp [rem1, hq_eq, Nat.mul_comm]
  have hmc1_src : (p1 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p1) (len := msg1.length) (q := q) hle1 hp1_bnd
    rwa [show msg1.length - q * 136 = remLen by omega] at this
  have hsp_msg1 := ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg1
  have hsp1_strb := pad_pre_strb (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  let ds := ds136 is1f
  cases is1f <;>
    (rcases_extra hex
     simp only [wp136, cfg136, ir136, ir6_136, b6Env136, ds136, ds64_136, mkCtx136, Bool.false_eq_true, ↓reduceIte,
       List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
     iStart as [[#hmc hd2 hm1 hpad1] hcont]
     iApply (VDec.V2.wpBlock_step (by rfl))
     conv =>
       arg 3
       first
         | (rw [← List.take_append_drop 12 mlkemKeccak2_136_06_ir_6.ops]
            dsimp only [mlkemKeccak2_136_06_ir_6, List.take, List.cons_append, List.nil_append])
         | (rw [← List.take_append_drop 12 mlkemKeccak2_136_1f_ir_6.ops]
            dsimp only [mlkemKeccak2_136_1f_ir_6, List.take, List.cons_append, List.nil_append])
     wp_steps
     iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)))
       with [hpad1] as [hpad1_pre hpad1_tail]
     iDestruct (Entails.of_eq hsp_msg1) with [hm1] as [hm1_pre hm1_rem]
     iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
       (dq := dq1) (dstBs := List.replicate remLen 0#8) (srcBs := rem1) (n := remLen) (stackNeed := 0)
       (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy)) with [#hmc] as #hmc1
     wp_call (memcpyFullCallSpec dq1 (List.replicate remLen 0#8) rem1 remLen 0)
     iSplitL [hpad1_pre hm1_rem]
     · dsimp_mc; iSplitL []; · iPureIntro; exact ⟨by simp, hrem1_len, rfl, by omega, hmc1_src⟩
       iFrame
     dsimp_mc; iIntros %_mc1 [%hmc1_ret hpad1_msg hm1_rem]
     iDestruct (Entails.of_eq hsp_msg1.symm) with [hm1_pre hm1_rem] as hm1
     iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
     iterate 4 wp_step
     have hm1_strb := pad_after_strb_merge (ab 0 + 720#64) (rateBytes := 136) ds rem1 hrem1_lt (by decide)
     rw [hrem1_len] at hm1_strb
     simp only [ds, ds136, Bool.false_eq_true, ↓reduceIte, AtomSep.atomAddr_add_off_add] at hm1_strb
     iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
     have hsp1_last := pad0_split_last (ab 0 + 720#64) (rateBytes := 136) (by decide) ds rem1 hrem1_lt (by decide)
     simp only [ds, ds136, Bool.false_eq_true, ↓reduceIte, AtomSep.atomAddr_add_off_add] at hsp1_last
     iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_135 hpad1_last]
     rw [hmc1_ret, hrem1_eq]
     dsimp only [mlkemKeccak2_136_06_ir_6, mlkemKeccak2_136_1f_ir_6]
     try rw [show BitVec.truncate 32 6#64 = 6#32 from rfl]
     try rw [show BitVec.truncate 32 31#64 = 31#32 from rfl]
     iApply hcont; iFrame)

private theorem keccak136_b6_to_b8 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (dqDesc dq1 : Dfrac) {desc p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    let q := msg0.length / 136
    let s0f := keccakAbsorb 17 (ds136 is1f) msg0
    let s1f := keccakAbsorb 17 (ds136 is1f) msg1
    ((CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
      scratchChain (ab 0) 0 11 ∗
      ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
      ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       loopSlotsProp (ab 0) s0f s1f (specL2 is1f).slots ∗ scratchChain (ab 0) 176 25 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 720#64) 136) -∗
      wp136 onExit pl is1f ab post 8
        (evalLoopExitArgs s0f s1f (rcAddr pl)
          (l2PassArgs is1f (ab 0) extra) (specL2 is1f).exitArgs) tailPost)) ⊢
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)), .i64 (BitVec.ofNat 64 (136 * q)),
        .i64 (ds64_136 is1f), .i64 (rcAddr pl)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136; set remLen := msg0.length % 136
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hir6_term : (ir6_136 is1f).term = .jump 7 (b6Idxs136 is1f) := by cases is1f <;> rfl
  let c6 := mkCtx136 (ds136 is1f) (ab 0) (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q) msg0 msg1
    (extra ++ [rcAddr pl, desc, p1, BitVec.ofNat 64 remLen,
      BitVec.ofNat 64 (136 * q), ab 0 + BitVec.ofNat 64 (720 + remLen),
      p1 + BitVec.ofNat 64 (136 * q), desc + 16#64])
  iStart as [[#hmc #hrc hd2 hm1 hst hscr hpad0 hpad1] hcont]
  iApply (b6_prefix_136 hpl (dqDesc := dqDesc) (dq1 := dq1) is1f extra hex hlen_eq hlt32 hp1_bnd hpad1_bnd)
  iSplitL [hd2 hm1 hpad1]; · iFrame
  iIntros [hd2 hm1 hpad1_135 hpad1_last]
  rw [hir6_term]
  iApply (wpOps_jump_of_check c6 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) (chkB6_136 is1f))
  iSplitL [hst hscr hpad0 hpad1_135 hpad1_last]
  · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      ← ptsTo_packDualState_eq_bSlots c6 .ab0 176 false, bSlotsProp_scratch_eq c6 .ab0 0 11,
      ← ptsTo_blk_eq_bSlots c6 .ab0 576 8 false rfl (by decide),
      ← ptsTo_pad1Pre_eq_bSlots c6 .ab0 720 8 rfl (by decide) (ds136_and_80 is1f)]
    dsimp only [BBase.denote, BSemCtx.s0, BSemCtx.s1, BSemCtx.blk0, BSemCtx.pad1Pre, BSemCtx.rateBytes, c6, mkCtx136]
    iFrame
  iIntros hsl6
  have hsl6_eq :
      bSlotsProp c6 (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL2 is1f).slots true ++
        blkSlotsList .ab0 576 8 false ++ blkSlotsList .ab0 720 8 true) =
      (((scratchChain (ab 0) 176 25 ∗ loopSlotsProp (ab 0) c6.s0' c6.s1' (specL2 is1f).slots) ∗
        ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0)) ∗
       ptsTo (ab 0 + 720#64) .full (keccakLastBlock 136 (ds136 is1f) msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c6 .ab0 176 25, ← loopSlotsProp_eq_bSlots c6 _ true,
      ← ptsTo_blk_eq_bSlots c6 .ab0 576 8 false rfl (by decide),
      ← ptsTo_blk_eq_bSlots c6 .ab0 720 8 true rfl (by decide)]; rfl
  iDestruct (Entails.of_eq hsl6_eq) with [hsl6] as [[[hstScr hslots] hpad0] hpad1]
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 (ds136 is1f) msg0)) with [hpad0] as hu576
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 (ds136 is1f) msg1)) with [hpad1] as hu720
  have hrc6 : (b6RcPass is1f).denote c6 = .i64 (rcAddr pl) := by
    cases is1f <;> (rcases_extra hex; rfl)
  have hpass6 : (b6PassBVs is1f).map (BVal.denote c6) = l2PassArgs is1f (ab 0) extra := by
    cases is1f <;> (rcases_extra hex; rfl)
  dsimp only [b6Exp136]
  rw [map_loopParamsBVal c6 true (b6RcPass is1f) (.const64 0#64) (rcAddr pl) 0#64 _ _ hrc6 rfl, hpass6]
  iApply (wpBlock_keccak24_of_check (specL2 is1f) (specL2_chk is1f) c6.s0' c6.s1' _)
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  have hs0f : keccakF1600 c6.s0' = keccakAbsorb 17 (ds136 is1f) msg0 :=
    (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg0).symm
  have hs1f : keccakF1600 c6.s1' = keccakAbsorb 17 (ds136 is1f) msg1 := by
    dsimp only [c6, BSemCtx.s1', BSemCtx.blk1, BSemCtx.rateBytes, mkCtx136]
    rw [← hq_eq]; exact (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg1).symm
  rw [hs0f, hs1f]; iApply hcont; iFrame

/-! ## 3. Shared Body Driver, `B8` Squeezes, & Exported AAPCS64 `AbiCallOk` Contracts -/

private theorem keccak136_body_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (dqDesc dq0 dq1 : Dfrac) {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extraIn extraOut : List (BitVec 64))
    (hex : extraOut.length = if is1f then 4 else 2)
    (hin : if is1f then ∃ o0 l0 o1 l1, extraIn = [o0, l0, o1, l1] ∧ extraOut = [l1, o0, l0, o1]
           else extraIn = extraOut)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64) :
    let s0f := keccakAbsorb 17 (ds136 is1f) msg0
    let s1f := keccakAbsorb 17 (ds136 is1f) msg1
    ((CodeAtomLoaded loadBlock136Atom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit (ab 0) 864) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       loopSlotsProp (ab 0) s0f s1f (specL2 is1f).slots ∗ scratchChain (ab 0) 176 25 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 712#64) 8 ∗
       ptsToUninit (ab 0 + 720#64) 136 ∗ ptsToUninit (ab 0 + 856#64) 8) -∗
      wp136 onExit pl is1f ab post 8
        (evalLoopExitArgs s0f s1f (rcAddr pl)
          (l2PassArgs is1f (ab 0) extraOut) (specL2 is1f).exitArgs) tailPost)) ⊢
    wp136 onExit pl is1f ab post 0 (.i64 desc :: extraIn.map .i64) tailPost := by
  dsimp only
  have hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iStart as [[#hlb #hmc #hrc hdesc hm0 hm1 h864] hcont]
  iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
    with [hdesc] as [hd0 hd1 hd2 hd3]
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0))) with [h864] as
    [hu176 hu400 hupad0 hupad0_8 hupad1 hupad1_8]
  iApply (uninit16s_elim_scratchChain (ab 0) 0 11 (by decide))
  iSplitL [hu176]; · rw [BitVec.add_zero]; iExact hu176
  iIntros hscr
  iApply (b0_zero_136 (dqDesc := dqDesc) is1f extraIn extraOut hex hin hlt32)
  iSplitL [hd1 hu400]; · iFrame
  iIntros [hd1 hst]
  by_cases hlt136 : msg0.length < 136 <;> (
    simp only [hlt136, ↓reduceIte]
    first
    | rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [Nat.div_eq_of_lt hlt136, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
    | (iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
       iApply (keccak136_block_loop dqDesc dq0 dq1 is1f extraOut hex hlen_eq hlt32 hp0_bnd hp1_bnd (by omega))
       iSplitL [hdesc hm0 hm1 hst hscr]; · iFrame
       iIntros [hdesc hm0 hm1 hst hscr]
       iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
        with [hdesc] as [hd0 hd1 hd2 hd3])
    iApply (b5_pad_136 hpl (dqDesc := dqDesc) (dq0 := dq0) is1f extraOut hex hlen_eq hlt32 hp0_bnd hpad0_bnd)
    iSplitL [hd0 hd3 hm0 hupad0 hupad1]; · iFrame
    iIntros [hd0 hd3 hm0 hpad0 hpad1]
    iApply (keccak136_b6_to_b8 hpl dqDesc dq1 is1f extraOut hex hlen_eq hlt32 hp1_bnd hpad1_bnd)
    iSplitL [hd2 hm1 hst hscr hpad0 hpad1]; · iFrame
    iIntros [hd2 hm1 hslots hstScr hu576 hu720]
    iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
      with [hd0 hd1 hd2 hd3] as hdesc
    iApply hcont; iFrame)

private theorem hu176_bupd (ab0 : BitVec 64) :
    scratchChain ab0 0 11 ⊢ |==> ptsToUninit ab0 176 := by
  simpa [BitVec.add_zero] using scratchChain_bupd_uninit16 ab0 0 11 (by decide)

private def keccak2_136_06CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 1040)
    (pre := fun desc out0 out1 =>
      ⌜msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit out0 32 ∗ ptsToUninit out1 32)
    (post := fun desc out0 out1 _ =>
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1))

private theorem keccak2_136_06_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit (cfg136 pl false) (KeccakNeonLoadedCtx pl) (ir136 false)
      (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  rcases argsMatch_c3 hargs with ⟨desc, out0, out1, rfl⟩
  have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := le_trans (hbounds 0 864 rfl) (by decide)
  simp only [keccak2_136_06CallSpec, CallSpec.fn3, CallSpec.a64, VDec.V2.abiValsOfVals,
    AtomSep.ABI.V2.AbiVal.as64, ir136, Bool.false_eq_true, ↓reduceIte,
    VDec.IR.allocasUninit, mlkemKeccak2_136_06IR]
  dsimp only [CallSpec.listGetD, List.map, VDec.V2.abiValOfVal]
  iStart as [#hctx hpre halloc]; unfold KeccakNeonLoadedCtx
  iDestruct hctx as [#hlb #_hsqz #_h06 #_h1f #_h72 #hmc #hrc]
  iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]; iDestruct halloc as [h864 _hemp]
  rcases hp with ⟨hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  iApply (keccak136_body_ok hpl dqDesc dq0 dq1 false [out0, out1] [out0, out1] rfl rfl hlen_eq hlt32 hp0_bnd hp1_bnd hab_bnd)
  iSplitL [hdesc hm0 hm1 h864]; · iFrame
  iIntros [hdesc hm0 hm1 hslots hstScr hu576 hupad0_8 hu720 hupad1_8]
  let c8 := mkCtx136 0x06#8 (ab 0) (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1)
    msg0 msg1 [out0, out1, rcAddr pl]
  have hb8 : evalLoopExitArgs (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1)
      (rcAddr pl) (l2PassArgs false (ab 0) [out0, out1]) spec06_L2.exitArgs =
      b8In06.map (BVal.denote c8) := by
    simp only [b8In06, l2PassArgs, Bool.false_eq_true, ↓reduceIte]
    rw [map_loopExitBVal c8 (.pass 2) (rcAddr pl) _ _ rfl]
    simp only [List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote, c8, mkCtx136,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.add_zero]
  simp only [ds136, specL2, Bool.false_eq_true, ↓reduceIte]
  rw [hb8]
  iApply (wpBlock_ret_of_check c8 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide)
    (show (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide) (by rfl) (by rfl) chk06_b8)
  iSplitL [hslots hstScr ho0 ho1]
  · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      ← loopSlotsProp_eq_bSlots c8 _ false, bSlotsProp_scratch_eq c8 .ab0 176 25,
      ← ptsToUninit16s_eq_bSlots c8 (.pass 0) 0 2 (by decide),
      ← ptsToUninit16s_eq_bSlots c8 (.pass 1) 0 2 (by decide)]
    simp only [BBase.denote, c8, mkCtx136, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
    iFrame
  iIntros hsl8
  have hsl8_eq :
      bSlotsProp c8 (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
        sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true) =
      (((scratchChain (ab 0) 0 11 ∗ scratchChain (ab 0) 176 25) ∗
        ptsTo out0 .full (sha3_256List msg0)) ∗ ptsTo out1 .full (sha3_256List msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c8 .ab0 0 11, bSlotsProp_scratch_eq c8 .ab0 176 25,
      bSlots_sqz_eq_extract c8 (.pass 0) 0 2 false (show 2 * 2 ≤ 17 by decide) (by decide),
      bSlots_sqz_eq_extract c8 (.pass 1) 0 2 true (show 2 * 2 ≤ 17 by decide) (by decide)]
    simp only [BBase.denote, c8, mkCtx136, Bool.false_eq_true, ↓reduceIte,
      show 16 * 2 = 32 from rfl, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
    rw [extract_sha3_256_eq msg0, extract_sha3_256_eq msg1]
  iDestruct (Entails.of_eq hsl8_eq) with [hsl8] as [[[hscr11 hscr25] ho0] ho1]
  iMod (hu176_bupd (ab 0)) with [hscr11] as hu176
  iMod (scratchChain_bupd_uninit16 (ab 0) 176 25 (by decide)) with [hscr25] as hu400
  iModIntro
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
    with [hu176 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
  simp only [VDec.IR.allocasUninit]
  iFrame

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_06Atom) (m := mlkemKeccak2_136_06MachCFG)
    (pl := pl) [0xac, 0x464, 0x4b4] (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl <;>
        first | exact hpl.ven_k88_06_load | exact hpl.ven_k88_06_mc0 | exact hpl.ven_k88_06_mc1) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := KeccakNeonLoadedCtx pl)
    keccak2_136_06Atom mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
    (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) 16
    (by unfold KeccakNeonLoadedCtx; iStart as [_ _ hc _ _ _ _]; iExact hc)
    hven mlkemKeccak2_136_06_decompiled
    (keccak2_136_06_v2_ok hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_06CallSpec, CallSpec.fn3, CallSig.c, mlkemKeccak2_136_06Hints])
    (hchkShape := chkShape_06)
  have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn <;>
    (intros; dsimp only [keccak2_136_06Spec, keccak2_136_06CallSpec, CallSpec.fn3,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
     rw [hg3]; dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
       List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]; exact Entails.rfl)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_136_06 (keccak2_136_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

private def keccak2_136_1fCallSpec (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec where
  sig := CallSig.c 5 1 1136
  pre := fun args =>
    let a i := (args.getD i (.gpr 0#64)).as64
    ⌜(outLen = 32 ∨ outLen = 128) ∧ a 2 = BitVec.ofNat 64 outLen ∧ a 4 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    slicePts (a 0) dqDesc p0 p1 msg0 msg1 ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit (a 1) outLen ∗ ptsToUninit (a 3) outLen
  post := fun args _ =>
    let a i := (args.getD i (.gpr 0#64)).as64
    slicePts (a 0) dqDesc p0 p1 msg0 msg1 ∗ ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo (a 1) .full (shake256List outLen msg0) ∗ ptsTo (a 3) .full (shake256List outLen msg1)

private theorem keccak2_136_1f_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit (cfg136 pl true) (KeccakNeonLoadedCtx pl) (ir136 true)
      (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  rcases argsMatch_c5 hargs with ⟨desc, out0, outLen0, out1, outLen1, rfl⟩
  have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := le_trans (hbounds 0 864 rfl) (by decide)
  simp only [keccak2_136_1fCallSpec, VDec.V2.abiValsOfVals, List.getD_eq_getElem?_getD,
    AtomSep.ABI.V2.AbiVal.as64, ir136, ↓reduceIte, VDec.IR.allocasUninit, mlkemKeccak2_136_1fIR]
  dsimp only [List.map, VDec.V2.abiValOfVal, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  iStart as [#hctx hpre halloc]; unfold KeccakNeonLoadedCtx
  iDestruct hctx as [#hlb #hsqz #_h06 #_h1f #_h72 #hmc #hrc]
  iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]; iDestruct halloc as [h864 _hemp]
  rcases hp with ⟨hout, rfl, rfl, hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  iApply (keccak136_body_ok hpl dqDesc dq0 dq1 true
    [out0, BitVec.ofNat 64 outLen, out1, BitVec.ofNat 64 outLen]
    [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1]
    rfl ⟨_, _, _, _, rfl, rfl⟩ hlen_eq hlt32 hp0_bnd hp1_bnd hab_bnd)
  iSplitL [hdesc hm0 hm1 h864]; · iFrame
  iIntros [hdesc hm0 hm1 hslots hstScr hu576 hupad0_8 hu720 hupad1_8]
  let c8 := mkCtx136 0x1f#8 (ab 0) (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1)
    msg0 msg1 [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1, rcAddr pl]
  have hb8 : evalLoopExitArgs (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1)
      (rcAddr pl)
      (l2PassArgs true (ab 0) [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1])
      spec1f_L2.exitArgs = b8In1f.map (BVal.denote c8) := by
    simp only [b8In1f, l2PassArgs, ↓reduceIte]
    rw [map_loopExitBVal c8 (.pass 4) (rcAddr pl) _ _ rfl]
    simp only [List.map, BVal.denote, c8, mkCtx136, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [ds136, specL2, ↓reduceIte]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [hb8, ← List.map_reverse, ← List.take_append_drop 39 mlkemKeccak2_136_1f_ir_8.ops]
  iApply (wpOps_append _ _ _ _)
  iApply (wpOps_prefix_of_check c8 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide)
    (show (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide) chk1f_b8)
  iSplitL [hslots hstScr]
  · rw [bSlotsProp_append, ← loopSlotsProp_eq_bSlots c8 _ false, bSlotsProp_scratch_eq c8 .ab0 176 25]
    dsimp only [BBase.denote, c8, mkCtx136]; iFrame
  iIntros env' [%hcallArgs hsl8]
  have hsl8_eq : bSlotsProp c8 (scratchSlotsList .ab0 0 11 ++ dualSlotsList .ab0 176 false) =
      (scratchChain (ab 0) 0 11 ∗ ptsTo (ab 0 + 176#64) .full (packDualState c8.s0 c8.s1)) := by
    rw [bSlotsProp_append, bSlotsProp_scratch_eq c8 .ab0 0 11, ← ptsTo_packDualState_eq_bSlots c8 .ab0 176 false]; rfl
  iDestruct (Entails.of_eq hsl8_eq) with [hsl8] as [hscr11 hst]
  dsimp only [mlkemKeccak2_136_1f_ir_8, List.drop]
  iDestruct (fnSpecAt_squeeze2_136 (pl := pl) (onExit := onExit) (dqS := .full)
    (s0 := c8.s0) (s1 := c8.s1) hout) with [#hsqz] as #hsqzFn
  iApply (VDec.V2.wpOps_call (spec := squeeze2_136_CallSpec outLen .full c8.s0 c8.s1)
    (hchk := by
      simp only [cfg136, ↓reduceIte, CallCfg.ofFn, VDec.V2.CallCfg.checkCall, squeeze2_136_CallSpec]
      decide))
  rw [hcallArgs]
  dsimp only [b8CallArgs1f, List.map, BVal.denote, BBase.denote, BSemCtx.pass64, c8, mkCtx136,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal]
  iSplitL []
  · have hsqzId :
        Generated.Crypto.rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
        squeeze2_136Atom.id := rfl
    simp only [cfg136, ↓reduceIte, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemKeccak2_136_1fMachCFG,
      LinkPlacement.targetBase, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hsqzId]
    iExact hsqzFn
  iSplitL [hst ho0 ho1]
  · simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨trivial, trivial, trivial⟩
    iFrame
  simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
  iIntros _rv %_hval [hst ho0 ho1]
  iApply (VDec.V2.wpOps_nil)
  iMod (hu176_bupd (ab 0)) with [hscr11] as hu176
  iMod (ptsTo_to_uninit_exact (packDualState_length c8.s0 c8.s1)) with [hst] as hu400
  wp_ret_raw
  rw [extract_shake256_eq hout msg0, extract_shake256_eq hout msg1]
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
    with [hu176 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
  simp only [VDec.IR.allocasUninit]
  iFrame

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_1fAtom) (m := mlkemKeccak2_136_1fMachCFG)
    (pl := pl) [0xb4, 0x46c, 0x4bc, 0x91c] (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl <;>
        first | exact hpl.ven_k88_1f_load | exact hpl.ven_k88_1f_mc0 | exact hpl.ven_k88_1f_mc1 | exact hpl.ven_k88_1f_sqz) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := KeccakNeonLoadedCtx pl)
    keccak2_136_1fAtom mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
    (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) 96
    (by unfold KeccakNeonLoadedCtx; iStart as [_ _ _ hc _ _ _]; iExact hc)
    hven mlkemKeccak2_136_1f_decompiled
    (keccak2_136_1f_v2_ok hpl onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_1fCallSpec, CallSig.c, mlkemKeccak2_136_1fHints])
    (hchkShape := chkShape_1f)
  have hg5 : AtomSep.ABI.V2.RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn <;>
    (intros; dsimp only [keccak2_136_1fSpec, keccak2_136_1fCallSpec, CallSig.readArgs, CallSig.readRets, CallSig.c]
     rw [hg5]; dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
       Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]; exact Entails.rfl)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  single_of_dual_136_1f (keccak2_136_1f_atom_ok hpl onExit outLen dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136
