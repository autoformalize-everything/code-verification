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
import GeneratedLean.VDec.MlkemKeccak2_72_06Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

/-!
# Dual-Lane NEON `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B Inputs) V2 Proof (`KeccakNeon72`)

Proves `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` contracts (`keccak2_72_06_atom_ok` and
`keccak2_72_06_single_atom_ok`) for `keccak2_72_06Atom` on ProofLib V2, discharging the 24-round
`Keccak-f[1600]` loop via `KeccakNeonPermute` and both straight-line XOR/squeeze blocks (`B3`, `B5`)
via `KeccakNeonBlockSim` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_72_06Decomp (
  mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
  mlkemKeccak2_72_06_decompiled mlkemKeccak2_72_06_ir_2 mlkemKeccak2_72_06_ir_3
  mlkemKeccak2_72_06_ir_5
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb sha3_512List
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full ptsTo_to_uninit_exact
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccakRcAtom KeccakNeonPlacement KeccakNeonLoadedCtx packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  umulh_lsr6_eq_zero_of_lt72 keccakLastBlock keccakLastBlock_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes leBytes128_zero_eq leBytes64_zero_eq packDualState_zero
  zeroChunks ptsTo_zeroChunks_eq replicate_split_at pad_pre_strb pad_after_strb_merge
  pad0_split_last pad0_merge_last truncate8_or32_0x80 condHolds_HI_self_false
  single_of_dual_72_06 extract_sha3_512_eq argsMatch_c3
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (
  uninitChunks ptsToUninit_eq_chunks BBase BVal BSemCtx bSlotsProp_append ipm_cut
  checkKeccakBlockOps wpOps_jump_of_check wpBlock_ret_of_check
  dualSlotsList scratchSlotsList scratchChain bSlotsProp_scratch_eq
  uninit16SlotsList loopSlotsList blkSlotsList pad1PreSlotsList sqzSlotsList
  ptsTo_packDualState_eq_bSlots loopSlotsProp_eq_bSlots ptsTo_blk_eq_bSlots
  ptsTo_pad1Pre_eq_bSlots ptsToUninit16s_eq_bSlots bSlots_sqz_eq_extract scratchChain_bupd_uninit16
  loopParamsBVal loopExitBVal map_loopParamsBVal map_loopExitBVal
)

/-! ## 1. Arithmetic, Loop Reflection Spec, & Block Sim Checks -/

private def spec72 : KeccakLoopSpec := {
  params := [.lane 18, .lane 7, .lane 11, .lane 16, .lane 9, .lane 14, .lane 19, .lane 5,
             .lane 0, .lane 12, .lane 17, .lane 13, .lane 10, .lane 15, .lane 23, .lane 24,
             .rcBase, .rcOff, .lane 20, .lane 21, .lane 8, .lane 22, .pass 0, .pass 1, .pass 2]
  slots := [(176#64, none), (192#64, some 1), (208#64, some 6), (224#64, some 2),
            (240#64, none), (256#64, none), (272#64, none), (288#64, none),
            (304#64, some 3), (320#64, none), (336#64, none), (352#64, none),
            (368#64, none), (384#64, some 4)]
  exitArgs := [.lane 0, .lane 5, .pass 0, .lane 7, .pass 1, .pass 2]
}

private theorem spec72_check : checkKeccakLoop mlkemKeccak2_72_06IR 4 5 spec72 = true := by decide +kernel

private theorem keccak72_chkShape :
    checkFnCallSpecShape mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
      (CallSig.c 3 1 720).argLocs (CallSig.c 3 1 720).retLocs = true := by decide +kernel

private def b3Env72 : List BVal :=
  [.ptr .ab0 400#64, .const32 6#32, .pass 6, .ptr .ab0 480#64, .ptr .ab0 480#64, .ptr .ab0 480#64,
   .pass 4, .pass 5, .const64 0#64, .pass 4, .pass 7, .const64 0x10#64,
   .pass 1, .pass 0, .pass 2, .const64 6#64, .const64 0#64, .pass 5, .pass 3]
private def b3Exp72 : List BVal :=
  loopParamsBVal true (.pass 2) (.const64 0#64) [.pass 0, .pass 1, .ptr .ab0 480#64] spec72.params
private theorem chk72_b3 :
    checkKeccakBlockOps 9 (mlkemKeccak2_72_06_ir_3.ops.drop 13) b3Env72
      (dualSlotsList .ab0 0 false ++ blkSlotsList .ab0 400 4 false ++ pad1PreSlotsList .ab0 480 4)
      (scratchSlotsList .ab0 0 11 ++ loopSlotsList spec72.slots true ++
       blkSlotsList .ab0 400 4 false ++ blkSlotsList .ab0 480 4 true)
      [([7, 11, 62, 0, 12, 83, 84, 28, 74, 104, 61, 69, 52, 51, 17, 108,
         135, 66, 22, 1, 5, 18, 134, 133, 125], b3Exp72)] true = true := by decide +kernel

private def b5In72 : List BVal :=
  loopExitBVal (.pass 2) [.ptr (.pass 0) 0#64, .ptr (.pass 1) 0#64, .ptr .ab0 480#64] spec72.exitArgs
private theorem chk72_b5 :
    checkKeccakBlockOps 9 mlkemKeccak2_72_06_ir_5.ops b5In72.reverse
      (loopSlotsList spec72.slots false ++
       uninit16SlotsList (.pass 0) 0 4 ++ uninit16SlotsList (.pass 1) 0 4)
      (scratchSlotsList .ab0 176 14 ++
       sqzSlotsList (.pass 0) 0 4 false ++ sqzSlotsList (.pass 1) 0 4 true)
      [([30], [.ptr .ab0 480#64])] = true := by decide +kernel

private theorem umulh_lsr6_eq_zero {len : Nat} (hlen : len < 72) :
    ((((BitVec.ofNat 64 len).zeroExtend 128 *
        (((((0xe38f#64 &&& 0xffffffff0000ffff#64) ||| 0x8e380000#64) &&& 0xffff0000ffffffff#64) |||
          0x38e300000000#64) &&& 0xffffffffffff#64 ||| 0xe38e000000000000#64).zeroExtend 128) >>> 64).truncate 64) >>> 6 =
      0#64 := by
  have hc :
      (((((0xe38f#64 &&& 0xffffffff0000ffff#64) ||| 0x8e380000#64) &&& 0xffff0000ffffffff#64) |||
        0x38e300000000#64) &&& 0xffffffffffff#64 ||| 0xe38e000000000000#64) = 0xe38e38e38e38e38f#64 := by
    decide
  rw [hc]; exact umulh_lsr6_eq_zero_of_lt72 hlen

private theorem condHolds_CC_lt72 {len : Nat} (hlen : len < 72) :
    Arm64.ConditionHolds .CC (subPState (BitVec.ofNat 64 len) 0x48#64) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, Bool.not_eq_true',
    decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega), show (0x48#64 : BitVec 64).toNat = 72 from rfl]
  omega

/-! ## 2. Stack Splitting & Block Proofs (`B2`, `B3→B4→B5`) -/

private theorem split_uninit_560_b0 (ab0 : BitVec 64) :
    ptsToUninit ab0 560 =
      (ptsToUninit ab0 288 ∗ ptsToUninit (ab0 + 288#64) 16 ∗ ptsToUninit (ab0 + 304#64) 96 ∗
       ptsToUninit (ab0 + 400#64) 72 ∗ ptsToUninit (ab0 + 472#64) 8 ∗
       ptsToUninit (ab0 + 480#64) 72 ∗ ptsToUninit (ab0 + 552#64) 8) := by
  simpa [uninitChunks] using ptsToUninit_eq_chunks ab0 0 [288, 16, 96, 72, 8, 72, 8] (by decide) (by decide)

private theorem merge_uninit_560_end (ab0 : BitVec 64) :
    ptsToUninit ab0 560 =
      (ptsToUninit ab0 176 ∗ ptsToUninit (ab0 + 176#64) 224 ∗
       ptsToUninit (ab0 + 400#64) 72 ∗ ptsToUninit (ab0 + 472#64) 8 ∗
       ptsToUninit (ab0 + 480#64) 72 ∗ ptsToUninit (ab0 + 552#64) 8) := by
  simpa [uninitChunks] using ptsToUninit_eq_chunks ab0 0 [176, 224, 72, 8, 72, 8] (by decide) (by decide)

private theorem split_uninit_72_pad (ab0 : BitVec 64) (off : Nat) :
    ptsToUninit (ab0 + BitVec.ofNat 64 off) 72 = uninitChunks ab0 off [32, 32, 8] :=
  ptsToUninit_eq_chunks ab0 off [32, 32, 8] (by decide) (by decide)

private theorem merge_zero_72_pad (ab0 : BitVec 64) (off : Nat) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (List.replicate 72 0#8) =
      zeroChunks ab0 off [16, 16, 16, 16, 8] :=
  ptsTo_zeroChunks_eq ab0 off [16, 16, 16, 16, 8] (by decide) (by decide)

private def b2InitEnv72 (desc rcBase out0 out1 : BitVec 64) (len0 : Nat) : List Val :=
  [.i64 out1, .i64 out0, .i64 rcBase,
   .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
   .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
   .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
   .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
   .i64 (BitVec.ofNat 64 len0), .v128 0#128, .v128 0#128, .v128 0#128,
   .i64 desc, .v128 0#128, .i64 0#64]

private theorem keccak72_b2_zero_state {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc p0 rcBase out0 out1 : BitVec 64}
    {len0 : Nat} {opsRest : List VDec.IR.Op} {K : List Val → SepProp} :
    ((ptsTo desc dqDesc (leBytes64 p0) ∗
      ptsToUninit (ab 0) 288 ∗ ptsTo (ab 0 + 288#64) .full (List.replicate 16 0#8) ∗
      ptsToUninit (ab 0 + 304#64) 96 ∗ ptsToUninit (ab 0 + 400#64) 72) ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (ab 0) .full (packDualState keccakZeroState keccakZeroState) ∗
       ptsTo (ab 0 + 400#64) .full (List.replicate 72 0#8)) -∗
      wpOps onExit cfg ab opsRest
        (.i64 (ab 0 + 432#64) :: .i64 (ab 0 + 400#64) :: .i64 0#64 :: .i64 (ab 0 + 464#64) ::
         .i64 (ab 0 + 0x160#64) :: .i64 0x160#64 :: .i64 (ab 0) :: .i64 (ab 0 + 368#64) ::
         .i64 (ab 0 + 0xf0#64) :: .i64 0xf0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0xb0#64) :: .i64 0xb0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x140#64) :: .i64 0x140#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0xd0#64) :: .i64 0xd0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x100#64) :: .i64 0x100#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x90#64) :: .i64 0x90#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x70#64) :: .i64 0x70#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x50#64) :: .i64 0x50#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x30#64) :: .i64 0x30#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 384#64) :: .i64 (BitVec.ofNat 64 len0) ::
         .i64 (ab 0 + 0x20#64) :: .i64 0x20#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x130#64) :: .i64 0x130#64 :: .i64 (ab 0) ::
         .i64 (BitVec.ofNat 64 len0) :: .i64 p0 :: .i64 (ab 0 + 0xe0#64) :: .i64 0xe0#64 ::
         .i64 (ab 0) :: .i64 (ab 0) :: .i64 p0 :: .i64 0#64 ::
         .i64 (ab 0 + 0xc0#64) :: .i64 0xc0#64 :: .i64 (ab 0) ::
         .v128 0#128 :: .i64 0#64 :: .i64 0#64 ::
         b2InitEnv72 desc rcBase out0 out1 len0) K)) ⊢
    wpOps onExit cfg ab (mlkemKeccak2_72_06_ir_2.ops.take 77 ++ opsRest)
      (b2InitEnv72 desc rcBase out0 out1 len0) K := by
  iStart as [[hd0 hu288 hz288 hu96 hupad0] hcont]
  have hsp288 := ptsToUninit_eq_chunks (ab 0) 0 [32, 16, 32, 32, 32, 32, 16, 16, 16, 16, 16, 32] (by decide) (by decide)
  simp only [uninitChunks, Nat.reduceAdd, BitVec.add_zero] at hsp288
  iDestruct (Entails.of_eq hsp288) with [hu288] as [u0 u32 u48 u80 u112 u144 u176 u192 u208 u224 u240 u256]
  have hsp96 := ptsToUninit_eq_chunks (ab 0) 304 [16, 32, 16, 16, 16] (by decide) (by decide)
  simp only [uninitChunks, Nat.reduceAdd] at hsp96
  iDestruct (Entails.of_eq hsp96) with [hu96] as [u304 u320 u352 u368 u384]
  have hup0 := split_uninit_72_pad (ab 0) 400; simp only [uninitChunks, Nat.reduceAdd] at hup0
  iDestruct (Entails.of_eq hup0) with [hupad0] as [up0 up32 up64]
  dsimp only [mlkemKeccak2_72_06_ir_2, b2InitEnv72, List.take, List.cons_append, List.nil_append]
  wp_steps
  simp only [show (0#64 : BitVec 64) <<< 3 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_zero]
  iApply hcont
  have hz400 : ptsTo (ab 0) .full (packDualState keccakZeroState keccakZeroState) =
      zeroChunks (ab 0) 0 (List.replicate 25 16) := by
    have h := ptsTo_zeroChunks_eq (ab 0) 0 (List.replicate 25 16) (by decide) (by decide)
    rw [show (List.replicate 25 16).sum = 400 from rfl, BitVec.add_zero] at h
    rw [packDualState_zero]; exact h
  rw [hz400, merge_zero_72_pad (ab 0) 400]
  simp only [zeroChunks, List.replicate, Nat.reduceAdd, BitVec.add_zero, leBytes128_zero_eq, leBytes64_zero_eq]; iFrame

local macro "dsimp_mc72" : tactic => `(tactic|
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64])

private theorem keccak72_b3_to_end {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq1 : Dfrac} {desc p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt0 : msg0.length < 72) (hlt1 : msg1.length < 72)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64) :
    ((CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
      ptsToUninit out0 64 ∗ ptsToUninit out1 64 ∗
      ptsTo (ab 0) .full (packDualState keccakZeroState keccakZeroState) ∗
      ptsTo (ab 0 + 400#64) .full (keccakLastBlock 72 0x06#8 msg0) ∗
      ptsTo (ab 0 + 480#64) .full (List.replicate 72 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1) ∗
       ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 176#64) 224 ∗
       ptsToUninit (ab 0 + 400#64) 72 ∗ ptsToUninit (ab 0 + 480#64) 72) -∗
      post [.i64 (ab 0 + 480#64)])) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints 0 .sysv)
      mlkemKeccak2_72_06IR ab post 3
      [.i64 desc, .i64 (BitVec.ofNat 64 msg0.length), .i64 0#64, .i64 6#64,
       .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost := by
  iStart as [[#hmc #hrc hd2 hm1 ho0 ho1 hz400 hpad0 hpad1] hcont]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [← List.take_append_drop 13 mlkemKeccak2_72_06_ir_3.ops]
  dsimp only [mlkemKeccak2_72_06_ir_3, List.take, List.cons_append, List.nil_append]
  wp_steps
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 480#64) (rateBytes := 72) (remLen := msg1.length) (by omega) (by decide)))
    with [hpad1] as [hpad1_pre hpad1_tail]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq1) (dstBs := List.replicate msg1.length 0#8) (srcBs := msg1) (n := msg1.length) (stackNeed := 0)
    (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy)) with [#hmc] as #hmc1
  wp_call (memcpyFullCallSpec dq1 (List.replicate msg1.length 0#8) msg1 msg1.length 0)
  iSplitL [hpad1_pre hm1]
  · dsimp_mc72; iSplitL []; · iPureIntro; exact ⟨by simp, rfl, by rw [hlen_eq], hpad1_bnd, hp1_bnd⟩
    iFrame
  dsimp_mc72; iIntros %_mc1 [%hmc1_ret hpad1_msg hm1]
  have hsp1_strb := pad_pre_strb (ab 0 + 480#64) (rateBytes := 72) (remLen := msg1.length) hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
  rw [hlen_eq]; wp_steps
  have hm1_strb := pad_after_strb_merge (ab 0 + 480#64) (rateBytes := 72) 0x06#8 msg1 hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hm1_strb
  iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
  have hsp1_last := pad0_split_last (ab 0 + 480#64) (rateBytes := 72) (by decide) 0x06#8 msg1 hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_last
  iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_71 hpad1_last]
  have hdrop1 : msg1.drop ((msg1.length / 72) * 72) = msg1 := by rw [Nat.div_eq_of_lt hlt1]; simp
  rw [hmc1_ret]
  let c3 : BSemCtx := ⟨9, 0x06#8, ab 0, keccakZeroState, keccakZeroState, msg0, msg1,
    [out0, out1, pl.atomAddr keccakRcAtom.id, desc, p1, BitVec.ofNat 64 msg1.length,
     ab 0 + BitVec.ofNat 64 (480 + msg1.length), desc + 0x10#64]⟩
  iApply (wpOps_jump_of_check c3 rfl (by dsimp only [c3]; decide) (by dsimp only [c3]; decide)
    (by dsimp only [c3]; decide) chk72_b3 (hz := fun _ => ⟨rfl, rfl⟩))
  iSplitL [hz400 hpad0 hpad1_71 hpad1_last]
  · rw [bSlotsProp_append, bSlotsProp_append,
      ← ptsTo_packDualState_eq_bSlots c3 .ab0 0 false,
      ← ptsTo_blk_eq_bSlots c3 .ab0 400 4 false rfl (by decide),
      ← ptsTo_pad1Pre_eq_bSlots c3 .ab0 480 4 rfl (by decide) (by dsimp only [c3]; decide)]
    simp only [BBase.denote, BSemCtx.pad1Pre, BSemCtx.rateBytes, c3, BitVec.add_zero, hdrop1]; iFrame
  iIntros hsl3
  have hsl3_eq :
      KeccakNeonBlockSim.bSlotsProp c3
        (scratchSlotsList .ab0 0 11 ++ loopSlotsList spec72.slots true ++
         blkSlotsList .ab0 400 4 false ++ blkSlotsList .ab0 480 4 true) =
      (((scratchChain (ab 0) 0 11 ∗
         KeccakNeonPermute.loopSlotsProp (ab 0) c3.s0' c3.s1' spec72.slots) ∗
        ptsTo (ab 0 + 400#64) .full (keccakLastBlock 72 0x06#8 msg0)) ∗
       ptsTo (ab 0 + 480#64) .full (keccakLastBlock 72 0x06#8 msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c3 .ab0 0 11, ← loopSlotsProp_eq_bSlots c3 _ true,
      ← ptsTo_blk_eq_bSlots c3 .ab0 400 4 false rfl (by decide),
      ← ptsTo_blk_eq_bSlots c3 .ab0 480 4 true rfl (by decide)]; rfl
  iDestruct (Entails.of_eq hsl3_eq) with [hsl3] as [[[hscr11 hslots] hpad0] hpad1]
  have hscr11_u : scratchChain (ab 0) 0 11 ⊢ |==> ptsToUninit (ab 0) 176 := by
    simpa [BitVec.add_zero] using scratchChain_bupd_uninit16 (ab 0) 0 11 (by decide)
  iMod (hscr11_u) with [hscr11] as hu176
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 72 0x06#8 msg0)) with [hpad0] as hu400
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 72 0x06#8 msg1)) with [hpad1] as hu480
  dsimp only [b3Exp72]
  rw [map_loopParamsBVal c3 true (.pass 2) (.const64 0#64) (pl.atomAddr keccakRcAtom.id) 0#64 _ _ rfl rfl]
  iApply (wpBlock_keccak24_of_check spec72 spec72_check c3.s0' c3.s1'
    [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)])
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  let c5 : BSemCtx := ⟨9, 0x06#8, ab 0, keccakF1600 c3.s0', keccakF1600 c3.s1', msg0, msg1,
    [out0, out1, pl.atomAddr keccakRcAtom.id]⟩
  have hb5 : KeccakNeonPermute.evalLoopExitArgs c5.s0 c5.s1 (pl.atomAddr keccakRcAtom.id)
      [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)] spec72.exitArgs = b5In72.map (BVal.denote c5) := by
    dsimp only [b5In72]; rw [map_loopExitBVal c5 (.pass 2) (pl.atomAddr keccakRcAtom.id) _ _ rfl]
    simp only [List.map, BVal.denote, BBase.denote, c5, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
  rw [hb5]
  iApply (wpBlock_ret_of_check c5 rfl (by dsimp only [c5]; decide) (by dsimp only [c5]; decide)
    (by dsimp only [c5]; decide) (by rfl) (by rfl) chk72_b5)
  iSplitL [hslots ho0 ho1]
  · rw [bSlotsProp_append, bSlotsProp_append, ← loopSlotsProp_eq_bSlots c5 _ false,
      ← ptsToUninit16s_eq_bSlots c5 (.pass 0) 0 4 (by decide),
      ← ptsToUninit16s_eq_bSlots c5 (.pass 1) 0 4 (by decide)]
    simp only [BBase.denote, c5, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]; iFrame
  iIntros hsl5
  have hsl5_eq :
      KeccakNeonBlockSim.bSlotsProp c5
        (scratchSlotsList .ab0 176 14 ++ sqzSlotsList (.pass 0) 0 4 false ++ sqzSlotsList (.pass 1) 0 4 true) =
      ((scratchChain (ab 0) 176 14 ∗ ptsTo out0 .full (sha3_512List msg0)) ∗
       ptsTo out1 .full (sha3_512List msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_scratch_eq c5 .ab0 176 14,
      bSlots_sqz_eq_extract c5 (.pass 0) 0 4 false (by dsimp only [c5]; decide) (by decide),
      bSlots_sqz_eq_extract c5 (.pass 1) 0 4 true (by dsimp only [c5]; decide) (by decide)]
    simp only [BBase.denote, c5, c3, BSemCtx.s0', BSemCtx.s1',
      BSemCtx.blk0, BSemCtx.blk1, BSemCtx.rateBytes, Bool.false_eq_true, ↓reduceIte,
      show 8 * 9 = 72 from rfl, show 16 * 4 = 64 from rfl,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.add_zero, extract_sha3_512_eq hlt0, extract_sha3_512_eq hlt1]
  iDestruct (Entails.of_eq hsl5_eq) with [hsl5] as [[hscr14 ho0] ho1]
  iMod (scratchChain_bupd_uninit16 (ab 0) 176 14 (by decide)) with [hscr14] as hu224
  iModIntro; dsimp only [List.map, BVal.denote, BBase.denote, c5]; iApply hcont; iFrame

/-! ## 3. Main V2 Proof & Exported AAPCS64 `AbiCallOk` Contracts -/

private def Keccak72Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_72_06Atom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak72Ctx (pl : LinkPlacement) : SepPersistent (Keccak72Ctx pl) := by
  unfold Keccak72Ctx; infer_instance

private def keccak2_72_06CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 720)
    (pre := fun desc out0 out1 =>
      ⌜msg0.length = msg1.length ∧ msg0.length < 72 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit out0 64 ∗ ptsToUninit out1 64)
    (post := fun desc out0 out1 _ =>
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1))

private theorem keccak2_72_06_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit (CallCfg.ofFn pl mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints 0 .sysv)
      (Keccak72Ctx pl) mlkemKeccak2_72_06IR (keccak2_72_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  rcases argsMatch_c3 hargs with ⟨desc, out0, out1, rfl⟩
  have hab_bnd : (ab 0).toNat + 560 ≤ 2 ^ 64 := le_trans (hbounds 0 560 rfl) (by decide)
  dsimp only [keccak2_72_06CallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64,
    VDec.IR.allocasUninit, mlkemKeccak2_72_06IR]
  iStart as [#hctx hpre halloc]; unfold Keccak72Ctx; iDestruct hctx as [#hcode #hmc #hrc]
  iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]; iDestruct halloc as [h560 _hemp]
  rcases hp with ⟨hlen_eq, hlt0, hp0_bnd, hp1_bnd⟩
  have hlt1 : msg1.length < 72 := by omega
  have hpad0_bnd : (ab 0 + 400#64).toNat + msg0.length ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
    with [hdesc] as [hd0 hd1 hd2 hd3]
  iDestruct (Entails.of_eq (split_uninit_560_b0 (ab 0))) with [h560] as
    [hu288 hu288_16 hu96 hupad0 hupad0_8 hupad1 hupad1_8]
  wp_steps; rw [leBytes128_zero_eq]; wp_branch hbr0
  · rw [umulh_lsr6_eq_zero hlt0]
    simp only [mlkemKeccak2_72_06MachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
    iApply (VDec.V2.wpBlock_step (by rfl))
    rw [← List.take_append_drop 77 mlkemKeccak2_72_06_ir_2.ops]
    iApply (keccak72_b2_zero_state (dqDesc := dqDesc) (p0 := p0) (len0 := msg0.length))
    iSplitL [hd0 hu288 hu288_16 hu96 hupad0]; · iFrame
    iIntros [hd0 hz400 hpad0]
    dsimp only [mlkemKeccak2_72_06_ir_2, b2InitEnv72, List.drop]; wp_steps
    iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 400#64) (rateBytes := 72) (remLen := msg0.length) (by omega) (by decide)))
      with [hpad0] as [hpad0_pre hpad0_tail]
    iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
      (dq := dq0) (dstBs := List.replicate msg0.length 0#8) (srcBs := msg0) (n := msg0.length) (stackNeed := 0)
      (memcpy_sym_ok dq0 _ _ hpl.sym_memcpy)) with [#hmc] as #hmc0
    wp_call (memcpyFullCallSpec dq0 (List.replicate msg0.length 0#8) msg0 msg0.length 0)
    iSplitL [hpad0_pre hm0]
    · dsimp_mc72; iSplitL []; · iPureIntro; exact ⟨by simp, rfl, rfl, hpad0_bnd, hp0_bnd⟩
      iFrame
    dsimp_mc72; iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0]
    have hsp0_strb := pad_pre_strb (ab 0 + 400#64) (rateBytes := 72) (remLen := msg0.length) hlt0 (by decide)
    simp only [AtomSep.atomAddr_add_off_add] at hsp0_strb
    iDestruct (Entails.of_eq hsp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
    wp_steps
    have hm0_strb := pad_after_strb_merge (ab 0 + 400#64) (rateBytes := 72) 0x06#8 msg0 hlt0 (by decide)
    simp only [AtomSep.atomAddr_add_off_add] at hm0_strb
    iDestruct (Entails.of_eq hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
    have hsp0_last := pad0_split_last (ab 0 + 400#64) (rateBytes := 72) (by decide) 0x06#8 msg0 hlt0 (by decide)
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceSub, Nat.reduceAdd] at hsp0_last
    iDestruct (Entails.of_eq hsp0_last) with [hpad0_prelast] as [hpad0_71 hpad0_last]
    have hup1 := split_uninit_72_pad (ab 0) 480; simp only [uninitChunks, Nat.reduceAdd] at hup1
    iDestruct (Entails.of_eq hup1) with [hupad1] as [up1_0 up1_32 up1_64]
    wp_steps
    rw [truncate8_or32_0x80, leBytes128_zero_eq, leBytes64_zero_eq]
    have hdrop0 : msg0.drop ((msg0.length / 72) * 72) = msg0 := by rw [Nat.div_eq_of_lt hlt0]; simp
    have hm0_last := pad0_merge_last (ab 0 + 400#64) (rateBytes := 72) (by decide) (ds := 0x06#8) (by decide) msg0 (by decide)
    rw [hdrop0] at hm0_last; simp only [AtomSep.atomAddr_add_off_add, Nat.reduceSub, Nat.reduceAdd] at hm0_last
    iDestruct (Entails.of_eq hm0_last) with [hpad0_71 hpad0_last] as hpad0
    iApply (ipm_cut (ptsTo (ab 0 + 480#64) .full (List.replicate 72 0#8)))
    iSplitR [hd0 hd1 hd2 hd3 hm0 hm1 ho0 ho1 hz400 hpad0 hupad0_8 hupad1_8]
    · rw [merge_zero_72_pad]; simp only [zeroChunks, Nat.reduceAdd]; iFrame
    iIntros hpad1
    wp_branch hbr2
    · rw [hlen_eq, condHolds_HI_self_false] at hbr2; cases hbr2
    · rw [show BitVec.zeroExtend 64 (6#32) = 6#64 from rfl]
      iApply (keccak72_b3_to_end hpl (dqDesc := dqDesc) (dq1 := dq1) hlen_eq hlt0 hlt1 hp1_bnd hpad1_bnd)
      iSplitL [hd2 hm1 ho0 ho1 hz400 hpad0 hpad1]; · iFrame
      iIntros [hd2 hm1 ho0 ho1 hu176 hu224 hu400 hu480]
      iDestruct (Entails.of_eq (merge_uninit_560_end (ab 0)).symm)
        with [hu176 hu224 hu400 hupad0_8 hu480 hupad1_8] as hu560
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
      iFrame
  · rw [condHolds_CC_lt72 hlt0] at hbr0; cases hbr0

/-- Dual-buffer `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B inputs). -/
theorem keccak2_72_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_72_06Atom) (m := mlkemKeccak2_72_06MachCFG)
    (pl := pl) [0x5b4, 0x5fc] (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl <;> first | exact hpl.ven_k48_06_mc0 | exact hpl.ven_k48_06_mc1) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := Keccak72Ctx pl)
    keccak2_72_06Atom mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
    (keccak2_72_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) 0
    (by unfold Keccak72Ctx; iStart as [hc _ _]; iExact hc)
    hven mlkemKeccak2_72_06_decompiled
    (keccak2_72_06_v2_ok hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_72_06CallSpec, CallSpec.fn3, CallSig.c, mlkemKeccak2_72_06Hints])
    (hchkShape := keccak72_chkShape)
  have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  refine AbiCallOk.mono_ctx
    (by unfold KeccakNeonLoadedCtx Keccak72Ctx; iStart as [_ _ _ _ h1 h2 h3]; iFrame)
    (AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn) <;>
    (intros; dsimp only [keccak2_72_06Spec, keccak2_72_06CallSpec, CallSpec.fn3,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
     rw [hg3]; dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
       List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]; exact Entails.rfl)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512`). -/
theorem keccak2_72_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_72_06 (keccak2_72_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
