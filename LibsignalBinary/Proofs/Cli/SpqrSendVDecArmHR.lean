/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec `States::HeaderReceived` Arm (`B23..B32 -> B33 -> B50`) (`Cli.SpqrSendVDecArmHR`)

Proves the `States::HeaderReceived` arm (`B23 -> B33 -> B50`) of
`GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`, parametric over the `B50` continuation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Authenticator States
  sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi spqrHkdfWith
)
open LibsignalBinary.Generated.Cli (cst32_off0Atom)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn ChunkOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn PolyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (hkdfToVecCallSpec authUpdateCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost mlkemEncaps1CallSpec MlkemEncaps1OutOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sckaKeyInfoAtom PolyEncoderEncodeResTag64Own
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec relocatable_polyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyDecoderOwn relocatable_authenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn PolyEncoderBodyOwn relocatable_polyEncoderBodyOwn
  relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (leBytes64_rev64_eq_u64ToBeBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedArmPhys headerReceivedArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees cliSpqrSendCalleesWithMlKem irReaches_cliSpqrSend_to_withMlKem
  ptsToUninit_split_at ptsToUninit_join2 ptsTo_split2 ptsTo_split2_dq ptsTo_join2 ptsTo_join2_dq
  q16_roundtrip ptsToU64_pair_eq_ptsTo16 ptsTo16_eq_ptsToU64_pair repack_3x16_q16
  chunk_idx_ext ncExtraPre_intro pack_spqrByteVecOwn pack_spqrByteVecOwn_exact
  ptsTo_full_to_uninit_len cliSpqrSendCallees_symAddr_66
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 b33_ct1_sampled_join_ok
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

private theorem z32_join (p : BitVec 64) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128)) =
    ptsTo p .full (List.replicate 32 0#8) := by
  rw [ptsTo_join2 p (p + 16#64) (leBytes128 0#128) (leBytes128 0#128) 16 16 rfl
    (by decide) (by decide) hbnd]; rfl

private theorem split_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 p bs 16 16 (by omega) hbnd

private theorem join_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs := by
  have h := ptsTo_join2 p (p + 16#64) (bs.take 16) (bs.drop 16) 16 16 rfl
    (by simp [hlen]) (by simp [hlen]) hbnd
  rwa [List.take_append_drop] at h

private theorem cliSpqrSendCallees_symAddr_64 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 64 =
      pl.atomAddr sckaKeyInfoAtom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, sckaKeyInfoAtom,
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom]

private theorem cliSpqrSendCallees_symAddr_65 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 65 =
      pl.atomAddr cst32_off0Atom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, cst32_off0Atom]

private theorem even_or_one (x : BitVec 64) (heven : x.toNat % 2 = 0) :
    (x ||| 1#64) = x + 1#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_add]
  have hlt : x.toNat + 1 < 2 ^ 64 := by have := x.isLt; omega
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt,
      show x.toNat = 2 * (x.toNat / 2) by omega]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, show 2 * (x.toNat / 2) % 2 = 0 by omega,
      show (2 * (x.toNat / 2) + 1) % 2 = 1 by omega]; decide
  | succ k =>
    simp only [Nat.testBit_succ, show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega,
      show (2 * (x.toNat / 2) + 1) / 2 = x.toNat / 2 by omega,
      show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]

private theorem scka_prefix_eq : sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by
  decide

private theorem cst32_0_eq : cst32_off0Atom.bytes = List.replicate 32 0#8 := by decide

private theorem scka_len_eq : sckaKeyInfoAtom.bytes.length = 33 := by decide

private theorem polyEncoderTag64Own_split_tag (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (ptsToU64 ptr .full tag64 ∗ rest ⊢ PolyEncoderTag64Own block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
  have step : ∀ (tag : BitVec 64) (sliceP : SepProp) (lenProp : Prop),
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP) ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = tag ∧ (ptsToU64 ptr .full tag64 ∗ rest ⊢
          ∃ₛ pad1 : List (BitVec 8),
            ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
            ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
            ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
    intro tag sliceP lenProp
    refine Entails.trans ?_ (sepExists_intro _ tag)
    refine Entails.trans ?_ (sepExists_intro _
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ sliceP))
    refine pure_sepConj_intro_left ⟨rfl, ?_⟩ ?_
    · rw [sepExists_sepConj_right]; apply sepExists_elim; intro pad1
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h (by sep_perm))
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro h
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left h (by sep_perm)
  unfold PolyEncoderTag64Own
  cases hs : enc.s with
  | points pts => exact step 0#64 _ _
  | polys polys => exact step 1#64 _ _

private theorem polyEncoderTag64Own_eq_tag_and_body (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ptsToU64 ptr .full (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
      PolyEncoderBodyOwn block (ptr + 8#64) .full enc := by
  cases hs : enc.s <;> {
    unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs]
    apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨by bv_omega, h2⟩ ?_
    rw [show ptr + 8#64 + 0x180#64 = ptr + 0x188#64 by bv_omega,
        show ptr + 8#64 + 0x184#64 = ptr + 0x18c#64 by bv_omega]
    sep_perm
  }

private theorem ct1Sampled_tagWord_eq {F : ShaCompress}
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    statesTagWord (.ct1Sampled s') = (match s'.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) :=
  rfl

private theorem ct1Sampled_tag_cmn1_false (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) + 1#64 == 0#64) = false := by
  cases enc.s <;> simp

private theorem tag01_ne_two (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = false := by
  cases enc.s <;> rfl

private theorem pack_uc_ct1Sent_1420 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64) (auth' : Authenticator)
    (hdr es ct1 : List (BitVec 8)) (hdrCap : Nat) (hdrPtr esPtr ct1Ptr epoch : BitVec 64)
    (_hhdr_len : hdr.length = 64) (hes_len : es.length = 2080) (hct1_len : ct1.length = 960)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_nz : ct1Ptr ≠ 0#64) (hct1_bd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    (AuthenticatorOwn block (ab0 + 0x13f0#64) .full auth' ∗
     ptsToU64 (ab0 + 0x1420#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (ab0 + 0x1428#64) .full hdrPtr ∗
     ptsToU64 (ab0 + 0x1430#64) .full (BitVec.ofNat 64 hdr.length) ∗
     (if hdrCap = 0 then emp else
       ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
       block hdrPtr hdrCap) ∗
     ptsToU64 (ab0 + 0x1438#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
     ptsToU64 (ab0 + 0x1448#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗
     ptsToU64 (ab0 + 0x1450#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
     ptsToU64 (ab0 + 0x1460#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960 ∗
     ptsToU64 (ab0 + 0x1468#64) .full epoch) ⊢
    UnchunkedCt1SentOwn (F := F) block (ab0 + 0x13f0#64) .full
      { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 } := by
  have h1 := pack_spqrByteVecOwn block (ab0 + 0x13f0#64 + 0x30#64) hdrPtr hdrCap hdr ⟨by bv_omega, hhdr_vec⟩
  have h2 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x48#64) esPtr 2080 es hes_len
    (by decide) (by decide) (by bv_omega) hes_nz hes_bd
  have h3 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x60#64) ct1Ptr 960 ct1 hct1_len
    (by decide) (by decide) (by bv_omega) hct1_nz hct1_bd
  simp only [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by bv_omega,
    show ab0 + 0x1420#64 + 8#64 = ab0 + 0x1428#64 by bv_omega,
    show ab0 + 0x1420#64 + 16#64 = ab0 + 0x1430#64 by bv_omega,
    show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by bv_omega,
    show ab0 + 0x1438#64 + 8#64 = ab0 + 0x1440#64 by bv_omega,
    show ab0 + 0x1438#64 + 16#64 = ab0 + 0x1448#64 by bv_omega,
    show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by bv_omega,
    show ab0 + 0x1450#64 + 8#64 = ab0 + 0x1458#64 by bv_omega,
    show ab0 + 0x1450#64 + 16#64 = ab0 + 0x1460#64 by bv_omega] at h1 h2 h3
  unfold UnchunkedCt1SentOwn
  rw [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x78#64 = ab0 + 0x1468#64 by bv_omega,
      show BitVec.zeroExtend 64 0x820#32 = BitVec.ofNat 64 2080 from rfl,
      show BitVec.zeroExtend 64 0x3c0#32 = BitVec.ofNat 64 960 from rfl]
  refine pure_sepConj_intro_left (by bv_omega) ?_
  iStart as [ha [hb0 [hb1 [hb2 [hb3 [he0 [he1 [he2 [he3 [he4 [hc0 [hc1 [hc2 [hc3 [hc4 hep]]]]]]]]]]]]]]]
  iFrame [ha hep]; iSplitL [hb0 hb1 hb2 hb3]
  · iApply (h1); iFrame
  · iSplitL [he0 he1 he2 he3 he4]
    · iApply (h2); iFrame
    · iApply (h3); iFrame

section ArmHR

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" bid:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ
      $bid $args $pre)

local macro "spqrIRMl" bid:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ
      $bid $args $pre)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 900000 in
/-- Second half of the `States::HeaderReceived` arm (`B29 -> B30 -> B32 -> B33 -> B50`). -/
private theorem b29_to_b50 (dqLog : Dfrac)
    (auth' : Authenticator) (receiving_ek : PolyDecoder)
    (hdr es ct1 secret : List (BitVec 8)) (epoch : BitVec 64)
    (hhdr_len : hdr.length = 64) (hes_len : es.length = 2080)
    (hct1_len : ct1.length = 960) (_hsec_len : secret.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 : BitVec 64) (hdrCap : Nat)
    (hct1Buf1_nz : ct1Buf1 ≠ 0#64) (hct1Buf1_bd : ct1Buf1.toNat + 960 ≤ 2 ^ 64)
    (hct1Buf2_nz : ct1Buf2 ≠ 0#64) (hct1Buf2_bd : ct1Buf2.toNat + 960 ≤ 2 ^ 64)
    (hinfo_nz : infoPtr ≠ 0#64) (hss_nz : ssPtr ≠ 0#64)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (pa_in sa_in : Nat)
    (hpa_in : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa_in)
    (hsa_in : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa_in)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa' →
      sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := receiving_ek }
      spqrIR 50, [.i64 epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
        .i64 sretPtr, .i64 esCap, .i64 esPtr'],
        (MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗ ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
         ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
         ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    spqrIRMl 29, [.i64 ct1Buf1, .i64 ct1Buf2, .i64 infoPtr, .i64 ssPtr, .i64 hdrPtr, .i64 esPtr,
      .i64 epoch, .i64 sretPtr, .i64 x23],
      (ptsTo ct1Buf1 .full ct1 ∗ m.Block ct1Buf1 960 ∗
       ptsToUninit ct1Buf2 960 ∗ m.Block ct1Buf2 960 ∗
       ptsToUninit infoPtr 41 ∗ m.Block infoPtr 41 ∗
       ptsToUninit ssPtr 32 ∗ m.Block ssPtr 32 ∗
       (if hdrCap = 0 then emp else
         ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
         m.Block hdrPtr hdrCap) ∗
       ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗
       ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
       ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
       ptsToUninit (ab 0 + 0x190#64) 0x398 ∗ ptsToUninit (ab 0 + 0x550#64) 38 ∗
       ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗
       ptsToUninit (ab 0 + 0xfe0#64) 16 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       AuthenticatorOwn m.Block (ab 0 + 0x1260#64) .full auth' ∗
       ptsToUninit (ab 0 + 0x1290#64) 0x370 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret ∗
       ptsToUninit (ab 0 + 0x1d88#64) 0x178 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa_in sa_in ∗ R) := by
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full ct1)
  · ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1260#64) (by bv_omega)]
    ir_exists authBs; ir_exists authH; ir_pure_left ⟨hauthLen, hauthRec⟩
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) authBs 16 32 hauthLen (by bv_omega)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 16#64) (authBs.drop 16) 16 16 (by simp [hauthLen]) (by bv_omega)]
    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec; simp only [ite_true]
    ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1d70#64) (ab 0 + 0x1d70#64 + 8#64) (BitVec.ofNat 64 secCap) secPtr rfl (by bv_omega)]
    ir_alloca_split (ab 0 + 0xff0#64), [16, 16, 16]
    ir_alloca_split (ab 0 + 0x1bc0#64), [16, 8, 8]
    ir_steps
    ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3a0, [16, 16, 16, 0x370]
    ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190, [16, 8, 0x178]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block infoPtr 41 pa_in sa_in m.freeStackNeed)
    · ir_steps
      ir_call (freeBlockNoRefundSpec m.Heap m.Block ssPtr 32 pa_in sa_in m.freeStackNeed)
      · ir_steps
        have hpa_enc : B.encodeBytesPhys ct1.length ≤ pa_in := by rw [hct1_len]; omega
        have hsa_enc : B.encodeBytesSlots ct1.length ≤ sa_in := by rw [hct1_len]; omega
        ir_call (VDec.Lift.abiCallSpecSret 2 0 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block
          (ab 0 + 0x1be0#64) ct1Buf1 .full ct1 (.ok enc0)
          pa_in sa_in (B.encodeBytesPhys ct1.length) (B.encodeBytesSlots ct1.length) B.encodeBytesStack))
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PolyEncoderEncodeResTag64Own]
          ir_sep_rw [polyEncoderTag64Own_split_tag m.Block (ab 0 + 0x1be0#64) enc0]
          ir_exists tag64; ir_exists encRest; ir_pure_left ⟨htag64, henc_back⟩
          ir_steps; ir_branch_bv htag_eq2
          · exfalso; subst htag64
            change ((match enc0.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = true at htag_eq2
            rw [tag01_ne_two enc0] at htag_eq2; exact absurd htag_eq2 (by decide)
          · ir_sep_rw [henc_back]
            ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc0 (ab 0 + 0x1be0#64) (by bv_omega)]
            ir_exists enc0Bs; ir_exists enc0H; ir_pure_left ⟨henc0Len, henc0Rec⟩
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full enc0Bs)
            · ir_sep_rw [henc0Rec (ab 0 + 0x1d70#64) (by bv_omega)]
              ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190
              ir_alloca_split (ab 0 + 0x1600#64), [0x22, 6, 16, 8, 8]
              have hpa_nc : B.nextChunkPhys ≤ pa1 := by rw [hct1_len] at hpa1; omega
              have hsa_nc : B.nextChunkSlots ≤ sa1 := by rw [hct1_len] at hsa1; omega
              ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
              ir_steps
              ir_call (VDec.Lift.abiCallSpecSret 1 0 (polyEncoderNextChunkTag64PtrSpec m.Block
                (ab 0 + 0x1d70#64) (ab 0 + 0x1600#64) enc0 enc1 chunk
                (NextChunkExtraPre pl m.Heap B pa1 sa1) (NextChunkExtraPost pl m.Heap B pa1 sa1) B.nextChunkStack))
              · dsimp only [NextChunkExtraPost]
                ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc1 (ab 0 + 0x1d70#64) (by bv_omega)]
                ir_exists enc1Bs; ir_exists enc1H; ir_pure_left ⟨henc1Len, henc1Rec⟩
                ir_alloca_split (ab 0 + 0x1060#64), [0x190, 16, 16, 16, 0x40]
                ir_steps
                ir_call (memcpyUninitSpec .full enc1Bs)
                · ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190
                  ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x9a8#64) (by bv_omega)]
                  ir_exists decBs; ir_exists decH; ir_pure_left ⟨hdecLen, hdecRec⟩
                  ir_alloca_split (ab 0 + 0x1260#64), [0x1c0, 0x50, 0x190]
                  ir_sep_rw [show ptsToUninit (ab 0 + 0x1260#64 + 0x210#64) 0x190 =
                    ptsToUninit (ab 0 + 0x1470#64) 0x190 by rw [BitVec.add_assoc]; rfl]
                  ir_steps
                  ir_call (memcpyUninitSpec .full decBs)
                  · ir_alloca_reclaim (ab 0 + 0x9a8#64), 0x190
                    ir_alloca_reclaim (ab 0 + 0xff0#64), 0x30, [16, 16, 16]
                    rw [q16_roundtrip (by simp [hauthLen]), q16_roundtrip (by simp [hauthLen]),
                        q16_roundtrip (by simp [hauthLen])]
                    ir_sep_rw [repack_3x16_q16 (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64) (ab 0 + 0x1210#64)
                      authBs (by bv_omega) (by bv_omega) hauthLen (by bv_omega)]
                    ir_sep_rw [ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs authBs 0x190 0x30
                      (by bv_omega) henc1Len hauthLen (by bv_omega)]
                    ir_steps
                    ir_call (memcpyUninitSpec .full (enc1Bs ++ authBs))
                    · ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [0x1c0, 0x40]
                      ir_alloca_split (ab 0 + 0x1420#64), [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
                      ir_steps
                      ir_alloca_reclaim (ab 0 + 0x20#64), 16, [8, 8]
                      ir_alloca_reclaim (ab 0 + 0x1bc0#64), 0x20, [16, 8, 8]
                      ir_sep_rw [ptsTo_full_to_uninit_len ct1Buf1 ct1 960 hct1_len]
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block ct1Buf1 960 pa2 sa2 m.freeStackNeed)
                      · ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (enc1Bs ++ authBs) 0x190 0x30 (by simp [henc1Len, hauthLen]) (by bv_omega)]
                        rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                        ir_sep_rw [henc1Rec (ab 0 + 0x1260#64) (by bv_omega)]
                        ir_sep_rw [polyEncoderTag64Own_eq_tag_and_body m.Block (ab 0 + 0x1260#64) enc1]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + BitVec.ofNat 64 0x190) .full authBs =
                          ptsTo (ab 0 + 0x13f0#64) .full authBs by rw [BitVec.add_assoc]; rfl]
                        ir_sep_rw [hauthRec (ab 0 + 0x13f0#64) (by bv_omega)]
                        ir_sep_rw [pack_uc_ct1Sent_1420 (F := F) m.Block (ab 0) hab_bnd auth' hdr es ct1
                          hdrCap hdrPtr esPtr ct1Buf2 epoch hhdr_len hes_len hct1_len hhdr_vec
                          hes_nz hes_bd hct1Buf2_nz hct1Buf2_bd]
                        ir_sep_rw [hdecRec (ab 0 + 0x1470#64) (by bv_omega)]
                        let uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
                          { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 }
                        let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
                          { uc := uc', sending_ct1 := enc1, receiving_ek := receiving_ek }
                        ir_sep_rw [relocatable_polyEncoderBodyOwn m.Block enc1 (ab 0 + 0x1260#64 + 8#64) (by bv_omega)]
                        ir_exists pbBs; ir_exists pbH; ir_pure_left ⟨hpbLen, hpbRec⟩
                        ir_sep_rw [relocatable_unchunkedCt1SentOwn m.Block uc' (ab 0 + 0x13f0#64) (by bv_omega)]
                        ir_exists ucBs; ir_exists ucH; ir_pure_left ⟨hucLen, hucRec⟩
                        ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x1470#64) (by bv_omega)]
                        ir_exists dec2Bs; ir_exists dec2H; ir_pure_left ⟨hdec2Len, hdec2Rec⟩
                        ir_sep_rw [ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x13f0#64) pbBs ucBs 0x188 0x80 (by bv_omega) hpbLen hucLen (by bv_omega)]
                        ir_sep_rw [ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x1470#64) (pbBs ++ ucBs) dec2Bs 0x208 0x190 (by bv_omega) (by simp [hpbLen, hucLen]) hdec2Len (by bv_omega)]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full ((pbBs ++ ucBs) ++ dec2Bs) =
                          ptsTo (ab 0 + 0x1268#64) .full ((pbBs ++ ucBs) ++ dec2Bs) by rw [BitVec.add_assoc]; rfl]
                        ir_steps
                        ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                        · ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3a0, [8, 0x398]
                          ir_sep_rw [chunkOwn_split16_at (ab 0 + 0x1600#64) (ab 0 + 0x1600#64) (ab 0 + 0x1610#64) (ab 0 + 0x1620#64) chunk rfl (by bv_omega) (by bv_omega)]
                          ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1, hcat⟩
                          rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64])]
                          ir_sep_rw [ptsTo16_eq_ptsToU64_pair (ab 0 + 0x1628#64) (ab 0 + 0x1630#64) (BitVec.ofNat 64 secCap) secPtr (by bv_omega) (by bv_omega)]
                          ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1638#64) (ab 0 + 0x1640#64) (BitVec.ofNat 64 secret.length) epoch (by bv_omega) (by bv_omega)]
                          ir_alloca_split (ab 0 + 0x1060#64), [16, 16, 2, 0x1de]
                          ir_steps; rw [cliSpqrSendCallees_symAddr_66]; ir_steps
                          ir_branch_bv hlog
                          · ir_alloca_reclaim (ab 0 + 0x1600#64), 0x48, [16, 16, 2, 6, 8, 8, 16]
                            ir_alloca_split (ab 0 + 0x550#64), [16, 16, 2, 4]
                            ir_enter; ir_steps
                            ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                            · ir_alloca_reclaim (ab 0 + 0x190#64), 0x398
                              ir_alloca_reclaim (ab 0 + 0xfe0#64), 16
                              ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [16, 16, 2, 0x1de]
                              rw [q16_roundtrip hc0, q16_roundtrip hc1, q16_roundtrip hc0, q16_roundtrip hc1,
                                  chunk_idx_ext, chunk_idx_ext]
                              ir_sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1 (by bv_omega) hc0 hc1 hcat]
                              have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x550#64 + 34#64) 4) ⊢
                                  MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } := by
                                rw [show ab 0 + 0x550#64 + 34#64 = ab 0 + 0x572#64 by bv_omega]
                                dsimp only [MsgSlotAt0c00]
                                exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                              ir_sep_rw [hmsg]
                              have hes_slot :
                                  (ptsTo (ab 0 + 0x580#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) 0)) 0)) ∗
                                   (if secCap = 0 then emp else
                                     ptsTo secPtr .full secret ∗
                                     ptsToUninit (secPtr + BitVec.ofNat 64 secret.length) (secCap - secret.length) ∗
                                     m.Block secPtr secCap)) ⊢
                                  OptEsSlotAt0c00 m.Block (ab 0) (BitVec.ofNat 64 secCap) secPtr
                                    (some { epoch := epoch, secret := secret }) := by
                                rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64]),
                                    ptsTo16_eq_ptsToU64_pair (ab 0 + 0x580#64) (ab 0 + 0x588#64) (BitVec.ofNat 64 secret.length) epoch (by bv_omega) (by bv_omega)]
                                unfold OptEsSlotAt0c00
                                refine Entails.trans ?_ (sepExists_intro _ secCap)
                                exact pure_sepConj_intro_left ⟨rfl, hsecVec.2.1, hsecVec.2.2.1, hsecVec.2.2.2.1, hsecVec.2.2.2.2⟩ (by sep_perm)
                              ir_sep_rw [hes_slot]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) ((pbBs ++ ucBs) ++ dec2Bs) 0x208 0x190 (by simp [hpbLen, hucLen, hdec2Len]) (by bv_omega)]
                              rw [List.take_left' (by simp [hpbLen, hucLen]), List.drop_left' (by simp [hpbLen, hucLen])]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (pbBs ++ ucBs) 0x188 0x80 (by simp [hpbLen, hucLen]) (by bv_omega)]
                              rw [List.take_left' hpbLen, List.drop_left' hpbLen]
                              ir_sep_rw [hpbRec (ab 0 + 0x590#64) (by bv_omega)]
                              ir_sep_rw [hucRec (ab 0 + 0x590#64 + 0x188#64) (by bv_omega)]
                              ir_sep_rw [hdec2Rec (ab 0 + 0x590#64 + 0x208#64) (by bv_omega)]
                              have hbody : (PolyEncoderBodyOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                                  UnchunkedCt1SentOwn m.Block (ab 0 + 0x590#64 + 0x188#64) .full uc' ∗
                                  PolyDecoderOwn m.Block (ab 0 + 0x590#64 + 0x208#64) .full receiving_ek) ⊢
                                  StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') :=
                                pure_sepConj_intro_left (by bv_omega) Entails.rfl
                              ir_sep_rw [hbody]; ir_steps
                              have hpa2_le : pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa2 := by rw [hct1_len] at hpa1; omega
                              have hsa2_le : sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa2 := by rw [hct1_len] at hsa1; omega
                              have hk' := hk pa2 sa2 (BitVec.ofNat 64 secCap) secPtr hpa2_le hsa2_le
                              dsimp only at hk'; rw [ct1Sampled_tagWord_eq s'] at hk'
                              exact irReaches_cliSpqrSend_to_withMlKem pl m F K B abortPre callocStack
                                (b33_ct1_sampled_join_ok pl m F K B abortPre callocStack ab retQ
                                  (match enc1.s with | .points _ => 0#64 | .polys _ => 1#64)
                                  sretPtr x23 epoch (BitVec.ofNat 64 secCap) secPtr
                                  (ct1Sampled_tag_cmn1_false enc1) _
                                  (VDec.IR.IRReaches.conseq (by sep_perm) hk'))
                            · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                            · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by bv_omega, by bv_omega⟩
                          · exfalso; revert hlog; decide
                        · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                        · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by bv_omega, by bv_omega⟩
                      · exact ⟨ct1Buf1, 960, pa2, sa2, rfl⟩
                    · exact ⟨.full, enc1Bs ++ authBs, rfl⟩
                    · exact ⟨by simp [henc1Len, hauthLen], by bv_omega, by bv_omega⟩
                  · exact ⟨.full, decBs, rfl⟩
                  · exact ⟨by rw [hdecLen]; rfl, by bv_omega, by bv_omega⟩
                · exact ⟨.full, enc1Bs, rfl⟩
                · exact ⟨by rw [henc1Len]; rfl, by bv_omega, by bv_omega⟩
              · exact Or.inr ⟨ab 0 + 0x1d70#64, ab 0 + 0x1600#64, enc0, enc1, chunk, pa1, sa1,
                  encWF_of_encodeBytes_ok henc (by omega) (by omega), hnc, rfl⟩
              · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega⟩
            · exact ⟨.full, enc0Bs, rfl⟩
            · exact ⟨by rw [henc0Len]; rfl, by bv_omega, by bv_omega⟩
        · exact Or.inr ⟨ab 0 + 0x1be0#64, ct1Buf1, .full, ct1, .ok enc0, pa_in, sa_in, rfl⟩
        · exact ⟨rfl, rfl, by rw [hct1_len]; rfl, henc, by bv_omega, by bv_omega, by omega, by omega, hpa_enc, hsa_enc⟩
      · exact ⟨ssPtr, 32, pa_in, sa_in, rfl⟩
    · exact ⟨infoPtr, 41, pa_in, sa_in, rfl⟩
  · exact ⟨.full, ct1, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
/-- Complete VDec proof of the `States::HeaderReceived` arm (`B23 -> B33 -> B50`), parametric over `hk`. -/
theorem b23_arm_headerReceived_ok
    (dqTape dqScka dqZ32 dqLog : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hhdr_len : s.uc.hdr.length = 64) (hauth_rk : s.uc.auth.rootKey.length = 32)
    (letRand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩)
    (hletRand : letRand = ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ := by rfl)
    (hterm : Mlkem768Encaps1Terminates s.uc.hdr)
    (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
    (ssVec : List.Vector (BitVec 8) 32)
    (henc1 : K.encaps1 s.uc.hdr letRand = some (ct1Vec, esVec, ssVec))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1Vec.toList = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (hscka_bd : (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64)
    (hz32_bd : (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64)
    (pa sa : Nat) (hpa : headerReceivedArmPhys B ≤ pa) (hsa : headerReceivedArmSlots B ≤ sa)
    (sretPtr x23 : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa - headerReceivedArmPhys B ≤ pa' → sa - headerReceivedArmSlots B ≤ sa' →
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr,
                  es := esVec.toList, ct1 := ct1Vec.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      spqrIR 50, [.i64 s.uc.epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
        .i64 sretPtr, .i64 esCap, .i64 esPtr'],
        (MsgSlotAt0c00 (ab 0) s.uc.epoch 5#64 { epoch := s.uc.epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := s.uc.epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
         ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ∗
         ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
         ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    spqrIRMl 23, [.i64 sretPtr, .i64 x23],
      (ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerReceived s) ∗
       ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) := by
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  let auth' := s.uc.auth.update F s.uc.epoch secret
  have hinfo_len : info.length = 41 := by
    simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
  have hsec_len : secret.length = 32 :=
    SpqrSendKemHelpers.spqrHkdfWith_length_32 F (List.replicate 32 0#8) ssVec.toList info
  have hab_1260_even : (ab 0 + 0x1260#64).toNat % 2 = 0 := by bv_omega
  have hab_1be0_32 : (ab 0 + 0x1be0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_32 : (ab 0 + 0x1d70#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_24 : (ab 0 + 0x1d70#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_al : (ab 0 + 0x1d70#64).toNat % 8 = 0 := by bv_omega
  have hab_1260_961 : (ab 0 + 0x1260#64).toNat + 961 ≤ 2 ^ 64 := by bv_omega
  have hab_1261_960 : (ab 0 + 0x1260#64 + 1#64).toNat + 960 ≤ 2 ^ 64 := by bv_omega
  have hab_1060_48 : (ab 0 + 0x1060#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hab_1060_al : (ab 0 + 0x1060#64).toNat % 8 = 0 := by bv_omega
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn]
  ir_exists tail440; ir_pure_left ⟨_, htail440⟩; ir_pure_left huc_bd
  rw [show ab 0 + 0x950#64 + 8#64 + 0x30#64 = ab 0 + 0x988#64 by bv_omega,
      show ab 0 + 0x950#64 + 8#64 + 0x48#64 = ab 0 + 0x9a0#64 by bv_omega,
      show ab 0 + 0x950#64 + 0x58#64 = ab 0 + 0x9a8#64 by bv_omega,
      show ab 0 + 0x950#64 + 0x1e8#64 = ab 0 + 0xb38#64 by bv_omega]
  ir_sep_rw [relocatable_authenticatorOwn m.Block s.uc.auth (ab 0 + 0x950#64 + 8#64) (by bv_omega)]
  ir_exists auth0Bs; ir_exists auth0H; ir_pure_left ⟨hauth0Len, hauth0Rec⟩
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64) auth0Bs 16 32 hauth0Len (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64 + 16#64) (auth0Bs.drop 16) 16 16 (by simp [hauth0Len]) (by bv_omega)]
  dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
  ir_exists hdrCap; ir_exists hdrPtr; ir_pure_left hhdrVec; simp only [ite_true]
  ir_alloca_split (ab 0 + 0x20#64), [8, 8]
  ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0xcf0#64) 0x1230)]
  ir_alloca_split (ab 0 + 0xcf0#64), [0x2e8, 8, 16, 0x30, 0x40, 16, 16, 16, 0x1d0, 0x3a0, 0x48, 0x578, 0x20, 16, 16, 0x170, 0x190, 0x20]
  ir_enter; ir_steps
  ir_sep_rw [z32_join (ab 0 + 0x1be0#64) (by bv_omega)]
  ir_call (coinsFillSpec pl dqTape (ab 0 + 0x1be0#64) nextPtr (List.replicate 32 0#8) tape)
  · ir_call rustNoAllocShimSpec
    · ir_steps
      have hpa1_ok : mallocPhysCost 2080 ≤ pa := by unfold headerReceivedArmPhys at hpa; omega
      have hsa1_ok : mallocSlotsCost 2080 ≤ sa := by unfold headerReceivedArmSlots at hsa; omega
      ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
      · revert r0; intro esPtr; ir_pure_left ⟨hes_nz, hes_al, _, hes_bd⟩
        ir_steps; ir_branch_bv hes_z
        · exfalso; exact hes_nz (of_decide_eq_true hes_z)
        · ir_enter; ir_call rustNoAllocShimSpec
          · ir_steps
            have hpa2_ok : mallocPhysCost 32 ≤ pa - mallocPhysCost 2080 := by unfold headerReceivedArmPhys at hpa; omega
            have hsa2_ok : mallocSlotsCost 32 ≤ sa - mallocSlotsCost 2080 := by unfold headerReceivedArmSlots at hsa; omega
            ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX
              (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) (Nat.max 48 callocStack))
            · revert r0; intro ssPtr; ir_pure_left ⟨hss_nz, hss_al, _, hss_bd⟩
              ir_steps; ir_branch_bv hss_z
              · exfalso; exact hss_nz (of_decide_eq_true hss_z)
              · have hrand_len : (coinsDraw tape 32).1.length = 32 := coinsDraw_fst_length tape 32
                ir_sep_rw [split_32_2x16 (ab 0 + 0x1be0#64) (coinsDraw tape 32).1 hrand_len (by bv_omega)]
                ir_alloca_split (ab 0 + 0x1d70#64), [16, 16, 0x170]
                ir_enter; ir_steps
                rw [q16_roundtrip (by simp [hrand_len]), q16_roundtrip (by simp [hrand_len])]
                ir_sep_rw [join_32_2x16 (ab 0 + 0x1d70#64) (coinsDraw tape 32).1 hrand_len (by bv_omega)]
                ir_sep_rw [show ptsTo (ab 0 + 0x1d70#64) .full (coinsDraw tape 32).1 =
                  ptsTo (ab 0 + 0x1d70#64) .full letRand.toList by rw [hletRand]; rfl]
                ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190, [16, 16, 0x170]
                ir_sep_rw [ptsTo_full_to_uninit_len esPtr (List.replicate (BitVec.zeroExtend 64 0x820#32).toNat 0#8) 2080 (by decide)]
                ir_sep_rw [ptsTo_full_to_uninit_len ssPtr (List.replicate (BitVec.zeroExtend 64 0x20#32).toNat 0#8) 32 (by decide)]
                have hhdr_nz : hdrCap ≠ 0 := by intro h; have := hhdrVec.2.1; rw [hhdr_len, h] at this; omega
                simp only [hhdr_nz, ite_false]
                ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3e8, [0x3a0, 0x48]
                ir_alloca_split (ab 0 + 0x1260#64), [961, 0x27]
                ir_call (VDec.Lift.abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr (ab 0 + 0x1d70#64) esPtr ssPtr
                  (ab 0 + 0x1260#64) .full .full s.uc.hdr letRand B.mlkemEncaps1Stack))
                · rw [henc1]; dsimp only [MlkemEncaps1OutOwn]
                  ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1d70#64) letRand.toList 32 letRand.2]
                  ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190, [32, 0x170]
                  ir_steps; ir_branch_bv htag1
                  · exfalso; revert htag1; decide
                  · ir_enter; ir_steps; ir_call rustNoAllocShimSpec
                    · ir_steps
                      let pa2 := pa - mallocPhysCost 2080 - mallocPhysCost 32
                      let sa2 := sa - mallocSlotsCost 2080 - mallocSlotsCost 32
                      have hpa3_ok : mallocPhysCost 960 ≤ pa2 := by unfold headerReceivedArmPhys at hpa; dsimp [pa2]; omega
                      have hsa3_ok : mallocSlotsCost 960 ≤ sa2 := by unfold headerReceivedArmSlots at hsa; dsimp [sa2]; omega
                      ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
                      · revert r0; intro ct1Buf1; ir_pure_left ⟨hct1_nz, hct1_al, _, hct1_bd⟩
                        ir_steps; ir_branch_bv hct1_z
                        · exfalso; exact hct1_nz (of_decide_eq_true hct1_z)
                        · ir_enter; ir_steps
                          have hor1 : (ab 0 + BitVec.ofInt 64 4704) ||| 1#64 = ab 0 + 0x1260#64 + 1#64 :=
                            even_or_one (ab 0 + 0x1260#64) hab_1260_even
                          rw [hor1]
                          ir_call (memcpyUninitSpec .full ct1Vec.toList)
                          · ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1260#64 + 1#64) ct1Vec.toList 960 ct1Vec.2]
                            ir_alloca_reclaim (ab 0 + 0x1260#64), 0x3e8, [1, 960, 0x27]
                            ir_alloca_split (ab 0 + 0x1260#64), [0x3a0, 0x48]
                            ir_call rustNoAllocShimSpec
                            · ir_steps
                              let pa3 := pa2 - mallocPhysCost 960
                              let sa3 := sa2 - mallocSlotsCost 960
                              have hpa4_ok : mallocPhysCost 41 ≤ pa3 := by unfold headerReceivedArmPhys at hpa; dsimp [pa3, pa2]; omega
                              have hsa4_ok : mallocSlotsCost 41 ≤ sa3 := by unfold headerReceivedArmSlots at hsa; dsimp [sa3, sa2]; omega
                              ir_call (rdlAllocSpec m.Heap m.Block pa3 sa3 m.mallocStackNeed)
                              · revert r0; intro infoPtr; ir_pure_left ⟨hinfo_nz, hinfo_al, _, hinfo_bd⟩
                                ir_steps; ir_branch_bv hinfo_z
                                · exfalso; exact hinfo_nz (of_decide_eq_true hinfo_z)
                                · ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes 32 1 scka_len_eq hscka_bd]
                                  ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka (sckaKeyInfoAtom.bytes.take 32) 16 16 (by decide) (by rw [scka_len_eq] at hscka_bd; omega)]
                                  ir_sep_rw [Entails.refl (ptsToUninit infoPtr 41)]
                                  ir_alloca_split infoPtr, [16, 16, 1, 8]
                                  ir_alloca_split (ab 0 + 0x1d70#64), [24, 0x178]
                                  ir_enter; ir_steps; rw [cliSpqrSendCallees_symAddr_64]
                                  ir_steps; rw [cliSpqrSendCallees_symAddr_65]
                                  have hscka_re : (ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka ((sckaKeyInfoAtom.bytes.take 32).take 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka ((sckaKeyInfoAtom.bytes.take 32).drop 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka (sckaKeyInfoAtom.bytes.drop 32)) =
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes := by
                                    have j1 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka
                                      (sckaKeyInfoAtom.bytes.take 32) (sckaKeyInfoAtom.bytes.drop 32) 32 1 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                                    rw [List.take_append_drop] at j2; rw [← sepConj_assoc, j1, j2]
                                  ir_sep_rw [hscka_re]
                                  have hinfo_re : (ptsTo infoPtr .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).take 16) 0)) ∗
                                      ptsTo (infoPtr + 16#64) .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).drop 16) 0)) ∗
                                      ptsToU8 (infoPtr + 32#64) .full (BitVec.truncate 8 0x79#32) ∗
                                      ptsToU64 (infoPtr + 33#64) .full (rev64 s.uc.epoch)) =
                                      ptsTo infoPtr .full info := by
                                    unfold ptsToU8 ptsToU64
                                    rw [q16_roundtrip (by decide), q16_roundtrip (by decide),
                                        leBytes64_rev64_eq_u64ToBeBytes, show BitVec.truncate 8 0x79#32 = 0x79#8 from rfl]
                                    have j1 := ptsTo_join2 infoPtr (infoPtr + 16#64)
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl (by decide) (by decide) (by bv_omega)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2 (infoPtr + 32#64) (infoPtr + 33#64) [0x79#8] (u64ToBeBytes s.uc.epoch) 1 8 (by bv_omega) rfl (by simp [u64ToBeBytes]) (by bv_omega)
                                    have j3 := ptsTo_join2 infoPtr (infoPtr + 32#64) (sckaKeyInfoAtom.bytes.take 32) ([0x79#8] ++ u64ToBeBytes s.uc.epoch) 32 9 rfl (by decide) (by simp [u64ToBeBytes]) (by bv_omega)
                                    rw [← sepConj_assoc, j1, j2, j3, ← List.append_assoc, scka_prefix_eq]
                                  ir_sep_rw [hinfo_re]
                                  ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes =
                                    ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) by rw [cst32_0_eq]]
                                  let pa4 := pa3 - mallocPhysCost 41
                                  let sa4 := sa3 - mallocSlotsCost 41
                                  have hpa_hk : B.hkdfToVecPhys ≤ pa4 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2]; omega
                                  have hsa_hk : B.hkdfToVecSlots ≤ sa4 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2]; omega
                                  ir_call (VDec.Lift.abiCallSpecSret 7 0 (hkdfToVecCallSpec F m.Heap m.Block
                                    (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr (ab 0 + 0x1d70#64)
                                    dqZ32 .full .full (List.replicate 32 0#8) ssVec.toList info 32
                                    pa4 sa4 B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack))
                                  · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
                                    ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) =
                                      ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes by rw [cst32_0_eq]]
                                    ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) auth0Bs
                                      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth0Len hab_1060_48]
                                    ir_sep_rw [hauth0Rec (ab 0 + 0x1060#64) hab_1060_48]
                                    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                                    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec
                                    have hsec_nz : secCap ≠ 0 := by intro h; have := hsecVec.2.1; rw [hsec_len, h] at this; omega
                                    simp only [hsec_nz, ite_false, ite_true]
                                    ir_steps
                                    have hpa_au : B.authUpdatePhys ≤ pa5 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                    have hsa_au : B.authUpdateSlots ≤ sa5 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                    ir_call (authUpdateCallSpec F m.Heap m.Block (ab 0 + 0x1060#64) secPtr .full
                                      s.uc.auth s.uc.epoch secret pa5 sa5 B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
                                    · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
                                      have hsec_re := pack_spqrByteVecOwn m.Block (ab 0 + 0x1d70#64) secPtr secCap secret hsecVec
                                      simp only [hsec_nz, ite_false] at hsec_re; ir_sep_rw [hsec_re]
                                      ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1060#64) (by bv_omega)]
                                      ir_exists auth1Bs; ir_exists auth1H; ir_pure_left ⟨hauth1Len, hauth1Rec⟩
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64) auth1Bs 16 32 hauth1Len (by bv_omega)]
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64 + 16#64) (auth1Bs.drop 16) 16 16 (by simp [hauth1Len]) (by bv_omega)]
                                      ir_alloca_split (ab 0 + 0x1260#64), [16, 16, 16, 0x370]
                                      ir_steps; ir_call rustNoAllocShimSpec
                                      · ir_steps
                                        have hpa7_ok : mallocPhysCost 960 ≤ pa6 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                        have hsa7_ok : mallocSlotsCost 960 ≤ sa6 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                        ir_call (rdlAllocSpec m.Heap m.Block pa6 sa6 m.mallocStackNeed)
                                        · revert r0; intro ct1Buf2; ir_pure_left ⟨hct12_nz, hct12_al, _, hct12_bd⟩
                                          ir_steps; ir_branch_bv hct12_z
                                          · exfalso; exact hct12_nz (of_decide_eq_true hct12_z)
                                          · ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) (ab 0 + 0x1280#64) auth1Bs
                                              (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth1Len (by omega)]
                                            ir_sep_rw [hauth1Rec (ab 0 + 0x1260#64) (by omega)]
                                            ir_alloca_reclaim (ab 0 + 0x1060#64), 0x200, [16, 16, 16, 0x1d0]
                                            ir_alloca_reclaim (ab 0 + 0x950#64), 0x58, [8, 16, 16, 16, 8, 8, 8, 8]
                                            ir_alloca_reclaim (ab 0 + 0xb38#64), 440
                                            ir_alloca_reclaim (ab 0 + 0xfd8#64), 8
                                            ir_sep_rw [ptsTo_full_to_uninit_len infoPtr info 41 hinfo_len]
                                            ir_sep_rw [ptsTo_full_to_uninit_len ssPtr ssVec.toList 32 ssVec.2]
                                            -- Normalize split offsets passed directly into b29_to_b50
                                            ir_alloca_reclaim (ab 0 + 0xfe0#64), 16, [16]
                                            ir_alloca_reclaim (ab 0 + 0xff0#64), 0x30, [0x30]
                                            ir_alloca_reclaim (ab 0 + 0x1290#64), 0x370, [0x370]
                                            ir_alloca_reclaim (ab 0 + 0x1600#64), 0x48, [0x48]
                                            ir_alloca_reclaim (ab 0 + 0x1bc0#64), 0x20, [0x20]
                                            ir_alloca_reclaim (ab 0 + 0x1d88#64), 0x178, [0x178]
                                            have hpa_b29 : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa6 - mallocPhysCost 960 := by
                                              unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                            have hsa_b29 : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa6 - mallocSlotsCost 960 := by
                                              unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                            refine VDec.IR.IRReaches.conseq (by
                                              simp only [hhdr_nz, ite_false,
                                                show (BitVec.zeroExtend 64 0x820#32).toNat = 2080 from rfl,
                                                show (BitVec.zeroExtend 64 0x3c0#32).toNat = 960 from rfl,
                                                show (BitVec.zeroExtend 64 0x20#32).toNat = 32 from rfl,
                                                show (BitVec.zeroExtend 64 0x29#32).toNat = 41 from rfl]
                                              sep_perm)
                                              (b29_to_b50 pl m F K B abortPre callocStack ab retQ dqLog
                                                auth' s.receiving_ek s.uc.hdr esVec.toList ct1Vec.toList secret s.uc.epoch
                                                hhdr_len esVec.2 ct1Vec.2 hsec_len enc0 enc1 chunk henc hnc
                                                ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 hdrCap
                                                hct1_nz (by simpa [BitVec.zeroExtend] using hct1_bd)
                                                hct12_nz (by simpa [BitVec.zeroExtend] using hct12_bd)
                                                hinfo_nz hss_nz hhdrVec.2
                                                hes_nz (by simpa [BitVec.zeroExtend] using hes_bd)
                                                (pa6 - mallocPhysCost 960) (sa6 - mallocSlotsCost 960)
                                                hpa_b29 hsa_b29 hab_al hab_bnd _ fun pa' sa' esCap esPtr' hpa' hsa' => ?_)
                                            have hpa'_le : pa - headerReceivedArmPhys B ≤ pa' := by
                                              unfold headerReceivedArmPhys; dsimp [pa4, pa3, pa2] at hpa5; omega
                                            have hsa'_le : sa - headerReceivedArmSlots B ≤ sa' := by
                                              unfold headerReceivedArmSlots; dsimp [sa4, sa3, sa2] at hsa5; omega
                                            ir_alloca_reclaim (ab 0 + 0x950#64), (0x1f20 - 0x950)
                                            exact VDec.IR.IRReaches.conseq (by simp only [List.length_replicate]; sep_perm)
                                              (hk pa' sa' esCap esPtr' hpa'_le hsa'_le)
                                        · exact ⟨pa6, sa6, rfl⟩
                                        · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa7_ok, hsa7_ok⟩
                                      · rfl
                                    · exact ⟨ab 0 + 0x1060#64, secPtr, .full, s.uc.auth, s.uc.epoch, secret, pa5, sa5,
                                        hauth_rk, hsec_len, rfl⟩
                                    · exact ⟨rfl, rfl, rfl, rfl, hab_1060_al, hab_1060_48,
                                        by have h1 := hsecVec.2.2.2.2; have h2 := hsecVec.2.1; dsimp only [secret] at hsec_len ⊢; omega,
                                        by rw [hauth_rk, hsec_len]; unfold MAX_MALLOC_REQ; decide, hpa_au, hsa_au⟩
                                  · exact ⟨pl.atomAddr cst32_off0Atom.id, ssPtr, infoPtr, ab 0 + 0x1d70#64,
                                      dqZ32, .full, .full, List.replicate 32 0#8, ssVec.toList, info, 32, pa4, sa4,
                                      by decide, rfl⟩
                                  · exact ⟨rfl, rfl, rfl, by rw [List.Vector.toList_length]; rfl, rfl, by rw [hinfo_len]; rfl, rfl, rfl,
                                      by simpa using hz32_bd, by rw [List.Vector.toList_length]; simpa [BitVec.zeroExtend] using hss_bd,
                                      by rw [hinfo_len]; simpa [BitVec.zeroExtend] using hinfo_bd,
                                      hab_1d70_al, hab_1d70_24, by decide, by unfold MAX_MALLOC_REQ; decide, hpa_hk, hsa_hk⟩
                              · exact ⟨pa3, sa3, rfl⟩
                              · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa4_ok, hsa4_ok⟩
                            · rfl
                          · exact ⟨.full, ct1Vec.toList, rfl⟩
                          · exact ⟨by rw [List.Vector.toList_length]; rfl, by simpa [BitVec.zeroExtend] using hct1_bd, hab_1261_960⟩
                      · exact ⟨pa2, sa2, rfl⟩
                      · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                    · rfl
                · exact ⟨hdrPtr, ab 0 + 0x1d70#64, esPtr, ssPtr, ab 0 + 0x1260#64, .full, .full, s.uc.hdr, letRand, rfl⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hterm, by omega,
                    by have := hhdrVec.2.2.2.2; have := hhdrVec.2.1; omega,
                    hab_1d70_32, by simpa [BitVec.zeroExtend] using hes_bd, by simpa [BitVec.zeroExtend] using hss_bd, hab_1260_961⟩
            · exact ⟨pa - mallocPhysCost 2080, sa - mallocSlotsCost 2080, rfl⟩
            · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
          · rfl
      · exact ⟨pa, sa, rfl⟩
      · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
    · rfl
  · exact Or.inr ⟨dqTape, ab 0 + 0x1be0#64, nextPtr, List.replicate 32 0#8, tape, rfl⟩
  · exact ⟨rfl, by decide, by simpa [List.length_replicate] using hab_1be0_32⟩

end ArmHR

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
