/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2c
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3d

/-!
# Arbitrary-`onExit` Bounded `<ProtocolAddress as Display>::fmt` (`NatTail.Bug37ProtoAddrFmt`)

Image-free specialization of `Cli.LinkExtProtocol2.cli_protocol_addr_fmt_bounded_ok` for
arbitrary `onExit : ProcessOutcome → Prop` and minimal RO-masked loaded contexts (zero
`CliNonProtocolLoaded`, zero `CryptoFullLoadedCtx`, zero `SpqrFullLoadedCtx`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37ProtoAddrFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded
  Reaches SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r bupd_intro
  emp length_leBytes64 pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_nil ptsTo_uninit_of_full pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds
  roDataAtomLoaded_extract_slice sepConj_assoc sepConj_comm sepConj_elim_left
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepExists_mono sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes rNvNtCs2kXltWtc1W_4core3fmt5writeAtom
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_double rawVecGrowCap_ge_eight
  rawVecGrowCap_ge_req rawVecGrowCap_le_of_bounds
)
open LibsignalBinary.Generated.Protocol (str1_1_off10eAtom)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
)
open LibsignalBinary.Proofs.LinkBase (CliAllLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolFmtAndErrRoCtx ProtocolPlacement2 coreFmtWriteSym coreStringFmtAtom
  deviceIdFmtSym displayStrSym protocolAddressFmtAtom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtocolAddressOwn RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_fmtHelpers)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (ratchetStringWriteStrAtom)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraCtx PanicHookExtraPlacement
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (rodata_slot_both)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  handshakeStringWriteStrAtom reaches_pure_4th stringWriteNewCap
  stringWritePhysNeed stringWriteSlotsNeed
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (
  handshake_string_write_str_ok ratchet_string_write_str_ok stringWriteStrSpec
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  StringRecvAt directFmtArgSpec directFmtArgSpec_frameX16 directFmtArgSpec_frameX30
  directStrDisplaySpec directWriteStrSpec directWriteStrSpec_frameX16
  directWriteStrSpec_frameX30 direct_str_display_ok runtimeFormatterPadAtom
  runtimeStrDisplayAtom stringRecvAt_empty_intro stringRecvAt_to_rustVecU8Own
  stringRecvAt_weaken_budget string_write_str_to_direct
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b (
  direct_device_id_display_ok formatDecimalNat_u8_len runtimeU8DisplayAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2c (
  direct_fmt_arg_at_74 direct_fmt_end_68 direct_fmt_entry direct_fmt_lit_at_74
  direct_fmt_step_68
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3d (
  mallocPhysCost_le_2120500 mallocSlotsCost_le_32 reallocPhysCost_le_2120500
  reallocSlotsCost_le_36
)

attribute [local simp]
  directWriteStrSpec_frameX16 directWriteStrSpec_frameX30
  directFmtArgSpec_frameX16 directFmtArgSpec_frameX30

private theorem reaches_forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs Tail Rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    (hperm : Tail ⊢ ptsTo addr .full bs ∗ Rest) (hlen : bs.length = len)
    (hk : Reaches onExit pc (C ∗ Regs ∗ (ptsToUninit addr len ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  subst hlen
  refine Reaches.bupd_left ?_ hk
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) =
      ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have hp := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [length_leBytes64] at hp; exact hp.symm

private theorem rustVecU8_expose_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        (if cap = 0 then emp else if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap else emp) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ => ?_
  have h16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, by omega⟩ ?_
  rw [← ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length), h16]
  by_cases hc : cap = 0
  · subst hc; rcases (List.eq_nil_of_length_eq_zero (by omega) : bs = []) with rfl
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem rustVecU8_repack_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗
      (if cap = 0 then emp else if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap else emp)) ⊢
    RustVecU8Own block hdrPtr dq bs := by
  unfold RustVecU8Own
  have h16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  rw [← ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length), h16]
  by_cases hc : cap = 0
  · subst hc; rcases (List.eq_nil_of_length_eq_zero (by omega) : bs = []) with rfl
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem direct_core_string_display_unaligned_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ strPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr dq bs)) :
    AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed) (RustVecU8Own block selfPtr dq bs)
        preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded coreStringFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have _hven := hpl.no_veneers coreStringFmtAtom.id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [directFmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
  sep_rw [rustVecU8_expose_slice block rb.x0 dq bs]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, hbufBs⟩ => ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 80 wsStackNeed) ∗
      (ptsToU64 rb.x0 dq (BitVec.ofNat 64 cap) ∗
       ptsTo (rb.x0 + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
       ptsTo bufPtr dq bs ∗
       (if cap = 0 then emp else if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
           block bufPtr cap else emp) ∗
       ptsTo rb.x1 .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
       preRecv)) (by sep_perm) ?_
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv bufPtr dq bs
    rb.x1 dataPtr vtablePtr writeStrFn hpl.no_veneers hsym_pad hsym_str hcode_pad
    hcode_str hvt_align hvt_slot (hws bufPtr)
  sym_steps 4; sym_jump
  refine exec_abi_tail_jump (rb0 := rb)
    (R := ptsToU64 rb.x0 dq (BitVec.ofNat 64 cap) ∗
      ptsTo (rb.x0 + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if cap = 0 then emp else if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap else emp))
    ?_ ?_ hsp (Nat.le_refl _) hstr_disp ?_ ?_ ?_
  · dsimp only [directStrDisplaySpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, rfl, hfmt_align, hfmt_bnd, hbufBs⟩ (by sep_perm)
  · intro rb' _; dsimp only [directStrDisplaySpec]
    sep_rw [rustVecU8_repack_slice block rb.x0 bufPtr dq cap bs
      hhdr24 hbsCap hcap63 hbufNe hbufCap]
    sep_perm
  all_goals first | rfl | exact {}

private theorem sep_pull2 (a b r : SepProp) : a ∗ b ∗ r = b ∗ (a ∗ r) := by
  rw [← sepConj_assoc, sepConj_comm a b, sepConj_assoc]

private theorem sep4_pull3 (a b c d : SepProp) : a ∗ b ∗ c ∗ d = c ∗ (a ∗ b ∗ d) := by
  rw [sep_pull2 b c d, ← sepConj_assoc a c (b ∗ d), sepConj_comm a c, sepConj_assoc c a (b ∗ d)]

private theorem sep4_pull4 (a b c d : SepProp) : a ∗ b ∗ c ∗ d = d ∗ (a ∗ b ∗ c) := by
  rw [sepConj_comm c d, sep4_pull3 a b d c]

private def directFmtWriteProtoAddrSpec (wsStackNeed : Nat)
    (argRes0 argRes1 preRecv postRecv : SepProp)
    (dataPtr vtablePtr tplPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) : AbiSpec where
  stackNeed :=
    112 + Nat.max (Nat.max (Nat.max 80 wsStackNeed) (208 + Nat.max 160 wsStackNeed)) wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr ∧
      argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0) ∗
    ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1) ∗
    argRes0 ∗ argRes1 ∗ preRecv
  post := fun _ rb' =>
    ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0) ∗
    ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1) ∗
    argRes0 ∗ argRes1 ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

private #derive_abi_frames directFmtWriteProtoAddrSpec

private theorem str10e_slices {pl : LinkPlacement} :
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ptsTo (pl.atomAddr str1_1_off10eAtom.id) .discarded [0xc0#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ptsTo (pl.atomAddr str1_1_off10eAtom.id + 1#64) .discarded [0x01#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ptsTo (pl.atomAddr str1_1_off10eAtom.id + 2#64) .discarded [0x2e#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ptsTo (pl.atomAddr str1_1_off10eAtom.id + 3#64) .discarded [0xc0#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ptsTo (pl.atomAddr str1_1_off10eAtom.id + 4#64) .discarded [0x00#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢
      ⌜((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64).toNat + 1 ≤ 2 ^ 64⌝) := by
  refine ⟨?_,
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl)
      (off := 1) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl)
      (off := 2) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl)
      (off := 3) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl)
      (off := 4) (len := 1) (by decide) rfl (by decide), ?_⟩
  · have hs := roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl)
      (off := 0) (len := 1) (by decide) rfl (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs
  · refine Entails.trans (roDataAtomLoaded_bounds str1_1_off10eAtom pl)
      (pure_elim fun ⟨_, hb⟩ => pure_intro ?_)
    have hb' : (pl.atomAddr str1_1_off10eAtom.id).toNat + 5 ≤ 2 ^ 48 := hb; bv_omega

private theorem direct_fmt_write_proto_addr_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat)
    (argRes0 argRes1 preRecv midRecv1 midRecv2 postRecv : SepProp)
    (dataPtr vtablePtr writeStrFn argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64)
    (hvt_al : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hro : ctx ⊢ RODataAtomLoaded str1_1_off10eAtom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfn0 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn0 ctx
        (directFmtArgSpec (Nat.max 80 wsStackNeed) argRes0 preRecv midRecv1
          valPtr0 fmtPtr dataPtr vtablePtr))
    (hws_dot : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed midRecv1 midRecv2 dataPtr
        ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8]))
    (hfn1 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn1 ctx
        (directFmtArgSpec (208 + Nat.max 160 wsStackNeed) argRes1 midRecv2 postRecv
          valPtr1 fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit (pl.symAddr coreFmtWriteSym) ctx
      (directFmtWriteProtoAddrSpec wsStackNeed argRes0 argRes1 preRecv postRecv
        dataPtr vtablePtr (pl.atomAddr str1_1_off10eAtom.id) argsPtr
        valPtr0 fmtFn0 valPtr1 fmtFn1) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx _
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hbnd_dot⟩ := str10e_slices (pl := pl)
  let cap :=
    112 + Nat.max (Nat.max (Nat.max 80 wsStackNeed) (208 + Nat.max 160 wsStackNeed)) wsStackNeed
  let s0 := ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0)
  let s1 := ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1)
  let invRes := s0 ∗ s1 ∗ argRes0 ∗ argRes1
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [directFmtWriteProtoAddrSpec]
  have hdup_dot :
      ctx ⊢ ⌜((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64).toNat + 1 ≤ 2 ^ 64⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_left _ (Entails.trans hro hbnd_dot))
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup_dot) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun hlit_bnd => ?_)
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hargs_al⟩ => ?_
  have hcap112 : 112 ≤ cap := by omega
  have hcap_a0 : Nat.max 80 wsStackNeed ≤ cap - 112 := by
    dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hcap_ws : wsStackNeed ≤ cap - 112 := by
    dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hcap_a1 : 208 + Nat.max 160 wsStackNeed ≤ cap - 112 := by
    dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hal0 : (argsPtr + BitVec.ofNat 64 (16 * 0)).toNat % 8 = 0 := by
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]; exact hargs_al
  have hal1 : (argsPtr + BitVec.ofNat 64 (16 * 1)).toNat % 8 = 0 := by
    change (argsPtr + 16#64).toNat % 8 = 0; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre
    (by dsimp only [invRes, s0, s1]; sep_perm :
      _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv) ?_
  refine Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only [invRes, s0, s1]; sep_perm))
    (direct_fmt_entry (onExit := onExit) vtablePtr writeStrFn rb cap invRes preRecv postRecv
      dataPtr (pl.atomAddr str1_1_off10eAtom.id) argsPtr 0xc0#8 hsp hcap112 hargs_al
      (by decide) hvt_al hvt_slot hx0 hx1 hx2 hx3 hcode (Entails.trans hro hb0) ?_)
  intro rb1 hsp_b hx2_1 hx8_1 hregs1
  refine direct_fmt_arg_at_74 vtablePtr writeStrFn rb rb1 cap (Nat.max 80 wsStackNeed)
    invRes argRes0 (s0 ∗ s1 ∗ argRes1) (s1 ∗ argRes0 ∗ argRes1) preRecv midRecv1 postRecv
    dataPtr argsPtr (pl.atomAddr str1_1_off10eAtom.id) valPtr0 fmtFn0 .full 0
    hsp hsp_b hcap112 hcap_a0 (by decide) hal0
    (by dsimp [invRes, s0]; rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero])
    (sep4_pull3 s0 s1 argRes0 argRes1) hcode hfn0 hx2_1 hx8_1 hregs1 ?_
  intro rb2 hx22_2 hregs2
  refine direct_fmt_step_68 vtablePtr writeStrFn rb rb2 cap invRes midRecv1 postRecv
    dataPtr argsPtr str1_1_off10eAtom 1 1 0x01#8 (by decide) hcode
    (Entails.trans hro hb1) hx22_2 hregs2 ?_
  intro rb3 hx2_3 hx8_3 hregs3
  have hlit_dot :
      ctx ⊢ ptsTo ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] := by
    rw [show (pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64 =
      pl.atomAddr str1_1_off10eAtom.id + 2#64 by bv_omega]
    exact Entails.trans hro hb2
  refine direct_fmt_lit_at_74 vtablePtr writeStrFn rb rb3 cap wsStackNeed
    invRes midRecv1 midRecv2 postRecv dataPtr argsPtr
    (pl.atomAddr str1_1_off10eAtom.id + 1#64) [0x2e#8] 1
    hsp hsp_b hcap112 hcap_ws (by decide) hlit_bnd hcode hlit_dot hws_dot
    hx2_3 hx8_3 hregs3 ?_
  intro rb4 hx22_4 hregs4
  have hx22_4' : rb4.x22 = pl.atomAddr str1_1_off10eAtom.id + 3#64 := by
    rw [hx22_4]; dsimp only [List.length_cons, List.length_nil]; bv_omega
  refine direct_fmt_step_68 vtablePtr writeStrFn rb rb4 cap invRes midRecv2 postRecv
    dataPtr argsPtr str1_1_off10eAtom 3 1 0xc0#8 (by decide) hcode
    (Entails.trans hro hb3) hx22_4' hregs4 ?_
  intro rb5 hx2_5 hx8_5 hregs5
  refine direct_fmt_arg_at_74 vtablePtr writeStrFn rb rb5 cap (208 + Nat.max 160 wsStackNeed)
    invRes argRes1 (s0 ∗ s1 ∗ argRes0) (s0 ∗ argRes0 ∗ argRes1) midRecv2 postRecv postRecv
    dataPtr argsPtr (pl.atomAddr str1_1_off10eAtom.id + 3#64) valPtr1 fmtFn1 .full 1
    hsp hsp_b hcap112 hcap_a1 (by decide) hal1 (sep_pull2 s0 s1 (argRes0 ∗ argRes1))
    (sep4_pull4 s0 s1 argRes0 argRes1) hcode hfn1 hx2_5 hx8_5 hregs5 ?_
  intro rb6 hx22_6 hregs6
  exact direct_fmt_end_68 vtablePtr writeStrFn rb rb6 cap invRes postRecv
    dataPtr argsPtr str1_1_off10eAtom 4 2 hsp hsp_b hcap112 hcode
    (Entails.trans hro hb4) (by rw [hx22_6]; bv_omega) hregs6

private theorem protoAddr_three_writes_bounds {N D : Nat}
    (hN : N ≤ 1048576) (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    let c1 := stringWriteNewCap 0 0 N; let c2 := stringWriteNewCap c1 N 1
    let c3 := stringWriteNewCap c2 (N + 1) D
    let p1 := stringWritePhysNeed 0 0 N; let p2 := stringWritePhysNeed c1 N 1
    let p3 := stringWritePhysNeed c2 (N + 1) D
    let s1 := stringWriteSlotsNeed 0 0 N; let s2 := stringWriteSlotsNeed c1 N 1
    let s3 := stringWriteSlotsNeed c2 (N + 1) D
    c1 ≤ MAX_MALLOC_REQ ∧ c2 ≤ MAX_MALLOC_REQ ∧ c3 ≤ MAX_MALLOC_REQ ∧
    p1 + p2 + p3 ≤ 4241000 ∧ s1 + s2 + s3 ≤ 68 := by
  have hfit : ∀ cap len add, add ≤ cap - len →
      stringWriteNewCap cap len add = cap ∧ stringWritePhysNeed cap len add = 0 ∧
      stringWriteSlotsNeed cap len add = 0 := fun cap len add h => by
    simp [stringWriteNewCap, stringWritePhysNeed, stringWriteSlotsNeed, h]
  dsimp only
  by_cases hN0 : N = 0
  · subst hN0
    have ⟨hc3, hp3, hs3⟩ := hfit 8 1 D (by omega)
    have hp2 : stringWritePhysNeed 0 0 1 ≤ 2120500 := by
      simp only [stringWritePhysNeed, show ¬(1 ≤ 0 - 0) by decide, show rawVecGrowCap 0 1 = 8 by decide,
        ↓reduceIte, Nat.zero_add]
      exact mallocPhysCost_le_2120500 (by decide)
    have hs2 : stringWriteSlotsNeed 0 0 1 ≤ 32 := by
      simp only [stringWriteSlotsNeed, show ¬(1 ≤ 0 - 0) by decide, show rawVecGrowCap 0 1 = 8 by decide,
        ↓reduceIte, Nat.zero_add]
      exact mallocSlotsCost_le_32 8
    simp only [show stringWriteNewCap 0 0 0 = 0 by decide,
      show stringWritePhysNeed 0 0 0 = 0 by decide, show stringWriteSlotsNeed 0 0 0 = 0 by decide,
      show stringWriteNewCap 0 0 1 = 8 by decide, Nat.zero_add, hc3, hp3, hs3]
    exact ⟨by decide, by dsimp [MAX_MALLOC_REQ]; decide, by dsimp [MAX_MALLOC_REQ]; decide,
      by omega, by omega⟩
  · have hnf1 : ¬ (N ≤ 0 - 0) := by omega
    by_cases hN7 : N ≤ 7
    · have hrg1 : rawVecGrowCap 0 N = 8 := by
        have := rawVecGrowCap_ge_eight (oldCap := 0) (reqCap := N)
        have := rawVecGrowCap_le_of_bounds (oldCap := 0) (reqCap := N) (bound := 8) (by omega) (by decide) (by decide)
        omega
      have hc1 : stringWriteNewCap 0 0 N = 8 := by simp [stringWriteNewCap, hN0, hrg1]
      have hp1 : stringWritePhysNeed 0 0 N ≤ 2120500 := by
        simp only [stringWritePhysNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocPhysCost_le_2120500 (by decide)
      have hs1 : stringWriteSlotsNeed 0 0 N ≤ 32 := by
        simp only [stringWriteSlotsNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocSlotsCost_le_32 8
      have ⟨hc2, hp2, hs2⟩ := hfit 8 N 1 (by omega)
      rw [hc1, hc2, hp2, hs2]
      have hstep3 : stringWriteNewCap 8 (N + 1) D ≤ 16 ∧
          stringWritePhysNeed 8 (N + 1) D ≤ 2120500 ∧ stringWriteSlotsNeed 8 (N + 1) D ≤ 36 := by
        by_cases hf : D ≤ 8 - (N + 1)
        · have ⟨a, b, c⟩ := hfit 8 (N + 1) D hf; omega
        · have hg := rawVecGrowCap_le_of_bounds (oldCap := 8) (reqCap := N + 1 + D) (bound := 16)
            (by omega) (by decide) (by decide)
          simp only [stringWriteNewCap, stringWritePhysNeed, stringWriteSlotsNeed, hf,
            (by decide : (8 : Nat) ≠ 0), ↓reduceIte]
          exact ⟨hg, reallocPhysCost_le_2120500 (Nat.le_trans hg (by decide)), reallocSlotsCost_le_36 _⟩
      exact ⟨by dsimp [MAX_MALLOC_REQ]; decide, by dsimp [MAX_MALLOC_REQ]; decide,
        Nat.le_trans hstep3.1 (by dsimp [MAX_MALLOC_REQ]; decide), by omega, by omega⟩
    · have hrg1 : rawVecGrowCap 0 N = N := by
        have := rawVecGrowCap_ge_req 0 N
        have := rawVecGrowCap_le_of_bounds (oldCap := 0) (reqCap := N) (bound := N) (by omega) (by omega) (by omega)
        omega
      have hc1 : stringWriteNewCap 0 0 N = N := by simp [stringWriteNewCap, hN0, hrg1]
      have hp1 : stringWritePhysNeed 0 0 N ≤ 2120500 := by
        simp only [stringWritePhysNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocPhysCost_le_2120500 (by omega)
      have hs1 : stringWriteSlotsNeed 0 0 N ≤ 32 := by
        simp only [stringWriteSlotsNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocSlotsCost_le_32 N
      have hnf2 : ¬ (1 ≤ N - N) := by omega
      have hnz : N ≠ 0 := by omega
      have hrg2 : rawVecGrowCap N (N + 1) = 2 * N := by
        have := rawVecGrowCap_ge_double N (N + 1)
        have := rawVecGrowCap_le_of_bounds (oldCap := N) (reqCap := N + 1) (bound := 2 * N) (by omega) (by omega) (by omega)
        omega
      have hc2 : stringWriteNewCap N N 1 = 2 * N := by simp [stringWriteNewCap, hrg2]
      have hp2 : stringWritePhysNeed N N 1 ≤ 2120500 := by
        simp only [stringWritePhysNeed, hnf2, hnz, ↓reduceIte, hrg2]; exact reallocPhysCost_le_2120500 (by omega)
      have hs2 : stringWriteSlotsNeed N N 1 ≤ 36 := by
        simp only [stringWriteSlotsNeed, hnf2, hnz, ↓reduceIte]; exact reallocSlotsCost_le_36 _
      have ⟨hc3, hp3, hs3⟩ := hfit (2 * N) (N + 1) D (by omega)
      rw [hc1, hc2, hc3, hp3, hs3]
      exact ⟨by dsimp [MAX_MALLOC_REQ]; omega, by dsimp [MAX_MALLOC_REQ]; omega,
        by dsimp [MAX_MALLOC_REQ]; omega, by omega, by omega⟩

private theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp

private theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp

private theorem merge_formatter_u64s (fmtPtr strPtr vtPtr : BitVec 64) :
    (ptsToU64 fmtPtr .full strPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗
      ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64) =
    ptsTo fmtPtr .full (formatterBytes strPtr vtPtr defaultFmtFlags 0#16 0#16) := by
  dsimp only [ptsToU64]
  have h2 := ptsTo_append (addr := fmtPtr + 8#64) (dq := .full)
    (bs1 := leBytes64 vtPtr) (bs2 := leBytes64 0x60000020#64) (by simp)
  rw [length_leBytes64, show (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 by bv_omega] at h2
  have h1 := ptsTo_append (addr := fmtPtr) (dq := .full)
    (bs1 := leBytes64 strPtr) (bs2 := leBytes64 vtPtr ++ leBytes64 0x60000020#64) (by simp)
  rw [length_leBytes64] at h1; rw [← h2, ← h1]; rfl

private theorem ptsToU32_split_head (ptr : BitVec 64) (dq : Dfrac) (w : BitVec 32)
    (_hbnd : ptr.toNat + 4 ≤ 2 ^ 64) :
    ptsToU32 ptr dq w = (ptsToU8 ptr dq (w.truncate 8) ∗ ptsTo (ptr + 1#64) dq (leBytes32 w).tail) := by
  have hcons : leBytes32 w = [w.truncate 8] ++ (leBytes32 w).tail := rfl
  dsimp only [ptsToU32, ptsToU8]
  conv_lhs => rw [hcons]
  exact ptsTo_append (by simp)

private theorem protocolAddressOwn_expose (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32) :
    ProtocolAddressOwn block ptr dq nameBytes deviceId ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 ∧
          (ptr + 24#64).toNat + 1 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
        (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad) := by
  dsimp only [ProtocolAddressOwn]
  refine sepExists_mono fun pad => pure_sepConj_elim_left fun ⟨hp32, hpad4⟩ => ?_
  have hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  rw [ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4]; simp only [BitVec.add_assoc]
  exact pure_sepConj_intro_left ⟨hp32, hp24_4, by omega, hpad4⟩ (by sep_perm)

private theorem protocolAddressOwn_repack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32)
    (pad : List (BitVec 8)) (hp32 : ptr.toNat + 32 ≤ 2 ^ 64)
    (hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
      (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad)) ⊢
      ProtocolAddressOwn block ptr dq nameBytes deviceId := by
  have hsp := ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4
  simp only [BitVec.add_assoc] at hsp; dsimp only [ProtocolAddressOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hp32, hpad4⟩ ?_; rw [hsp]; sep_perm

attribute [local simp]
  directFmtWriteProtoAddrSpec_frameX16 directFmtWriteProtoAddrSpec_frameX30
  formatterBytes_read0 formatterBytes_read8

/-- Arbitrary-`onExit` bounded `<ProtocolAddress as Display>::fmt` (`nameBytes.length ≤ 1048576`)
requiring only RO-masked `Runtime`/`PanicHook`/`CliAll`/`CliRuntimeFmt`/`ProtocolFmtAndErrRo`
contexts (zero `CliNonProtocolLoaded`, zero `Crypto`, zero `Spqr`). -/
theorem anyExit_protocol_addr_fmt_bounded_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hplProt : ProtocolPlacementCore pl) (hplProt2 : ProtocolPlacement2 pl)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hplFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hcli_ctx : ctx ⊢ CliAllLoadedCtx pl) (hfmt_ctx : ctx ⊢ CliRuntimeFmtCtx pl)
    (hph_ctx : ctx ⊢ PanicHookLoadedCtx pl) (hex_ctx : ctx ⊢ PanicHookExtraCtx pl)
    (hpfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (h64 : 64 ≤ m.reallocStackNeed)
    (hm_stk : m.mallocStackNeed ≤ 16384 ∧ m.reallocStackNeed ≤ 16384)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat)
    (hname_bnd : nameBytes.length ≤ 1048576) :
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  change AbiCallOk onExit
    (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement2.protocolAddressFmtSym) ctx _
  rw [hplProt2.sym_proto_addr_fmt]
  have hfmtH : ctx ⊢ CliHrmFmtHelpersCtx pl := cliAllLoadedCtx_to_fmtHelpers hcli_ctx
  have hcode : ctx ⊢ CodeAtomLoaded protocolAddressFmtAtom pl :=
    Entails.trans hpfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro10e : ctx ⊢ RODataAtomLoaded str1_1_off10eAtom pl :=
    Entails.trans hpfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl :=
    Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)
  have hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have _hven := hplProt.no_veneers protocolAddressFmtAtom.id 0x38
  let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  have hws_vt : ∀ (vt : BitVec 64),
      (vt = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
        vt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) →
      ∃ writeStrFn : BitVec 64,
        (ctx ⊢ ⌜(vt + 0x18#64).toNat % 8 = 0⌝ ∗
          ptsTo (vt + 0x18#64) .discarded (leBytes64 writeStrFn)) ∧
        (∀ hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0,
          AbiCallOk onExit writeStrFn ctx
            (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
              p0 s0 m.mallocStackNeed m.reallocStackNeed)) := by
    intro vt hvt_or; rcases hvt_or with rfl | rfl
    · refine ⟨pl.atomAddr ratchetStringWriteStrAtom.id, ?_,
        fun hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0 =>
          ratchet_string_write_str_ok m hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0
            hrt hplFmt.no_veneers hsym_memcpy hrt_ctx hm_ctx hcli_ctx h64⟩
      have hro161 : ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom pl :=
        Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
      simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using
        Entails.trans hro161
          (rodata_slot_both (atom := lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
            (pl := pl) (off := 24) (tgt := .atom ratchetStringWriteStrAtom.id 0))
    · refine ⟨pl.atomAddr handshakeStringWriteStrAtom.id, ?_,
        fun hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0 =>
          handshake_string_write_str_ok m hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0
            hrt hplFmt.no_veneers hsym_memcpy hrt_ctx hm_ctx hcli_ctx hfmt_ctx h64⟩
      have hro115 : ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_115Atom pl :=
        Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
      simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using
        Entails.trans hro115
          (rodata_slot_both (atom := lanon_f338034f43cf1bed19add95adef97012_115Atom)
            (pl := pl) (off := 24) (tgt := .atom handshakeStringWriteStrAtom.id 0))
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [protocolAddressFmtSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfmt_al, hfmt_bd, hstr_al, hstr_bd, hvt_or, _, hpa, hsa⟩ => ?_
  subst hx0 hx1
  obtain ⟨writeStrFn, hvt_ctx, hws_raw⟩ := hws_vt vtPtr hvt_or
  have hdup_vt : ctx ⊢ ⌜(vtPtr + 0x18#64).toNat % 8 = 0⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_left _ (Entails.trans hvt_ctx (sepConj_elim_left _ _)))
  have hvt_slot : ctx ⊢ ptsTo (vtPtr + 0x18#64) .discarded (leBytes64 writeStrFn) :=
    Entails.trans hvt_ctx (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup_vt) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun hvt_al24 => ?_)
  sep_rw [protocolAddressOwn_expose m.Block rb.x0 dqAddr nameBytes dev32]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hp32, hp24_4, hp24_1, hpad4⟩ => ?_
  have hrecv0 := stringRecvAt_empty_intro m strPtr pa sa hstr_al hstr_bd
  have hfmt_eq := merge_formatter_u64s rb.x1 strPtr vtPtr
  let decBs := formatDecimalNat (dev32.truncate 8).toNat
  obtain ⟨hD1, hD3⟩ := formatDecimalNat_u8_len (dev32.truncate 8)
  obtain ⟨hc1_m, hc2_m, hc3_m, hp_sum, hs_sum⟩ :=
    protoAddr_three_writes_bounds hname_bnd hD1 hD3
  let c1 := stringWriteNewCap 0 0 nameBytes.length
  let c2 := stringWriteNewCap c1 nameBytes.length 1
  let c3 := stringWriteNewCap c2 (nameBytes.length + 1) decBs.length
  let p1 := stringWritePhysNeed 0 0 nameBytes.length
  let p2 := stringWritePhysNeed c1 nameBytes.length 1
  let p3 := stringWritePhysNeed c2 (nameBytes.length + 1) decBs.length
  let s1 := stringWriteSlotsNeed 0 0 nameBytes.length
  let s2 := stringWriteSlotsNeed c1 nameBytes.length 1
  let s3 := stringWriteSlotsNeed c2 (nameBytes.length + 1) decBs.length
  have hpa_ok :
      p1 ≤ pa ∧ p2 ≤ pa - p1 ∧ p3 ≤ pa - p1 - p2 ∧
      pa - cliProtocolOps.callPhys ≤ pa - p1 - p2 - p3 := by
    dsimp only [p1, p2, p3, c1, c2, decBs, cliProtocolOps] at hpa ⊢; omega
  have hsa_ok :
      s1 ≤ sa ∧ s2 ≤ sa - s1 ∧ s3 ≤ sa - s1 - s2 ∧
      sa - cliProtocolOps.callSlots ≤ sa - s1 - s2 - s3 := by
    dsimp only [s1, s2, s3, c1, c2, decBs, cliProtocolOps] at hsa ⊢; omega
  let recv0 := StringRecvAt m strPtr 0 [] pa sa
  let recv1 := StringRecvAt m strPtr c1 nameBytes (pa - p1) (sa - s1)
  let recv2 := StringRecvAt m strPtr c2 (nameBytes ++ [0x2e#8]) (pa - p1 - p2) (sa - s1 - s2)
  let recv3 := StringRecvAt m strPtr c3 ((nameBytes ++ [0x2e#8]) ++ decBs)
    (pa - p1 - p2 - p3) (sa - s1 - s2 - s3)
  have hcb0 : ∀ fp : BitVec 64, fp.toNat % 8 = 0 → fp.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id) ctx
        (directFmtArgSpec (Nat.max 80 wsSn) (RustVecU8Own m.Block rb.x0 dqAddr nameBytes)
          recv0 recv1 rb.x0 fp strPtr vtPtr) := fun fp hfAl hfBd =>
    direct_core_string_display_unaligned_ok m.Block wsSn recv0 recv1 rb.x0 fp strPtr vtPtr
      writeStrFn dqAddr nameBytes hfAl hfBd hplProt hpfmt
      hplEx.sym_fmt_pad hplEx.sym_str_display hcode_pad hcode_str hvt_al24 hvt_slot
      (fun sPtr => string_write_str_to_direct m writeStrFn strPtr 0 [] sPtr dqAddr nameBytes pa sa
        hc1_m hpa_ok.1 hsa_ok.1
        (fun bp p0 s0 => hws_raw strPtr bp 0 [] sPtr dqAddr nameBytes p0 s0))
  have hws_dot : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsSn recv1 recv2 strPtr
        ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8]) :=
    string_write_str_to_direct m writeStrFn strPtr c1 nameBytes
      ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] (pa - p1) (sa - s1)
      hc2_m hpa_ok.2.1 hsa_ok.2.1
      (fun bp p0 s0 => hws_raw strPtr bp c1 nameBytes
        ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] p0 s0)
  have hcb1 : ∀ fp : BitVec 64, fp.toNat % 8 = 0 → fp.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr deviceIdFmtSym) ctx
        (directFmtArgSpec (208 + Nat.max 160 wsSn)
          (ptsToU8 (rb.x0 + 24#64) dqAddr (dev32.truncate 8))
          recv2 recv3 (rb.x0 + 24#64) fp strPtr vtPtr) := fun fp hfAl hfBd =>
    direct_device_id_display_ok wsSn recv2 recv3 (rb.x0 + 24#64) fp strPtr vtPtr writeStrFn
      dqAddr (dev32.truncate 8) hp24_1 hfAl hfBd hplProt hplProt2 hpfmt hplPh hph_ctx
      hplFmt.sym_display_u8 hplEx.alias_lanon_203 hcode_u8 hvt_al24 hvt_slot
      (fun dPtr => by
        have hlen2 : (nameBytes ++ [0x2e#8]).length = nameBytes.length + 1 := by simp
        have h := string_write_str_to_direct m writeStrFn strPtr c2 (nameBytes ++ [0x2e#8])
          dPtr .full decBs (pa - p1 - p2) (sa - s1 - s2)
          (by rw [hlen2]; exact hc3_m) (by rw [hlen2]; exact hpa_ok.2.2.1)
          (by rw [hlen2]; exact hsa_ok.2.2.1)
          (fun bp p0 s0 => hws_raw strPtr bp c2 (nameBytes ++ [0x2e#8]) dPtr .full decBs p0 s0)
        rwa [hlen2] at h)
  have hfw := direct_fmt_write_proto_addr_ok wsSn
    (RustVecU8Own m.Block rb.x0 dqAddr nameBytes)
    (ptsToU8 (rb.x0 + 24#64) dqAddr (dev32.truncate 8))
    recv0 recv1 recv2 recv3 strPtr vtPtr writeStrFn (rb.sp - 48#64) rb.x0
    (pl.atomAddr coreStringFmtAtom.id) (rb.x0 + 24#64) (pl.symAddr deviceIdFmtSym)
    hvt_al24 hvt_slot hro10e hplPh hph_ctx hcb0 hws_dot hcb1
  have _h48 : 48 ≤ cliProtocolOps.callStack := by dsimp [cliProtocolOps]; decide
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cliProtocolOps.callStack ∗
      (RustVecU8Own m.Block rb.x0 dqAddr nameBytes ∗
       ptsToU8 (rb.x0 + 24#64) dqAddr (dev32.truncate 8) ∗
       (ptsTo (rb.x0 + 25#64) dqAddr (leBytes32 dev32).tail ∗
        ptsTo (rb.x0 + 28#64) dqAddr pad) ∗
       ptsTo rb.x1 .full (formatterBytes strPtr vtPtr defaultFmtFlags 0#16 0#16) ∗ recv0))
    (by sep_rw [Entails.of_eq hfmt_eq, hrecv0]; sep_perm) ?_
  sym_stack_alloc 48
  have hargs_al : (rb.sp - 48#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 48) % 8 = 0; omega
  have _hcap_fw :
      112 + Nat.max (Nat.max (Nat.max 80 wsSn) (208 + Nat.max 160 wsSn)) wsSn ≤
        cliProtocolOps.callStack - 48 := by
    dsimp [wsSn, cliProtocolOps]; have := hm_stk.1; have := hm_stk.2
    simp only [Nat.max_def]; repeat (split <;> try omega)
  stack_frame split (rb.sp - 48#64) [16, 16, 16]; sym_steps; sym_call hfw
  refine Reaches.assert_pure (φ := rb_ret.x0.truncate 32 = 0#32) (by sep_frame) fun hw0_zero => ?_
  sym_steps
  refine reaches_forget_ptsTo_at (rb.sp - 48#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_at ((rb.sp - 48#64) + 16#64) 16
    (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_at ((rb.sp - 48#64) + 32#64) 16
    (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_at rb.x1 24 (by sep_cancel; exact Entails.rfl)
    (by simp [formatterBytes, leBytes64, leBytes32, leBytes16]) ?_
  stack_frame join (rb.sp - 48#64); sym_stack_free; sym_ret
  refine Entails.trans (sepConj_elim_right _ _) ?_
  have hwk_recv : recv3 ⊢ ∃ₛ (pa' sa' : Nat) (fmtBytes : List (BitVec 8)),
      ⌜pa - cliProtocolOps.callPhys ≤ pa' ∧ sa - cliProtocolOps.callSlots ≤ sa'⌝ ∗
      RustVecU8Own m.Block strPtr .full fmtBytes ∗ m.Heap pa' sa' :=
    Entails.trans
      (stringRecvAt_weaken_budget m strPtr _ _
        (paMin' := pa - cliProtocolOps.callPhys) (saMin' := sa - cliProtocolOps.callSlots)
        hpa_ok.2.2.2 hsa_ok.2.2.2)
      (stringRecvAt_to_rustVecU8Own m strPtr _ _ _ _)
  sep_rw [protocolAddressOwn_repack m.Block rb.x0 dqAddr nameBytes dev32 pad hp32 hp24_4 hpad4,
    hwk_recv]
  refine Entails.trans ?_ (bupd_intro _)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun fmtBytes => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ fmtBytes)
  exact pure_sepConj_intro_left ⟨hw0_zero, hpa', hsa'⟩ (by sep_perm)

end BugInjection.Proofs.Computational.NatTail.Bug37ProtoAddrFmt
