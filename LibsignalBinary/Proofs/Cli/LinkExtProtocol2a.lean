/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# `<String as core::fmt::Write>::write_str` Proofs (`Cli.LinkExtProtocol2a`)

Verifies `<String as core::fmt::Write>::write_str` across `RuntimeAtoms`, `Cli`
`libsignal_cli_ratchet`, and `Cli` `libsignal_cli_handshake` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_eight rawVecGrowCap_ge_req
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx cliAllLoadedCtx_to_fmtHelpers cliAllLoadedCtx_to_spqrSend
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendLoadedCtx ratchetFinishGrowAtom ratchetDoReserveAtom ratchetStringWriteStrAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  handshakeFinishGrowAtom handshakeDoReserveAtom
  handshakeStringWriteStrAtom runtimeStringWriteStrAtom runtimeDoReserveAtom
  StringBufAt stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed
  specDoReserveFreshU8Spec specDoReserveGrowU8Spec reaches_pure_4th
  ratchet_fg_fresh_ok ratchet_fg_realloc_ok handshake_fg_fresh_ok handshake_fg_realloc_ok
  runtime_dr_fresh_ok runtime_dr_grow_ok
  ratchet_dr_fresh_ok ratchet_dr_grow_ok
  handshake_dr_fresh_ok handshake_dr_grow_ok
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)

/-- `<String as core::fmt::Write>::write_str(hdrPtr @ x0, srcPtr @ x1, bs.length @ x2)`. -/
@[expose] def stringWriteStrSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    let newCap := stringWriteNewCap oldCap curBs.length bs.length
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      stringWritePhysNeed oldCap curBs.length bs.length ≤ physAvail ∧
      stringWriteSlotsNeed oldCap curBs.length bs.length ≤ slotsAvail⌝ ∗
    StringBufAt block hdrPtr oldCap bufPtr curBs ∗
    ptsTo srcPtr sdq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    let newCap := stringWriteNewCap oldCap curBs.length bs.length
    ∃ₛ bufPtr' : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜rb'.x0 = 0#64 ∧
        physAvail - stringWritePhysNeed oldCap curBs.length bs.length ≤ pa' ∧
        slotsAvail - stringWriteSlotsNeed oldCap curBs.length bs.length ≤ sa'⌝ ∗
      StringBufAt block hdrPtr newCap bufPtr' (curBs ++ bs) ∗
      ptsTo srcPtr sdq bs ∗
      heap pa' sa'

#derive_abi_frames stringWriteStrSpec

private theorem ws_bounds_of_newCap {oldCap curLen addLen : Nat}
    (hcur : curLen ≤ oldCap) (hold : oldCap ≤ MAX_MALLOC_REQ)
    (hnew : stringWriteNewCap oldCap curLen addLen ≤ MAX_MALLOC_REQ) :
    oldCap < 2 ^ 64 ∧ curLen < 2 ^ 64 ∧ addLen < 2 ^ 64 ∧ curLen + addLen < 2 ^ 64 ∧
    curLen + addLen ≤ stringWriteNewCap oldCap curLen addLen := by
  have hm : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  unfold stringWriteNewCap at hnew ⊢
  by_cases hfit : addLen ≤ oldCap - curLen
  · simp only [hfit, ↓reduceIte] at hnew ⊢; omega
  · simp only [hfit, ↓reduceIte] at hnew ⊢
    have hr := rawVecGrowCap_ge_req oldCap (curLen + addLen); omega

private theorem bv_sub_ofNat_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  have hbv_le : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hle
  rw [BitVec.toNat_sub_of_le hbv_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_ofNat_lt {a b : Nat} (_hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem uninit_split_append (ptr : BitVec 64) {curLen addLen cap : Nat}
    (hcur_lt : curLen < 2 ^ 64) (hadd_pos : 0 < addLen)
    (hfit : curLen + addLen ≤ cap) (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (ptr + BitVec.ofNat 64 curLen) (cap - curLen) =
      (ptsToUninit (ptr + BitVec.ofNat 64 curLen) addLen ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (curLen + addLen)) (cap - (curLen + addLen))) ∧
    (ptr + BitVec.ofNat 64 curLen).toNat + addLen ≤ 2 ^ 64 := by
  have hcur_add : (ptr + BitVec.ofNat 64 curLen).toNat = ptr.toNat + curLen := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hrem : cap - curLen = addLen + (cap - (curLen + addLen)) := by omega
  have hsp := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 curLen)
    (m := addLen) (n := cap - (curLen + addLen)) (by omega)
  have haddr : (ptr + BitVec.ofNat 64 curLen) + BitVec.ofNat 64 addLen =
      ptr + BitVec.ofNat 64 (curLen + addLen) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hrem, haddr] at hsp
  exact ⟨hsp, by omega⟩

private theorem ptsTo_merge_append (ptr : BitVec 64) (curBs bs : List (BitVec 8))
    (hbnd : ptr.toNat + (curBs.length + bs.length) ≤ 2 ^ 64) :
    (ptsTo ptr .full curBs ∗ ptsTo (ptr + BitVec.ofNat 64 curBs.length) .full bs) =
      ptsTo ptr .full (curBs ++ bs) :=
  (ptsTo_append (addr := ptr) (dq := .full) (bs1 := curBs) (bs2 := bs) (by omega)).symm

private theorem runtime_string_write_str_core_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64) (oldCap : Nat)
    (curBs : List (BitVec 8)) (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (pa sa : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeStringWriteStrAtom pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdr_fresh : ∀ sp op, AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block sp op pa sa m.mallocStackNeed))
    (hdr_grow : ∀ sp op oc cbs, AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block sp op oc cbs pa sa m.reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) ctx
      (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
        pa sa m.mallocStackNeed m.reallocStackNeed) := by
  have _hven_mc := hno_ven runtimeStringWriteStrAtom.id 0x3c
  have _hven_dr := hno_ven runtimeStringWriteStrAtom.id 0x6c
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringWriteStrSpec]; unfold StringBufAt
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsrc_bnd, hnewMax, hphys, hslots⟩ => ?_
  apply Reaches.mono_pre (P' :=
    ⌜hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ curBs.length ≤ oldCap ∧
      oldCap ≤ MAX_MALLOC_REQ ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + oldCap ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      (if oldCap = 0 then emp
       else ptsTo bufPtr .full curBs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (oldCap - curBs.length) ∗
         m.Block bufPtr oldCap) ∗
      ptsTo srcPtr sdq bs ∗ m.Heap pa sa)) (by sep_perm)
  refine Reaches.pure_left fun ⟨hhdr_al, hhdr_bnd, hcur_le, hold_max, hbuf_nz, hbuf_bnd⟩ => ?_
  subst hx0 hx1
  obtain ⟨hold64, hcur64, hbs64, hsum64, hsum_new⟩ := ws_bounds_of_newCap hcur_le hold_max hnewMax
  have hx2_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64]
  have hcur_toNat : (BitVec.ofNat 64 curBs.length).toNat = curBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]
  sym_stack_alloc 48; sym_steps; rw [hx2, bv_sub_ofNat_le hcur_le hold64]
  sym_branch hbr_hi
  · have hgt : oldCap - curBs.length < bs.length := by
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : oldCap - curBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt hbs64] at hbr_hi
      exact hbr_hi
    have hnot_fit : ¬(bs.length ≤ oldCap - curBs.length) := by omega
    have hnew_eq : stringWriteNewCap oldCap curBs.length bs.length =
        rawVecGrowCap oldCap (curBs.length + bs.length) := by
      unfold stringWriteNewCap; simp [hnot_fit]
    sym_steps
    by_cases hcap0 : oldCap = 0
    · subst hcap0
      have hcur_nil : curBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hcur_nil
      have hbs_pos : 0 < bs.length := by simp at hgt; omega
      have hbs_not_le0 : ¬(bs.length ≤ 0) := by omega
      dsimp only [stringWritePhysNeed, stringWriteSlotsNeed] at hphys hslots ⊢
      simp only [List.length_nil, Nat.sub_zero, Nat.zero_add, hbs_not_le0, ↓reduceIte]
        at hphys hslots hnew_eq hsum_new hnewMax ⊢
      let newCap0 := rawVecGrowCap 0 bs.length
      have hnew0_ge8 : 8 ≤ newCap0 := rawVecGrowCap_ge_eight 0 bs.length
      have hnew0_ne0 : rawVecGrowCap 0 bs.length ≠ 0 := by dsimp only [newCap0] at hnew0_ge8; omega
      have hcall_dr := hdr_fresh rb.x0 bufPtr
      have _hdr_stack : (96 + m.mallocStackNeed) ≤ 96 + Nat.max m.mallocStackNeed m.reallocStackNeed := by
        simp only [Nat.max_def]; repeat' (first | omega | split)
      have h0_sum : (0#64 : BitVec 64).toNat + (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        change 0 + (BitVec.ofNat 64 bs.length).toNat = bs.length; rw [Nat.zero_add, hx2_toNat]
      have h0_sum' : 0 + (BitVec.ofNat 64 bs.length).toNat = bs.length := h0_sum
      have _hdr_bnd : rb.x0.toNat + 16 ≤ 2 ^ 64 := by omega
      have _hdr_max : rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 bs.length).toNat) ≤ MAX_MALLOC_REQ := by
        rw [h0_sum, ← hnew_eq]; exact hnewMax
      have _hdr_p : mallocPhysCost (rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 bs.length).toNat)) ≤ pa := by
        rw [h0_sum]; exact hphys
      have _hdr_s : mallocSlotsCost (rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 bs.length).toNat)) ≤ sa := by
        rw [h0_sum]; exact hslots
      sym_call hcall_dr; sym_open_inv as ⟨newPtr⟩
      have hnew_bnd64 : newPtr.toNat + newCap0 ≤ 2 ^ 64 := by
        dsimp only [newCap0]; rw [← h0_sum']; omega
      have hnew_nz : newPtr ≠ 0#64 := by assumption
      simp only [h0_sum']; sym_steps
      obtain ⟨hsplit, hdst_bnd⟩ := uninit_split_append newPtr (curLen := 0) (addLen := bs.length)
        (cap := newCap0) (by decide) hbs_pos
        (by dsimp only [newCap0]; have := rawVecGrowCap_ge_req 0 bs.length; omega) hnew_bnd64
      have hptr0 : newPtr + BitVec.ofNat 64 0 = newPtr := by simp
      rw [hptr0] at hsplit hdst_bnd; simp only [Nat.zero_add] at hsplit
      sep_rw [Entails.of_eq hsplit]
      have _hmc1 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hx2_toNat.symm
      have _hmc2 : (newPtr + 0#64).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat, BitVec.add_zero]; exact hdst_bnd
      have _hmc3 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat]; exact hsrc_bnd
      sym_call (hmemcpy sdq bs); try rw [BitVec.add_zero]
      sym_steps; sym_stack_free; try rw [BitVec.zero_add]
      sym_ret; rw [hnew_eq]; simp only [hnew0_ne0, ↓reduceIte]
      have hnew0_max : newCap0 ≤ MAX_MALLOC_REQ := by dsimp only [newCap0]; rwa [← hnew_eq]
      have hnew0_req : bs.length ≤ newCap0 := rawVecGrowCap_ge_req 0 bs.length
      sym_pack_post [newPtr, pa - mallocPhysCost newCap0, sa - mallocSlotsCost newCap0] <;>
        (try first | decide | assumption | (dsimp only [newCap0] at *; omega))
    · have hold1 : 1 ≤ oldCap := by omega
      have hbs_pos : 0 < bs.length := by omega
      let newCap := rawVecGrowCap oldCap (curBs.length + bs.length)
      have hnew_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap (curBs.length + bs.length)
      have hnew_ne0 : rawVecGrowCap oldCap (curBs.length + bs.length) ≠ 0 := by
        dsimp only [newCap] at hnew_ge8; omega
      have hnew_req : curBs.length + bs.length ≤ newCap :=
        rawVecGrowCap_ge_req oldCap (curBs.length + bs.length)
      dsimp only [stringWritePhysNeed, stringWriteSlotsNeed] at hphys hslots ⊢
      simp only [hnot_fit, hcap0, ↓reduceIte] at hphys hslots ⊢
      have _hdr_stack : (96 + m.reallocStackNeed) ≤ 96 + Nat.max m.mallocStackNeed m.reallocStackNeed := by
        simp only [Nat.max_def]; repeat' (first | omega | split)
      have _hdr_bnd : rb.x0.toNat + 16 ≤ 2 ^ 64 := by omega
      have _hdr_max : rawVecGrowCap oldCap ((BitVec.ofNat 64 curBs.length).toNat + (BitVec.ofNat 64 bs.length).toNat) ≤ MAX_MALLOC_REQ := by
        rw [hcur_toNat, hx2_toNat, ← hnew_eq]; exact hnewMax
      have _hdr_p : reallocPhysCost (rawVecGrowCap oldCap ((BitVec.ofNat 64 curBs.length).toNat + (BitVec.ofNat 64 bs.length).toNat)) ≤ pa := by
        rw [hcur_toNat, hx2_toNat]; exact hphys
      have _hdr_s : reallocSlotsCost (rawVecGrowCap oldCap ((BitVec.ofNat 64 curBs.length).toNat + (BitVec.ofNat 64 bs.length).toNat)) ≤ sa := by
        rw [hcur_toNat, hx2_toNat]; exact hslots
      sym_call (hdr_grow rb.x0 bufPtr oldCap curBs); sym_open_inv as ⟨newPtr⟩
      have hnew_bnd64 : newPtr.toNat + newCap ≤ 2 ^ 64 := by
        dsimp only [newCap]; rw [← hcur_toNat, ← hx2_toNat]; omega
      have hnew_nz : newPtr ≠ 0#64 := by assumption
      simp only [hcur_toNat, hx2_toNat]; sym_steps
      obtain ⟨hsplit, hdst_bnd⟩ := uninit_split_append newPtr (curLen := curBs.length)
        (addLen := bs.length) (cap := newCap) hcur64 hbs_pos hnew_req hnew_bnd64
      sep_rw [Entails.of_eq hsplit]
      have _hmc1 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hx2_toNat.symm
      have _hmc2 : (newPtr + BitVec.ofNat 64 curBs.length).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat]; exact hdst_bnd
      have _hmc3 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat]; exact hsrc_bnd
      sym_call (hmemcpy sdq bs)
      sep_rw [Entails.of_eq (ptsTo_merge_append newPtr curBs bs (by omega))]
      sym_steps; sym_stack_free
      rw [bv_add_ofNat_lt hsum64, ← List.length_append]
      sym_ret; rw [hnew_eq]; simp only [hnew_ne0, ↓reduceIte, List.length_append]
      have hnew_max' : newCap ≤ MAX_MALLOC_REQ := by dsimp only [newCap]; rwa [← hnew_eq]
      sym_pack_post [newPtr, pa - reallocPhysCost newCap + freePhysRefund oldCap,
        sa - reallocSlotsCost newCap] <;>
        (try first | decide | assumption | (dsimp only [newCap] at *; omega))
  · have hfit : bs.length ≤ oldCap - curBs.length := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : oldCap - curBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt hbs64] at hbr_hi
      omega
    have hnew_eq : stringWriteNewCap oldCap curBs.length bs.length = oldCap := by
      unfold stringWriteNewCap; simp [hfit]
    have hp0 : stringWritePhysNeed oldCap curBs.length bs.length = 0 := by
      unfold stringWritePhysNeed; simp [hfit]
    have hs0 : stringWriteSlotsNeed oldCap curBs.length bs.length = 0 := by
      unfold stringWriteSlotsNeed; simp [hfit]
    sym_branch hbr_cbz
    · have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by
        simp only [beq_iff_eq] at hbr_cbz
        have hz := congrArg BitVec.toNat hbr_cbz; rwa [hx2_toNat] at hz)
      subst hbs_nil; simp only [List.length_nil] at hnew_eq hp0 hs0
      sym_steps; sym_stack_free
      simp only [List.length_nil, List.append_nil]
      sym_ret; simp only [hnew_eq, hp0, hs0, Nat.sub_zero]
      sym_pack_post [bufPtr, pa, sa]
    · have hbs_pos : 0 < bs.length := by
        by_contra hle; have hz : bs.length = 0 := by omega
        rw [hz] at hbr_cbz; simp at hbr_cbz
      have hcap_ne0 : oldCap ≠ 0 := by omega
      simp only [hcap_ne0, ↓reduceIte]; sym_steps
      obtain ⟨hsplit, hdst_bnd⟩ := uninit_split_append bufPtr (curLen := curBs.length)
        (addLen := bs.length) (cap := oldCap) hcur64 hbs_pos (by omega) hbuf_bnd
      sep_rw [Entails.of_eq hsplit]
      have _hmc1 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hx2_toNat.symm
      have _hmc2 : (bufPtr + BitVec.ofNat 64 curBs.length).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat]; exact hdst_bnd
      have _hmc3 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hx2_toNat]; exact hsrc_bnd
      sym_call (hmemcpy sdq bs)
      sep_rw [Entails.of_eq (ptsTo_merge_append bufPtr curBs bs (by omega))]
      sym_steps; sym_stack_free
      rw [bv_add_ofNat_lt hsum64, ← List.length_append]
      sym_ret; rw [hnew_eq, hp0, hs0]
      simp only [hcap_ne0, ↓reduceIte, List.length_append, Nat.sub_zero]
      sym_pack_post [bufPtr, pa, sa]

private def mkWsRemap (wsAtom drAtom : AtomSep.ObjLink.CodeAtom) : PlRemap :=
  { atoms := [
      (runtimeStringWriteStrAtom.id, .atom wsAtom.id 0),
      (runtimeDoReserveAtom.id, .atom drAtom.id 0)
    ] }

private theorem string_write_str_of_twin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsAtom drAtom : AtomSep.ObjLink.CodeAtom)
    (htwin : checkTwinCodeAtom (mkWsRemap wsAtom drAtom) wsAtom runtimeStringWriteStrAtom = true)
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64) (oldCap : Nat)
    (curBs : List (BitVec 8)) (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (pa sa : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded wsAtom pl)
    (hdr_fresh : ∀ sp op, AbiCallOk onExit (pl.atomAddr drAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block sp op pa sa m.mallocStackNeed))
    (hdr_grow : ∀ sp op oc cbs, AbiCallOk onExit (pl.atomAddr drAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block sp op oc cbs pa sa m.reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr wsAtom.id) ctx
      (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
        pa sa m.mallocStackNeed m.reallocStackNeed) := by
  let rm := mkWsRemap wsAtom drAtom
  have hmc : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit ((rm.apply pl).symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) := fun dq srcBs => by
    rw [rm.apply_symAddr_of_none pl "memcpy" rfl]
    exact AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
  have hrm_dr : (rm.apply pl).atomAddr runtimeDoReserveAtom.id = pl.atomAddr drAtom.id := by
    rw [rm.apply_atomAddr_of_lookup pl _ (t := .atom drAtom.id 0)
      (by
        dsimp only [rm, mkWsRemap, List.lookup]
        rw [show (runtimeDoReserveAtom.id == runtimeStringWriteStrAtom.id) = false by decide]
        simp)]
    simp [AtomSep.ObjLink.LinkPlacement.targetBase]
  have hpres : rm.preservesMallocngSyms = true := by
    dsimp only [rm, mkWsRemap, PlRemap.preservesMallocngSyms]; decide
  exact abiCallOk_of_twin_entry (m := rm) (aSrc := wsAtom) (aDst := runtimeStringWriteStrAtom)
    (by unfold PlRemap.idMapsTo; simp [rm, mkWsRemap])
    (runtime_string_write_str_core_ok (pl := rm.apply pl) (rm.liftMallocng m hpres)
      hdrPtr bufPtr oldCap curBs srcPtr sdq bs pa sa (rm.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode htwin) hmc
      (fun sp op => by rw [hrm_dr]; exact hdr_fresh sp op)
      (fun sp op oc cbs => by rw [hrm_dr]; exact hdr_grow sp op oc cbs))

/-- `<String as fmt::Write>::write_str` on `Runtime`'s copy (`format_inner`). -/
theorem runtime_string_write_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdrPtr bufPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hrt : RuntimeSatisfiesModule pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hfmt_ctx : ctx ⊢ CliRuntimeFmtCtx pl) (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) ctx
      (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
        pa sa m.mallocStackNeed m.reallocStackNeed) := by
  have hdr_code : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl :=
    Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)
  have hmax64 : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by
    simp only [Nat.max_def]; repeat' (first | omega | split)
  exact runtime_string_write_str_core_ok m hdrPtr bufPtr oldCap curBs srcPtr sdq bs pa sa hno_ven
    (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel))
    (fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hsym_memcpy))
    (fun sp op => runtime_dr_fresh_ok m sp op pa sa m.mallocStackNeed hno_ven hdr_code
      (fun outPtr => hrt.finish_grow_u8_fresh_ok m outPtr pa sa hrt_ctx hm_ctx))
    (fun sp op oc cbs => runtime_dr_grow_ok m sp op oc cbs pa sa m.reallocStackNeed hno_ven hdr_code
      fun outPtr => by have h1 := hrt.finish_grow_u8_realloc_ok m outPtr op cbs pa sa hrt_ctx hm_ctx; rwa [hmax64] at h1)

/-- `<String as fmt::Write>::write_str` on `Cli` `libsignal_cli_ratchet`'s copy (`lanon_..._161Atom`). -/
theorem ratchet_string_write_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdrPtr bufPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hrt : RuntimeSatisfiesModule pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hcli_ctx : ctx ⊢ CliAllLoadedCtx pl) (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr ratchetStringWriteStrAtom.id) ctx
      (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
        pa sa m.mallocStackNeed m.reallocStackNeed) := by
  have hfmtH := cliAllLoadedCtx_to_fmtHelpers hcli_ctx
  have hfg_code : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hdr_code : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hmax64 : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by
    simp only [Nat.max_def]; repeat' (first | omega | split)
  exact string_write_str_of_twin ratchetStringWriteStrAtom ratchetDoReserveAtom (by rfl_kernel)
    m hdrPtr bufPtr oldCap curBs srcPtr sdq bs pa sa hno_ven hsym_memcpy hrt_ctx
    (Entails.trans (cliAllLoadedCtx_to_spqrSend hcli_ctx) (by unfold CliSpqrSendLoadedCtx; sep_cancel))
    (fun sp op => ratchet_dr_fresh_ok m sp op pa sa m.mallocStackNeed hno_ven hdr_code
      (fun outPtr => ratchet_fg_fresh_ok m outPtr pa sa m.mallocStackNeed hno_ven hfg_code
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx) (hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx)))
    (fun sp op oc cbs => ratchet_dr_grow_ok m sp op oc cbs pa sa m.reallocStackNeed hno_ven hdr_code
      fun outPtr => ratchet_fg_realloc_ok m outPtr op cbs pa sa m.reallocStackNeed hno_ven hfg_code
        fun oldReq => by have h1 := hrt.rust_realloc_ok m op cbs oldReq pa sa hrt_ctx hm_ctx; rwa [hmax64] at h1)

/-- `<String as fmt::Write>::write_str` on `Cli` `libsignal_cli_handshake`'s copy (`lanon_..._115Atom`). -/
theorem handshake_string_write_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdrPtr bufPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hrt : RuntimeSatisfiesModule pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hcli_ctx : ctx ⊢ CliAllLoadedCtx pl) (hfmt_ctx : ctx ⊢ CliRuntimeFmtCtx pl)
    (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr handshakeStringWriteStrAtom.id) ctx
      (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
        pa sa m.mallocStackNeed m.reallocStackNeed) := by
  have hfmtH := cliAllLoadedCtx_to_fmtHelpers hcli_ctx
  have hfg_code : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hdr_code : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hmax64 : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by
    simp only [Nat.max_def]; repeat' (first | omega | split)
  exact string_write_str_of_twin handshakeStringWriteStrAtom handshakeDoReserveAtom (by rfl_kernel)
    m hdrPtr bufPtr oldCap curBs srcPtr sdq bs pa sa hno_ven hsym_memcpy hrt_ctx
    (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel))
    (fun sp op => handshake_dr_fresh_ok m sp op pa sa m.mallocStackNeed hno_ven hdr_code
      (fun outPtr => handshake_fg_fresh_ok m outPtr pa sa m.mallocStackNeed hno_ven hfg_code
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx) (hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx)))
    (fun sp op oc cbs => handshake_dr_grow_ok m sp op oc cbs pa sa m.reallocStackNeed hno_ven hdr_code
      fun outPtr => handshake_fg_realloc_ok m outPtr op cbs pa sa m.reallocStackNeed hno_ven hfg_code
        fun oldReq => by have h1 := hrt.rust_realloc_ok m op cbs oldReq pa sa hrt_ctx hm_ctx; rwa [hmax64] at h1)

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
