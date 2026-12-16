/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockWriteAllV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockWriteAllWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# Buffered `Stdout` Core Entry Points (`VerifiedLibraries.RustStd.Proofs.Io.StdoutBufBase`)

Verifies the lower-level buffered standard-output entry points over `m : MallocngIface onExit pl`:
1. `std::io::stdio::stdout()` — both the already-initialized fast path (`stdoutReadySpec`) and
   first-initialization cold path (`stdoutFirstInitSpec`).
2. `BufWriter<StdoutRaw>::write_all_cold` from an empty buffer (`bufWriterWriteAllColdEmptySpec`).
3. Unbounded `<StdoutLock as Write>::write_all` starting from an empty `LineWriter` buffer
   (`stdoutLockWriteAllFromEmptySpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memrchrSpec_frameX16 memrchrSpec_frameX30
  unixStdoutWriteAllSpec_frameX16 unixStdoutWriteAllSpec_frameX30
  bufWriterFlushBufSpec_frameX16 bufWriterFlushBufSpec_frameX30

abbrev stdoutSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"

abbrev stdoutAtom : CodeAtom :=
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdoutAtom

abbrev stdoutWriteAllColdSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"

abbrev stdoutWriteAllColdAtom : CodeAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom

abbrev stdoutFlushBufAtom : CodeAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom

abbrev unixStdoutWriteAllAtom : CodeAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom

theorem stdout_sp_slot8_align {sp : BitVec 64} (n : Nat) (hn16 : n % 16 = 0) (_hn_ge : 16 ≤ n)
    (hn_lt : n < 2 ^ 64) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n + 8#64).toNat % 8 = 0 := by
  have hspM : sp.toNat < 2 ^ 64 := sp.isLt
  have hno : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_lt
  have hsub : (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]
  have ha8 : (sp - BitVec.ofNat 64 n + 8#64).toNat = sp.toNat - n + 8 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem stdout_reentrant_fields_align {s : BitVec 64}
    (hal : s.toNat % 8 = 0) (hbnd : s.toNat + 64 ≤ 2 ^ 48) :
    (s + 8#64).toNat % 4 = 0 ∧ (s + 12#64).toNat % 4 = 0 ∧ (s + 0x10#64).toNat % 8 = 0 ∧
    (s + 0x18#64).toNat % 8 = 0 ∧ (s + 0x18#64).toNat + 25 ≤ 2 ^ 64 ∧ s.toNat + 56 ≤ 2 ^ 64 := by
  have hbM : s.toNat + 64 ≤ 2 ^ 64 := Nat.le_trans hbnd (by decide)
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 56) :
      (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  have h8 := ha 8 rfl (by decide); have h12 := ha 12 rfl (by decide)
  have h16 := ha 16 rfl (by decide); have h24 := ha 24 rfl (by decide)
  exact ⟨by omega, by omega, by change (s + BitVec.ofNat 64 16).toNat % 8 = 0; omega,
    by change (s + BitVec.ofNat 64 24).toNat % 8 = 0; omega,
    by change (s + BitVec.ofNat 64 24).toNat + 25 ≤ 2 ^ 64; omega, by omega⟩

/-! ## 1. `std::io::stdio::stdout()` (Ready & First Initialization) -/

/-- Contract for `std::io::stdio::stdout()` when `STDOUT` is already initialized
    (`StdoutInstanceReady pl m bufBytes`). -/
@[expose] def stdoutReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun _ => StdoutInstanceReady pl m bufBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = stdoutGlobalAddr pl⌝ ∗ StdoutInstanceReady pl m bufBytes

#derive_abi_frames stdoutReadySpec

theorem stdout_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdoutAtom.id) ctx (stdoutReadySpec pl m bufBytes) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym => if sym = 0 then stdoutGlobalAddr pl else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := stdoutFast_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode rfl
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 0 1
      pre := fun args => ⌜args = []⌝ ∗ StdoutInstanceReady pl m bufBytes
      post := fun _ rets => ⌜rets = [.int .w64 (stdoutGlobalAddr pl)]⌝ ∗ StdoutInstanceReady pl m bufBytes }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
    intro args ab
    change (v4Spec.pre args ∗ emp) ⊢ _
    dsimp only [v4Spec]
    rw [sepConj_emp]
    apply pure_sepConj_elim_left; intro hargs; subst hargs
    have hwp := stdoutFast_wp (onExit := onExit) (pl := pl)
      (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab) m bufBytes rfl
    exact Entails.trans hwp
      (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        stdoutFast_l2 ab
        (fun _ => bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _))
  exact AbiCallOk.conseq (Nat.le_refl 0)
    (fun _ => by dsimp only [stdoutReadySpec, v4Spec]; exact pure_sepConj_intro_left rfl Entails.rfl)
    (fun _ rb' => by
      dsimp only [stdoutReadySpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

#derive_fn_specs sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"
  from stdout_ready_atom_ok as stdout_ready_sym_ok

/-- Contract for `std::io::stdio::stdout()` on first initialization
    (`RWDataAtomInit stdoutGlobalAtom pl`). -/
@[expose] def stdoutFirstInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdoutGlobalAddr pl ≠ 0#64 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = stdoutGlobalAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)

#derive_abi_frames stdoutFirstInitSpec

private theorem align4_and3_eq_zero {p : BitVec 64} (h : p.toNat % 4 = 0) :
    p &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  have hmod : p.toNat &&& 3 = p.toNat % 4 := by
    change p.toNat &&& (2 ^ 2 - 1) = p.toNat % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 2
  omega

theorem stdout_first_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutAtom pl)
    (hven_init : pl.veneerAt stdoutAtom.id 0x24 = none)
    (hinit : AbiCallOk onExit (pl.atomAddr stdoutInitializeAtom.id) ctx
      (stdoutInitializeIncompleteSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdoutAtom.id) ctx
      (stdoutFirstInitSpec pl m dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  let initSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args =>
        ⌜args = [] ∧
          stdoutGlobalAddr pl ≠ 0#64 ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutPayloadZero pl ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
        ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => stdoutGlobalAddr pl
      calls := fun sym cc spec => sym = 1 ∧ cc = ccId_gpr 0 0 ∧ spec = initSpec
      callsInd := fun _ _ _ => False }
  have hLower := stdoutFull_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    (176 + allocStackNeed) hcode hven_init rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩
      exact ABI.V2.fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl (176 + allocStackNeed))
        (fun rb => by
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
            ABI.V2.CallSig.c, stdoutInitializeIncompleteSpec, initSpec]
          apply pure_sepConj_elim_left; rintro ⟨_, hrest⟩
          exact pure_sepConj_intro_left hrest Entails.rfl)
        (fun _ _ => by
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
            ABI.V2.CallSig.c, stdoutInitializeIncompleteSpec, initSpec]
          exact pure_sepConj_intro_left rfl Entails.rfl)
        hinit))
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 0 1
      pre := fun args =>
        ⌜args = [] ∧ stdoutGlobalAddr pl ≠ 0#64 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        RWDataAtomInit stdoutGlobalAtom pl ∗ m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ⌜rets = [.int .w64 (stdoutGlobalAddr pl)]⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
    intro args ab
    change (v4Spec.pre args ∗ emp) ⊢ _
    dsimp only [v4Spec]
    rw [sepConj_emp]
    apply pure_sepConj_elim_left; rintro ⟨rfl, hbase_ne, hphys, hslots⟩
    have hsplit := stdoutGlobal_rwInit_split pl; dsimp only at hsplit
    refine Entails.trans (Q := ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutPayloadZero pl ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
          ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
          m.Heap physAvail slotsAvail))
      (by
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsplit)) ?_
        sep_cancel) ?_
    apply pure_sepConj_elim_left; rintro ⟨hbase_al, hbase_bnd⟩
    have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
    -- Block 0: loadAtm.acquire w32 at stdoutGlobalAddr + 56 = 3#32 != 0 → Block 2
    apply StdoutV4.wpFnTerm_unfold_blk rfl
    dsimp only [List.reverse_nil]
    apply StdoutV4.wp_pure_symAddr (res := stdoutGlobalAddr pl + 56#64) (by simp [envCtx])
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
      (by simp [ProofLib.V4.evalCmpPred, align4_and3_eq_zero honce_al]) ?_
    apply StdoutV4.wp_assert_step rfl
    refine StdoutV4.wp_loadAtm_step (addr := stdoutGlobalAddr pl + 56#64) (dq := .full)
      (bs := leBytes32 3#32)
      (F := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutPayloadZero pl ∗
        ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
        m.Heap physAvail slotsAvail)
      rfl (by simp) (StdoutV4.decodeLE_w32_leBytes32 3#32) (by dsimp only [ptsToU32]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 2: call stdoutInitializeAtom → return stdoutGlobalAddr pl
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_nil]
    refine StdoutV4.wp_call_step (spec := initSpec) (argVals := []) (F := emp)
      rfl ⟨rfl, rfl, rfl⟩
      (by
        dsimp only [initSpec]
        refine StdoutV4.sepConj_pure_intro_l ⟨rfl, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ ?_
        dsimp only [ptsToU32]; sep_perm)
      (fun rets => ?_)
    refine Entails.trans (by dsimp only [initSpec]; exact Entails.rfl) ?_
    apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
    apply StdoutV4.wp_pure_symAddr (res := stdoutGlobalAddr pl) (by simp [envCtx])
    refine StdoutV4.wp_ret_step (retVals := [.int .w64 (stdoutGlobalAddr pl)]) rfl ?_
    refine Entails.trans ?_ (bupd_intro _)
    change _ ⊢ emp ∗ _
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    sep_cancel)
  exact AbiCallOk.conseq (by dsimp only [stdoutFirstInitSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; omega)
    (fun _ => by
      dsimp only [stdoutFirstInitSpec, v4Spec]
      apply pure_sepConj_elim_left; intro h
      exact pure_sepConj_intro_left ⟨rfl, h⟩ Entails.rfl)
    (fun _ rb' => by
      dsimp only [stdoutFirstInitSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

#derive_fn_specs sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stdout"
  from stdout_first_init_atom_ok as stdout_first_init_sym_ok

/-! ## 2. `BufWriter<StdoutRaw>::write_all_cold` -/

/-- Contract for `BufWriter<StdoutRaw>::write_all_cold` from an empty buffer (`bufLen = 0`)
    when `cap.toNat ≤ bs.length < syscallErrThreshold.toNat`. -/
@[expose] def bufWriterWriteAllColdEmptySpec (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
      cap.toNat ≤ bs.length ∧ bs.length < syscallErrThreshold.toNat ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
    ptsTo strPtr dq bs ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
    ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)

#derive_abi_frames bufWriterWriteAllColdEmptySpec

attribute [local simp] bufWriterWriteAllColdEmptySpec_frameX16 bufWriterWriteAllColdEmptySpec_frameX30

theorem buf_writer_write_all_cold_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllColdAtom pl)
    (hven_fl : pl.veneerAt stdoutWriteAllColdAtom.id 0x34 = none)
    (hven_uw : pl.veneerAt stdoutWriteAllColdAtom.id 0x98 = none)
    (hflush : AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
      (bufWriterFlushBufSpec bwPtr cap bufPtr [] outBytes))
    (huw : AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
      (unixStdoutWriteAllSpec strPtr dq bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteAllColdAtom.id) ctx
      (bufWriterWriteAllColdEmptySpec bwPtr cap bufPtr strPtr dq bs outBytes) := by
  let flushSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 bwPtr] ∧
          bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
          bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ bufWriterStdoutBuf cap bufPtr [] ∗
        stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ bufWriterStdoutBuf cap bufPtr [] ∗
        stdoutStream outBytes }
  let uwSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_gpr 1 1 ∧ spec = flushSpec) ∨
        (sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = uwSpec)
      callsInd := fun _ _ _ => False }
  have hLower := stdoutWriteAllCold_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode hven_fl hven_uw
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩
      · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 144)
          (flavor := .sysv) (callConvToCallSig?_cc1_1 144 .sysv)
          (by dsimp only [bufWriterFlushBufSpec]; decide)
          (fun rb => by
            dsimp only [flushSpec, bufWriterFlushBufSpec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4⟩
            change [ProofLib.V4.Val.int .w64 rb.x0] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            exact pure_sepConj_intro_left ⟨hargs, h1, h2, Nat.zero_le _, h3, h4⟩ Entails.rfl)
          (fun _ rb' => by
            dsimp only [flushSpec, bufWriterFlushBufSpec, bufWriterStdoutBuf]
            apply pure_sepConj_elim_left; intro hret
            simp only [List.length_nil, ptsTo_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero, List.append_nil]
            exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
          hflush
      · cases h)
    (by
      intro spec hcall
      rcases hcall with ⟨h, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 144)
          (flavor := .sysv) (callConvToCallSig?_cc2_1 144 .sysv)
          (by dsimp only [unixStdoutWriteAllSpec]; decide)
          (fun rb => by
            dsimp only [uwSpec, unixStdoutWriteAllSpec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2⟩
            change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            exact pure_sepConj_intro_left ⟨hargs.1, hargs.2, h1, h2⟩ Entails.rfl)
          (fun _ rb' => by
            dsimp only [uwSpec, unixStdoutWriteAllSpec]
            apply pure_sepConj_elim_left; intro hret
            exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
          huw)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 bwPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
          cap.toNat ≤ bs.length ∧ bs.length < syscallErrThreshold.toNat ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs) }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
    intro args ab
    change (v4Spec.pre args ∗ emp) ⊢ _
    dsimp only [v4Spec]
    rw [sepConj_emp]
    apply pure_sepConj_elim_left; rintro ⟨rfl, hrest⟩
    have hwp := stdoutWriteAllCold_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
      bwPtr cap bufPtr strPtr dq bs outBytes hcap_err
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by dsimp only [flushSpec]; apply pure_sepConj_elim_left; intro h; exact pure_sepConj_intro_left ⟨rfl, h⟩ Entails.rfl)
      (fun _ => Entails.rfl)
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by dsimp only [uwSpec]; apply pure_sepConj_elim_left; intro h; exact pure_sepConj_intro_left ⟨rfl, h⟩ Entails.rfl)
      (fun _ => Entails.rfl)
    refine Entails.trans (pure_sepConj_intro_left hrest Entails.rfl) (Entails.trans hwp
      (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        stdoutWriteAllCold_l2 ab
        (fun _ => bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _)))
  exact AbiCallOk.conseq (Nat.le_refl 192)
    (fun rb => by
      dsimp only [bufWriterWriteAllColdEmptySpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hrest⟩
      refine pure_sepConj_intro_left ⟨?_, hrest⟩ Entails.rfl
      change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
        ProofLib.V4.Val.int .w64 rb.x2] = _
      simp [hx0, hx1, hx2])
    (fun _ rb' => by
      dsimp only [bufWriterWriteAllColdEmptySpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

#derive_fn_specs sym "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"
  from buf_writer_write_all_cold_empty_atom_ok as buf_writer_write_all_cold_empty_sym_ok

/-! ## 3. Unbounded `<StdoutLock as Write>::write_all` (From Empty Buffer) -/

/-- Unbounded `<StdoutLock as Write>::write_all` contract starting from an empty `LineWriter`
    buffer (`cap = 1024`), handling arbitrary slice lengths `< syscallErrThreshold`. -/
@[expose] def stdoutLockWriteAllFromEmptySpec (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr 1024#64 bufPtr [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)),
      ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
      stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutLockWriteAllFromEmptySpec

attribute [local simp]
  stdoutLockWriteAllFromEmptySpec_frameX16 stdoutLockWriteAllFromEmptySpec_frameX30

theorem stdout_lock_write_all_from_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hven_cold : pl.veneerAt lockWriteAllAtom.id 0x184 = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ s : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (huwrite : ∀ s : List (BitVec 8),
      AbiCallOk onExit (pl.atomAddr unixStdoutWriteAllAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes))
    (hcold : ∀ (sPtr : BitVec 64) (s pre : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr stdoutWriteAllColdSym) ctx
        (bufWriterWriteAllColdEmptySpec (reentrantPtr + 0x18#64) 1024#64 bufPtr sPtr dq s
          (outBytes ++ pre))) :
    AbiCallOk onExit (pl.atomAddr lockWriteAllAtom.id) ctx
      (stdoutLockWriteAllFromEmptySpec lockPtr ldq reentrantPtr bufPtr strPtr dq bs outBytes) := by
  by_cases hcond :
      lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat
  · rcases hcond with ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hbs_err⟩
    have hrb := stdout_reentrant_align_bounds hr_al hr_bnd
    have hsys_lt : syscallErrThreshold.toNat < 2 ^ 64 := by decide
    have hva_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
    let mrSpec : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 2
        pre := fun args =>
          ⌜args = [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
          ptsTo strPtr dq bs
        post := fun args rets =>
          let needle := match args with | .int .w64 x0 :: _ => x0.truncate 8 | _ => 0#8
          (match Pure.findLastByte bs needle with
           | none => ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 0#64, .int .w64 r1]⌝
           | some idx => ⌜rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗
          ptsTo strPtr dq bs }
    let mcSpec (dst src : BitVec 64) (s : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)]⌝ ∗
          ptsToUninit dst s.length ∗ ptsTo src dq s
        post := fun args rets =>
          match args with
          | [.int .w64 d, .int .w64 sr, _] => ⌜rets = [.int .w64 d]⌝ ∗ ptsTo d .full s ∗ ptsTo sr dq s
          | _ => ⌜False⌝ }
    let uwSpec (s : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 2 1
        pre := fun args =>
          ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)] ∧
            s.length < syscallErrThreshold.toNat⌝ ∗
          ptsTo strPtr dq s ∗ stdoutStream outBytes
        post := fun _ rets =>
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq s ∗ stdoutStream (outBytes ++ s) }
    let wacSpec (sPtr : BitVec 64) (s pre : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr, .int .w64 (BitVec.ofNat 64 s.length)] ∧
            1024 ≤ s.length ∧ s.length < syscallErrThreshold.toNat⌝ ∗
          bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
          ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ pre)
        post := fun _ rets =>
          ⌜rets = [.int .w64 0#64]⌝ ∗
          bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
          ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream ((outBytes ++ pre) ++ s) }
    let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
      { symAddr := fun _ => 0#64
        calls := fun sym cc spec =>
          (sym = 0 ∧ cc = ccId_gpr 3 2 ∧ spec = mrSpec) ∨
          (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ ∃ dst src s, spec = mcSpec dst src s) ∨
          (sym = 3 ∧ cc = ccId_gpr 2 1 ∧ ∃ s, spec = uwSpec s) ∨
          (sym = 4 ∧ cc = ccId_gpr 3 1 ∧ ∃ sPtr s pre, spec = wacSpec sPtr s pre)
        callsInd := fun _ _ _ => False }
    have hLower := lockWriteAllFromEmpty_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
      hcode hven_mr hven_mc2 hven_uw hven_mc3 hven_cold
      (by
        intro spec hcall
        rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_2) (stackNeed := 16)
            (flavor := .sysv) (callConvToCallSig?_cc3_2 16 .sysv)
            (by dsimp only [memrchrSpec]; decide)
            (fun rb => by
              dsimp only [mrSpec, memrchrSpec]
              apply pure_sepConj_elim_left; intro hargs
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
                ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨_, hx1, hx2⟩
              exact pure_sepConj_intro_left ⟨hx1, hx2, hstr_bnd, by omega⟩ Entails.rfl)
            (fun rb rb' => by
              dsimp only [mrSpec, memrchrSpec]
              apply pure_sepConj_elim_left; intro hres
              change _ ⊢ (match Pure.findLastByte bs (rb.x0.truncate 8) with
                | none => ∃ₛ r1 : BitVec 64, ⌜[ProofLib.V4.Val.int .w64 rb'.x0, ProofLib.V4.Val.int .w64 rb'.x1] =
                    [.int .w64 0#64, .int .w64 r1]⌝
                | some idx => ⌜[ProofLib.V4.Val.int .w64 rb'.x0, ProofLib.V4.Val.int .w64 rb'.x1] =
                    [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗ ptsTo strPtr dq bs
              cases hfl : Pure.findLastByte bs (rb.x0.truncate 8) with
              | none =>
                rw [hfl] at hres
                rw [sepExists_sepConj_left]
                refine Entails.trans ?_ (sepExists_intro _ rb'.x1)
                exact pure_sepConj_intro_left (by simp [hres]) Entails.rfl
              | some idx =>
                rw [hfl] at hres
                exact pure_sepConj_intro_left (by simp [hres.1, hres.2]) Entails.rfl)
            hmemrchr⟩
        · cases h
        · cases h
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨_, _, dst, src, s, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
            (flavor := .sysv) (callConvToCallSig?_cc3_1 0 .sysv)
            (by dsimp only [memcpyUninitSpec]; decide)
            (fun rb => by
              dsimp only [mcSpec, memcpyUninitSpec]
              apply pure_sepConj_elim_left; intro hargs
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
                ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨hx0, hx1, hx2⟩
              rw [hx0, hx1, hx2]
              cases s with
              | nil =>
                have hx0_lt := dst.isLt; have hx1_lt := src.isLt
                exact pure_sepConj_intro_left ⟨by decide, by simp; omega, by simp; omega⟩ Entails.rfl
              | cons b tl =>
                by_cases hdb : dst.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                · by_cases hsb : src.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                  · have hslen : (BitVec.ofNat 64 (b :: tl).length).toNat = (b :: tl).length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hslen]
                    exact pure_sepConj_intro_left ⟨rfl, by omega, by omega⟩ Entails.rfl
                  · refine Entails.trans (sepConj_mono_right _ (ptsTo_va_bound (by simp))) ?_
                    rw [sepConj_comm]
                    exact pure_sepConj_elim_left (fun h => absurd h hsb)
                · refine Entails.trans (sepConj_mono_left _ (ptsToUninit_va_bound (by simp))) ?_
                  exact pure_sepConj_elim_left (fun h => absurd h hdb))
            (fun rb rb' => by
              dsimp only [mcSpec, memcpyUninitSpec]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full s ∗ ptsTo rb.x1 dq s)) ?_
              apply pure_sepConj_elim_left; intro hret
              change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = [.int .w64 rb.x0]⌝ ∗ _
              exact pure_sepConj_intro_left (by simp [hret]) Entails.rfl)
            (hmemcpy s)⟩
        · cases h
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, s, rfl⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 144)
            (flavor := .sysv) (callConvToCallSig?_cc2_1 144 .sysv)
            (by dsimp only [unixStdoutWriteAllSpec]; decide)
            (fun rb => by
              dsimp only [uwSpec, unixStdoutWriteAllSpec]
              apply pure_sepConj_elim_left; rintro ⟨hargs, hslt⟩
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨hx0, hx1⟩
              cases s with
              | nil =>
                have := strPtr.isLt
                exact pure_sepConj_intro_left ⟨hx0, hx1, by simp; omega, hslt⟩ Entails.rfl
              | cons b tl =>
                by_cases hsb : strPtr.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                · exact pure_sepConj_intro_left ⟨hx0, hx1, by omega, hslt⟩ Entails.rfl
                · refine Entails.trans (sepConj_mono_left _ (ptsTo_va_bound (by simp))) ?_
                  exact pure_sepConj_elim_left (fun h => absurd h hsb))
            (fun _ rb' => by
              dsimp only [uwSpec, unixStdoutWriteAllSpec]
              apply pure_sepConj_elim_left; intro hret
              exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
            (huwrite s)
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, sPtr, s, pre, rfl⟩
        · cases h
        · cases h
        · cases h
        · refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 192)
            (flavor := .sysv) (callConvToCallSig?_cc3_1 192 .sysv)
            (by dsimp only [bufWriterWriteAllColdEmptySpec]; decide)
            (fun rb => by
              dsimp only [wacSpec, bufWriterWriteAllColdEmptySpec]
              apply pure_sepConj_elim_left; rintro ⟨hargs, hge, herr⟩
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
                ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨hx0, hx1, hx2⟩
              cases s with
              | nil => simp at hge
              | cons b tl =>
                by_cases hsb : sPtr.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                · exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hrb.2.1, hrb.2.2.2.2, hge, herr, by omega, hbuf_bnd⟩ Entails.rfl
                · refine Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr dq (b :: tl) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ (ptsTo_va_bound (by simp))) ?_
                  exact pure_sepConj_elim_left (fun h => absurd h hsb))
            (fun _ rb' => by
              dsimp only [wacSpec, bufWriterWriteAllColdEmptySpec]
              apply pure_sepConj_elim_left; intro hret
              exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
            (hcold sPtr s pre)⟩)
    let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr 1024#64 bufPtr [] ∗ stdoutStream outBytes
        post := fun _ rets =>
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          ∃ₛ (flushed bufAfter : List (BitVec 8)),
            ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
            stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) }
    have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
      intro args ab
      change (v4Spec.pre args ∗ emp) ⊢ _
      dsimp only [v4Spec]
      rw [sepConj_emp]
      apply pure_sepConj_elim_left; intro hargs; subst hargs
      have hwp := lockWriteAll_fromEmpty_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        lockPtr ldq reentrantPtr bufPtr strPtr dq bs outBytes
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (pure_sepConj_intro_left rfl Entails.rfl)
        (fun _ => Entails.rfl)
        (fun dst src s => Or.inr (Or.inl ⟨rfl, rfl, dst, src, s, rfl⟩))
        (fun _ _ _ => pure_sepConj_intro_left rfl Entails.rfl)
        (fun _ _ _ _ => Entails.rfl)
        (fun s => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, s, rfl⟩)))
        (fun s hslt => pure_sepConj_intro_left ⟨rfl, hslt⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (fun sPtr s pre => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, sPtr, s, pre, rfl⟩)))
        (fun _ _ _ hge herr => pure_sepConj_intro_left ⟨rfl, hge, herr⟩ Entails.rfl)
        (fun _ _ _ _ => Entails.rfl)
      refine Entails.trans (pure_sepConj_intro_left ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hbs_err⟩ Entails.rfl)
        (Entails.trans hwp
          (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
            lockWriteAllFromEmpty_l2 ab
            (fun _ => bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
            (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
            (fun _ _ h => h) _)))
    exact AbiCallOk.conseq (Nat.le_refl 256)
      (fun rb => by
        dsimp only [stdoutLockWriteAllFromEmptySpec, v4Spec]
        apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, _⟩
        exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
          ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2]) Entails.rfl)
      (fun _ rb' => by
        dsimp only [stdoutLockWriteAllFromEmptySpec, v4Spec]
        apply pure_sepConj_elim_left; intro hrets
        change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
        simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
        exact pure_sepConj_intro_left hrets Entails.rfl)
      hOk
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [stdoutLockWriteAllFromEmptySpec]
    exact stdout_reaches_pure_4th fun ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ =>
      False.elim (hcond ⟨h1, h2, h3, h4, h5, h6⟩)

#derive_fn_specs sym "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"
  from stdout_lock_write_all_from_empty_atom_ok as stdout_lock_write_all_from_empty_sym_ok

end VerifiedLibraries.RustStd

end
