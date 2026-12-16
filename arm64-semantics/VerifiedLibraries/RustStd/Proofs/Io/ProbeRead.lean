/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.ProbeReadV4
import VerifiedLibraries.RustStd.Proofs.Io.ProbeReadV4Wp

/-!
# `std::io::default_read_to_end::small_probe_read::<Stdin>` (`VerifiedLibraries.RustStd.Proofs.Io.ProbeRead`)

ProofLib V4 verification of `small_probe_read::<Stdin>` (376 B) on an initially empty `Vec<u8>`
(`cap = 0, len = 0`):
1. `small_probe_read_eof_atom_ok`: at EOF (`stdinStream []`), returns `Ok(0)` without allocating.
2. `small_probe_read_nonempty_atom_ok`: on `origStdin ≠ []`, reads `chunk := origStdin.take 32`
   (`1 ≤ n0 ≤ 32`), reserves `cap0 := Pure.rawVecGrowCap 0 n0`, copies `chunk`, and returns `Ok(n0)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Io.ProbeReadV4 VerifiedLibraries.RustStd.Io.ProbeReadV4Wp

abbrev smallProbeReadAtom : CodeAtom :=
  rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom
abbrev doReserveU8Atom : CodeAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
abbrev finishGrowAtom : CodeAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

private theorem readArgs_cc1_2 (rb : MachineRegs) :
    readCallConvArgs cc1_2 rb = [.int .w64 rb.x0] := rfl
private theorem readRets_cc1_2 (rb' : MachineRegs) :
    readCallConvRets cc1_2 rb' = [.int .w64 rb'.x0, .int .w64 rb'.x1] := rfl
private theorem readArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc3_1 (rb' : MachineRegs) :
    readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
private theorem readArgs_cc5_0 (rb : MachineRegs) :
    readCallConvArgs cc5_0 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc5_0 (rb' : MachineRegs) :
    readCallConvRets cc5_0 rb' = [] := rfl

private theorem elim_pure_perm {φ : Prop} {P R Q : SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left hk)

private theorem intro_pure_left {φ : Prop} {P Q : SepProp}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm)
    (sepConj_mono (pure_intro hφ) h)

private theorem zero32_to_uninit32 (base : BitVec 64) :
    (ptsTo base .full (leBytes128 0#128) ∗ ptsTo (base + 16#64) .full (leBytes128 0#128)) ⊢
      |==> ptsToUninit base 32 := by
  have hlen : (leBytes128 0#128).length = 16 := rfl
  have u1 : ptsTo base .full (leBytes128 0#128) ⊢ |==> ptsToUninit base 16 := by
    rw [← hlen]; exact ptsTo_uninit_of_full base _
  have u2 : ptsTo (base + 16#64) .full (leBytes128 0#128) ⊢ |==> ptsToUninit (base + 16#64) 16 := by
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have hm : (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16) = ptsToUninit base 32 := by
    change _ = ptsToUninit base (16 + 16)
    exact (ptsToUninit_add (by decide)).symm
  rw [← hm]
  exact Entails.trans (sepConj_mono u1 u2) (bupd_sepConj _ _)

/-! ## 1. EOF Case (`origStdin = []`) -/

@[expose] def smallProbeReadEofSpec (vecPtr oldPtr : BitVec 64) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream []
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = 0#64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream []

#derive_abi_frames smallProbeReadEofSpec

abbrev smallProbeReadSym : String :=
  "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"

theorem small_probe_read_eof_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr oldPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec [])) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadEofSpec vecPtr oldPtr) := by
  let readSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ∃ₛ buf : BitVec 64,
          ⌜args = [.int .w64 0#64, .int .w64 buf, .int .w64 32#64]⌝ ∗
          ptsTo buf .full (leBytes128 0#128) ∗
          ptsTo (buf + 16#64) .full (leBytes128 0#128) ∗
          stdinStream []
      post := fun args rets =>
        match args with
        | [_, .int .w64 buf, _] =>
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToUninit buf 32 ∗ stdinStream []
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ spec = readSpec
      callsInd := fun _ _ _ => False }
  have hReadAbi : AbiCallOk onExit (pl.symAddr "read") ctx
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0 = 0#64 ∧ rb.x2 = 32#64⌝ ∗
          ptsTo rb.x1 .full (leBytes128 0#128) ∗
          ptsTo (rb.x1 + 16#64) .full (leBytes128 0#128) ∗
          stdinStream []
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ptsToUninit rb.x1 32 ∗ stdinStream [] } := by
    intro rb k hsp hle
    dsimp only at hle ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0#64 ∧ rb.x2 = 32#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
          ptsTo rb.x1 .full (leBytes128 0#128) ∗
          ptsTo (rb.x1 + 16#64) .full (leBytes128 0#128) ∗
          stdinStream []))
      (by sep_perm) (Reaches.pure_left fun ⟨hr0, hr2⟩ => ?_)
    have hpre : rb.x0.truncate 32 = 0#32 ∧ rb.x2 < syscallErrThreshold ∧
        (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) := by
      rw [hr0, hr2]; exact ⟨by decide, by decide, fun h => by cases h⟩
    have h2 : rb.x2.toNat = 32 := by rw [hr2]; rfl
    refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
        (muslStdinReadSpec []).pre rb) ?_
      (Reaches.mono_post ?_ (hread rb k hsp hle))
    · dsimp only [muslStdinReadSpec]
      rw [h2]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (zero32_to_uninit32 rb.x1))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      exact Entails.trans (intro_pure_left hpre Entails.rfl) (by sep_perm)
    · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      dsimp only [muslStdinReadSpec]
      have htake0 : ([] : List (BitVec 8)).take (min rb.x2.toNat MAX_RW_COUNT) = [] := by simp
      have hdrop0 : ([] : List (BitVec 8)).drop (min rb.x2.toNat MAX_RW_COUNT) = [] := by simp
      rw [htake0, hdrop0, h2]
      simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj]
      exact Entails.rfl
  have hLower := small_probe_read_eof_lower_l2 onExit pl ctx envCtx 32 hcode hven_read
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 32) (flavor := .sysv)
        (by simp [callConvToCallSig?_cc3_1]) (Nat.le_refl _)
        (fun rb => by
          rw [readArgs_cc3_1]
          dsimp only [readSpec]
          apply sepExists_elim; intro buf
          apply pure_sepConj_elim_left; intro hargs
          have hr0 : rb.x0 = 0#64 := by
            have h := congrArg (fun l => l[0]?) hargs; simpa using h
          have hr1 : rb.x1 = buf := by
            have h := congrArg (fun l => l[1]?) hargs; simpa using h
          have hr2 : rb.x2 = 32#64 := by
            have h := congrArg (fun l => l[2]?) hargs; simpa using h
          rw [hr1]
          exact intro_pure_left ⟨hr0, hr2⟩ Entails.rfl)
        (fun rb rb' => by
          rw [readArgs_cc3_1, readRets_cc3_1]
          dsimp only [readSpec]
          apply pure_sepConj_elim_left; intro hr0
          rw [hr0]
          exact intro_pure_left rfl Entails.rfl)
        hReadAbi⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr]⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream []
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream [] }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec)
    (by dsimp only [smallProbeReadEofSpec]; omega)
    (fun rb => by
      rw [readArgs_cc1_2]
      dsimp only [smallProbeReadEofSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hr0, _⟩
      rw [hr0]
      exact intro_pure_left rfl Entails.rfl)
    (fun _ rb' => by
      rw [readRets_cc1_2]
      dsimp only [smallProbeReadEofSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      have hr0 : rb'.x0 = 0#64 := by
        have h := congrArg (fun l => l[0]?) hrets; simpa using h
      have hr1 : rb'.x1 = 0#64 := by
        have h := congrArg (fun l => l[1]?) hrets; simpa using h
      exact intro_pure_left ⟨hr0, hr1⟩ Entails.rfl)
    hLower ?_
  intro args ab _
  dsimp only [v4Spec]
  refine elim_pure_perm (φ := args = [.int .w64 vecPtr]) (by sep_perm) fun hargs => ?_
  subst hargs
  have hwp := small_probe_read_eof_v4_wp onExit envCtx { tlsBase := 0#64 } ab vecPtr oldPtr
    (stdinStream []) (stdinStream []) readSpec ⟨rfl, rfl, rfl⟩
    (by
      dsimp only [readSpec]
      refine Entails.trans ?_ (sepExists_intro _ (ab 0))
      exact intro_pure_left rfl Entails.rfl)
    (fun _ => Entails.rfl)
  exact Entails.trans (by sep_perm) hwp

@[fn_spec "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"]
theorem small_probe_read_eof_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr oldPtr : BitVec 64)
    (hsym : pl.symAddr smallProbeReadSym = pl.atomAddr smallProbeReadAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec [])) :
    AbiCallOk onExit (pl.symAddr smallProbeReadSym) ctx
      (smallProbeReadEofSpec vecPtr oldPtr) := by
  rw [hsym]; exact small_probe_read_eof_atom_ok vecPtr oldPtr hcode hven_read hread

/-! ## 2. Non-Empty Case (`origStdin ≠ []`) -/

@[expose] def smallProbeReadNonEmptySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + allocStackNeed
  pre := fun rb =>
    let n0 := (origStdin.take 32).length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ⌜rb.x0 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin ≠ [] ∧
      Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 n0 ∧
        newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
      ptsTo newPtr .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
      m.Block newPtr cap0 ∗
      stdinStream (origStdin.drop 32) ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)

#derive_abi_frames smallProbeReadNonEmptySpec

private theorem take32_bounds {xs : List (BitVec 8)} (hne : xs ≠ []) :
    1 ≤ (xs.take 32).length ∧ (xs.take 32).length ≤ 32 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    simp only [List.take_succ_cons, List.length_cons]
    have hle : (rest.take 31).length ≤ 31 := List.length_take_le 31 rest
    omega

theorem small_probe_read_nonempty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadNonEmptySpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed) := by
  let chunk := origStdin.take 32
  let n0 := chunk.length
  let cap0 := Pure.rawVecGrowCap 0 n0
  let readSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ∃ₛ buf : BitVec 64,
          ⌜args = [.int .w64 0#64, .int .w64 buf, .int .w64 32#64]⌝ ∗
          ptsTo buf .full (leBytes128 0#128) ∗
          ptsTo (buf + 16#64) .full (leBytes128 0#128) ∗
          stdinStream origStdin
      post := fun args rets =>
        match args with
        | [_, .int .w64 buf, _] =>
          ⌜rets = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          ptsTo buf .full chunk ∗
          ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
          stdinStream (origStdin.drop 32)
        | _ => ⌜False⌝ }
  let memcpySpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ∃ₛ dst : BitVec 64, ∃ₛ src : BitVec 64,
          ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n0)] ∧ 1 ≤ n0⌝ ∗
          ptsToUninit dst n0 ∗ ptsTo src .full chunk
      post := fun args rets =>
        match args with
        | [.int .w64 dst, .int .w64 src, _] =>
          ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full chunk ∗ ptsTo src .full chunk
        | _ => ⌜False⌝ }
  let resPost (newPtr : BitVec 64) : SepProp :=
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
    m.Block newPtr cap0 ∗
    m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)
  let resSpec : V4CallSpec SepProp :=
    { cc := ccId_gpr 5 0
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0),
            .int .w64 1#64, .int .w64 1#64] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = []⌝ ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToUninit newPtr n0 ∗
          resPost newPtr }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ spec = readSpec) ∨
        (sym = 1 ∧ ccId = ccId_gpr 3 1 ∧ spec = memcpySpec) ∨
        (sym = 2 ∧ ccId = ccId_gpr 5 0 ∧ spec = resSpec)
      callsInd := fun _ _ _ => False }
  have hReadAbi : AbiCallOk onExit (pl.symAddr "read") ctx
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0 = 0#64 ∧ rb.x2 = 32#64⌝ ∗
          ptsTo rb.x1 .full (leBytes128 0#128) ∗
          ptsTo (rb.x1 + 16#64) .full (leBytes128 0#128) ∗
          stdinStream origStdin
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
          stdinStream (origStdin.drop 32) } := by
    intro rb k hsp hle
    dsimp only at hle ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0#64 ∧ rb.x2 = 32#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
          ptsTo rb.x1 .full (leBytes128 0#128) ∗
          ptsTo (rb.x1 + 16#64) .full (leBytes128 0#128) ∗
          stdinStream origStdin))
      (by sep_perm) (Reaches.pure_left fun ⟨hr0, hr2⟩ => ?_)
    have hpre : rb.x0.truncate 32 = 0#32 ∧ rb.x2 < syscallErrThreshold ∧
        (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) := by
      rw [hr0, hr2]; exact ⟨by decide, by decide, fun h => by cases h⟩
    have h2 : rb.x2.toNat = 32 := by rw [hr2]; rfl
    have hmin32 : min rb.x2.toNat MAX_RW_COUNT = 32 := by rw [h2]; decide
    refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
        (muslStdinReadSpec origStdin).pre rb) ?_
      (Reaches.mono_post ?_ (hread rb k hsp hle))
    · dsimp only [muslStdinReadSpec]
      rw [h2]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (zero32_to_uninit32 rb.x1))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      exact Entails.trans (intro_pure_left hpre Entails.rfl) (by sep_perm)
    · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      dsimp only [muslStdinReadSpec]
      rw [hmin32, h2]
      exact Entails.rfl
  have hMemcpyAbi : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x2 = BitVec.ofNat 64 n0 ∧ 1 ≤ n0⌝ ∗
          ptsToUninit rb.x0 n0 ∗ ptsTo rb.x1 .full chunk
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full chunk ∗ ptsTo rb.x1 .full chunk } := by
    intro rb k hsp hle
    dsimp only at hle ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x2 = BitVec.ofNat 64 n0 ∧ 1 ≤ n0⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
          ptsToUninit rb.x0 n0 ∗ ptsTo rb.x1 .full chunk))
      (by sep_perm) (Reaches.pure_left fun ⟨hr2, hn0_ge1⟩ => ?_)
    have hn0_le32 : n0 ≤ 32 := List.length_take_le 32 origStdin
    have hchunk_ne : chunk ≠ [] := fun h => by
      have : n0 = 0 := by dsimp only [n0]; rw [h]; rfl
      omega
    have hr2_nat : rb.x2.toNat = n0 := by
      rw [hr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine Reaches.mono_pre
      (P' := ptsToUninit rb.x0 n0 ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗ ptsTo rb.x1 .full chunk))
      (by sep_perm)
      (Reaches_ptsToUninit_va_bound (by omega) fun hdst_va => ?_)
    refine Reaches.mono_pre
      (P' := ptsTo rb.x1 .full chunk ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗ ptsToUninit rb.x0 n0))
      (by sep_perm)
      (Reaches_ptsTo_va_bound hchunk_ne fun hsrc_va => ?_)
    have hva_le : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    have hpre : chunk.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 :=
      ⟨hr2_nat.symm, by omega, by omega⟩
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hmemcpy rb k hsp hle))
    · dsimp only [memcpyUninitSpec]
      rw [hr2_nat] at hpre ⊢
      exact Entails.trans (intro_pure_left hpre Entails.rfl) (by sep_perm)
    · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      dsimp only [memcpyUninitSpec]
      sep_perm
  have hResOk := do_reserve_fresh_u8_atom_ok m vecPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_res hcode_fg hven_fg hven_shim hven_alloc hshim halloc
  have hResAbi : AbiCallOk onExit (pl.atomAddr doReserveU8Atom.id) ctx
      { stackNeed := 112 + allocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = vecPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 n0 ∧
            rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
            Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          m.Heap physAvail slotsAvail
        post := fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr n0 ∗
            resPost newPtr } := by
    intro rb k hsp hle
    dsimp only at hle ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = vecPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 n0 ∧
          rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp k ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          m.Heap physAvail slotsAvail))
      (by sep_perm)
      (Reaches.pure_left fun ⟨hr0, hr1, hr2, hr3, hr4, hvec24, hne, hphys, hslots⟩ => ?_)
    have ⟨hn0_ge1, hn0_le32⟩ := take32_bounds hne
    have hn0_lt64 : n0 < 2 ^ 64 := by dsimp only [n0, chunk]; omega
    have hsum : rb.x1.toNat + rb.x2.toNat = n0 := by
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [hr1, hr2, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0_lt64]; omega
    have hcap_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      have hle' : cap0 ≤ 32 :=
        Pure.rawVecGrowCap_le_of_bounds hn0_le32 (by omega) (by omega)
      have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      omega
    have hcap_ge : n0 ≤ cap0 := Pure.rawVecGrowCap_ge_req 0 n0
    have hcap_split : ∀ newPtr : BitVec 64,
        ptsToUninit newPtr cap0 =
          (ptsToUninit newPtr n0 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0)) := by
      intro newPtr
      have hcap_lt : cap0 ≤ 2 ^ 64 := by
        have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
      conv => lhs; rw [show cap0 = n0 + (cap0 - n0) by omega]
      exact ptsToUninit_add (by omega)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hResOk rb k hsp hle))
    · dsimp only [doReserveFreshU8Spec]
      rw [hsum]
      exact Entails.trans
        (intro_pure_left
          (φ := rb.x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
            cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail)
          ⟨hr0, by omega, hr3, hr4, hcap_max, hphys, hslots⟩ Entails.rfl)
        (by sep_perm)
    · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      dsimp only [doReserveFreshU8Spec, resPost]
      rw [hsum]
      apply sepExists_mono; intro newPtr
      rw [hcap_split newPtr]
      sep_perm
  have hLower := small_probe_read_lower_l2 onExit pl ctx envCtx
    (112 + allocStackNeed) 32 0 (112 + allocStackNeed)
    (by omega) (by omega) (Nat.le_refl _)
    hcode hven_read hven_memcpy hven_res
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩ | ⟨h02, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 32) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc3_1]) (Nat.le_refl _)
          (fun rb => by
            rw [readArgs_cc3_1]
            dsimp only [readSpec]
            apply sepExists_elim; intro buf
            apply pure_sepConj_elim_left; intro hargs
            have hr0 : rb.x0 = 0#64 := by
              have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hr1 : rb.x1 = buf := by
              have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hr2 : rb.x2 = 32#64 := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            rw [hr1]
            exact intro_pure_left ⟨hr0, hr2⟩ Entails.rfl)
          (fun rb rb' => by
            rw [readArgs_cc3_1, readRets_cc3_1]
            dsimp only [readSpec]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl Entails.rfl)
          hReadAbi⟩
      · cases h01
      · cases h02)
    (fun spec hcall => by
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h12, _, _⟩
      · cases h10
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
          (by simp [callConvToCallSig?_cc3_1]) (Nat.le_refl _)
          (fun rb => by
            rw [readArgs_cc3_1]
            dsimp only [memcpySpec]
            apply sepExists_elim; intro dst
            apply sepExists_elim; intro src
            apply pure_sepConj_elim_left; rintro ⟨hargs, hn0_ge1⟩
            have hr0 : rb.x0 = dst := by
              have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hr1 : rb.x1 = src := by
              have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hr2 : rb.x2 = BitVec.ofNat 64 n0 := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            rw [hr0, hr1]
            exact intro_pure_left ⟨hr2, hn0_ge1⟩ Entails.rfl)
          (fun rb rb' => by
            rw [readArgs_cc3_1, readRets_cc3_1]
            dsimp only [memcpySpec]
            apply pure_sepConj_elim_left; intro hr0
            rw [hr0]
            exact intro_pure_left rfl Entails.rfl)
          hMemcpyAbi⟩
      · cases h12)
    (fun spec hcall => by
      rcases hcall with ⟨h20, _, _⟩ | ⟨h21, _, _⟩ | ⟨_, _, rfl⟩
      · cases h20
      · cases h21
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc5_0) (stackNeed := 112 + allocStackNeed)
          (flavor := .sysv) (by simp [callConvToCallSig?_cc5_0]) (Nat.le_refl _)
          (fun rb => by
            rw [readArgs_cc5_0]
            dsimp only [resSpec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, hvec24, hne, hphys, hslots⟩
            have hr0 : rb.x0 = vecPtr := by
              have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hr1 : rb.x1 = 0#64 := by
              have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hr2 : rb.x2 = BitVec.ofNat 64 n0 := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            have hr3 : rb.x3 = 1#64 := by
              have h := congrArg (fun l => l[3]?) hargs; simpa using h
            have hr4 : rb.x4 = 1#64 := by
              have h := congrArg (fun l => l[4]?) hargs; simpa using h
            exact intro_pure_left ⟨hr0, hr1, hr2, hr3, hr4, hvec24, hne, hphys, hslots⟩ Entails.rfl)
          (fun _ _ => by
            rw [readRets_cc5_0]
            dsimp only [resSpec]
            apply sepExists_mono; intro newPtr
            exact intro_pure_left rfl Entails.rfl)
          hResAbi⟩)
  let finalPost : SepProp :=
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
      ptsTo newPtr .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
      m.Block newPtr cap0 ∗
      stdinStream (origStdin.drop 32) ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream origStdin ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)]⌝ ∗ finalPost }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec)
    (by dsimp only [smallProbeReadNonEmptySpec]; omega)
    (fun rb => by
      rw [readArgs_cc1_2]
      dsimp only [smallProbeReadNonEmptySpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hr0, hvec24, hne, hphys, hslots⟩
      rw [hr0]
      exact intro_pure_left ⟨rfl, hvec24, hne, hphys, hslots⟩ Entails.rfl)
    (fun _ rb' => by
      rw [readRets_cc1_2]
      dsimp only [smallProbeReadNonEmptySpec, v4Spec, finalPost]
      apply pure_sepConj_elim_left; intro hrets
      have hr0 : rb'.x0 = 0#64 := by
        have h := congrArg (fun l => l[0]?) hrets; simpa using h
      have hr1 : rb'.x1 = BitVec.ofNat 64 n0 := by
        have h := congrArg (fun l => l[1]?) hrets; simpa using h
      apply sepExists_mono; intro newPtr
      apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4⟩
      exact intro_pure_left ⟨hr0, hr1, h1, h2, h3, h4⟩ Entails.rfl)
    hLower ?_
  intro args ab _
  dsimp only [v4Spec]
  refine elim_pure_perm
    (φ := args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
      Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail)
    (by sep_perm) fun ⟨hargs, hvec24, hne, hphys, hslots⟩ => ?_
  subst hargs
  have ⟨hn0_ge1, hn0_le32⟩ := take32_bounds hne
  have hwp := small_probe_read_nonempty_v4_wp onExit envCtx { tlsBase := 0#64 } ab
    vecPtr oldPtr chunk hn0_ge1 hn0_le32
    (stdinStream origStdin) (stdinStream (origStdin.drop 32)) (m.Heap physAvail slotsAvail)
    resPost finalPost readSpec resSpec memcpySpec
    (Or.inl ⟨rfl, rfl, rfl⟩)
    (by
      dsimp only [readSpec]
      refine Entails.trans ?_ (sepExists_intro _ (ab 0))
      exact intro_pure_left rfl Entails.rfl)
    (fun _ => Entails.rfl)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    (by
      dsimp only [resSpec]
      exact intro_pure_left ⟨rfl, hvec24, hne, hphys, hslots⟩ Entails.rfl)
    (fun _ => Entails.rfl)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (fun newPtr => by
      dsimp only [memcpySpec]
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (ab 0))
      exact intro_pure_left ⟨rfl, hn0_ge1⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun newPtr => by
      dsimp only [finalPost, resPost]
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      sep_perm)
  exact Entails.trans (by sep_perm) hwp

@[fn_spec "_RINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6_"]
theorem small_probe_read_nonempty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr smallProbeReadSym = pl.atomAddr smallProbeReadAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr smallProbeReadSym) ctx
      (smallProbeReadNonEmptySpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact small_probe_read_nonempty_atom_ok m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed hcode hcode_res hcode_fg
    hven_read hven_memcpy hven_res hven_fg hven_shim hven_alloc
    hread hmemcpy hshim halloc

end VerifiedLibraries.RustStd

end
