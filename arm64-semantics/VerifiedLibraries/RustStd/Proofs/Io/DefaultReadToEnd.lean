/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndLoop
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndV4
import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndV4Wp

/-!
# `std::io::default_read_to_end::<Stdin>` (`VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEnd`)

Assembles `DefaultReadToEndV4.default_read_to_end_lower_l2` (`NoTpidr` + live-only veneers) and
`DefaultReadToEndV4Wp.default_read_to_end_v4_wp` into the complete contract
`defaultReadToEndStdinSpec` (`default_read_to_end_stdin_atom_ok` and `@[fn_spec]`
`default_read_to_end_stdin_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Io.DefaultReadToEndV4
open VerifiedLibraries.RustStd.Io.DefaultReadToEndV4Wp

/-- Stack headroom below `sp - 144` required by `default_read_to_end::<Stdin>` across
    `small_probe_read` (`256 + allocStackNeed`) and `default_read_loop` (`48 + reallocStackNeed`). -/
@[expose] def defaultReadToEndStackRest (allocStackNeed reallocStackNeed : Nat) : Nat :=
  Nat.max (256 + allocStackNeed) (48 + reallocStackNeed)

/-- Persistent code, veneer, and leaf call obligations for `default_read_to_end::<Stdin>`. -/
structure DefaultReadToEndDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : Prop where
  hcode_dr        : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl
  hcode_probe     : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl
  hcode_res       : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl
  hcode_fg        : ctx ⊢ CodeAtomLoaded finishGrowAtom pl
  hven_dr_probe   : pl.veneerAt defaultReadToEndAtom.id 0x90 = none
  hven_dr_read    : pl.veneerAt defaultReadToEndAtom.id 0x150 = none
  hven_dr_fg      : pl.veneerAt defaultReadToEndAtom.id 0x220 = none
  hven_probe_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none
  hven_probe_mc   : pl.veneerAt smallProbeReadAtom.id 0x78 = none
  hven_probe_res  : pl.veneerAt smallProbeReadAtom.id 0x154 = none
  hven_res_fg     : pl.veneerAt doReserveU8Atom.id 0x54 = none
  hven_fg_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none
  hven_fg_shim    : pl.veneerAt finishGrowAtom.id 0x68 = none
  hven_fg_alloc   : pl.veneerAt finishGrowAtom.id 0x74 = none
  hread           : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem')
  hmemcpy         : AbiCallOk onExit (pl.symAddr "memcpy") ctx
                      (memcpyUninitSpec .full (origStdin.take 32))
  hshim           : AbiCallOk onExit
                      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
                      ctx rustNoAllocShimSpec
  halloc          : AbiCallOk onExit
                      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
                      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  hrealloc        : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
                      AbiCallOk onExit
                        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
                        ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pAvail sAvail
                          reallocStackNeed)

/-- Postcondition pure properties on `(finalCap, finalPtr, physFinal, slotsFinal)` produced when
    reading `origStdin` into an initially empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
@[expose] def StdinVecResultProps (oldPtr finalPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal : Nat) : Prop :=
  origStdin.length ≤ finalCap ∧
  finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  finalPtr.toNat + finalCap ≤ 2 ^ 64 ∧
  (finalCap = 0 →
    origStdin = [] ∧ finalPtr = oldPtr ∧ physFinal = physAvail ∧ slotsFinal = slotsAvail) ∧
  (finalCap ≠ 0 →
    8 ≤ finalCap ∧ finalPtr ≠ 0#64 ∧ finalPtr.toNat % 16 = 0 ∧
    finalPtr.toNat + finalCap ≤ USER_VA_LIMIT) ∧
  physAvail - Pure.stdinReadPhysBudget origStdin.length ≤ physFinal ∧
  physFinal ≤ physAvail ∧
  slotsAvail - Pure.stdinReadSlotsBudget ≤ slotsFinal ∧
  slotsFinal ≤ slotsAvail

/-- Contract for `std::io::default_read_to_end::<sys::stdio::unix::Stdin>(buf, None)` on an
    initially empty `Vec<u8>` (`cap = 0, ptr = oldPtr, len = 0`). -/
@[expose] def defaultReadToEndStdinSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      rb.x1 = 0#64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        StdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal

#derive_abi_frames defaultReadToEndStdinSpec

private theorem readArgs_cc2_2 (rb : MachineRegs) :
    readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readRets_cc2_2 (rb : MachineRegs) :
    readCallConvRets cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readArgs_cc1_2 (rb : MachineRegs) :
    readCallConvArgs cc1_2 rb = [.int .w64 rb.x0] := rfl
private theorem readRets_cc1_2 (rb : MachineRegs) :
    readCallConvRets cc1_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc3_1 (rb : MachineRegs) :
    readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc6_0 (rb : MachineRegs) :
    readCallConvArgs cc6_0 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
       .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] := rfl
private theorem readRets_cc6_0 (rb : MachineRegs) :
    readCallConvRets cc6_0 rb = [] := rfl

private theorem sepExists4_intro {α β γ δ : Type} (Φ : α → β → γ → δ → SepProp)
    (a : α) (b : β) (c : γ) (d : δ) :
    Φ a b c d ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w :=
  Entails.trans (sepExists_intro (fun w => Φ a b c w) d)
    (Entails.trans (sepExists_intro (fun z => ∃ₛ w, Φ a b z w) c)
      (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ∃ₛ w, Φ a y z w) b)
        (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w) a)))

private theorem take32_nonempty_bounds {xs : List (BitVec 8)} (hne : xs ≠ []) :
    1 ≤ (xs.take 32).length ∧ (xs.take 32).length ≤ 32 := by
  simp only [List.length_take]
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ tl => simp only [List.length_cons]; omega

private theorem dr_probe_eof_v4_of_abi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vecPtr oldPtr : BitVec 64) (allocStackNeed : Nat)
    (hprobe : AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadEofSpec vecPtr oldPtr)) :
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 1 2
        pre := fun args =>
          ⌜args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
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
    ctx ⊢ FnSpecAt onExit (pl.atomAddr smallProbeReadAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 1 2 (256 + allocStackNeed) .sysv) v4Spec) := by
  intro v4Spec
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_2) rfl (by dsimp only [smallProbeReadEofSpec]; omega) ?_ ?_ hprobe
  · intro rb
    rw [readArgs_cc1_2]
    dsimp only [v4Spec, smallProbeReadEofSpec]
    refine pure_sepConj_elim_left fun ⟨hargs, hvec24⟩ => ?_
    have hx0 : rb.x0 = vecPtr := by
      have h := List.cons.inj hargs
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    have hp : (emp : SepProp) ⊢ ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ :=
      pure_intro ⟨hx0, hvec24⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro rb rb'
    rw [readRets_cc1_2]
    dsimp only [v4Spec, smallProbeReadEofSpec]
    refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) = [.int .w64 0#64, .int .w64 0#64]⌝ :=
      pure_intro (by rw [hr0, hr1])
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)

private theorem dr_probe_ne_v4_of_abi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hprobe : AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadNonEmptySpec pl m vecPtr oldPtr origStdin physAvail slotsAvail allocStackNeed)) :
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 1 2
        pre := fun args =>
          ⌜args = [.int .w64 vecPtr] ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            origStdin ≠ [] ∧
            Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream origStdin ∗
          m.Heap physAvail slotsAvail
        post := fun _ rets =>
          ∃ₛ newPtr : BitVec 64,
            ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)] ∧
              newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
            ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
            ptsTo newPtr .full chunk ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
            m.Block newPtr cap0 ∗
            stdinStream (origStdin.drop 32) ∗
            m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0) }
    ctx ⊢ FnSpecAt onExit (pl.atomAddr smallProbeReadAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 1 2 (256 + allocStackNeed) .sysv) v4Spec) := by
  intro chunk n0 cap0 v4Spec
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_2) rfl (Nat.le_refl _) ?_ ?_ hprobe
  · intro rb
    rw [readArgs_cc1_2]
    dsimp only [v4Spec, smallProbeReadNonEmptySpec]
    refine pure_sepConj_elim_left fun ⟨hargs, hvec24, hne, hphys, hslots⟩ => ?_
    have hx0 : rb.x0 = vecPtr := by
      have h := List.cons.inj hargs
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    have hp : (emp : SepProp) ⊢
        ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ :=
      pure_intro ⟨hx0, hvec24, hne, hphys, hslots⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro rb rb'
    rw [readRets_cc1_2]
    dsimp only [v4Spec, smallProbeReadNonEmptySpec]
    refine sepExists_elim fun newPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hr0, hr1, hne0, hal, hva, h64⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) =
          [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)] ∧
          newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ :=
      pure_intro ⟨by rw [hr0, hr1], hne0, hal, hva, h64⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)

private theorem dr_read_v4_of_abi'
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (buf : BitVec 64) (spare : Nat) (rem : List (BitVec 8))
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem)) :
    let nMax := min spare MAX_RW_COUNT
    let got := rem.take nMax
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] ∧
            0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit buf spare ∗
          stdinStream rem
        post := fun _ rets =>
          ⌜rets = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ ∗
          ptsTo buf .full got ∗
          ptsToUninit (buf + BitVec.ofNat 64 got.length) (spare - got.length) ∗
          stdinStream (rem.drop nMax) }
    ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 32 .sysv) v4Spec) := by
  intro nMax got v4Spec
  let wrappedAbi : AbiSpec :=
    { stackNeed := 32
      pre := fun rb =>
        ⌜rb.x0 = 0#64 ∧ rb.x1 = buf ∧ rb.x2 = BitVec.ofNat 64 spare ∧
          0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        ptsToUninit buf spare ∗ stdinStream rem
      post := fun _ rb' =>
        ⌜rb'.x0 = BitVec.ofNat 64 got.length⌝ ∗
        ptsTo buf .full got ∗
        ptsToUninit (buf + BitVec.ofNat 64 got.length) (spare - got.length) ∗
        stdinStream (rem.drop nMax) }
  have hWrapped : AbiCallOk onExit (pl.symAddr "read") ctx wrappedAbi := by
    refine AbiCallOk.of_exact_stack fun rb hsp => ?_
    dsimp only [wrappedAbi]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0#64 ∧ rb.x1 = buf ∧ rb.x2 = BitVec.ofNat 64 spare ∧
        0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ ptsToUninit buf spare ∗ stdinStream rem))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hpos, hmax⟩ => ?_
    have hmax_val : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hthr_val : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hsp_lt64 : spare < 2 ^ 64 := by omega
    have hx2_toNat : rb.x2.toNat = spare := by
      rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp_lt64]
    have hx2_ne0 : rb.x2 ≠ 0#64 := by
      intro h0; have ht := congrArg BitVec.toNat h0; rw [hx2_toNat] at ht
      change spare = 0 at ht; omega
    have hCall := hread rb 32 hsp (Nat.le_refl 32)
    dsimp only [muslStdinReadSpec] at hCall
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hCall)
    · intro pc'
      rw [hx1, hx2_toNat]
      exact Entails.refl _
    · rw [hx1, hx2_toNat]
      have hp : (emp : SepProp) ⊢
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2 < syscallErrThreshold ∧
            (rb.x2 = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ :=
        pure_intro ⟨by rw [hx0]; decide, BitVec.lt_def.mpr (by rw [hx2_toNat]; omega),
          fun h0 => absurd h0 hx2_ne0⟩
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
      refine Entails.trans (sepConj_mono_left _ hp) ?_
      sep_perm
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) rfl (Nat.le_refl 32) ?_ ?_ hWrapped
  · intro rb
    rw [readArgs_cc3_1]
    dsimp only [v4Spec, wrappedAbi]
    refine pure_sepConj_elim_left fun ⟨hargs, hpos, hmax⟩ => ?_
    have hcons := List.cons.inj hargs
    have hx0 : rb.x0 = 0#64 := Val.int.inj hcons.1 |>.2 |> eq_of_heq
    have hcons1 := List.cons.inj hcons.2
    have hx1 : rb.x1 = buf := Val.int.inj hcons1.1 |>.2 |> eq_of_heq
    have hcons2 := List.cons.inj hcons1.2
    have hx2 : rb.x2 = BitVec.ofNat 64 spare := Val.int.inj hcons2.1 |>.2 |> eq_of_heq
    have hp : (emp : SepProp) ⊢
        ⌜rb.x0 = 0#64 ∧ rb.x1 = buf ∧ rb.x2 = BitVec.ofNat 64 spare ∧
          0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ :=
      pure_intro ⟨hx0, hx1, hx2, hpos, hmax⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro rb rb'
    rw [readRets_cc3_1]
    dsimp only [v4Spec, wrappedAbi]
    refine pure_sepConj_elim_left fun hr0 => ?_
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 rb'.x0] : List Val) = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ :=
      pure_intro (by rw [hr0])
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)

private theorem dr_fg_v4_of_abi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (cap pAvail sAvail reallocStackNeed : Nat)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_fg_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pAvail sAvail reallocStackNeed)) :
    let newCap := Pure.defaultReadGrowCap cap
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 6 0
        pre := fun args =>
          ⌜args.length = 6 ∧
            (args.getD 1 default).as64 = BitVec.ofNat 64 cap ∧
            (args.getD 2 default).as64 = oldPtr ∧
            (args.getD 3 default).as64 = BitVec.ofNat 64 newCap ∧
            (args.getD 4 default).as64 = 1#64 ∧
            (args.getD 5 default).as64 = 1#64 ∧
            bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldPtr ≠ 0#64 ∧
            Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
            Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ ∗
          (|==> ptsToUninit (args.getD 0 default).as64 24) ∗
          ptsTo oldPtr .full bs ∗
          m.Block oldPtr cap ∗
          m.Heap pAvail sAvail
        post := fun args rets =>
          ∃ₛ newPtr : BitVec 64,
            ⌜rets = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (args.getD 0 default).as64 .full 0#64 ∗
            ptsToU64 ((args.getD 0 default).as64 + 8#64) .full newPtr ∗
            ptsToU64 ((args.getD 0 default).as64 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
            m.Block newPtr newCap ∗
            m.Heap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
              (sAvail - Mallocng.Pure.reallocSlotsCost newCap) }
    ctx ⊢ FnSpecAt onExit (pl.atomAddr finishGrowAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 6 0 (48 + reallocStackNeed) .sysv) v4Spec) := by
  intro newCap v4Spec
  let wrappedAbi : AbiSpec :=
    { stackNeed := 48 + reallocStackNeed
      pre := fun rb =>
        ⌜rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = oldPtr ∧
          rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
          bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldPtr ≠ 0#64 ∧
          Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
          Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ ∗
        (|==> ptsToUninit rb.x0 24) ∗
        ptsTo oldPtr .full bs ∗
        m.Block oldPtr cap ∗
        m.Heap pAvail sAvail
      post := fun rb _ =>
        ∃ₛ newPtr : BitVec 64,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb.x0 .full 0#64 ∗
          ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
          ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          m.Block newPtr newCap ∗
          m.Heap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
            (sAvail - Mallocng.Pure.reallocSlotsCost newCap) }
  have hWrapped : AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx wrappedAbi := by
    refine AbiCallOk.of_exact_stack fun rb hsp => ?_
    dsimp only [wrappedAbi]
    refine Reaches.mono_pre
      (P' := ⌜rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = oldPtr ∧
          rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
          bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldPtr ≠ 0#64 ∧
          Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
          Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + reallocStackNeed) ∗
          (|==> ptsToUninit rb.x0 24) ∗ ptsTo oldPtr .full bs ∗
          m.Block oldPtr cap ∗ m.Heap pAvail sAvail))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx1, hx2, hx3, hx4, hx5, hlen, hcap8, hcapMax, holdNe, hpc, hsc⟩ => ?_
    refine Reaches.mono_pre
      (P' := (|==> ptsToUninit rb.x0 24) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + reallocStackNeed) ∗
          ptsTo oldPtr .full bs ∗ m.Block oldPtr cap ∗ m.Heap pAvail sAvail))
      (by sep_perm) ?_
    refine Reaches.bupd_elim_pre ?_
    refine Reaches_ptsToUninit_va_bound (by omega) fun houtVa => ?_
    have hout64 : rb.x0.toNat + 24 ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have hnew_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      Pure.defaultReadGrowCap_le_max_malloc_req (Nat.le_refl cap) hcapMax
    have hnew_gt : cap < newCap := Pure.defaultReadGrowCap_gt cap
    have hmax_val : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hcap_lt64 : cap < 2 ^ 64 := by omega
    have hnew_lt64 : newCap < 2 ^ 64 := by omega
    have hx1_toNat : rb.x1.toNat = cap := by
      rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
    have hx3_toNat : rb.x3.toNat = newCap := by
      rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt64]
    have hx4_toNat : rb.x4.toNat = 1 := by rw [hx4]; rfl
    have hx5_toNat : rb.x5.toNat = 1 := by rw [hx5]; rfl
    have hx1_ne0 : rb.x1 ≠ 0#64 := by
      intro h0; have ht := congrArg BitVec.toNat h0; rw [hx1_toNat] at ht
      change cap = 0 at ht; omega
    have hFg := finish_grow_realloc_atom_ok m rb.x0 oldPtr bs pAvail sAvail reallocStackNeed
      hcode_fg hven_fg_realloc hrealloc rb (48 + reallocStackNeed) hsp (Nat.le_refl _)
    dsimp only [finishGrowReallocSpec] at hFg
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hFg)
    · intro pc'
      simp only [hx1_toNat, hx3_toNat, hx5_toNat, Nat.one_mul]
      refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
      refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
      exact sepExists_intro (fun newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 rb.x0 .full 0#64 ∗
        ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
        ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        m.Block newPtr newCap ∗
        m.Heap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
          (sAvail - Mallocng.Pure.reallocSlotsCost newCap)) rb'.x0
    · simp only [hx1_toNat, hx3_toNat, hx4_toNat, hx5_toNat, Nat.one_mul]
      have hsub0 : cap - bs.length = 0 := by omega
      rw [hsub0, ptsToUninit_zero, emp_sepConj]
      have hp : (emp : SepProp) ⊢
          ⌜True ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
            oldPtr ≠ 0#64 ∧ bs.length ≤ cap ∧ cap ≤ newCap ∧ 1 ≤ newCap ∧
            newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ newCap ∧
            Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
            Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ :=
        pure_intro ⟨trivial, hout64, hx1_ne0, hx2, holdNe, Nat.le_of_eq hlen, Nat.le_of_lt hnew_gt,
          by omega, hnew_max, by omega, by omega, hpc, hsc⟩
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
      refine Entails.trans (sepConj_mono_left _ hp) ?_
      sep_perm
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc6_0) rfl (Nat.le_refl _) ?_ ?_ hWrapped
  · intro rb
    rw [readArgs_cc6_0]
    dsimp only [v4Spec, wrappedAbi, List.length_cons, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine pure_sepConj_elim_left fun ⟨_, hx1, hx2, hx3, hx4, hx5, hlen, hcap8, hcapMax, holdNe, hpc, hsc⟩ => ?_
    have hp : (emp : SepProp) ⊢
        ⌜rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = oldPtr ∧
          rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = 1#64 ∧ rb.x5 = 1#64 ∧
          bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldPtr ≠ 0#64 ∧
          Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
          Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ :=
      pure_intro ⟨hx1, hx2, hx3, hx4, hx5, hlen, hcap8, hcapMax, holdNe, hpc, hsc⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro rb rb'
    rw [readArgs_cc6_0, readRets_cc6_0]
    dsimp only [v4Spec, wrappedAbi, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    refine sepExists_elim fun newPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hne0, hal, hva, h64⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    have hp : (emp : SepProp) ⊢
        ⌜([] : List Val) = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ :=
      pure_intro ⟨rfl, hne0, hal, hva, h64⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)

theorem default_read_to_end_stdin_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr defaultReadToEndAtom.id) ctx
      (defaultReadToEndStdinSpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rcases deps with ⟨hcode_dr, hcode_probe, hcode_res, hcode_fg,
    hven_dr_probe, hven_dr_read, hven_dr_fg,
    hven_probe_read, hven_probe_mc, hven_probe_res,
    hven_res_fg, hven_fg_realloc, hven_fg_shim, hven_fg_alloc,
    hread, hmemcpy, hshim, halloc, hrealloc⟩
  let stackRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  let chunk := origStdin.take 32
  let n0 := chunk.length
  let cap0 := Pure.rawVecGrowCap 0 n0
  let probeEofV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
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
  let probeNeV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream origStdin ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
          ptsTo newPtr .full chunk ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
          m.Block newPtr cap0 ∗
          stdinStream (origStdin.drop 32) ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0) }
  let readV4 : BitVec 64 → Nat → List (BitVec 8) → V4CallSpec SepProp := fun buf spare rem =>
    let nMax := min spare MAX_RW_COUNT
    let got := rem.take nMax
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] ∧
          0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        ptsToUninit buf spare ∗
        stdinStream rem
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ ∗
        ptsTo buf .full got ∗
        ptsToUninit (buf + BitVec.ofNat 64 got.length) (spare - got.length) ∗
        stdinStream (rem.drop nMax) }
  let fgV4 : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → V4CallSpec SepProp :=
    fun oldP bs cap pAvail sAvail =>
      let newCap := Pure.defaultReadGrowCap cap
      { cc := ccId_gpr 6 0
        pre := fun args =>
          ⌜args.length = 6 ∧
            (args.getD 1 default).as64 = BitVec.ofNat 64 cap ∧
            (args.getD 2 default).as64 = oldP ∧
            (args.getD 3 default).as64 = BitVec.ofNat 64 newCap ∧
            (args.getD 4 default).as64 = 1#64 ∧
            (args.getD 5 default).as64 = 1#64 ∧
            bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldP ≠ 0#64 ∧
            Mallocng.Pure.reallocPhysCost newCap ≤ pAvail ∧
            Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail⌝ ∗
          (|==> ptsToUninit (args.getD 0 default).as64 24) ∗
          ptsTo oldP .full bs ∗
          m.Block oldP cap ∗
          m.Heap pAvail sAvail
        post := fun args rets =>
          ∃ₛ newPtr : BitVec 64,
            ⌜rets = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (args.getD 0 default).as64 .full 0#64 ∗
            ptsToU64 ((args.getD 0 default).as64 + 8#64) .full newPtr ∗
            ptsToU64 ((args.getD 0 default).as64 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
            m.Block newPtr newCap ∗
            m.Heap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
              (sAvail - Mallocng.Pure.reallocSlotsCost newCap) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 3 then pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId else 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_gpr 1 2 ∧
          ((origStdin = [] ∧ spec = probeEofV4) ∨ (origStdin ≠ [] ∧ spec = probeNeV4))) ∨
        (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ ∃ buf spare rem, spec = readV4 buf spare rem) ∨
        (sym = 2 ∧ cc = ccId_gpr 6 0 ∧ ∃ oldP bs cap pAvail sAvail, spec = fgV4 oldP bs cap pAvail sAvail)
      callsInd := fun _ _ _ => False }
  have hLower := default_read_to_end_lower_l2 onExit pl ctx envCtx
    stackRest (256 + allocStackNeed) 32 (48 + reallocStackNeed)
    (Nat.le_max_left _ _)
    (Nat.le_trans (by omega : 32 ≤ 48 + reallocStackNeed) (Nat.le_max_right _ _))
    (Nat.le_max_right _ _)
    hcode_dr hven_dr_probe hven_dr_read hven_dr_fg
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, ⟨_, hspec⟩ | ⟨_, hspec⟩⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
      · subst hspec
        refine ⟨rfl, dr_probe_eof_v4_of_abi vecPtr oldPtr allocStackNeed ?_⟩
        exact small_probe_read_eof_atom_ok vecPtr oldPtr hcode_probe hven_probe_read (hread [])
      · subst hspec
        refine ⟨rfl, dr_probe_ne_v4_of_abi m vecPtr oldPtr origStdin physAvail slotsAvail allocStackNeed ?_⟩
        exact small_probe_read_nonempty_atom_ok m vecPtr oldPtr origStdin
          physAvail slotsAvail allocStackNeed
          hcode_probe hcode_res hcode_fg
          hven_probe_read hven_probe_mc hven_probe_res
          hven_res_fg hven_fg_shim hven_fg_alloc
          (hread origStdin) hmemcpy hshim halloc
      · exact absurd h01 (by decide)
      · exact absurd h02 (by decide))
    (by
      intro spec hcall
      rcases hcall with ⟨h10, _⟩ | ⟨_, _, buf, spare, rem, hspec⟩ | ⟨h12, _⟩
      · exact absurd h10 (by decide)
      · subst hspec
        exact ⟨rfl, dr_read_v4_of_abi' buf spare rem (hread rem)⟩
      · exact absurd h12 (by decide))
    (by
      intro spec hcall
      rcases hcall with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, _, oldP, bs, cap, pAvail, sAvail, hspec⟩
      · exact absurd h20 (by decide)
      · exact absurd h21 (by decide)
      · subst hspec
        exact ⟨rfl, dr_fg_v4_of_abi m oldP bs cap pAvail sAvail reallocStackNeed
          hcode_fg hven_fg_realloc (fun oldReq => hrealloc oldP bs oldReq pAvail sAvail)⟩)
    rfl
  let finalPost : SepProp :=
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜StdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 2
      pre := fun args =>
        ⌜args = [.int .w64 vecPtr, .int .w64 0#64] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
          Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
          Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream origStdin ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗
        finalPost }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) (Nat.le_refl _)
    ?_ ?_ hLower ?_
  · intro rb
    rw [readArgs_cc2_2]
    dsimp only [defaultReadToEndStdinSpec, v4Spec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
    rw [hx0, hx1]
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 vecPtr, .int .w64 0#64] : List Val) = [.int .w64 vecPtr, .int .w64 0#64] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
          Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
          Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ :=
      pure_intro ⟨rfl, hvec24, horig_max, hphys_bud, hslots_bud⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro rb rb'
    rw [readRets_cc2_2]
    dsimp only [defaultReadToEndStdinSpec, v4Spec, finalPost]
    refine pure_sepConj_elim_left fun hret => ?_
    have hcons := List.cons.inj hret
    have hx0' : rb'.x0 = 0#64 := Val.int.inj hcons.1 |>.2 |> eq_of_heq
    have hcons1 := List.cons.inj hcons.2
    have hx1' : rb'.x1 = BitVec.ofNat 64 origStdin.length := Val.int.inj hcons1.1 |>.2 |> eq_of_heq
    refine sepExists_elim fun fc => sepExists_elim fun fp =>
      sepExists_elim fun pf => sepExists_elim fun sf => ?_
    refine pure_sepConj_elim_left fun hprops => ?_
    refine Entails.trans ?_ (sepExists4_intro _ fc fp pf sf)
    have hp : (emp : SepProp) ⊢
        ⌜rb'.x0 = 0#64 ∧ rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
          StdinVecResultProps oldPtr fp origStdin physAvail slotsAvail fc pf sf⌝ :=
      pure_intro ⟨hx0', hx1', hprops⟩
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp)
  · intro args ab _
    dsimp only [v4Spec]
    refine Entails.trans
      (Q := ⌜args = [.int .w64 vecPtr, .int .w64 0#64] ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
          Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
          Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
        (ptsToU64 vecPtr .full 0#64 ∗
         ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
         ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
         stdinStream origStdin ∗
         m.Heap physAvail slotsAvail ∗
         allocaRes default_read_to_end_l2.allocas ab))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hargs, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_)
    subst hargs
    have hWp := default_read_to_end_v4_wp onExit envCtx { tlsBase := 0#64 } ab
      m.Block m.Heap vecPtr oldPtr origStdin physAvail slotsAvail finalPost
      horig_max hphys_bud hslots_bud
      probeEofV4 probeNeV4
      (fun hnil => Or.inl ⟨rfl, rfl, Or.inl ⟨hnil, rfl⟩⟩)
      (fun _ => by
        dsimp only [probeEofV4]
        have hp : (emp : SepProp) ⊢
            ⌜([.int .w64 vecPtr] : List Val) = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ :=
          pure_intro ⟨rfl, hvec24⟩
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
      (fun _ _ => Entails.refl _)
      (fun hnil => by
        subst hnil
        dsimp only [finalPost]
        refine Entails.trans ?_ (sepExists4_intro _ 0 oldPtr physAvail slotsAvail)
        have hprops : StdinVecResultProps oldPtr oldPtr [] physAvail slotsAvail 0 physAvail slotsAvail :=
          ⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_of_lt oldPtr.isLt,
            fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            fun hne => absurd rfl hne,
            Nat.sub_le _ _, Nat.le_refl _, Nat.sub_le _ _, Nat.le_refl _⟩
        simp only [List.length_nil, Nat.sub_zero, ↓reduceIte, ptsTo_nil, ptsToUninit_zero, emp_sepConj]
        have hp : (emp : SepProp) ⊢
            ⌜StdinVecResultProps oldPtr oldPtr [] physAvail slotsAvail 0 physAvail slotsAvail⌝ :=
          pure_intro hprops
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
      (fun hne => Or.inl ⟨rfl, rfl, Or.inr ⟨hne, rfl⟩⟩)
      (fun hne => by
        dsimp only [probeNeV4]
        have ⟨hn0_ge1, hn0_le32⟩ := take32_nonempty_bounds hne
        have ⟨hbud_phys, hbud_slots⟩ :=
          Pure.stdin_probe_and_loop_budget (L := origStdin.length) hn0_ge1 hn0_le32
        have hphys_c0 : Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hbud_phys hphys_bud)
        have hslots_c0 : Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hbud_slots hslots_bud)
        have hp : (emp : SepProp) ⊢
            ⌜([.int .w64 vecPtr] : List Val) = [.int .w64 vecPtr] ∧
              vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
              Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ :=
          pure_intro ⟨rfl, hvec24, hne, hphys_c0, hslots_c0⟩
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
      (fun _ _ => Entails.refl _)
      readV4
      (fun buf spare rem => Or.inr (Or.inl ⟨rfl, rfl, buf, spare, rem, rfl⟩))
      (fun buf spare rem hpos hmax => by
        dsimp only [readV4]
        have hp : (emp : SepProp) ⊢
            ⌜([.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] : List Val) =
              [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] ∧
              0 < spare ∧ spare ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ :=
          pure_intro ⟨rfl, hpos, hmax⟩
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
      (fun _ _ _ _ _ _ => Entails.refl _)
      fgV4
      (fun oldP bs cap pAvail sAvail => Or.inr (Or.inr ⟨rfl, rfl, oldP, bs, cap, pAvail, sAvail, rfl⟩))
      (fun oldP bs cap pAvail sAvail hlen hcap8 hcapMax holdNe hpc hsc => by
        dsimp only [fgV4, List.length_cons, List.length_nil, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        have hp : (emp : SepProp) ⊢
            ⌜6 = 6 ∧
              BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧
              oldP = oldP ∧
              BitVec.ofNat 64 (Pure.defaultReadGrowCap cap) = BitVec.ofNat 64 (Pure.defaultReadGrowCap cap) ∧
              (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
              bs.length = cap ∧ 8 ≤ cap ∧ cap ≤ Pure.MAX_STDIN_LEN ∧ oldP ≠ 0#64 ∧
              Mallocng.Pure.reallocPhysCost (Pure.defaultReadGrowCap cap) ≤ pAvail ∧
              Mallocng.Pure.reallocSlotsCost (Pure.defaultReadGrowCap cap) ≤ sAvail⌝ :=
          pure_intro ⟨rfl, rfl, rfl, rfl, rfl, rfl, hlen, hcap8, hcapMax, holdNe, hpc, hsc⟩
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => by
        dsimp only [fgV4, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        simp only [BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
          show (24#64 : BitVec 64) + 16#64 = 40#64 from rfl]
        exact Entails.refl _)
      (fun finalCap physFinal slotsFinal finalPtr hfc8 hfcMax horigLe hfpNe hfpAl hfpVa hfp64 hpSlack hpLe hsSlack hsLe => by
        dsimp only [finalPost]
        refine Entails.trans ?_ (sepExists4_intro _ finalCap finalPtr physFinal slotsFinal)
        have hfcNe0 : finalCap ≠ 0 := by omega
        have hprops : StdinVecResultProps oldPtr finalPtr origStdin
            physAvail slotsAvail finalCap physFinal slotsFinal :=
          ⟨horigLe, hfcMax, hfp64,
            fun h0 => absurd h0 hfcNe0,
            fun _ => ⟨hfc8, hfpNe, hfpAl, hfpVa⟩,
            hpSlack, hpLe, hsSlack, hsLe⟩
        simp only [hfcNe0, ↓reduceIte]
        have hp : (emp : SepProp) ⊢
            ⌜StdinVecResultProps oldPtr finalPtr origStdin
              physAvail slotsAvail finalCap physFinal slotsFinal⌝ :=
          pure_intro hprops
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hp))
    exact hWp

@[fn_spec "_RINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4_"]
theorem default_read_to_end_stdin_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr defaultReadToEndSym = pl.atomAddr defaultReadToEndAtom.id)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr defaultReadToEndSym) ctx
      (defaultReadToEndStdinSpec pl m vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact default_read_to_end_stdin_atom_ok m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps

end VerifiedLibraries.RustStd
