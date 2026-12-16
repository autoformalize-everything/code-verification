/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolLoop
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEnd
public import VerifiedLibraries.RustStd.Proofs.IfaceBase
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinBufReaderV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinBufReaderWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndWpV4

/-!
# `<Stdin as Read>::read_to_end` Staged Pool Initialization (`StdinPool`)

Defines `HashbrownStdinVecResultProps` and `stdinReadPoolInitSpec`, and proves
`default_read_to_end_pool_init_atom_ok`, `bufreader_stdin_read_pool_init_atom_ok`,
`stdin_read_pool_init_rust_sym_ok`, and `stdin_read_pool_init_sym_ok` (`initHeap 1 → initHeap 2`
under the tightened 6-branch `Pure.hashbrownStdinPhysBound` non-OOM budget), all backed by
ProofLib V4 (`StdinPoolLoop`, `StdinBufReaderV4`/`StdinBufReaderWpV4`, and `StdinReadToEndWpV4`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. Public Staged `Stdin::read_to_end` Pool Specification -/

/-- Postcondition pure properties on `(finalCap, finalPtr, physFinal, slotsFinal)` under the
    tightened 6-branch `Pure.hashbrownStdinPhysBound` budget. -/
def HashbrownStdinVecResultProps (oldPtr finalPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail finalCap physFinal slotsFinal : Nat) : Prop :=
  origStdin.length ≤ finalCap ∧
  finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  finalPtr.toNat + finalCap ≤ 2 ^ 64 ∧
  (finalCap = 0 →
    origStdin = [] ∧ finalPtr = oldPtr ∧ physFinal = physAvail ∧ slotsFinal = slotsAvail) ∧
  (finalCap ≠ 0 →
    8 ≤ finalCap ∧ finalPtr ≠ 0#64 ∧ finalPtr.toNat % 16 = 0 ∧
    finalPtr.toNat + finalCap ≤ USER_VA_LIMIT) ∧
  physAvail - Pure.hashbrownStdinPhysBound origStdin.length ≤ physFinal ∧
  physFinal ≤ physAvail ∧
  slotsAvail - Pure.stdinReadSlotsBudget ≤ slotsFinal ∧
  slotsFinal ≤ slotsAvail

/-- `<Stdin as Read>::read_to_end` contract stepping `initHeap 1` (`1` live allocation) to
    `initHeap 2` (`≤ 2` live allocations across the entire process) under
    `Pure.hashbrownStdinPhysBound origStdin.length`. -/
def stdinReadPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 336 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    StdinInstanceReady pl m ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames stdinReadPoolInitSpec

/-! ## 2. `default_read_to_end::<Stdin>` Staged Pool Proof (`initHeap 1 → initHeap 2`) -/

def defaultReadToEndPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      rb.x1 = 0#64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames defaultReadToEndPoolInitSpec

private theorem take32_nonempty_bounds_pool {bs : List (BitVec 8)} (hne : bs ≠ []) :
    1 ≤ (bs.take 32).length ∧ (bs.take 32).length ≤ 32 := by
  simp only [List.length_take]
  cases bs with
  | nil => exact absurd rfl hne
  | cons _ tl => simp only [List.length_cons]; omega

theorem default_read_to_end_pool_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr defaultReadToEndAtom.id) ctx
      (defaultReadToEndPoolInitSpec pl m initHeap vecPtr oldPtr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  have hcode_dr : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_probe : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  let physSlack := physAvail - Pure.hashbrownStdinPhysBound origStdin.length
  let slotsSlack := slotsAvail - Pure.stdinReadSlotsBudget
  have hv4 := default_read_to_end_pool_v4_atom_ok initHeap m.Block vecPtr oldPtr origStdin
    physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed
    hcode_dr hcode_probe hcode_res hcode_fg
    hpl.ven_dr_probe hpl.ven_dr_read hpl.ven_dr_fg
    hpl.ven_probe_read hpl.ven_probe_mc hpl.ven_probe_res
    hpl.ven_do_reserve_fg hpl.ven_fg_shim hpl.ven_fg_alloc hpl.ven_fg_realloc
    hmono12 hread hmemcpy hshim halloc hrealloc
  refine AbiCallOk.conseq
    (spec := defaultReadToEndPoolV4Spec initHeap m.Block vecPtr oldPtr origStdin
      physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [defaultReadToEndPoolInitSpec, defaultReadToEndPoolV4Spec, physSlack, slotsSlack]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hv24, horig_max, hphys_bud, hslots_bud⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hx1, hv24, horig_max, fun hne => ?_, fun _ => ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩⟩
        Entails.rfl
      have ⟨hn1, hn32⟩ := take32_nonempty_bounds_pool hne
      have ⟨hbp, hbs⟩ := Pure.stdin_probe_and_loop_hashbrown_budget (L := origStdin.length) hn1 hn32
      exact ⟨by omega, by omega⟩)
    (fun _ _ => Entails.rfl)
    hv4

/-! ## 3. `<BufReader<StdinRaw> as Read>::read_to_end` Staged Pool Proof -/

def bufreaderStdinReadPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = brPtr ∧
      rb.x1 = vecPtr ∧
      brPtr.toNat + 32 ≤ 2 ^ 64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 brPtr dqBr bufPtr ∗
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗
    ptsToU64 (brPtr + 24#64) .full 0#64 ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        HashbrownStdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames bufreaderStdinReadPoolInitSpec

theorem bufreader_stdin_read_pool_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id) ctx
      (bufreaderStdinReadPoolInitSpec pl m initHeap brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  have hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  let drStack := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  let drAbi := defaultReadToEndPoolInitSpec pl m initHeap vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let drPostBody : SepProp :=
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin
        physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal
  let drV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 vecPtr, .int .w64 0#64] ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
        Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      initHeap 1 physAvail slotsAvail
    post := fun _ rv =>
      ⌜rv = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗
      drPostBody
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 2 2 ∧ spec = drV4
    callsInd := fun _ _ _ => False
  }
  have hdr := default_read_to_end_pool_init_atom_ok m initHeap vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hpl hcode_rs hmono12 hread hmemcpy hshim halloc hrealloc
  have hLower := bufReaderStdinReadToEnd_lower_l2 (onExit := onExit) (envCtx := envCtx)
    drStack hcode_br hpl.ven_br_dr
    (fun spec ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_2) (stackNeed := drStack)
        (flavor := .sysv) rfl (Nat.le_refl _)
        (fun rb => by
          change (⌜([.int .w64 rb.x0, .int .w64 rb.x1] : List Val) = [.int .w64 vecPtr, .int .w64 0#64] ∧ _⌝ ∗ _) ⊢ _
          refine pure_sepConj_elim_left fun ⟨hargs, hv24, hlen, hp, hs⟩ => ?_
          have h0 : rb.x0 = vecPtr := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
          have h1 : rb.x1 = 0#64 := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
          dsimp only [defaultReadToEndPoolInitSpec]
          exact pure_sepConj_intro_left ⟨h0, h1, hv24, hlen, hp, hs⟩ Entails.rfl)
        (fun rb rb' => by
          change drAbi.post rb rb' ⊢
            ⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) =
              [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ drPostBody
          dsimp only [drAbi, defaultReadToEndPoolInitSpec, drPostBody]
          refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
            sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
          refine pure_sepConj_elim_left fun ⟨hr0, hr1, hprops⟩ => ?_
          refine pure_sepConj_intro_left (by rw [hr0, hr1]) ?_
          refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
          exact pure_sepConj_intro_left hprops Entails.rfl) hdr⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧
        brPtr.toNat + 32 ≤ 2 ^ 64 ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
        Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      initHeap 1 physAvail slotsAvail
    post := fun _ rets =>
      ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      drPostBody
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec)
    (show 128 + drStack ≤ 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed by
      dsimp only [drStack]; omega)
    (fun rb => by
      change (bufreaderStdinReadPoolInitSpec pl m initHeap brPtr bufPtr vecPtr oldPtr dqBr origStdin
          physAvail slotsAvail allocStackNeed reallocStackNeed).pre rb ⊢
        v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1]
      dsimp only [bufreaderStdinReadPoolInitSpec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hb32, hv24, hlen, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨by rw [hx0, hx1], hb32, hv24, hlen, hp, hs⟩ Entails.rfl)
    (fun rb rb' => by
      change (⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) =
        [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ _) ⊢ _
      refine pure_sepConj_elim_left fun hr => ?_
      have hr0 : rb'.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hr; simpa using h
      have hr1 : rb'.x1 = BitVec.ofNat 64 origStdin.length := by
        have h := congrArg (fun l => l[1]?) hr; simpa using h
      dsimp only [bufreaderStdinReadPoolInitSpec, drPostBody]
      simp only [sepExists_sepConj_right]
      refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
        sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
      refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
      refine Entails.trans (by sep_cancel :
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗
         (⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
          ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo finalPtr .full origStdin ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
          (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
          stdinStream [] ∗ initHeap 2 physFinal slotsFinal)) ⊢
        ⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
         ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
         ptsTo finalPtr .full origStdin ∗
         ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
         (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
         stdinStream [] ∗ initHeap 2 physFinal slotsFinal)) ?_
      refine pure_sepConj_elim_left fun hprops => ?_
      exact pure_sepConj_intro_left ⟨hr0, hr1, hprops⟩ Entails.rfl)
    hLower
    (fun args ab => by
      change (v4Spec.pre args ∗ allocaRes bufReaderStdinReadToEnd_l2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } bufReaderStdinReadToEnd_l2 ab
          (fun rets => |==> (allocaRes bufReaderStdinReadToEnd_l2.allocas ab ∗ v4Spec.post args rets))
          _ _ args
      dsimp only [v4Spec]
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧ brPtr.toNat + 32 ≤ 2 ^ 64 ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
            Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
            Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
          ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
          ptsToU64 (brPtr + 24#64) .full 0#64 ∗ ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream origStdin ∗ initHeap 1 physAvail slotsAvail) ∗
         allocaRes bufReaderStdinReadToEnd_l2.allocas ab) ⊢
        ⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧ brPtr.toNat + 32 ≤ 2 ^ 64 ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
          Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
          Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗ ptsToU64 vecPtr .full 0#64 ∗
         ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
         (ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ stdinStream origStdin ∗
          initHeap 1 physAvail slotsAvail) ∗
         allocaRes bufReaderStdinReadToEnd_l2.allocas ab)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, _, hv24, hlen, hp, hs⟩ => ?_
      subst hargs
      exact bufReaderStdinReadToEnd_wp envCtx { tlsBase := 0#64 } ab _
        brPtr bufPtr vecPtr dqBr (BitVec.ofNat 64 origStdin.length)
        drV4 _ drPostBody (allocaRes bufReaderStdinReadToEnd_l2.allocas ab) _ _
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [drV4]
          refine pure_sepConj_intro_left ⟨rfl, hv24, hlen, hp, hs⟩ ?_
          sep_cancel)
        (fun _ => Entails.rfl)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          sep_cancel))

/-! ## 4. Top-Level `<Stdin as Read>::read_to_end` Staged Pool Theorems -/

/-- `<Stdin as Read>::read_to_end` staged pool initialization parameterized directly over
    `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc` (`initHeap 1 → initHeap 2`), and
    `__rust_realloc` (`initHeap 2`). -/
theorem stdin_read_pool_init_rust_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadPoolInitSpec pl m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
        origStdin physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_stdin_read_to_end]
  have hcode_sr : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym stdinGlobalPanicCountSym false) :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx,
            stdinGlobalPanicCountSym, globalPanicCountSym]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcas4 := AbiCallOk.mono_ctx hcode_cas
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hpl.sym_cas4_acq)
  have hswp4 := AbiCallOk.mono_ctx hcode_swp
    (aarch64_swp4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hpl.sym_swp4_rel)
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  let extraPre : SepProp :=
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
      Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  let extraPost : SepProp :=
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin
        physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal
  have hCore := stdinReadToEnd_v4_abi m selfPtr vecPtr dqSelf dqLse dqPanic lseFlag
    (272 + drRest) (BitVec.ofNat 64 origStdin.length) extraPre extraPost
    hcode_sr hgot_panic hpl.ven_sr_cas4 hpl.ven_sr_br hpl.ven_sr_swp4 hcas4 hswp4
    (fun bufPtr => by
      have hbr_ok := bufreader_stdin_read_pool_init_atom_ok m initHeap (stdinInstanceAddr pl + 8#64)
        bufPtr vecPtr oldPtr .full origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed
        hpl hcode_rs hmono12 hread hmemcpy hshim halloc hrealloc
      refine AbiCallOk.conseq
        (spec := bufreaderStdinReadPoolInitSpec pl m initHeap (stdinInstanceAddr pl + 8#64) bufPtr
          vecPtr oldPtr .full origStdin physAvail slotsAvail allocStackNeed reallocStackNeed)
        (Nat.le_refl _)
        (fun rb => by
          dsimp only [bufreaderStdinReadPoolInitSpec, extraPre]
          have hpull :
              (⌜rb.x0 = stdinInstanceAddr pl + 8#64 ∧ rb.x1 = vecPtr ∧
                  (stdinInstanceAddr pl + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
                ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
                ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
                ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
                (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
                    Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
                    Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
                  ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                  ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
                  initHeap 1 physAvail slotsAvail)) ⊢
              ⌜rb.x0 = stdinInstanceAddr pl + 8#64 ∧ rb.x1 = vecPtr ∧
                (stdinInstanceAddr pl + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
              ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.HASHBROWN_MAX_STDIN ∧
                Pure.hashbrownStdinPhysBound origStdin.length ≤ physAvail ∧
                Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
              (ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
               ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
               ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
               ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
               ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
               initHeap 1 physAvail slotsAvail) := by sep_cancel
          refine Entails.trans hpull (pure_sepConj_elim_left fun ⟨h0, h1, h32⟩ =>
            pure_sepConj_elim_left fun ⟨hv24, hlen, hphys, hslots⟩ => ?_)
          have ha24 : (stdinInstanceAddr pl + 8#64) + 16#64 = stdinInstanceAddr pl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha32 : (stdinInstanceAddr pl + 8#64) + 24#64 = stdinInstanceAddr pl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha24, ha32]
          exact pure_sepConj_intro_left ⟨h0, h1, h32, hv24, hlen, hphys, hslots⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [bufreaderStdinReadPoolInitSpec, extraPost]
          refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
            sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
          refine pure_sepConj_elim_left fun ⟨hr0, hr1, hprops⟩ => ?_
          have ha24 : (stdinInstanceAddr pl + 8#64) + 16#64 = stdinInstanceAddr pl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha32 : (stdinInstanceAddr pl + 8#64) + 24#64 = stdinInstanceAddr pl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha24, ha32]
          refine pure_sepConj_intro_left ⟨hr0, hr1⟩ ?_
          simp only [sepExists_sepConj_right]
          refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
          sep_cancel)
        hbr_ok)
  refine AbiCallOk.conseq (show 64 + (272 + drRest) ≤ 336 + drRest by omega)
    (fun rb => by
      dsimp only [stdinReadPoolInitSpec, extraPre]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hv24, hlen, hphys, hslots⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hx1⟩ ?_
      sep_cancel)
    (fun _ rb' => by
      dsimp only [stdinReadPoolInitSpec, extraPost]
      refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
      simp only [sepExists_sepConj_right]
      refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
        sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
      refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
      refine Entails.trans (by sep_cancel :
        (ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
         ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
         StdinInstanceReady pl m ∗
         (⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
          ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo finalPtr .full origStdin ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
          (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
          stdinStream [] ∗ initHeap 2 physFinal slotsFinal)) ⊢
        ⌜HashbrownStdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
        (ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
         ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
         StdinInstanceReady pl m ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
         ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
         ptsTo finalPtr .full origStdin ∗
         ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
         (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
         stdinStream [] ∗ initHeap 2 physFinal slotsFinal)) ?_
      refine pure_sepConj_elim_left fun hprops => ?_
      exact pure_sepConj_intro_left ⟨hr0, hr1, hprops⟩ Entails.rfl)
    hCore

/-- `<Stdin as Read>::read_to_end` staged pool initialization (`initHeap 1 → initHeap 2`)
    assembled directly from C `"malloc"` (`1 → 2`), C `"realloc"` (`initHeap 2`),
    `RustStdAllocShimFwd`, and `RustStdIoMuslDeps`. -/
@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"]
theorem stdin_read_pool_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraCtx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hextra : ctx ⊢ extraCtx)
    (hfwd : RustStdAllocShimFwd onExit pl extraCtx)
    (hmusl : RustStdIoMuslDeps onExit pl extraCtx)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (_hmono2 : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa →
      initHeap 2 pa sa ⊢ initHeap 2 pa' sa')
    (halloc12 : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocInitStepSpec initHeap m.Block 1 pa sa allocStackNeed))
    (hrealloc2 : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "realloc") ctx
        (reallocGrowSpec (initHeap 2) m.Block ptr bs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadPoolInitSpec pl m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag
        origStdin physAvail slotsAvail allocStackNeed (Nat.max 64 reallocStackNeed)) := by
  have hrdl_alloc_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_realloc_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_alloc_ok := rdl_alloc_init_step_sym_ok initHeap m.Block 1 physAvail slotsAvail
    allocStackNeed hpl.sym_rdl_alloc hrdl_alloc_code hpl.ven_rdl_alloc
    (halloc12 physAvail slotsAvail)
  have hrust_realloc_ok :
      ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
          (rdlReallocGrowSpec (initHeap 2) m.Block oldP bs oldReq pAvail sAvail
            (Nat.max 64 reallocStackNeed)) :=
    fun oldP bs oldReq pAvail sAvail =>
      hfwd.rust_realloc_fwd hextra
        (rdl_realloc_grow_gen_sym_ok (initHeap 2) m.Block oldP bs oldReq pAvail sAvail
          reallocStackNeed hpl.sym_rdl_realloc hrdl_realloc_code hpl.ven_rdl_realloc
          (hrealloc2 oldP bs oldReq pAvail sAvail))
  exact stdin_read_pool_init_rust_sym_ok m initHeap selfPtr vecPtr oldPtr dqSelf dqLse dqPanic
    lseFlag origStdin physAvail slotsAvail allocStackNeed (Nat.max 64 reallocStackNeed)
    hpl hcode_rs hmono12
    (fun rem' => AbiCallOk.mono_ctx hextra (hmusl.read_ok rem'))
    (AbiCallOk.mono_ctx hextra (hmusl.memcpy_ok .full (origStdin.take 32)))
    (AbiCallOk.mono_ctx hextra hfwd.no_alloc_shim_ok)
    (hfwd.rust_alloc_fwd hextra hrdl_alloc_ok)
    hrust_realloc_ok

end VerifiedLibraries.RustStd

end