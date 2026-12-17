/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1

/-! # `libsignal_cli_ratchet` `RawVecInner` (`Cli.SpqrSendRawVec`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendRawVec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_intro pure_sepConj_intro_left sepExists_elim pure_sepConj_elim_left
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_double)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  ratchetFinishGrowAtom ratchetDoReserveAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  ratchet_fg_fresh_ok ratchet_fg_realloc_ok ratchet_dr_fresh_ok ratchet_dr_grow_ok
  specDoReserveFreshU8Spec specDoReserveGrowU8Spec
)

/-! ## 1. Explicit-Capacity `Vec<u8>` Ownership & Reserve Budget Models -/

/-- Rust `Vec<u8>` / `String` (`24` B header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`) with
explicit capacity `cap`, `rfl`-refining `RustVecU8Own`. -/
@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp))

theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs := rfl

theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap

theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp}
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ⊢
      RustVecU8CapOwn block ptr .full cap bs := by
  iStart as [h0 [h1 [h2 htail]]]
  dsimp only [RustVecU8CapOwn]
  iExists bufPtr; simp only [↓reduceIte]; iFrame!

/-- Combined allocator sub-stack budget covering both fresh `malloc` and `realloc`. -/
@[expose] def ratchetRawVecSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat := Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)
@[expose] def ratchetGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if oldCap = 0 then physAvail - mallocPhysCost newCap else physAvail - reallocPhysCost newCap + freePhysRefund oldCap
@[expose] def ratchetGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if oldCap = 0 then slotsAvail - mallocSlotsCost newCap else slotsAvail - reallocSlotsCost newCap
@[expose] def RatchetGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  1 ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
    (if oldCap = 0 then mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail
     else reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail)

/-- Unified `Vec<u8>`-header `AbiSpec` for `ratchetDoReserveAtom` (`oldCap = 0` or `1 ≤ oldCap`). -/
@[expose] def ratchetDoReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + subStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ RatchetGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    RustVecU8CapOwn block selfPtr .full oldCap bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    RustVecU8CapOwn block selfPtr .full newCap bs ∗
    heap (ratchetGrowPhysAfter oldCap newCap physAvail) (ratchetGrowSlotsAfter oldCap newCap slotsAvail)

#derive_abi_frames ratchetDoReserveSpec

/-! ## 2. `ratchet_do_reserve_ok` via Twin-Atom Transfer (`LinkExtProtocol2a1`) -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega

private theorem reaches_open_vec_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C H : SepProp} {φ : Prop} {P : BitVec 64 → Prop} {D : BitVec 64 → SepProp}
    {Q : BitVec 64 → SepProp}
    (h : ∀ p, φ → P p → Reaches onExit pc (A ∗ B ∗ C ∗ D p ∗ H) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ (∃ₛ p, ⌜P p⌝ ∗ D p) ∗ H)) Q := by
  refine Reaches.mono_pre ?_ (Reaches.exists_left fun p =>
    Reaches.pure_left fun h1 => Reaches.pure_left fun h2 => h p h1 h2)
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right, sepExists_sepConj_right]
  exact sepExists_mono fun p => by sep_perm

/-- Unified `Vec<u8>`-header `AbiCallOk` for `ratchetDoReserveAtom` (`oldCap = 0` or `1 ≤ oldCap`). -/
theorem ratchet_do_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (ratchetDoReserveSpec m.Heap m.Block selfPtr oldCap bs physAvail slotsAvail
        (ratchetRawVecSubStackNeed m)) := by
  have hcode_fg : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hcode_dr : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  intro rb cap hsp hneed
  dsimp only [ratchetDoReserveSpec, RustVecU8CapOwn] at hneed ⊢
  refine reaches_open_vec_pre fun oldPtr ⟨hx0, hnew1, hcapMax, hcost⟩ ⟨hself24, hbsOld, hold63, holdNe, holdBnd⟩ => ?_
  have hlt63 : rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hcapMax max_malloc_req_lt_pow63
  have hne0 : rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat) ≠ 0 := by omega
  have hbsNew : bs.length ≤ rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat) :=
    Nat.le_trans hbsOld (Nat.le_trans (by omega) (rawVecGrowCap_ge_double oldCap _))
  by_cases hc : oldCap = 0
  · subst hc
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs_nil
    simp only [↓reduceIte] at hcost
    have hdr := AbiCallOk.frame (ptsToU64 (selfPtr + 16#64) .full 0#64)
      (ratchet_dr_fresh_ok m selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed
        hpl.no_veneers hcode_dr (fun outPtr =>
          ratchet_fg_fresh_ok m outPtr physAvail slotsAvail m.mallocStackNeed hpl.no_veneers hcode_fg
            (hrt.rust_no_alloc_shim_ok hrt_ctx) (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm)))
    have hrun := hdr rb cap hsp (by
      dsimp only [specDoReserveFreshU8Spec, AtomSep.AbiSpec.frame] at hneed ⊢
      have : m.mallocStackNeed ≤ ratchetRawVecSubStackNeed m := Nat.le_max_left _ _; omega)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · iStart as [h1 [h2 [h3 [[hcap [hptr [hlen hemp]]] hheap]]]]
      dsimp only [specDoReserveFreshU8Spec, AtomSep.AbiSpec.frame]
      iFrame!; exact ⟨hx0, by omega, hcapMax, hcost.1, hcost.2⟩
    · intro pc'; dsimp only [specDoReserveFreshU8Spec, AtomSep.AbiSpec.frame]
      iStart as [%hpc ⟨%rb', [%hcs [hr [hs [hpost hlen]]]]⟩]
      iDestruct hpost as ⟨%newPtr, [%hnp [hcap [hptr [hun [hblk hheap]]]]]⟩
      iSplit; · exact hpc
      iExists rb'; iSplit; · exact hcs
      dsimp only [RustVecU8CapOwn, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      simp only [↓reduceIte, hne0, List.length_nil, Nat.sub_zero, BitVec.add_zero]
      iFrame; iExists newPtr; iSplit; · exact ⟨hself24, Nat.zero_le _, hlt63, hnp.1, hnp.2.2.2⟩
      rw [AtomSep.ptsTo_nil newPtr .full]; iFrame!
  · simp only [hc, ↓reduceIte] at hcost
    have hdr := AbiCallOk.frame (ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length))
      (ratchet_dr_grow_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
        hpl.no_veneers hcode_dr (fun outPtr =>
          ratchet_fg_realloc_ok m outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed) hpl.no_veneers hcode_fg
            (fun oldReq => hrt.rust_realloc_ok m oldPtr bs oldReq physAvail slotsAvail hrt_ctx hm)))
    have hrun := hdr rb cap hsp (by
      dsimp only [specDoReserveGrowU8Spec, AtomSep.AbiSpec.frame] at hneed ⊢
      have : Nat.max 64 m.reallocStackNeed ≤ ratchetRawVecSubStackNeed m := Nat.le_max_right _ _; omega)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · simp only [hc, ↓reduceIte]
      iStart as [h1 [h2 [h3 [[hcap [hptr [hlen [hobs [hou hoblk]]]]] hheap]]]]
      dsimp only [specDoReserveGrowU8Spec, AtomSep.AbiSpec.frame]
      iFrame!; exact ⟨hx0, by omega, by omega, holdNe, hbsOld, hcapMax, hcost.1, hcost.2⟩
    · intro pc'; dsimp only [specDoReserveGrowU8Spec, AtomSep.AbiSpec.frame]
      iStart as [%hpc ⟨%rb', [%hcs [hr [hs [hpost hlen]]]]⟩]
      iDestruct hpost as ⟨%newPtr, [%hnp [hcap [hptr [hnbs [hun [hblk hheap]]]]]]⟩
      iSplit; · exact hpc
      iExists rb'; iSplit; · exact hcs
      dsimp only [RustVecU8CapOwn, ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
      simp only [hc, hne0, ↓reduceIte]
      iFrame; iExists newPtr; iSplit; · exact ⟨hself24, hbsNew, hlt63, hnp.1, hnp.2.2.2⟩
      iFrame!

end LibsignalBinary.Proofs.Cli.SpqrSendRawVec
