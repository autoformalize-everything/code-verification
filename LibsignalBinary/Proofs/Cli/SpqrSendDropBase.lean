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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.VDecIpmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.VDecIpmTactics -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.ProtoDropStates

/-!
# `libsignal_cli_ratchet` SPQR Drop-Glue Specs & V2 Reclamation Helpers (`Cli.SpqrSendDropBase`)

Defines the `AbiSpec` and V2 `CallSpec` contracts (`freeBlockNoRefundSpec`, `dropGlueFixedSpec`,
`dropSliceChainEpochFixedSpec`, `dropSliceChainEpochEmptySpec`), `RuntimeSatisfiesModule` no-refund
deallocation bridges, and IPM-friendly ownership/reclamation lemmas shared across
`Cli.SpqrSendDrop*` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right bupd_intro bupd_sepConj affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk_conseq
)
open AtomSep.IPM (ptsToU64_to_uninit ptsTo_reclaim_len ptsToUninit_merge ptsToUninit_merge_at)
open VDec.Lift (FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point ChainEpoch)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  gf16ListLeBytes SpqrByteVecOwn SpqrByteVecSliceOwn SpqrFlatVecOwn
  PolyOwn PointOwn PolySliceOwn PointSliceOwn ChainEpochSliceOwn
)

/-! ## 1. `AbiSpec` & V2 `CallSpec` Contracts, Frame Lemmas, & Runtime Dealloc Bridge -/

/-- Shorthand for block-level `__rust_dealloc` availability at stack budget `deallocSN`. -/
abbrev DeallocOk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (deallocSN : Nat) : Prop :=
  ∀ (p : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p req pa sa deallocSN)

/-- Derive `DeallocOk pl ctx m m.freeStackNeed` from `RuntimeSatisfiesModule`. -/
theorem deallocOk_of_runtime {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hrt : RuntimeSatisfiesModule pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm_ctx : ctx ⊢ m.Ctx) : DeallocOk pl ctx m m.freeStackNeed :=
  fun ptr req pa sa => hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm_ctx

/-- No-refund `__rust_dealloc` contract preserving `heap physAvail slotsAvail` in-place. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc

/-- V2 `CallSpec` for no-refund `__rust_dealloc(ptr @ x0, size @ x1, align @ x2)`. -/
@[expose] def freeBlockNoRefundCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail deallocSN : Nat) : CallSpec :=
  .fn3_void (stackNeed := deallocSN)
    (pre := fun x0 _ _ =>
      ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail)
    (post := fun _ _ _ => heap physAvail slotsAvail)

/-- Lift `DeallocOk` directly into persistent V2 `FnSpecAt` for `__rust_dealloc`. -/
theorem dealloc_no_refund_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (freeBlockNoRefundCallSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc)

/-- Fixed-budget `core::ptr::drop_glue<T>(ptr @ x0)` ABI contract (`heap pa sa` preserved in-place). -/
@[expose] def dropGlueFixedSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ ownPred ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueFixedSpec

/-- V2 `CallSpec` whose `.toAbiSpec` is definitionally equal to `dropGlueFixedSpec`. -/
@[expose] def dropGlueCallSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : CallSpec :=
  .fn1_void (stackNeed := stackNeed)
    (pre := fun x0 => ⌜x0 = ptr⌝ ∗ ownPred ∗ heap physAvail slotsAvail)
    (post := fun _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail)

/-- Fixed-budget `AbiSpec` for `drop_glue<[spqr::chain::ChainEpoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropSliceChainEpochFixedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail

#derive_abi_frames dropSliceChainEpochFixedSpec

/-- V2 `CallSpec` whose `.toAbiSpec` is definitionally equal to `dropSliceChainEpochFixedSpec`. -/
@[expose] def dropSliceChainEpochCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail stackNeed : Nat) : CallSpec :=
  .fn2_void (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = basePtr ∧ x1 = BitVec.ofNat 64 es.length ∧
        es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail)
    (post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail)

/-- Zero-length `drop_glue<[spqr::chain::ChainEpoch]>(basePtr @ x0, 0 @ x1)` fast-path spec. -/
@[expose] def dropSliceChainEpochEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames dropSliceChainEpochEmptySpec

/-- Discharge `AtomVeneersLoaded` from `CliSpqrSendPlacement`. -/
theorem atomVeneers_of_placement {pl : LinkPlacement} {ctx : SepProp}
    (atom : CodeAtom) (hpl : CliSpqrSendPlacement pl) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))

/-! ## 2. Deallocation-Ready Slot/Slice, Reclamation, & Pure Arithmetic Helpers -/

@[expose] def FlatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (basePtr : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | bs :: rest =>
    SpqrFlatVecOwn block elemSize elemAlign basePtr .full bs ∗
    FlatVecSliceOwn block elemSize elemAlign (basePtr + 24#64) rest

theorem polySliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      FlatVecSliceOwn block 2 2 basePtr (polys.map fun p => gf16ListLeBytes p.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PolySliceOwn, List.map_cons, FlatVecSliceOwn, PolyOwn, ih]

theorem pointSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      FlatVecSliceOwn block 2 2 basePtr (pts.map fun p => gf16ListLeBytes p.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PointSliceOwn, List.map_cons, FlatVecSliceOwn, PointOwn, ih]

@[expose] def DropSlotReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full lenWord ∗
    (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))

@[expose] def DropSliceReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => DropSlotReady block elemSize basePtr ∗ DropSliceReady block elemSize (basePtr + 24#64) n

private theorem dropSliceReady_eq_spqr (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) :
    ∀ (basePtr : BitVec 64) (n : Nat),
      DropSliceReady block elemSize basePtr n =
        LibsignalBinary.Proofs.Spqr.ProtoDropBase.DropSliceReady block elemSize basePtr n
  | _, 0 => rfl
  | p, n + 1 => congrArg (DropSlotReady block elemSize p ∗ ·) (dropSliceReady_eq_spqr block elemSize (p + 24#64) n)

theorem byteVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block p .full bs ⊢ |==> DropSlotReady m.Block 1 p :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.byteVecOwn_to_dropSlotReady m (hdrPtr := p) (bs := bs)

theorem flatVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} :
    ∀ (basePtr : BitVec 64) (bss : List (List (BitVec 8))),
      FlatVecSliceOwn m.Block elemSize elemAlign basePtr bss ⊢
        |==> DropSliceReady m.Block elemSize basePtr bss.length
  | _, [] => by dsimp only [FlatVecSliceOwn, List.length_nil, DropSliceReady]; exact bupd_intro _
  | basePtr, _ :: rest => by
    dsimp only [FlatVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Spqr.ProtoDropBase.flatVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (flatVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem byteVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (basePtr : BitVec 64) (vecs : List (List (BitVec 8))),
      SpqrByteVecSliceOwn m.Block basePtr .full vecs ⊢
        |==> DropSliceReady m.Block 1 basePtr vecs.length
  | _, [] => by
    dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_nil, DropSliceReady]
    exact bupd_intro _
  | basePtr, _ :: rest => by
    dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Spqr.ProtoDropBase.byteVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (byteVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem bvec5_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 v4 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3 ∗
      SpqrByteVecOwn m.Block (p + 96#64) .full v4) ⊢ |==> DropSliceReady m.Block 1 p 5 := by
  rw [dropSliceReady_eq_spqr]; exact LibsignalBinary.Proofs.Spqr.ProtoDropStates.bvec5_to_slice m p v0 v1 v2 v3 v4

/-- Unpack `DropSlotReady` into its explicit existential form for IPM destructuring. -/
theorem dropSlotReady_open (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (slotPtr : BitVec 64) :
    DropSlotReady block elemSize slotPtr ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
        ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) :=
  Entails.rfl

/-- Modus ponens cut helper for structuring linear V2 IPM slot-drop steps. -/
theorem ipm_cut_step (K G : SepProp) : ((K -∗ G) ∗ K) ⊢ G := by
  iStart as [hfg hk]; iApply hfg; iExact hk

/-- Unpack a non-empty `DropSliceReady` head slot and tail for IPM destructuring. -/
theorem dropSliceReady_cons (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) (rem : Nat) :
    DropSliceReady block elemSize slotPtr (rem + 1) ⊢
      DropSlotReady block elemSize slotPtr ∗ DropSliceReady block elemSize (slotPtr + 24#64) rem :=
  Entails.rfl

/-- Offset-rewritten variant of `dropSliceReady_cons` for normalized `base + k` slot pointers. -/
theorem dropSliceReady_cons_at {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    (p p' : BitVec 64) (n : Nat) (hp' : p' = p + 24#64 := by bv_omega) :
    DropSliceReady block elemSize p (n + 1) ⊢
      (DropSlotReady block elemSize p ∗ DropSliceReady block elemSize p' n) := by
  subst hp'; exact dropSliceReady_cons block elemSize p n

/-- Reclaim a 24-byte Rust `Vec` header (`[cap, ptr, len]`) to `ptsToUninit p 24`. -/
theorem vecHdr24_to_uninit (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]
  iMod (ptsToU64_to_uninit p w0) with [h0] as hu0
  iMod (ptsToU64_to_uninit (p + 8#64) w1) with [h1] as hu1
  iMod (ptsToU64_to_uninit (p + 16#64) w2) with [h2] as hu2
  iDestruct (ptsToUninit_merge (addr := p) (m := 8) (n := 8)) with [hu0 hu1] as hu16
  iDestruct (ptsToUninit_merge (addr := p) (m := 16) (n := 8)) with [hu16 hu2] as hu24
  iModIntro; iExact hu24

/-- Offset-normalized variant of `vecHdr24_to_uninit` for `base + off`, `base + (off + 8)`, `base + (off + 16)`. -/
theorem vecHdr24_to_uninit_off (base : BitVec 64) (off : Nat) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w0 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full w1 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full w2) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 24 := by
  have h8 : base + BitVec.ofNat 64 (off + 8) = (base + BitVec.ofNat 64 off) + 8#64 := by bv_omega
  have h16 : base + BitVec.ofNat 64 (off + 16) = (base + BitVec.ofNat 64 off) + 16#64 := by bv_omega
  rw [h8, h16]; exact vecHdr24_to_uninit (base + BitVec.ofNat 64 off) w0 w1 w2

theorem pair_u32_pad4_to_uninit8 (ptr : BitVec 64) (w : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.pair_u32_pad4_to_uninit8 ptr w pad hpad

/-- Reclaim a niche-encoded `None` slot (`vecNoneNicheWord` + `tail`) into `ptsToUninit p sz`. -/
theorem niche_to_uninit (p : BitVec 64) (sz tlen : Nat) (ht : 8 + tlen = sz)
    (tail : List (BitVec 8)) (hl : tail.length = tlen) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p sz := by
  iStart as [h0 h1]
  iMod (ptsToU64_to_uninit p vecNoneNicheWord) with [h0] as hu0
  iMod (ptsTo_reclaim_len tlen hl) with [h1] as hu1
  iDestruct (ptsToUninit_merge (addr := p) (m := 8) (n := tlen)) with [hu0 hu1] as huAll
  rw [ht]; iModIntro; iExact huAll

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.cap_ofNat64_eq_zero_iff hcap

theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h1
  change (cap + 1) % 2 ^ 64 = 0 at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.ofNat64_sub_one h1 hn

theorem bv_cap_mul2 {cap : Nat} (h : cap * 2 < 2 ^ 63) :
    BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (cap * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 < 2 ^ 64),
    show (2 : Nat) ^ 1 = 2 by decide]

theorem bv_cap_mul24 {cap : Nat} (h : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3 = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : cap < 2 ^ 64 := by omega
  have h2 : cap * 2 < 2 ^ 64 := by omega
  have h3 : cap + cap * 2 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1, show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : cap * 24 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_cap_mul112 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : cap < 2 ^ 64 := by omega
  have h2 : cap * 128 < 2 ^ 64 := by omega
  have h3 : cap * 16 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1, show (2 : Nat) ^ 7 = 128 by decide, show (2 : Nat) ^ 4 = 16 by decide,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : cap * 112 < 2 ^ 64)]
  omega

/-! ## 3. Shared V2 Drop-Glue Macros -/

-- Lift a `dropGlueFixedSpec` `AbiCallOk` goal to a V2 IPM block goal and unpack `x0 = ptr`.
set_option hygiene false in
macro "wp_drop_glue_start " atom:ident "," cfg:ident "," hints:ident "," ir:ident ","
    sz:term "," ownP:term "," sn:term "," mcs:term "," hdec:ident : tactic =>
  `(tactic| (
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl :=
      Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
    refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
      $atom $cfg $hints $ir
      (dropGlueCallSpec m.Heap ptr $sz $ownP physAvail slotsAvail $sn)
      $mcs hcode (atomVeneers_of_placement $atom hpl) $hdec ?_
      (hstack := by
        dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, $hints:ident]; try omega)
      (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
    v2_start as [#hctx hpre]
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iDestruct hpre as [%hx0 [hown hheap]]
    subst a0))

-- Non-tail V2 call to `__rust_dealloc(bufV, reqV, _)` consuming `[hbu hblk hheap]`.
set_option hygiene false in
macro "wp_dealloc_call " bufV:term "," reqV:term : tactic =>
  `(tactic| (
    iDestruct (dealloc_no_refund_fnSpecAt m $bufV $reqV physAvail slotsAvail deallocSN hdealloc)
      with [#hctx] as #hfree
    wp_call (freeBlockNoRefundCallSpec m.Heap m.Block $bufV $reqV physAvail slotsAvail deallocSN)
    try (dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c]; omega)
    dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbu hblk hheap]
    · iFrame!
    iIntros hheap; iClear hfree))

-- Tail V2 call to `__rust_dealloc(bufV, reqV, _)` consuming `[hbu hblk hheap]`.
set_option hygiene false in
macro "wp_dealloc_tail " bufV:term "," reqV:term "," hintsId:ident "," irId:ident : tactic =>
  `(tactic| (
    iDestruct (dealloc_no_refund_fnSpecAt m $bufV $reqV physAvail slotsAvail deallocSN hdealloc)
      with [#hctx] as #hfree
    wp_tail_call
      (freeBlockNoRefundCallSpec m.Heap m.Block $bufV $reqV physAvail slotsAvail deallocSN)
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c, $hintsId:ident]; omega
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64, $irId:ident]
      iSplitL [hbu hblk hheap]
      · iFrame!
      · iSplitL []
        · iFrame!
        · iIntros %_rv hheap; iModIntro; iFrame!))

-- Finish an already-opened `DropSlotReady` (`hcap hbuf hlen htail`) and jump to `hk_slot`.
set_option hygiene false in
macro "wp_finish_slot " reqExpr:term "," capV:ident "," bufV:ident ","
    hcapV:ident "," callPre:tactic "," hdrZero:tactic "," hdrPos:tactic : tactic =>
  `(tactic| (
    wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff $hcapV).mp hcbz with rfl
      $hdrZero
      iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    · have hc_ne : $capV ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc_ne, ↓reduceIte]; try simp only [Nat.mul_one]
      iDestruct htail as [hbu hblk]
      wp_steps; $callPre
      wp_dealloc_call $bufV, $reqExpr
      $hdrPos
      wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!))

-- Linear cut step dropping a `DropSlotReady` at `slotAddr` into `[$huOut hheap]` at `joinGoal`.
set_option hygiene false in
macro "wp_drop_slot_gen " hslot:ident "," elemSz:term "," reqExpr:term "," slotAddr:term ","
    huOut:ipat "," joinGoal:term "," preNorm:tactic "," callPre:tactic ","
    hdrZero:tactic "," hdrPos:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step
      ((ptsToUninit $slotAddr 24 ∗ m.Heap physAvail slotsAvail) -∗ $joinGoal) _)
    iSplitL [$hslot hheap]
    · iIntros hk_slot
      iRename $hslot to hslot_cur
      iDestruct (dropSlotReady_open m.Block $elemSz $slotAddr) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; $preNorm
      wp_finish_slot $reqExpr, cap_s, buf_s, hcap63, $callPre, $hdrZero, $hdrPos
    iIntros [$huOut hheap]))

-- Standard `elemSz = 1` slot drop at arbitrary `slotAddr` with optional `preNorm` / `callNorm`.
set_option hygiene false in
macro "wp_drop_slot1 " hslot:ident "," slotAddr:term "," huOut:ipat "," joinGoal:term ","
    preNorm:tactic "," callNorm:tactic : tactic =>
  `(tactic| (
    wp_drop_slot_gen $hslot, 1, cap_s, $slotAddr, $huOut, $joinGoal, $preNorm, $callNorm,
      (try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
       iMod (vecHdr24_to_uninit $slotAddr 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
      (try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
       iMod (vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 cap_s) buf_s len_s)
         with [hcap hbuf hlen] as hu_s)))

-- Terminal slot drop (`cbz` → `wp_ret` vs non-zero → `wp_dealloc_tail`).
set_option hygiene false in
macro "wp_drop_last_slot " hslot:ident "," elemSz:term "," slotAddr:term "," reqExpr:term ","
    callPre:tactic "," hdrZero:tactic "," hdrPos:tactic "," mergeTac:tactic ","
    hintsId:ident "," irId:ident : tactic =>
  `(tactic| (
    iRename $hslot to hslot_last
    iDestruct (dropSlotReady_open m.Block $elemSz $slotAddr) with [hslot_last] as
      ⟨%cap_l, %buf_l, %len_l, [%hp_l [hcap [hbuf [hlen htail]]]]⟩
    rcases hp_l with ⟨_h24, hcap_l, hr_l, hne_l⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch hcbz_l
    · rcases (cap_ofNat64_eq_zero_iff hcap_l).mp hcbz_l with rfl
      $hdrZero
      iClear htail
      $mergeTac
      wp_steps; wp_ret
    · have hc_l : cap_l ≠ 0 := by rintro rfl; simp at hcbz_l
      simp only [hc_l, ↓reduceIte]; try simp only [Nat.mul_one]
      iDestruct htail as [hbu hblk]
      wp_steps; $callPre
      $hdrPos
      $mergeTac
      wp_dealloc_tail buf_l, $reqExpr, $hintsId, $irId))

-- Niche `Option::None` arm: check `vecNoneNicheWord`, reclaim to `ptsToUninit`, and finish.
set_option hygiene false in
macro "wp_drop_opt_none " hown:ident "," ownDef:ident "," addr:term "," sz:term "," tlen:term ","
    preTac:tactic "," finishTac:tactic : tactic =>
  `(tactic| (
    dsimp only [$ownDef:ident]
    iDestruct $hown as ⟨%ntail, [%np [nw ntailH]]⟩
    rcases np with ⟨_, ntlen⟩
    dsimp only [ptsToU64]
    wp_steps; $preTac
    wp_branch hneq
    · try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      iMod (niche_to_uninit $addr $sz $tlen rfl ntail ntlen) with [nw ntailH] as huNone
      $finishTac
    · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at hneq
      simp at hneq))

end LibsignalBinary.Proofs.Cli.SpqrSendDropBase
