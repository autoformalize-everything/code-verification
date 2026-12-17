/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.WireV2Defs
import ProofLib
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import GeneratedLean.VDec.WireBytesPromotableOddCloneDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenCloneDecomp
import GeneratedLean.VDec.WireBytesShallowCloneVecDecomp
import GeneratedLean.VDec.WireBytesPromotableOddToVecDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenToVecDecomp
import GeneratedLean.VDec.WireBytesSharedToVecImplDecomp
import GeneratedLean.VDec.WireBytesPromotableOddToMutDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenToMutDecomp
import GeneratedLean.VDec.WireBytesSharedToMutImplDecomp

/-!
# `bytes` Promotable `clone`, `to_vec`, and `to_mut` Proofs (`Wire.BytesPromotableCow`)

Proves the 12 promotable clone / conversion contracts of `WireBytesContracts` (`LibsignalBinary`)
via ProofLib V2 (`wp_steps` / `wp_call` / `wp_tail_call` / `liftFn_abi_liveVen`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesPromotableCow

open Arm64 (USER_VA_LIMIT leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  promotableOddCloneSym promotableEvenCloneSym promotableOddToVecSym promotableEvenToVecSym
  promotableOddToMutSym promotableEvenToMutSym ldadd8RelaxSym cas8AcqRelSym
  WireBytesPlacement WireBytesLoadedCtx bytesMutInlineData
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  promotableCloneArcSpec promotableCloneInlineSpec
  promotableToVecInlineSpec promotableToVecArcUniqueSpec
  promotableToMutInlineSpec promotableToMutArcUniqueSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  getLsbD_63_false_of_lt add_sub_cancel_off bv_add_ofNat_eq bv_add_no_carry_of_lt64 shared_plus16_mod8
)
open LibsignalBinary.Proofs.Wire.WireV2Defs (
  abiC abiSret fnSpecAt_ldadd fnSpecAt_cas liftFn_abi_liveVen
  argsMatch_c4 argsMatch_c6 argsMatch_sret3
  liveVen_of_eq liveVen_nil liveVen_cons
  isAligned_X64_of_mod8 ptsToU64_triple_to_uninit24 inline_data_zero_off_eq inline_data_off_eq
  ldadd8CallSpec cas8CallSpec
)
open GeneratedLean.VDec.WireBytesPromotableOddCloneDecomp (
  wireBytesPromotableOddCloneMachCFG wireBytesPromotableOddCloneHints
  wireBytesPromotableOddCloneIR wireBytesPromotableOddClone_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenCloneDecomp (
  wireBytesPromotableEvenCloneMachCFG wireBytesPromotableEvenCloneHints
  wireBytesPromotableEvenCloneIR wireBytesPromotableEvenClone_decompiled
)
open GeneratedLean.VDec.WireBytesShallowCloneVecDecomp (
  wireBytesShallowCloneVecMachCFG wireBytesShallowCloneVecHints
  wireBytesShallowCloneVecIR wireBytesShallowCloneVec_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableOddToVecDecomp (
  wireBytesPromotableOddToVecMachCFG wireBytesPromotableOddToVecHints
  wireBytesPromotableOddToVecIR wireBytesPromotableOddToVec_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenToVecDecomp (
  wireBytesPromotableEvenToVecMachCFG wireBytesPromotableEvenToVecHints
  wireBytesPromotableEvenToVecIR wireBytesPromotableEvenToVec_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToVecImplDecomp (
  wireBytesSharedToVecImplMachCFG wireBytesSharedToVecImplHints
  wireBytesSharedToVecImplIR wireBytesSharedToVecImpl_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableOddToMutDecomp (
  wireBytesPromotableOddToMutMachCFG wireBytesPromotableOddToMutHints
  wireBytesPromotableOddToMutIR wireBytesPromotableOddToMut_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenToMutDecomp (
  wireBytesPromotableEvenToMutMachCFG wireBytesPromotableEvenToMutHints
  wireBytesPromotableEvenToMutIR wireBytesPromotableEvenToMut_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToMutImplDecomp (
  wireBytesSharedToMutImplMachCFG wireBytesSharedToMutImplHints
  wireBytesSharedToMutImplIR wireBytesSharedToMutImpl_decompiled
)

/-! ## 1. Pure Slice, BitVector & Pair-Load Helpers -/

theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have h : BitVec.ofNat 64 x.toNat = x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  rw [← h]; exact getLsbD_63_false_of_lt hx

theorem readSlice_pair64_w0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  unfold AtomSep.Pure.readSlice; simp only [List.drop_zero]
  rw [List.take_of_length_le (l := leBytes64 a ++ leBytes64 b) (by simp)]
  exact AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

theorem readSlice_pair64_w8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  unfold AtomSep.Pure.readSlice; simp only [List.drop_zero]
  rw [List.take_of_length_le (l := leBytes64 a ++ leBytes64 b) (by simp),
      AtomSep.word64OfBytesLE_append_leBytes64_eight]
  exact AtomSep.word64OfBytesLE_leBytes64 b

theorem writeSlice_zero_readSlice_eq (bufBs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bufBs.length) :
    AtomSep.Pure.writeSlice bufBs 0 (AtomSep.Pure.readSlice bufBs off len) =
      (bufBs.drop off).take len ++ bufBs.drop len := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  have hlen : ((bufBs.drop off).take len).length = len := by simp [List.length_take]; omega
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hlen]

private theorem lsr59_zero_of_lt {off : Nat} (hoff : off < 2 ^ 59) :
    (BitVec.ofNat 64 off) >>> 59 = 0#64 :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)

private theorem add_ofNat_ne_self_of_pos_lt {base : BitVec 64} {off : Nat}
    (hpos : 0 < off) (hlt : off < 2 ^ 64) : base + BitVec.ofNat 64 off ≠ base := by
  intro heq
  have h0 : BitVec.ofNat 64 off = 0#64 := by
    simpa [BitVec.add_comm base, BitVec.add_sub_cancel] using congrArg (· - base) heq
  have htn : (BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at htn; omega

theorem bv_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm b d, ← bv_add_ofNat_eq d b, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem bv_not_lt_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega

private theorem csel_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = true then 0#64
      else BitVec.ofNat 64 a - BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [decide_eq_false (bv_not_lt_of_le hle ha)]; exact bv_sub_ofNat_eq hle ha

/-! ## 2. `promotable_{odd,even}_clone` (`KIND_ARC` & `shallow_clone_vec` `KIND_VEC`) -/

private theorem oddClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableOddCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom.id off = none :=
  liveVen [0x2c, 0x78] [hpl.ven_odd_clone_ldadd, hpl.ven_odd_clone_shallow]

private theorem evenClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableEvenCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom.id off = none :=
  liveVen [0x2c, 0x78] [hpl.ven_even_clone_ldadd, hpl.ven_even_clone_shallow]

set_option hygiene false in
local macro "promotable_clone_arc_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData
    let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
    have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_relax") ldSpec := fnSpecAt_ldadd hldadd
    refine liftFn_abi_liveVen _ $cfg $hints $ir spec (abiSret 3 spec) 0 hcode ($lv hpl) $decomp
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableCloneArcSpec, $hL, abiSret, CallSig.sret])
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableCloneArcSpec, BytesValOwn, $irL]
    iIntros [#hctx [[hpre [hlse [hdata [hrc hsret]]]] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩
    subst hx0 hx1 hx2 hx8
    have _ := isAligned_X64_of_mod8 hdal; have hal16 := shared_plus16_mod8 hshal hshbnd
    have href_b63 := getLsbD_63_false_of_toNat_lt href63
    iDestruct (hldV2) with [#hctx] as #hldC; dsimp only [ptsToU64]
    wp_steps; wp_branch hbr_b0; · bv_bit_absurd hbit0 hbr_b0
    wp_steps; v2_call_ldadd ldSpec, hlse hrc, hal16, rv hlse' hrc'
    wp_steps; wp_branch hbr63; · bv_bit_absurd href_b63 hbr63
    wp_steps
    rw [show ($cfg).symSigs[2]? = some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]; wp_steps; wp_ret)

promotable_clone_arc_thm promotable_odd_clone_arc_holds promotableOddCloneSym sym_promotable_odd_clone
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom wireBytesPromotableOddCloneMachCFG
  wireBytesPromotableOddCloneHints wireBytesPromotableOddCloneIR wireBytesPromotableOddClone_decompiled oddClone_liveVen

promotable_clone_arc_thm promotable_even_clone_arc_holds promotableEvenCloneSym sym_promotable_even_clone
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom wireBytesPromotableEvenCloneMachCFG
  wireBytesPromotableEvenCloneHints wireBytesPromotableEvenCloneIR wireBytesPromotableEvenClone_decompiled evenClone_liveVen

private def shallowCloneVecSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let cap := off + len
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = dataVal ∧
      rb.x3 = origPtr ∧ rb.x4 = ptr ∧ rb.x5 = BitVec.ofNat 64 len ∧
      dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ ptr = origPtr + BitVec.ofNat 64 off ∧
      origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr .full dataVal ∗
    ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := off + len
    ∃ₛ sharedPtr : BitVec 64,
      ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
        sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr .full sharedPtr ∗
      BytesSharedHeaderOwn sharedPtr origPtr (BitVec.ofNat 64 cap) 2#64 ∗ block sharedPtr 24 ∗
      BytesValOwn sretPtr (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
        ptr (BitVec.ofNat 64 len) sharedPtr ∗
      heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)

private def shallowCloneVecDead : List Nat := [4, 5]

private theorem shallow_clone_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id) ctx
      (shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let casSpec := cas8CallSpec lseAddr dqLse lseFlag dataVal
  have hshimV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym) (abiC 0 0 rustNoAllocShimSpec) := fnSpecAt_c 0 0 hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym) (abiC 2 1 allocSpec) := fnSpecAt_c 2 1 halloc
  have hcasV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq_rel") casSpec := fnSpecAt_cas hcas
  refine liftFn_abi_liveVen _ (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead)
    wireBytesShallowCloneVecHints (wireBytesShallowCloneVecIR.markDeadBlocks shallowCloneVecDead)
    spec (abiC 6 0 spec) allocStackNeed hcode
    (liveVen [0x30, 0x3c, 0x6c] [hpl.ven_shallow_shim, hpl.ven_shallow_alloc, hpl.ven_shallow_cas])
    (VDec.Lift.checkFnDecompiled_markDeadBlocks shallowCloneVecDead wireBytesShallowCloneVec_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, shallowCloneVecSpec, wireBytesShallowCloneVecHints, abiC, CallSig.c])
  intro ab args _ hmatch; obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := argsMatch_c6 hmatch
  v2_dsimp [spec, shallowCloneVecSpec, BytesSharedHeaderOwn, BytesValOwn, wireBytesShallowCloneVecIR]
  iIntros [#hctx [[hpre [hlse [hdata [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hdal, hdbnd, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx3 hx4 hx5 hptr
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC; iDestruct (hcasV2) with [#hctx] as #hcasC
  wp_steps; v2_call_shim; wp_steps
  v2_call_alloc allocSpec, hheap, (exact ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩),
    sharedPtr hsh_nz hsh_al hsh_va hsh_64 hu24 hblk hheap'
  rw [show (BitVec.zeroExtend 64 0x18#32).toNat = 24 from rfl] at hsh_va hsh_64 ⊢
  wp_steps; wp_branch hbr_null; · exfalso; exact hsh_nz (beq_iff_eq.mp hbr_null)
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  wp_steps; wp_branch hbr_ovf
  · exfalso; rw [add_sub_cancel_off a3 off] at hbr_ovf; simp at hbr_ovf; omega
  rw [add_sub_cancel_off a3 off, bv_add_ofNat_eq off len]; wp_steps
  v2_call_cas casSpec, hlse hdata, hdal, rv hlse' hdata'
  simp only [beq_self_eq_true, ↓reduceIte]; wp_steps; wp_branch hbr_ne; · exfalso; simp at hbr_ne
  wp_steps
  rw [show (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead).symSigs[5]? =
      some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
  dsimp only; rw [BitVec.add_zero]; wp_steps; wp_ret
  rw [show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
  iExists sharedPtr; iSplit; · exact ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
  iFrame!

set_option hygiene false in
local macro "promotable_clone_inline_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident isEven:term:max origFn:term:max : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr dataVal ptr sretPtr : BitVec 64) (off len physAvail slotsAvail allocStackNeed : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
      (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
      (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableCloneInlineSpec $isEven pl heap block lseAddr dqLse lseFlag
          dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableCloneInlineSpec $isEven pl heap block lseAddr dqLse lseFlag
      dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed
    let shSpec := shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
      sretPtr dataPtr dataVal ($origFn dataVal) ptr off len physAvail slotsAvail allocStackNeed
    have hshV2 : ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId) (abiC 6 0 shSpec) :=
      fnSpecAt_c 6 0 (shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag sretPtr dataPtr dataVal
        ($origFn dataVal) ptr off len physAvail slotsAvail allocStackNeed hpl hctx hshim halloc hcas)
    refine liftFn_abi_liveVen _ $cfg $hints $ir spec (abiSret 3 spec) (32 + allocStackNeed) hcode ($lv hpl) $decomp
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableCloneInlineSpec, $hL, abiSret, CallSig.sret]; omega)
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableCloneInlineSpec, $irL]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    try simp only [↓reduceIte]
    iIntros [#hctx [[hpre [hlse [hdata [hsret hheap]]]] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
    subst hx0 hx1 hx2 hx8 hptr
    have _ := isAligned_X64_of_mod8 hdal; iDestruct (hshV2) with [#hctx] as #hshC
    dsimp only [ptsToU64]; wp_steps; wp_branch hbr_b0
    · wp_steps
      wp_tail_call (abiC 6 0 shSpec)
      · dsimp only [shSpec, shallowCloneVecSpec, abiC, CallSig.c, $hL]; omega
      v2_call_dsimp [shSpec, shallowCloneVecSpec]
      iSplitL [hlse hdata hsret hheap]
      · iSplit
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdal, hdbnd, rfl, horig_bnd, hcap64, hsret32, hphys, hslots⟩
        · dsimp only [ptsToU64]; iFrame
      iIntros %_ret hpost; iFrame
    · bv_bit_absurd hbit0 hbr_b0)

promotable_clone_inline_thm promotable_odd_clone_inline_holds promotableOddCloneSym sym_promotable_odd_clone
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom wireBytesPromotableOddCloneMachCFG
  wireBytesPromotableOddCloneHints wireBytesPromotableOddCloneIR wireBytesPromotableOddClone_decompiled
  oddClone_liveVen false (fun x => x)

promotable_clone_inline_thm promotable_even_clone_inline_holds promotableEvenCloneSym sym_promotable_even_clone
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom wireBytesPromotableEvenCloneMachCFG
  wireBytesPromotableEvenCloneHints wireBytesPromotableEvenCloneIR wireBytesPromotableEvenClone_decompiled
  evenClone_liveVen true (fun x => x &&& 0xfffffffffffffffe#64)

/-! ## 3. `promotable_{odd,even}_to_vec` (`KIND_VEC` & Unique `KIND_ARC`) -/

private theorem oddToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableOddToVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom.id off = none :=
  liveVen [0x3c, 0x58] [hpl.ven_odd_to_vec_shared, hpl.ven_odd_to_vec_memmove]

private theorem evenToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableEvenToVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom.id off = none :=
  liveVen [0x38, 0x58] [hpl.ven_even_to_vec_shared, hpl.ven_even_to_vec_memmove]

set_option hygiene false in
local macro "promotable_to_vec_inline_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident isEven:term:max origFn:term:max : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec ($origFn dataVal) bufBs 0 off)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableToVecInlineSpec $isEven dataVal ptr sretPtr bufBs off len) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableToVecInlineSpec $isEven dataVal ptr sretPtr bufBs off len
    have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
        (abiC 3 1 (memmoveInBufSpec ($origFn dataVal) bufBs 0 off)) := fnSpecAt_c 3 1 hmemmove
    refine liftFn_abi_liveVen _ $cfg $hints $ir spec (abiSret 3 spec) 0 hcode ($lv hpl) $decomp
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableToVecInlineSpec, $hL, abiSret, CallSig.sret])
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableToVecInlineSpec, VecU8HeaderOwn, $irL]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    try simp only [↓reduceIte]
    iIntros [#hctx [[hpre [hbuf hsret]] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩
    subst hx0 hx1 hx2 hx8 hptr
    have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
    iDestruct (hmvV2) with [#hctx] as #hmvC
    wp_steps; wp_branch hbr_b0
    · wp_steps; wp_branch hbr_ovf
      · exfalso; rw [add_sub_cancel_off ($origFn a0) off] at hbr_ovf; simp at hbr_ovf; omega
      rw [add_sub_cancel_off ($origFn a0) off, bv_add_ofNat_eq off len]; wp_steps
      wp_call (abiC 3 1 (memmoveInBufSpec ($origFn a0) bufBs 0 off))
      v2_call_dsimp [memmoveInBufSpec]
      iSplitL [hbuf]
      · iSplit; · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
        · iExact hbuf
      iIntros %_mv hbuf'
      rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
      wp_steps; wp_ret
    · bv_bit_absurd hbit0 hbr_b0)

promotable_to_vec_inline_thm promotable_odd_to_vec_inline_holds promotableOddToVecSym sym_promotable_odd_to_vec
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom wireBytesPromotableOddToVecMachCFG
  wireBytesPromotableOddToVecHints wireBytesPromotableOddToVecIR wireBytesPromotableOddToVec_decompiled
  oddToVec_liveVen false (fun x => x)

promotable_to_vec_inline_thm promotable_even_to_vec_inline_holds promotableEvenToVecSym sym_promotable_even_to_vec
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom wireBytesPromotableEvenToVecMachCFG
  wireBytesPromotableEvenToVecHints wireBytesPromotableEvenToVecIR wireBytesPromotableEvenToVec_decompiled
  evenToVec_liveVen true (fun x => x &&& 0xfffffffffffffffe#64)

@[expose] def sharedToVecImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗ ptsTo bufPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsTo bufPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToVecUniqueDead : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

theorem shared_to_vec_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
  let casSpec := cas8CallSpec lseAddr dqLse lseFlag 1#64
  let dSpec := freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed
  have hcasV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq_rel") casSpec := fnSpecAt_cas hcas
  have hdV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym) (abiC 3 0 dSpec) := fnSpecAt_c 3 0 hdealloc
  have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove") (abiC 3 1 (memmoveInBufSpec bufPtr bufBs 0 off)) :=
    fnSpecAt_c 3 1 hmemmove
  refine liftFn_abi_liveVen _ (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecUniqueDead)
    wireBytesSharedToVecImplHints (wireBytesSharedToVecImplIR.markDeadBlocks sharedToVecUniqueDead)
    spec (abiC 4 0 spec) freeStackNeed hcode
    (liveVen [0x34, 0x50, 0x60] [hpl.ven_shared_to_vec_cas, hpl.ven_shared_to_vec_dealloc1, hpl.ven_shared_to_vec_memmove])
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToVecUniqueDead wireBytesSharedToVecImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToVecImplUniqueSpec, wireBytesSharedToVecImplHints, abiC, CallSig.c])
  intro ab args _ hmatch; obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  v2_dsimp [spec, sharedToVecImplUniqueSpec, BytesSharedHeaderOwn, VecU8HeaderOwn, wireBytesSharedToVecImplIR]
  iIntros [#hctx [[hpre [hlse [[hbuf [hcap hrc]] [hblk [hmem [hsret hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx3 hptr
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hcasV2) with [#hctx] as #hcasC
  iDestruct (hdV2) with [#hctx] as #hdC; iDestruct (hmvV2) with [#hctx] as #hmvC
  wp_steps; v2_call_cas casSpec, hlse hrc, hal16, rv hlse' hrc'
  simp only [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl, beq_self_eq_true, ↓reduceIte]
  wp_steps; wp_branch hbr_ne; · exfalso; simp at hbr_ne
  dsimp only [ptsToU64]; wp_steps; iCombine hcap hrc' as hcap_rc; iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a1 bufPtr (BitVec.ofNat 64 bufBs.length) 0#64) with [hhdr] as hush
  v2_call_dealloc dSpec, hush hblk hheap, hsh_nz, hheap'
  wp_steps; wp_call (abiC 3 1 (memmoveInBufSpec bufPtr bufBs 0 off)); v2_call_dsimp [memmoveInBufSpec]
  iSplitL [hmem]
  · iSplit; · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, hle, by omega, hbuf_bnd⟩
    · iExact hmem
  iIntros %_mv hmem'; rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
  wp_steps; wp_ret

set_option hygiene false in
local macro "promotable_to_vec_arc_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
      (off len physAvail slotsAvail freeStackNeed : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
      (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
      (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
          sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
      sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed
    let implSpec := sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
      sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    have himplV2 : ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId) (abiC 4 0 implSpec) :=
      fnSpecAt_c 4 0 (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed hpl hctx hcas hdealloc hmemmove)
    refine liftFn_abi_liveVen _ $cfg $hints $ir spec (abiSret 3 spec) (32 + freeStackNeed) hcode ($lv hpl) $decomp
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableToVecArcUniqueSpec, $hL, abiSret, CallSig.sret]; omega)
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableToVecArcUniqueSpec, $irL]
    iIntros [#hctx [[hpre [hlse [hhdr [hblk [hmem [hsret hheap]]]]]] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
    subst hx0 hx1 hx2 hx8 hptr
    iDestruct (himplV2) with [#hctx] as #himplC
    wp_steps; wp_branch hbr_b0; · bv_bit_absurd hbit0 hbr_b0
    wp_steps
    wp_tail_call (abiC 4 0 implSpec)
    · dsimp only [implSpec, sharedToVecImplUniqueSpec, abiC, CallSig.c, $hL]; omega
    v2_call_dsimp [implSpec, sharedToVecImplUniqueSpec]
    iSplitL [hlse hhdr hblk hmem hsret hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hle, hcap63, hbuf_bnd, hsret24⟩
      · iFrame
    iIntros %_ret hpost; iFrame)

promotable_to_vec_arc_thm promotable_odd_to_vec_arc_unique_holds promotableOddToVecSym sym_promotable_odd_to_vec
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom wireBytesPromotableOddToVecMachCFG
  wireBytesPromotableOddToVecHints wireBytesPromotableOddToVecIR wireBytesPromotableOddToVec_decompiled oddToVec_liveVen

promotable_to_vec_arc_thm promotable_even_to_vec_arc_unique_holds promotableEvenToVecSym sym_promotable_even_to_vec
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom wireBytesPromotableEvenToVecMachCFG
  wireBytesPromotableEvenToVecHints wireBytesPromotableEvenToVecIR wireBytesPromotableEvenToVec_decompiled evenToVec_liveVen

/-! ## 4. `promotable_{odd,even}_to_mut` (`KIND_VEC` & Unique `KIND_ARC`) -/

private def promotableToMutDead : List Nat := [7, 8]

private theorem oddToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesPromotableOddToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom.id off = none :=
  liveVen [0x40] [hpl.ven_odd_to_mut_shared]

private theorem evenToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesPromotableEvenToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom.id off = none :=
  liveVen [0x3c] [hpl.ven_even_to_mut_shared]

set_option hygiene false in
local macro "promotable_to_mut_inline_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident isEven:term:max origFn:term:max : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableToMutInlineSpec $isEven dataVal ptr sretPtr off len) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableToMutInlineSpec $isEven dataVal ptr sretPtr off len
    refine liftFn_abi_liveVen _ (($cfg).markDeadBlocks promotableToMutDead) $hints
      (($ir).markDeadBlocks promotableToMutDead) spec (abiSret 3 spec) 0 hcode ($lv hpl)
      (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead $decomp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableToMutInlineSpec, $hL, abiSret, CallSig.sret])
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableToMutInlineSpec, BytesMutValOwn, $irL]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    try simp only [↓reduceIte]
    iIntros [#hctx [[hpre hsret] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩
    subst hx0 hx1 hx2 hx8 hptr
    have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
    wp_steps; wp_branch hbr_b0
    · wp_steps; wp_branch hbr_ovf
      · exfalso; rw [add_sub_cancel_off ($origFn a0) off] at hbr_ovf; simp at hbr_ovf; omega
      rw [add_sub_cancel_off ($origFn a0) off, bv_add_ofNat_eq off len]; wp_steps
      by_cases hoff0 : off = 0
      · subst hoff0; simp only [Nat.zero_add] at *
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        wp_branch hbr_eq
        · wp_steps; wp_jump; wp_steps; wp_ret
          rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
              show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
              show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
          simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_off_eq]; iFrame!
        · exfalso; simp at hbr_eq
      · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := $origFn a0) (Nat.pos_of_ne_zero hoff0) (by omega)
        have hlsr59 := lsr59_zero_of_lt hoff59
        wp_branch hbr_eq; · exfalso; simp at hbr_eq; exact hne_ptr (by rw [hbr_eq, BitVec.add_zero])
        wp_steps; wp_branch hbr_lsr; · exfalso; rw [hlsr59] at hbr_lsr; simp at hbr_lsr
        wp_steps; wp_jump; wp_steps; wp_jump; wp_steps; wp_ret
        rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
            show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
            show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
        simp only [AtomSep.conditionHolds_CC_subPState,
          csel_sub_of_le (a := off + len) (b := off) (by omega) hcap64,
          Nat.add_sub_cancel_left, inline_data_off_eq]; iFrame!
    · bv_bit_absurd hbit0 hbr_b0)

promotable_to_mut_inline_thm promotable_odd_to_mut_inline_holds promotableOddToMutSym sym_promotable_odd_to_mut
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom wireBytesPromotableOddToMutMachCFG
  wireBytesPromotableOddToMutHints wireBytesPromotableOddToMutIR wireBytesPromotableOddToMut_decompiled
  oddToMut_liveVen false (fun x => x)

promotable_to_mut_inline_thm promotable_even_to_mut_inline_holds promotableEvenToMutSym sym_promotable_even_to_mut
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom wireBytesPromotableEvenToMutMachCFG
  wireBytesPromotableEvenToMutHints wireBytesPromotableEvenToMutIR wireBytesPromotableEvenToMut_decompiled
  evenToMut_liveVen true (fun x => x &&& 0xfffffffffffffffe#64)

@[expose] def sharedToMutImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToMutUniqueDead : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem shared_to_mut_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
        off len cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
  let dSpec := freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed
  have hdV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym) (abiC 3 0 dSpec) := fnSpecAt_c 3 0 hdealloc
  refine liftFn_abi_liveVen _ (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutUniqueDead)
    wireBytesSharedToMutImplHints (wireBytesSharedToMutImplIR.markDeadBlocks sharedToMutUniqueDead)
    spec (abiC 4 0 spec) freeStackNeed hcode (liveVen [0x48] [hpl.ven_shared_to_mut_dealloc1])
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToMutUniqueDead wireBytesSharedToMutImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToMutImplUniqueSpec, wireBytesSharedToMutImplHints, abiC, CallSig.c])
  intro ab args _ hmatch; obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  v2_dsimp [spec, sharedToMutImplUniqueSpec, BytesSharedHeaderOwn, BytesMutValOwn, wireBytesSharedToMutImplIR]
  iIntros [#hctx [[hpre [[hbuf [hcap hrc]] [hblk [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx3 hptr
  have hal16 := shared_plus16_mod8 hshal hshbnd; have _ := isAligned_X64_of_mod8 hal16
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  iDestruct (hdV2) with [#hctx] as #hdC; dsimp only [ptsToU64]
  wp_steps; wp_branch hbr_ne; · exfalso; simp at hbr_ne
  wp_steps; iCombine hcap hrc as hcap_rc; iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a1 bufPtr (BitVec.ofNat 64 cap) 1#64) with [hhdr] as hush
  v2_call_dealloc dSpec, hush hblk hheap, hsh_nz, hheap'
  wp_steps; wp_branch hbr_ovf
  · exfalso; rw [add_sub_cancel_off bufPtr off] at hbr_ovf; simp at hbr_ovf; omega
  rw [add_sub_cancel_off bufPtr off, bv_add_ofNat_eq off len]; wp_steps
  by_cases hoff0 : off = 0
  · subst hoff0; simp only [Nat.zero_add, Nat.sub_zero] at *
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    wp_branch hbr_eq
    · wp_steps; wp_ret
      rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
          show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
          show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_off_eq]; iFrame!
    · exfalso; simp at hbr_eq
  · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := bufPtr) (Nat.pos_of_ne_zero hoff0) (by omega)
    have hlsr59 := lsr59_zero_of_lt hoff59
    have hnot_lt_cap := bv_not_lt_of_le (a := cap) (b := off) (by omega) hcap64
    wp_branch hbr_eq; · exfalso; simp at hbr_eq; exact hne_ptr (by rw [hbr_eq, BitVec.add_zero])
    wp_steps; wp_branch hbr_lsr; · exfalso; rw [hlsr59] at hbr_lsr; simp at hbr_lsr
    wp_steps; wp_jump; wp_steps; wp_branch hbr_cap_lo
    · exfalso; simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq] at hbr_cap_lo
      exact hnot_lt_cap hbr_cap_lo
    wp_steps; wp_jump; wp_steps; wp_ret
    rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
        show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    simp only [AtomSep.conditionHolds_CC_subPState,
      csel_sub_of_le (a := off + len) (b := off) (by omega) (by omega),
      Nat.add_sub_cancel_left, bv_sub_ofNat_eq (a := cap) (b := off) (by omega) hcap64,
      inline_data_off_eq]; iFrame!

set_option hygiene false in
local macro "promotable_to_mut_arc_thm" name:ident sym:ident symF:ident atom:ident
    cfg:ident hints:ident ir:ident decomp:ident lv:ident : command => do
  let hL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  let irL ← `(Lean.Parser.Tactic.simpLemma| $ir:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64)
      (off len cap physAvail slotsAvail freeStackNeed : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx
        (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
          off len cap physAvail slotsAvail freeStackNeed) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
    let spec := promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
      off len cap physAvail slotsAvail freeStackNeed
    let implSpec := sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
      off len cap physAvail slotsAvail freeStackNeed
    have himplV2 : ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId) (abiC 4 0 implSpec) :=
      fnSpecAt_c 4 0 (shared_to_mut_impl_unique_atom_ok heap block sretPtr sharedPtr bufPtr ptr
        off len cap physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    refine liftFn_abi_liveVen _ (($cfg).markDeadBlocks promotableToMutDead) $hints
      (($ir).markDeadBlocks promotableToMutDead) spec (abiSret 3 spec) (16 + freeStackNeed) hcode ($lv hpl)
      (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead $decomp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      (hstack := by dsimp only [spec, promotableToMutArcUniqueSpec, $hL, abiSret, CallSig.sret]; omega)
    intro ab args _ hmatch; obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
    v2_dsimp [spec, promotableToMutArcUniqueSpec, $irL]
    iIntros [#hctx [[hpre [hhdr [hblk [hsret hheap]]]] _]]
    iDestruct hpre as %hpre
    rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
    subst hx0 hx1 hx2 hx8 hptr
    iDestruct (himplV2) with [#hctx] as #himplC
    wp_steps; wp_branch hbr_b0; · bv_bit_absurd hbit0 hbr_b0
    wp_steps
    wp_tail_call (abiC 4 0 implSpec)
    · dsimp only [implSpec, sharedToMutImplUniqueSpec, abiC, CallSig.c, $hL]; omega
    v2_call_dsimp [implSpec, sharedToMutImplUniqueSpec]
    iSplitL [hhdr hblk hsret hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
      · iFrame
    iIntros %_ret hpost; iFrame)

promotable_to_mut_arc_thm promotable_odd_to_mut_arc_unique_holds promotableOddToMutSym sym_promotable_odd_to_mut
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom wireBytesPromotableOddToMutMachCFG
  wireBytesPromotableOddToMutHints wireBytesPromotableOddToMutIR wireBytesPromotableOddToMut_decompiled oddToMut_liveVen

promotable_to_mut_arc_thm promotable_even_to_mut_arc_unique_holds promotableEvenToMutSym sym_promotable_even_to_mut
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom wireBytesPromotableEvenToMutMachCFG
  wireBytesPromotableEvenToMutHints wireBytesPromotableEvenToMutIR wireBytesPromotableEvenToMut_decompiled evenToMut_liveVen

end LibsignalBinary.Proofs.Wire.BytesPromotableCow
