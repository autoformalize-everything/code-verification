/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbAfter -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase

/-!
# SPQR v1.6.0 `Chain::into_pb` & `Chain::from_pb` (`LibsignalBinary.Proofs.Spqr.ChainCodec`)

Exports verified `0-sorry` `AbiCallOk` contracts for `spqrChainIntoPbSym` (`Chain::into_pb`,
re-exported from `ChainIntoPb`) and `spqrChainFromPbSym` (`Chain::from_pb`, proved here as
`chain_from_pb_sym_ok`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainCodec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_sepConj_left sepConj_mono_left ptsTo_append
)
open AtomSep.Pure (leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainPB Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainFromPbSym SpqrByteVecOwn VecDequeChainEpochOwn
  ChainEpochSliceOwn ChainEpochPBSliceOwn
  ChainOwn ChainPBOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromPbAtom SpqrChainPlacement SpqrChainCodeCtx add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
  lsl7_sub_lsl4 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  drop_slice_epoch_pb_atom_ok drop_slice_epoch_pb_empty_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (
  drop_slice_chain_epoch_empty_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (
  fromPb_of_ge_two fromI32_of_lt_two
  chainPBHdr80 chainPBHdr80_length optParams_to_flat12
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase (
  SimdPreserved reaches_prep_vec_dealloc FromPbAt318
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbLoop (fromPb_loop)
open LibsignalBinary.Proofs.Spqr.ChainFromPbAfter (
  chainFromPbSpec CalleeSavedSlots192
  reaches_pack_err_sret1 fromPb_after_318
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)

/-! ## 1. `ChainPBOwn` 80-Byte Header Flattening Helper -/

private theorem join_chainPBHdr80 (pbPtr : BitVec 64)
    (cap : Nat) (bufPtr : BitVec 64) (linksLen nrCap : Nat)
    (nrBufPtr : BitVec 64) (nrLen : Nat) (curEp sendEp : BitVec 64)
    (pTag : BitVec 32) (pTailW : BitVec 64) (dir : BitVec 32) :
    (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (pbPtr + 8#64) .full bufPtr ∗
      ptsToU64 (pbPtr + 0x10#64) .full (BitVec.ofNat 64 linksLen) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 nrCap) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full nrBufPtr ∗
      ptsToU64 (pbPtr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 nrLen) ∗
      ptsToU64 (pbPtr + 0x30#64) .full curEp ∗
      ptsToU64 (pbPtr + 0x38#64) .full sendEp ∗
      ptsTo (pbPtr + 0x40#64) .full (leBytes32 pTag ++ leBytes64 pTailW) ∗
      ptsToU32 (pbPtr + 0x4c#64) .full dir) =
    ptsTo pbPtr .full
      (chainPBHdr80 cap bufPtr linksLen nrCap nrBufPtr nrLen
        curEp sendEp pTag (leBytes64 pTailW) dir) := by
  conv_rhs =>
    unfold chainPBHdr80
    rw [← List.append_assoc (leBytes32 pTag) (leBytes64 pTailW) (leBytes32 dir),
      ptsTo_append (by simp),
      show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl,
      ptsTo_append (by simp),
      show pbPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = pbPtr + 0x10#64 from
        addr_add_nat_add pbPtr 8 8,
      ptsTo_append (by simp),
      show pbPtr + 0x10#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 linksLen)).length =
        pbPtr + 0x18#64 from addr_add_nat_add pbPtr 16 8,
      ptsTo_append (by simp),
      show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 nrCap)).length = 8#64 from rfl,
      ptsTo_append (by simp),
      show pbPtr + 0x18#64 + 8#64 + BitVec.ofNat 64 (leBytes64 nrBufPtr).length =
        pbPtr + 0x18#64 + 16#64 from addr_add_nat_add (pbPtr + 0x18#64) 8 8,
      ptsTo_append (by simp),
      show pbPtr + 0x18#64 + 16#64 +
          BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 nrLen)).length =
        pbPtr + 0x30#64 by
        rw [BitVec.add_assoc pbPtr, show (0x18#64 : BitVec 64) + 16#64 = 0x28#64 by decide]
        exact addr_add_nat_add pbPtr 40 8,
      ptsTo_append (by simp),
      show pbPtr + 0x30#64 + BitVec.ofNat 64 (leBytes64 curEp).length = pbPtr + 0x38#64 from
        addr_add_nat_add pbPtr 48 8,
      ptsTo_append (by simp),
      show pbPtr + 0x38#64 + BitVec.ofNat 64 (leBytes64 sendEp).length = pbPtr + 0x40#64 from
        addr_add_nat_add pbPtr 56 8,
      ptsTo_append (by simp),
      show (leBytes32 pTag ++ leBytes64 pTailW).length = 12 by simp,
      show pbPtr + 0x40#64 + BitVec.ofNat 64 12 = pbPtr + 0x4c#64 from
        addr_add_nat_add pbPtr 64 12]
  simp only [ptsToU64, ptsToU32]

/-! ## 2. Verified `spqrChainFromPbSym` Contract (`chain_from_pb_sym_ok`) -/

private theorem bv64_add_32_8 : (32#64 : BitVec 64) + 8#64 = 40#64 := rfl
private theorem bv64_add_48_8 : (48#64 : BitVec 64) + 8#64 = 56#64 := rfl
private theorem bv64_add_48_40 : (48#64 : BitVec 64) + 40#64 = 88#64 := rfl
private theorem bv64_add_112_16 : (112#64 : BitVec 64) + 16#64 = 128#64 := rfl

private theorem reaches_forget_nil_stack96 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64)
    {b16 b32 b44 b80 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsToUninit spF 16 ∗ ptsTo (spF + 0x10#64) .full b16 ∗ ptsTo (spF + 0x20#64) .full b32 ∗
        ptsToUninit (spF + 0x28#64) 4 ∗ ptsTo (spF + 0x2c#64) .full b44 ∗
        ptsToUninit (spF + 0x30#64) 32 ∗ ptsTo (spF + 0x50#64) .full b80) ∗ R)
    (hb16 : b16.length = 16) (hb32 : b32.length = 8) (hb44 : b44.length = 4) (hb80 : b80.length = 16)
    (hk : Reaches onExit pc (ptsToUninit spF 96 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo (spF + 0x10#64) 16 (by sep_frame; exact Entails.rfl) hb16 ?_
  refine reaches_forget_ptsTo (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) hb32 ?_
  refine reaches_forget_ptsTo (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) hb44 ?_
  refine reaches_forget_ptsTo (spF + 0x50#64) 16 (by sep_frame; exact Entails.rfl) hb80 ?_
  have hm := ptsToUninit_eq_segments [16, 16, 8, 4, 4, 32, 16] spF (by decide)
  dsimp only [listNatSum, UninitSegments] at hm; simp only [BitVec.add_assoc] at hm
  exact Reaches.mono_pre (by rw [hm]; sep_perm) hk

local macro "fromPb_finish_nr_err_plain" m:ident nrCap:ident nrBufPtr:ident pb:ident
    hlnNr:ident hnrBnd:ident phys:ident slots:ident fsn:ident hdealloc:ident : tactic =>
  `(tactic| (
    by_cases hnr0 : $nrCap = 0
    · subst hnr0; simp only [ite_true]
      sym_steps to 0x490; sym_stack_free; sym_ret
    · have hcbz_nr : (BitVec.ofNat 64 $nrCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hnr0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      refine reaches_prep_vec_dealloc ($m).Block $nrCap $nrBufPtr ($pb).nextRoot hnr0 $hlnNr $hnrBnd
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x410
      sym_stack_free
      sym_call (dealloc_no_refund_ok $m $nrBufPtr $nrCap $phys $slots $fsn $hdealloc)))

local macro "fromPb_finish_nr_err" m:ident nrCap:ident nrBufPtr:ident pb:ident
    hlnNr:ident hnrBnd:ident phys:ident slots:ident fsn:ident hdealloc:ident
    extra0:tactic "|" extra1:tactic : tactic =>
  `(tactic| (
    by_cases hnr0 : $nrCap = 0
    · subst hnr0; simp only [ite_true]; $extra0
      sym_steps to 0x490; sym_stack_free; sym_ret
    · have hcbz_nr : (BitVec.ofNat 64 $nrCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hnr0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      refine reaches_prep_vec_dealloc ($m).Block $nrCap $nrBufPtr ($pb).nextRoot hnr0 $hlnNr $hnrBnd
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x410
      $extra1
      sym_stack_free
      sym_call (dealloc_no_refund_ok $m $nrBufPtr $nrCap $phys $slots $fsn $hdealloc)))

set_option maxHeartbeats 1600000 in
/-- Verified `AbiCallOk` contract for `spqrChainFromPbSym` (`Chain::from_pb`). -/
theorem chain_from_pb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_chain_from_pb]
  have hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_epb1 := hpl.ven_from_pb_drop_epb1
  have hven_154 := hpl.ven_from_pb_dealloc_154
  have hven_410 := hpl.ven_from_pb_dealloc_410
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainFromPbSpec]
  sym_open_inv as ⟨hx0, hx8, hsret_bnd⟩
  subst hx0 hx8
  sym_open_inv [ChainPBOwn] as
    ⟨cap, bufPtr, hpb_bnd, hlen_le_cap, hcap_lt63, hbuf_ne, hbuf_al, hbuf_bnd⟩
  sym_open_inv [SpqrByteVecOwn] as
    ⟨nrCap, nrBufPtr, hnr_hdr_bnd, hlnNr, hnrCap, hnrNe, hnrBnd⟩
  simp only [ite_true]
  -- Flatten `OptChainParamsPBOwn (rb0.x0 + 0x40#64)` into `leBytes32 pTag ++ leBytes64 pTailW`
  have hflatP := optParams_to_flat12 (rb0.x0 + 0x40#64) pb.params
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hflatP)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pTag
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pTail8
  rw [AtomSep.sepConj_assoc]
  apply Reaches.pure_left; rintro ⟨_, hpTail8_len, hpMatch0⟩
  let pTailW := word64OfBytesLE pTail8 0
  have hpTail_eq : pTail8 = leBytes64 pTailW := by
    dsimp only [pTailW]
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  rw [hpTail_eq] at hpMatch0 ⊢
  sep_rw [Entails.of_eq (join_chainPBHdr80 rb0.x0 cap bufPtr pb.links.length
    nrCap nrBufPtr pb.nextRoot.length pb.currentEpoch pb.sendEpoch pTag pTailW pb.direction)]
  -- Allocate `192`-byte stack frame (`[spF .. spF + 96)` scratch + `[spF + 96 .. spF + 192)` CS)
  sym_stack_alloc 192
  have hsp0_lt := rb0.sp.isLt
  let spF := rb0.sp - 192#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 192 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 192 ≤ rb0.sp.toNat; omega)]
    rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 192 ≤ 2 ^ 64 := by omega
  have hsimd0 : SimdPreserved rb0 rb0 := {}
  have hhdr80_len := chainPBHdr80_length (cap := cap) (bufPtr := bufPtr)
    (linksLen := pb.links.length) (nrCap := nrCap) (nrBufPtr := nrBufPtr)
    (nrLen := pb.nextRoot.length) (curEp := pb.currentEpoch) (sendEp := pb.sendEpoch)
    (pTag := pTag) (pTail8 := leBytes64 pTailW) (dir := pb.direction) (by simp)
  dsimp only [chainPBHdr80] at hhdr80_len ⊢
  sym_steps to 0x30
  by_cases hdir_ge2 : decide (BitVec.truncate 32 2#64 ≤ pb.direction) = true
  · -- Early invalid-direction exit `0x124..0x164 -> 0x474 / 0x3f0..0x410`
    have hfromPb_err := fromPb_of_ge_two pb hdir_ge2
    sym_steps to 0x138
    by_cases hc0 : cap = 0
    · subst hc0
      have hlinks_nil : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hlinks_nil]
      simp only [ite_true, List.length_nil]
      sym_call (drop_slice_epoch_pb_empty_atom_ok m bufPtr physAvail slotsAvail
        freeStackNeed hpl hctx hdealloc)
      sym_steps to 0x15c
      refine reaches_pack_err_sret1 m.Block rb0.x8 pb hsret_bnd hfromPb_err
        (by sep_frame; exact Entails.rfl) ?_
      fromPb_finish_nr_err m nrCap nrBufPtr pb hlnNr hnrBnd physAvail slotsAvail freeStackNeed hdealloc
        (refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_) |
        (refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_)
    · simp only [hc0, ite_false]
      have hcbz_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      sym_call (drop_slice_epoch_pb_atom_ok m bufPtr pb.links physAvail slotsAvail
        freeStackNeed hpl hctx hdealloc)
      refine reaches_merge_uninit bufPtr (pb.links.length * 112) ((cap - pb.links.length) * 112)
        (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
        rw [← Nat.add_mul, Nat.add_sub_of_le hlen_le_cap]]
      sym_steps to 0x154
      rw [lsl7_sub_lsl4 hcap_lt63]
      sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail
        freeStackNeed hdealloc)
      sym_steps to 0x15c
      refine reaches_pack_err_sret1 m.Block rb0.x8 pb hsret_bnd hfromPb_err
        (by sep_frame; exact Entails.rfl) ?_
      fromPb_finish_nr_err m nrCap nrBufPtr pb hlnNr hnrBnd physAvail slotsAvail freeStackNeed hdealloc
        (refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_) |
        (refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_)
  · -- Valid `pb.direction < 2`
    have hdir_lt2 : decide (BitVec.truncate 32 2#64 ≤ pb.direction) = false :=
      Bool.eq_false_iff.mpr hdir_ge2
    obtain ⟨dir, hdir_ok, hdir_i32⟩ := fromI32_of_lt_two hdir_lt2
    have hN_lt63 : pb.links.length * 112 < 2 ^ 63 := by omega
    sym_steps to 0x6c
    conv in Reaches _ _ _ _ =>
      arg 3
      repeat first
        | rw [BitVec.add_assoc (rb0.sp - 192#64)]
        | rw [bv64_add_32_8] | rw [bv64_add_48_40] | rw [bv64_add_112_16]
    rw [lsl7_sub_lsl4 hN_lt63]
    cases hlinks_case : pb.links with
    | nil =>
      simp only [List.length_nil, Nat.zero_mul, BitVec.add_zero]
      -- Materialize uninitialized stack slots `[spF .. spF + 16)` and `[spF + 0x30 .. spF + 0x50)`
      -- and overwrite `[spF + 8 .. spF + 16)` / `[spF + 0x30 .. spF + 0x50)`? No: `0x168..0x178`
      -- does NOT write to stack! Look: at `0x6c`, `[spF .. spF + 16)` (`16` B) and
      -- `[spF + 0x30 .. spF + 0x50)` (`32` B) are STILL `ptsToUninit`!
      -- Wait: in `FromPbAt318` (for `pb.links = []`), `spF + 8`, `spF + 0x30`, `spF + 0x38`
      -- have specific bytes (`endPtr`, `pbPtr`, `sretPtr ++ nrBufPtr ++ nrCap`) ONLY because
      -- `0x74..0x84` wrote them on the non-empty path, whereas `0x354..0x474` on the `nil` path
      -- NEVER reads `sp + 0x8`, `sp + 0x30`, or `sp + 0x38..0x50` (`0x354` reads `x29-0x10`, `x25`,
      -- `sp+0x10`, `sp+0x20`, `sp+0x2c`, and `0x414` reads `x29-0x10`, `x29-0x8`)!
      -- Even simpler: let's step `0x6c -> 0x350` directly on the `nil` case!
      sym_steps to 0x344
      have hven_epb2 := hpl.ven_from_pb_drop_epb2
      sym_call (drop_slice_epoch_pb_empty_atom_ok m bufPtr physAvail slotsAvail
        freeStackNeed hpl hctx hdealloc)
      refine reaches_join_ptsTo (rb0.sp - 192#64 + 0x10#64)
        (leBytes64 (BitVec.ofNat 64 pb.nextRoot.length)) (leBytes64 pb.currentEpoch) (by simp)
        (by
          rw [show (leBytes64 (BitVec.ofNat 64 pb.nextRoot.length)).length = 8 by simp,
            show rb0.sp - 192#64 + 0x10#64 + BitVec.ofNat 64 8 =
              rb0.sp - 192#64 + 0x18#64 from addr_add_nat_add (rb0.sp - 192#64) 16 8]
          sep_frame; exact Entails.rfl) ?_
      refine reaches_join_ptsTo (rb0.sp - 192#64 + 0x50#64)
        (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp)
        (by
          rw [show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp,
            show rb0.sp - 192#64 + 0x50#64 + BitVec.ofNat 64 8 =
              rb0.sp - 192#64 + 0x58#64 from addr_add_nat_add (rb0.sp - 192#64) 80 8]
          sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x350
      cases hparams : pb.params with
      | some p =>
        rw [hparams] at hpMatch0
        rcases hpMatch0 with ⟨hpTag, hpTail⟩
        subst hpTag
        have hfromPb_ok : Chain.fromPb pb = .ok
            { dir := dir, currentEpoch := pb.currentEpoch, sendEpoch := pb.sendEpoch,
              nextRoot := pb.nextRoot, links := [], params := p } := by
          simp [Chain.fromPb, hdir_ok, hlinks_case, show Chain.linksFromPb [] = .ok [] from rfl,
            hparams, Bind.bind, Except.bind, Pure.pure, Except.pure]
        conv in ptsTo (rb0.sp - 192#64 + 0x2c#64) _ _ => rw [← hdir_i32]
        sym_steps to 0x474
        conv in Reaches _ _ _ _ =>
          arg 3
          simp only [BitVec.add_assoc]
        refine reaches_materialize_uninit (rb0.x8 + 0x54#64) 4
          (by sep_frame; exact Entails.rfl) fun padSret hpadSret => ?_
        conv in ptsTo (rb0.x8 + 0x48#64) _ _ => rw [hpTail]
        refine reaches_split_ptsTo (rb0.x8 + 0x48#64)
          (leBytes32 p.maxJump) (leBytes32 p.maxOooKeys) (by simp)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show rb0.x8 + 0x48#64 + BitVec.ofNat 64 (leBytes32 p.maxJump).length =
            rb0.x8 + 0x4c#64 from addr_add_nat_add rb0.x8 72 4]
        refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_nil_stack96 (rb0.sp - 192#64) (by sep_frame; exact Entails.rfl)
          (by simp) (by simp) (by simp) (by simp) ?_
        sym_steps to 0x490
        sym_stack_free
        have hnr_hdr_bnd' : (rb0.x8 + 0x20#64).toNat + 24 ≤ 2 ^ 64 :=
          add_ofNat_bound (n1 := 32) (n2 := 24) (by omega)
        rw [hfromPb_ok]
        dsimp only [ChainResultOwn]
        have hpair : ∀ (p a b : BitVec 64),
            ptsTo p .full (leBytes64 a ++ leBytes64 b) =
              (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := fun p a b => by
          rw [ptsTo_append (by simp)]; rfl
        conv in Reaches _ _ _ _ =>
          arg 3
          simp only [hpair,
            show rb0.x8 + (32#64 + 16#64) = rb0.x8 + 32#64 + 16#64 from (BitVec.add_assoc ..).symm,
            show rb0.x8 + 32#64 + 16#64 + 8#64 = rb0.x8 + 56#64 from by
              rw [addr_add_nat_add rb0.x8 32 16, addr_add_nat_add rb0.x8 48 8]]
        sym_pack_post unfold [ChainOwn, VecDequeChainEpochOwn, SpqrByteVecOwn]
          [padSret, cap, 0, bufPtr, nrCap, nrBufPtr]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.sub_zero,
          AtomSep.ptsToUninit_zero, Nat.zero_le, ite_true,
          ChainEpochSliceOwn, ChainEpochPBSliceOwn, BitVec.add_zero]
        by_cases hc0 : cap = 0 <;> by_cases hnr0 : nrCap = 0 <;>
          simp only [hc0, hnr0, ite_true, ite_false] <;> sep_cancel
      | none =>
        rw [hparams] at hpMatch0
        subst hpMatch0
        have hfromPb_err : Chain.fromPb pb = .error .stateDecode := by
          simp [Chain.fromPb, hdir_ok, hlinks_case, show Chain.linksFromPb [] = .ok [] from rfl,
            hparams, Bind.bind, Except.bind]
        have hven_ce3 := hpl.ven_from_pb_drop_ce3
        have hven_ce4 := hpl.ven_from_pb_drop_ce4
        have hven_46c := hpl.ven_from_pb_dealloc_46c
        sym_steps to 0x448
        sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail
          freeStackNeed hpl hctx hdealloc)
        sym_steps to 0x454
        sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail
          freeStackNeed hpl hctx hdealloc)
        refine reaches_forget_nil_stack96 (rb0.sp - 192#64) (by sep_frame; exact Entails.rfl)
          (by simp) (by simp) (by simp) (by simp) ?_
        refine reaches_pack_err_sret1 m.Block rb0.x8 pb hsret_bnd hfromPb_err
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo rb0.x0 80 (by sep_frame; exact Entails.rfl) (by simp) ?_
        by_cases hc0 : cap = 0
        · subst hc0; simp only [ite_true]
          sym_steps to 0x470
          fromPb_finish_nr_err_plain m nrCap nrBufPtr pb hlnNr hnrBnd physAvail slotsAvail freeStackNeed hdealloc
        · simp only [hc0, ite_false, ChainEpochPBSliceOwn, Nat.sub_zero]
          have hcbz_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro h
            exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
          sym_steps to 0x46c
          rw [lsl7_sub_lsl4 hcap_lt63]
          sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail
            freeStackNeed hdealloc)
          fromPb_finish_nr_err_plain m nrCap nrBufPtr pb hlnNr hnrBnd physAvail slotsAvail freeStackNeed hdealloc
    | cons ep0 rest0 =>
      have hN_pos : 0 < (ep0 :: rest0).length := by simp
      have hcap_ne0 : cap ≠ 0 := by rw [hlinks_case] at hlen_le_cap; omega
      have hcbz_N : (BitVec.ofNat 64 (ep0 :: rest0).length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [hlinks_case] at hN_lt63
        exact absurd ((ofNat64_eq_zero_iff (by omega)).mp h) (by omega)
      simp only [hcap_ne0, ite_false]
      have hcbz_N' : (BitVec.ofNat 64 (rest0.length + 1) == 0#64) = false := hcbz_N
      sym_steps to 0x88
      conv in Reaches _ _ _ _ =>
        arg 3
        repeat first
          | rw [BitVec.add_assoc (rb0.sp - 192#64)]
          | rw [bv64_add_48_8]
      -- Materialize `[spF .. spF + 8)` (`sp0Bs`) and join `(spF + 0x38)` (`16` B) + `(spF + 0x48)` (`8` B)
      refine reaches_materialize_uninit (rb0.sp - 192#64) 8
        (by sep_frame; exact Entails.rfl) fun sp0Bs hsp0Bs => ?_
      refine reaches_join_ptsTo (rb0.sp - 192#64 + 0x38#64)
        (leBytes64 rb0.x8 ++ leBytes64 nrBufPtr) (leBytes64 (BitVec.ofNat 64 nrCap)) (by simp)
        (by
          rw [show (leBytes64 rb0.x8 ++ leBytes64 nrBufPtr).length = 16 by simp,
            show rb0.sp - 192#64 + 0x38#64 + BitVec.ofNat 64 16 =
              rb0.sp - 192#64 + 0x48#64 from addr_add_nat_add (rb0.sp - 192#64) 56 16]
          sep_frame; exact Entails.rfl) ?_
      rw [List.append_assoc]
      sym_bind_regs rb88
      have hbuf_N_bnd : bufPtr.toNat + (ep0 :: rest0).length * 112 ≤ 2 ^ 64 := by
        rw [← hlinks_case]; omega
      have hloop := fromPb_loop m (rb0.sp - 192#64) rb0.x0 rb0.x8 bufPtr nrBufPtr nrCap
        (ep0 :: rest0).length physAvail slotsAvail (256 + freeStackNeed - 192) rb0
        hpl hcode (fun p req pa sa =>
          AbiCallOk.mono_stackNeed (by dsimp only [freeBlockBudgetSpec]; omega)
            (hdealloc p req pa sa))
        hspF_al hspF_bnd (by rw [← hlinks_case]; exact hN_lt63) hbuf_N_bnd
        ep0 rest0 0 sp0Bs rb88 (Nat.zero_add _) hsp0Bs
        rfl rfl (by simp [rb88]) rfl rfl hsimd0
      rw [show bufPtr + BitVec.ofNat 64 (0 * 112) = bufPtr by simp] at hloop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      have hafter := fromPb_after_318 m rb0.x0 rb0.x8 bufPtr nrBufPtr pb dir
        cap nrCap physAvail slotsAvail freeStackNeed pTag pTailW rb0
        hpl hctx hcode hdealloc hsp0 ‹192 ≤ rb0.sp.toNat› hpb_bnd hsret_bnd
        hdir_ok hdir_i32 hlen_le_cap hcap_lt63 hbuf_ne hbuf_al hbuf_bnd
        hlnNr hnrCap hnrNe hnrBnd hpMatch0
      dsimp only [ChainFromPbAfter.FromPbAfterRest, chainPBHdr80] at hafter
      rw [hlinks_case] at hafter
      simp only [hcap_ne0, ite_false] at hafter
      refine Reaches.mono_pre ?_ hafter
      unfold CalleeSavedSlots192
      simp only [
        show (128#64 : BitVec 64) + 16#64 = 144#64 from rfl,
        show (144#64 : BitVec 64) + 16#64 = 160#64 from rfl,
        show (160#64 : BitVec 64) + 16#64 = 176#64 from rfl]
      sep_cancel

end LibsignalBinary.Proofs.Spqr.ChainCodec
