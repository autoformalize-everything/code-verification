/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4e3 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Protocol.CodecsProst4
import LibsignalBinary.Proofs.Protocol.CodecsProst10
import LibsignalBinary.Proofs.Protocol.CodecsProst11
import LibsignalBinary.Proofs.Protocol.CodecsProst12
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d2
import LibsignalBinary.Proofs.Protocol.RawVecGenBase

/-!
# Top-Level Pooled `prost::encoding::bytes::merge` (`P038`) (`Protocol.PoolAlloc4e5`)

Top-level `0-sorry` `AbiCallOk` contract `prost_bytes_merge_vec_deser_atom_ok` (`P038`) over
`DeserPoolHeap`, instantiated directly from the unified `CodecsProst12.prost_bytes_merge_vec_gen_atom_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4e5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac GName Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (rustAllocSym rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  WireBytesLoadedCtx PromotableEvenVtableLoaded
  promotableEvenVtableSym promotableEvenDropSym bytesFromVecEvenSpec
)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx bytesFromVecSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire VecU8HeaderOwn BytesValOwn bytesFromVecEvenCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  mallocSlotsCost_le_32 mergeBytes_of_ok even_ptr_or1_props
)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (
  BmVecCapOwn bmEvenDropStepSpec bmReserveStepSpec BytesMergeAppendOps
)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (
  bmAllocStepSpec BytesMergePosPlan BytesMergeBackend prostBytesMergeVecGenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst12 (prost_bytes_merge_vec_gen_atom_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (DeserPoolHeap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (
  allocRemW allocRemCnt allocLiveMp allocRemMp allocLiveMc allocRemMc
  freeLiveMp freeRemMp freeLiveMc freeRemMc DeserAllocBudgetOk
  rdlAllocDeserSpec abiCallOk_conseq rust_alloc_deser_ok
  evenDropStepSpec promotable_even_drop_deser_ok
  protocolExtWire_reheap decodeVarintSlowOk_of_atom
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d1 (
  DeserPairedMid rdlAllocPairedSlottedSpec
  rust_alloc_paired_slotted_ok promotable_even_drop_paired_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 (
  DeserReallocBudgetOk fieldSlackPot reallocLiveMp reallocRemMp reallocDmc reallocLiveMc reallocRemMc
  vecStepRemSlack vecStepLiveMp vecStepRemMp vecStepLiveMc vecStepRemMc
  freePhysRefund_mono vecFieldGrow_pot_ok rdlReallocDeserSpec rust_realloc_deser_ok
)
open LibsignalBinary.Proofs.Protocol.RawVecGenBase (
  rvAllocStepSpec rvReallocStepSpec rvDoReserveFreshU8Spec rvDoReserveGrowU8Spec
  proto_fg_fresh_gen_ok proto_fg_realloc_gen_ok
  proto_do_reserve_fresh_u8_gen_ok proto_do_reserve_grow_u8_gen_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  RustVecU8CapOwn prostBytesMergeDeserSubStack
  bmNewCap bmRemW bmRemCnt bmRemSlack bmLiveMp bmRemMp bmLiveMc bmRemMc
  BytesMergeDeserBudgetOk m72_phys_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e3 (
  PlainGuardPred mkPlainGuardIface
  mkPlainGuardIface_ctx mkPlainGuardIface_heap mkPlainGuardIface_block
  mkPlainGuardIface_mallocStackNeed mkPlainGuardIface_reallocStackNeed
  mkPlainGuardIface_freeStackNeed
  deserPoolHeap_to_plainGuard plainGuard_to_deserPoolHeap plainGuard_exit
)

attribute [local irreducible] RustVecU8Own ProstDecodeErr0Own

/-! ## 1. Pooled `P038` Specification -/

@[expose] def prostBytesMergeVecDeserSpec (γ : GName) (pl : LinkPlacement) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (oldCap gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 224 + prostBytesMergeDeserSubStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length ≤ 2097152 ∧
      1085440 ≤ paFloor ∧
      64 ≤ saFloor ∧
      (∀ valBs bs', mergeBytes wt bs = some (valBs, bs') →
        BytesMergeDeserBudgetOk oldCap valBs.length paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc)⌝ ∗
    RustVecU8CapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      let len := valBs.length
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8CapOwn (MallocngBlock γ) vecPtr .full (bmNewCap oldCap len) valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
        (bmRemW remW oldCap len) (bmRemCnt remCnt oldCap len)
        (bmRemSlack remSlack oldCap len)
        (bmLiveMp liveMp oldCap len) (bmRemMp remMp oldCap len)
        (bmLiveMc liveMc oldCap len) (bmRemMc remMc oldCap len) 0 0
    | none =>
      ∃ₛ paOut saOut : Nat,
        ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut

#derive_abi_frames prostBytesMergeVecDeserSpec

/-! ## 2. Pooled `BytesMergePosPlan` & Top-Level Instantiation -/

private theorem bmDropStep_of_evenDrop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heapIn heapOut1 heapOut2 : SepProp}
    {block : BitVec 64 → Nat → SepProp} {dataVal slicePtr : BitVec 64} {off len : Nat}
    (hpost : heapOut1 ⊢ heapOut2)
    (hdrop : AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (evenDropStepSpec heapIn heapOut1 block dataVal slicePtr off len)) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (bmEvenDropStepSpec heapIn heapOut2 block prostBytesMergeDeserSubStack
        dataVal slicePtr off len) :=
  abiCallOk_conseq hdrop (by decide : 48 + 1680 ≤ prostBytesMergeDeserSubStack)
    (fun _ => by
      dsimp only [evenDropStepSpec, bmEvenDropStepSpec]
      apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h6, h5, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => hpost)

private theorem bmGrow_mmap_eqs {oldCap l nc liveMp remMp liveMc remMc : Nat}
    (hlt : oldCap < l) (hle_nc : l ≤ nc) (hnc_eq : nc = rawVecGrowCapGen 1 oldCap l)
    (hmp2 : freePhysRefund l + freePhysRefund nc ≤ remMp) (hmc2 : 2 ≤ remMc) :
    freeLiveMp (vecStepLiveMp (allocLiveMp liveMp l) oldCap nc) (l + 0) = bmLiveMp liveMp oldCap l ∧
    freeRemMp (vecStepRemMp (allocRemMp remMp l) oldCap nc) (l + 0) = bmRemMp remMp oldCap l ∧
    freeLiveMc (vecStepLiveMc (allocLiveMc liveMc l) oldCap nc) (l + 0) = bmLiveMc liveMc oldCap l ∧
    freeRemMc (vecStepRemMc (allocRemMc remMc l) oldCap nc) (l + 0) = bmRemMc remMc oldCap l := by
  have href_mono : freePhysRefund oldCap ≤ freePhysRefund nc := freePhysRefund_mono (by omega)
  rw [Nat.add_zero]; dsimp only [bmLiveMp, bmRemMp, bmLiveMc, bmRemMc]; rw [← hnc_eq]
  simp only [hlt, ↓reduceIte]
  unfold freeLiveMp freeRemMp freeLiveMc freeRemMc
    vecStepLiveMp vecStepRemMp vecStepLiveMc vecStepRemMc
    allocLiveMp allocRemMp allocLiveMc allocRemMc
    reallocLiveMp reallocRemMp reallocLiveMc reallocRemMc reallocDmc
  by_cases hc0 : oldCap = 0 <;> by_cases hl : l < MMAP_THRESHOLD
  · have hl' : ¬ MMAP_THRESHOLD ≤ l := by omega
    simp only [hc0, hl, hl', ↓reduceIte]; exact ⟨trivial, trivial, trivial, trivial⟩
  · have hl' : MMAP_THRESHOLD ≤ l := by omega
    have hnc' : ¬ nc < MMAP_THRESHOLD := by omega
    simp only [hc0, hl, hl', hnc', ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega⟩
  · have hl' : ¬ MMAP_THRESHOLD ≤ l := by omega
    simp only [hc0, hl, hl', ↓reduceIte]; exact ⟨trivial, trivial, trivial, trivial⟩
  · have hl' : MMAP_THRESHOLD ≤ l := by omega
    have hnc' : MMAP_THRESHOLD ≤ nc := by omega
    simp only [hc0, hl, hl', hnc', ↓reduceIte]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> split <;> omega

private structure BmDeserEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) where
  hplM : MallocngPlacement pl
  muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl
  auxvPtr : BitVec 64
  pairs : List (BitVec 64 × BitVec 64)
  randPtr : BitVec 64
  rand16 : List (BitVec 8)
  secureByte : BitVec 8
  γ : GName
  hpl : ProtocolPlacementCore pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx
  gid0 : Nat
  uCap : Nat
  wCap : Nat
  maxExtra : Nat
  paFloor : Nat
  saFloor : Nat
  remW : Nat
  remCnt : Nat
  remSlack : Nat
  liveMp : Nat
  remMp : Nat
  liveMc : Nat
  remMc : Nat

private abbrev BmDeserEnv.heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (E : BmDeserEnv (onExit := onExit) (pl := pl) ctx)
    (w c sl lm rm lc rc : Nat) : SepProp :=
  DeserPoolHeap E.γ pl E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor w c sl lm rm lc rc 0 0

private abbrev BmDeserEnv.heapAfterAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (E : BmDeserEnv (onExit := onExit) (pl := pl) ctx) (len : Nat) : SepProp :=
  E.heap (allocRemW E.remW len) (allocRemCnt E.remCnt len) E.remSlack
    (allocLiveMp E.liveMp len) (allocRemMp E.remMp len)
    (allocLiveMc E.liveMc len) (allocRemMc E.remMc len)

private theorem deser_alloc_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmDeserEnv (onExit := onExit) (pl := pl) ctx)
    (len : BitVec 64) (hlen_pos : 1 ≤ len.toNat)
    (halloc_ok : DeserAllocBudgetOk len.toNat E.paFloor E.saFloor E.remW E.remCnt E.remMp E.remMc) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (bmAllocStepSpec (MallocngBlock E.γ) prostBytesMergeDeserSubStack len.toNat
        (E.heap E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc)
        (fun _ => E.heapAfterAlloc len.toNat)) :=
  abiCallOk_conseq
    (rust_alloc_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
      E.hpl.runtime E.hrt E.hm len.toNat E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor
      E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc)
    (by decide : 4880 ≤ prostBytesMergeDeserSubStack)
    (fun _ => by
      dsimp only [bmAllocStepSpec, rdlAllocDeserSpec]
      apply pure_sepConj_elim_left; rintro ⟨hx0', hx1'⟩
      refine pure_sepConj_intro_left ?_ Entails.rfl
      rw [hx0', hx1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]
      exact ⟨rfl, by decide, hlen_pos, halloc_ok⟩)
    (fun _ _ => by
      dsimp only [bmAllocStepSpec, rdlAllocDeserSpec]
      apply pure_sepConj_elim_left; rintro ⟨hp1, hp2, _, hp4⟩
      exact pure_sepConj_intro_left ⟨hp1, hp2, hp4⟩ Entails.rfl)

private theorem deser_even_drop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmDeserEnv (onExit := onExit) (pl := pl) ctx)
    {heapOut : SepProp} (hwireMod : WireSatisfiesModule pl) (hbCtx : ctx ⊢ WireBytesLoadedCtx pl)
    (allocPtr len : BitVec 64) (w c sl lm rm lc rc : Nat)
    (hlive : MMAP_THRESHOLD ≤ len.toNat + 0 → freePhysRefund (len.toNat + 0) ≤ lm ∧ 1 ≤ lc)
    (hpost : E.heap w c sl (freeLiveMp lm (len.toNat + 0)) (freeRemMp rm (len.toNat + 0))
      (freeLiveMc lc (len.toNat + 0)) (freeRemMc rc (len.toNat + 0)) ⊢ heapOut) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (bmEvenDropStepSpec (E.heap w c sl lm rm lc rc) heapOut (MallocngBlock E.γ)
        prostBytesMergeDeserSubStack (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0) :=
  bmDropStep_of_evenDrop hpost
    (promotable_even_drop_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
      E.secureByte E.γ hwireMod.bytes.placement hbCtx E.hpl.runtime E.hrt E.hm
      (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor
      w c sl lm rm lc rc hlive)

private noncomputable def deser_pos_plan {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmDeserEnv (onExit := onExit) (pl := pl) ctx)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (vecPtr len : BitVec 64) (oldCap : Nat) (hlen_ne : len ≠ 0#64)
    (hbud : BytesMergeDeserBudgetOk oldCap len.toNat E.paFloor E.saFloor
      E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc) :
    BytesMergePosPlan onExit pl ctx (MallocngBlock E.γ) prostBytesMergeDeserSubStack
      vecPtr len oldCap
      (E.heap E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc)
      (E.heap (bmRemW E.remW oldCap len.toNat) (bmRemCnt E.remCnt oldCap len.toNat)
        (bmRemSlack E.remSlack oldCap len.toNat)
        (bmLiveMp E.liveMp oldCap len.toNat) (bmRemMp E.remMp oldCap len.toNat)
        (bmLiveMc E.liveMc oldCap len.toNat) (bmRemMc E.remMc oldCap len.toNat)) := by
  have hbCtx : ctx ⊢ WireBytesLoadedCtx pl := Entails.trans hwireCtx (by unfold WireLoadedCtx; sep_cancel)
  have hvt_even : ctx ⊢ ptsToU64 (pl.symAddr promotableEvenVtableSym + 32#64) .discarded
      (pl.symAddr promotableEvenDropSym) :=
    Entails.trans (Entails.trans hbCtx hwireMod.bytes.promotable_even_vtable_ok)
      (by unfold PromotableEvenVtableLoaded Wire.BytesDefs.BytesVtableSlotsLoaded; sep_cancel)
  have hfrom_even : ∀ vp bp sp l dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenCallSpec (pl.symAddr promotableEvenVtableSym) 48 vp bp sp l dq) := fun vp bp sp l dq' =>
    AbiCallOk.conseq (by dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (hwireMod.bytes.from_vec_even_ok (onExit := onExit) vp bp sp l dq' hbCtx)
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  rcases hbud with ⟨hlen_cap, hpa, hsa, hfits_mm, hg_all⟩
  by_cases hlt : oldCap < len.toNat
  · rcases hg_all hlt with ⟨hw_pot, hc_pot, hs_pot, hmp_two, hmc_two, hold_live⟩
    set newCap := rawVecGrowCapGen 1 oldCap len.toNat
    rcases vecFieldGrow_pot_ok hlt hlen_cap rfl hw_pot hc_pot hs_pot with
      ⟨hnc_max, _, hlen_slotted, hnc_slotted, hsl_ge, _, _, _⟩
    have hnc_ge : len.toNat ≤ newCap := rawVecGrowCapGen_ge_req 1 oldCap len.toNat
    have halloc_ok : DeserAllocBudgetOk len.toNat E.paFloor E.saFloor E.remW E.remCnt E.remMp E.remMc :=
      ⟨hlen_pos, by omega, hpa, hsa, hlen_slotted, fun _ => ⟨by omega, by omega⟩⟩
    exact {
      vtEven := pl.symAddr promotableEvenVtableSym, fnDropEven := pl.symAddr promotableEvenDropSym
      hvt_even := hvt_even, hfrom_even := hfrom_even
      heapMid1 := fun _ => E.heapAfterAlloc len.toNat
      halloc_step := deser_alloc_step E len hlen_pos halloc_ok
      append_ops := fun allocPtr _ _ _ => by
        let heapMid2 := E.heap (allocRemW (allocRemW E.remW len.toNat) newCap)
          (allocRemCnt (allocRemCnt E.remCnt len.toNat) newCap)
          (vecStepRemSlack E.remSlack oldCap newCap)
          (vecStepLiveMp (allocLiveMp E.liveMp len.toNat) oldCap newCap)
          (vecStepRemMp (allocRemMp E.remMp len.toNat) oldCap newCap)
          (vecStepLiveMc (allocLiveMc E.liveMc len.toNat) oldCap newCap)
          (vecStepRemMc (allocRemMc E.remMc len.toNat) oldCap newCap)
        have hr_fresh : oldCap = 0 → DeserAllocBudgetOk newCap E.paFloor E.saFloor
            (allocRemW E.remW len.toNat) (allocRemCnt E.remCnt len.toNat)
            (allocRemMp E.remMp len.toNat) (allocRemMc E.remMc len.toNat) := fun _ =>
          ⟨by omega, hnc_max, hpa, hsa, hnc_slotted, fun _ => by unfold allocRemMp allocRemMc; split <;> omega⟩
        have hr_grow : oldCap ≠ 0 → DeserReallocBudgetOk oldCap newCap E.paFloor E.saFloor
            (allocRemW E.remW len.toNat) (allocRemCnt E.remCnt len.toNat) E.remSlack
            (allocLiveMp E.liveMp len.toNat) (allocRemMp E.remMp len.toNat)
            (allocLiveMc E.liveMc len.toNat) (allocRemMc E.remMc len.toNat) := fun hc0 =>
          ⟨by omega, by omega, hnc_max, hpa, hsa, hnc_slotted,
            fun hm_nc => by have := hsl_ge hc0 hm_nc; unfold allocRemMp allocRemMc; split <;> omega,
            fun hm_o => by have := hold_live hm_o; unfold allocLiveMp allocLiveMc; split <;> omega⟩
        have hlive_drop : MMAP_THRESHOLD ≤ len.toNat + 0 →
            freePhysRefund (len.toNat + 0) ≤ vecStepLiveMp (allocLiveMp E.liveMp len.toNat) oldCap newCap ∧
            1 ≤ vecStepLiveMc (allocLiveMc E.liveMc len.toNat) oldCap newCap := by
          intro hm_l; rw [Nat.add_zero] at hm_l ⊢
          have hl_not : ¬ len.toNat < MMAP_THRESHOLD := by omega
          have hnc_not : ¬ newCap < MMAP_THRESHOLD := by omega
          have hnc_ge_m : MMAP_THRESHOLD ≤ newCap := by omega
          unfold vecStepLiveMp allocLiveMp reallocLiveMp vecStepLiveMc allocLiveMc reallocLiveMc reallocDmc
          by_cases hc0 : oldCap = 0
          · simp only [hc0, hl_not, hnc_not, ↓reduceIte]; omega
          · have := freePhysRefund_mono (show oldCap ≤ newCap by omega)
            have : (if MMAP_THRESHOLD ≤ oldCap then 1 else 0) ≤ 1 := by split <;> omega
            simp only [hc0, hl_not, hnc_ge_m, ↓reduceIte]; omega
        obtain ⟨h_eq1, h_eq2, h_eq3, h_eq4⟩ := bmGrow_mmap_eqs hlt hnc_ge rfl hmp_two hmc_two
        refine .grow hlt (by omega) heapMid2 ?_ ?_
        · intro oldPtr hvec16 _ holdNe _
          by_cases hc0 : oldCap = 0
          · subst hc0
            have hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr AllocGrow.protoFinishGrowAtom.id) ctx
                (RawVecGenBase.rvFinishGrowFreshSpec (MallocngBlock E.γ) outPtr newCap 4880
                  (E.heapAfterAlloc len.toNat) heapMid2) := fun outPtr => by
              refine proto_fg_fresh_gen_ok (MallocngBlock E.γ) outPtr newCap 4880 _ _ E.hpl halloc
                E.hrt (by decide) (abiCallOk_conseq
                  (rust_alloc_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
                    E.secureByte E.γ E.hpl.runtime E.hrt E.hm newCap E.gid0 E.uCap E.wCap E.maxExtra
                    E.paFloor E.saFloor (allocRemW E.remW len.toNat) (allocRemCnt E.remCnt len.toNat)
                    E.remSlack (allocLiveMp E.liveMp len.toNat) (allocRemMp E.remMp len.toNat)
                    (allocLiveMc E.liveMc len.toNat) (allocRemMc E.remMc len.toNat))
                  (Nat.le_refl _)
                  (fun _ => by
                    dsimp only [rvAllocStepSpec, rdlAllocDeserSpec]
                    refine pure_sepConj_elim_left fun ⟨h1, _, _, h4, h5⟩ =>
                      pure_sepConj_intro_left ⟨h1, h4, h5, hr_fresh rfl⟩ Entails.rfl)
                  (fun _ _ => by
                    dsimp only [rvAllocStepSpec, rdlAllocDeserSpec, heapMid2,
                      vecStepRemSlack, vecStepLiveMp, vecStepRemMp, vecStepLiveMc, vecStepRemMc]
                    simp only [↓reduceIte]; exact Entails.rfl))
            refine abiCallOk_conseq
              (proto_do_reserve_fresh_u8_gen_ok (MallocngBlock E.γ) vecPtr oldPtr newCap 4880 _ _
                E.hpl halloc hfg)
              (by dsimp only [rvDoReserveFreshU8Spec, bmReserveStepSpec, prostBytesMergeDeserSubStack]; omega)
              (fun rb' => by
                dsimp only [rvDoReserveFreshU8Spec, bmReserveStepSpec]
                simp only [↓reduceIte, AtomSep.emp_sepConj]
                refine pure_sepConj_elim_left fun ⟨hx0', hx1', hx2', hx3', hx4'⟩ => ?_
                have hsum : rb'.x1.toNat + rb'.x2.toNat = len.toNat := by rw [hx1', hx2']; simp
                exact pure_sepConj_intro_left
                  ⟨hx0', hvec16, hx3', hx4', by omega, by rw [hsum], by omega⟩ Entails.rfl)
              (fun _ _ => by
                dsimp only [rvDoReserveFreshU8Spec, bmReserveStepSpec, newCap]
                exact AtomSep.sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
                  pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
          · have hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr AllocGrow.protoFinishGrowAtom.id) ctx
                (RawVecGenBase.rvFinishGrowReallocSpec (MallocngBlock E.γ) outPtr oldPtr []
                  oldCap newCap 4960 (E.heapAfterAlloc len.toNat) heapMid2) := fun outPtr => by
              refine proto_fg_realloc_gen_ok (MallocngBlock E.γ) outPtr oldPtr [] oldCap newCap 4960
                _ _ E.hpl halloc (abiCallOk_conseq
                  (rust_realloc_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
                    E.secureByte E.γ E.hpl.runtime E.hrt E.hm oldPtr [] oldCap newCap E.gid0 E.uCap
                    E.wCap E.maxExtra E.paFloor E.saFloor (allocRemW E.remW len.toNat)
                    (allocRemCnt E.remCnt len.toNat) E.remSlack (allocLiveMp E.liveMp len.toNat)
                    (allocRemMp E.remMp len.toNat) (allocLiveMc E.liveMc len.toNat)
                    (allocRemMc E.remMc len.toNat))
                  (Nat.le_refl _)
                  (fun _ => by
                    dsimp only [rvReallocStepSpec, rdlReallocDeserSpec]
                    refine pure_sepConj_elim_left fun ⟨h1, _, h3, h4, h5, h6, h7, _, _, _⟩ =>
                      pure_sepConj_intro_left ⟨h1, h6, h3, h4, h5, h7, hr_grow hc0⟩ Entails.rfl)
                  (fun _ _ => by
                    dsimp only [rvReallocStepSpec, rdlReallocDeserSpec, heapMid2,
                      vecStepRemSlack, vecStepLiveMp, vecStepRemMp, vecStepLiveMc, vecStepRemMc]
                    simp only [hc0, ↓reduceIte]; exact Entails.rfl))
            refine abiCallOk_conseq
              (proto_do_reserve_grow_u8_gen_ok (MallocngBlock E.γ) vecPtr oldPtr [] oldCap newCap
                4960 _ _ E.hpl halloc hfg)
              (by dsimp only [rvDoReserveGrowU8Spec, bmReserveStepSpec, prostBytesMergeDeserSubStack]; omega)
              (fun rb' => by
                dsimp only [rvDoReserveGrowU8Spec, bmReserveStepSpec]
                simp only [hc0, ↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj,
                  List.length_nil, Nat.sub_zero, BitVec.add_zero]
                refine pure_sepConj_elim_left fun ⟨hx0', hx1', hx2', hx3', hx4'⟩ => ?_
                have hsum : rb'.x1.toNat + rb'.x2.toNat = len.toNat := by rw [hx1', hx2']; simp
                exact pure_sepConj_intro_left ⟨hx0', hvec16, hx3', hx4', by omega, by omega,
                  holdNe, Nat.zero_le _, by omega, by rw [hsum], by omega⟩ (by sep_perm))
              (fun _ _ => by
                dsimp only [rvDoReserveGrowU8Spec, bmReserveStepSpec, newCap]
                simp only [AtomSep.ptsTo_nil, AtomSep.emp_sepConj, List.length_nil, Nat.sub_zero,
                  BitVec.add_zero]
                exact AtomSep.sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
                  pure_sepConj_intro_left ⟨h1, h2, h4⟩ (by sep_perm))
        · exact deser_even_drop E hwireMod hbCtx allocPtr len _ _ _ _ _ _ _ hlive_drop
            (by rw [h_eq1, h_eq2, h_eq3, h_eq4]; dsimp only [bmRemW, bmRemCnt, bmRemSlack, newCap]; simp [hlt]; exact Entails.rfl)
    }
  · have hle_cap : len.toNat ≤ oldCap := by omega
    have hbm_out :
        E.heap (bmRemW E.remW oldCap len.toNat) (bmRemCnt E.remCnt oldCap len.toNat)
          (bmRemSlack E.remSlack oldCap len.toNat)
          (bmLiveMp E.liveMp oldCap len.toNat) (bmRemMp E.remMp oldCap len.toNat)
          (bmLiveMc E.liveMc oldCap len.toNat) (bmRemMc E.remMc oldCap len.toNat) =
        E.heap E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc := by
      dsimp only [bmRemW, bmRemCnt, bmRemSlack, bmLiveMp, bmRemMp, bmLiveMc, bmRemMc]; simp only [hlt, ↓reduceIte]
    rw [hbm_out]
    by_cases hsl : len.toNat < MMAP_THRESHOLD
    · exact {
        vtEven := pl.symAddr promotableEvenVtableSym, fnDropEven := pl.symAddr promotableEvenDropSym
        hvt_even := hvt_even, hfrom_even := hfrom_even
        heapMid1 := fun ptr => DeserPairedMid E.γ pl ptr len.toNat E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor
          E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc
        halloc_step := abiCallOk_conseq
          (rust_alloc_paired_slotted_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
            E.secureByte E.γ E.hpl.runtime E.hrt E.hm len.toNat E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor
            E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc)
          (by decide : 4880 ≤ prostBytesMergeDeserSubStack)
          (fun _ => by
            dsimp only [bmAllocStepSpec, rdlAllocPairedSlottedSpec]
            apply pure_sepConj_elim_left; rintro ⟨hx0', hx1'⟩
            refine pure_sepConj_intro_left ?_ Entails.rfl
            rw [hx0', hx1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]
            exact ⟨rfl, by decide, hlen_pos, hlen_pos, hsl, hpa, hsa⟩)
          (fun _ _ => by
            dsimp only [bmAllocStepSpec, rdlAllocPairedSlottedSpec]
            apply pure_sepConj_elim_left; rintro ⟨hp1, hp2, _, hp4⟩
            exact pure_sepConj_intro_left ⟨hp1, hp2, hp4⟩ Entails.rfl)
        append_ops := fun allocPtr _ hallocEven _ =>
          .fits hle_cap
            (abiCallOk_conseq
              (promotable_even_drop_paired_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
                E.secureByte E.γ hwireMod.bytes.placement hbCtx E.hpl.runtime E.hrt E.hm
                (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0
                E.gid0 E.uCap E.wCap E.maxExtra E.paFloor E.saFloor E.remW E.remCnt E.remSlack E.liveMp E.remMp E.liveMc E.remMc)
              (by decide : 48 + 1680 ≤ prostBytesMergeDeserSubStack)
              (fun _ => by
                dsimp only [evenDropStepSpec, bmEvenDropStepSpec]
                rw [(even_ptr_or1_props hallocEven).2, Nat.add_zero]
                apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
                exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h6, h5, h7, h8, h9⟩ Entails.rfl)
              (fun _ _ => Entails.rfl))
      }
    · have hm_len : MMAP_THRESHOLD ≤ len.toNat := by omega
      rcases hfits_mm hlen_pos hle_cap hm_len with ⟨hmp_ok, hmc_ok⟩
      have halloc_ok : DeserAllocBudgetOk len.toNat E.paFloor E.saFloor E.remW E.remCnt E.remMp E.remMc :=
        ⟨hlen_pos, by omega, hpa, hsa, fun h => absurd h hsl, fun _ => ⟨hmp_ok, hmc_ok⟩⟩
      have hlive_mm : MMAP_THRESHOLD ≤ len.toNat + 0 →
          freePhysRefund (len.toNat + 0) ≤ allocLiveMp E.liveMp len.toNat ∧ 1 ≤ allocLiveMc E.liveMc len.toNat := by
        intro _; rw [Nat.add_zero]; unfold allocLiveMp allocLiveMc; simp only [hsl, ↓reduceIte]; omega
      exact {
        vtEven := pl.symAddr promotableEvenVtableSym, fnDropEven := pl.symAddr promotableEvenDropSym
        hvt_even := hvt_even, hfrom_even := hfrom_even
        heapMid1 := fun _ => E.heapAfterAlloc len.toNat
        halloc_step := deser_alloc_step E len hlen_pos halloc_ok
        append_ops := fun allocPtr _ _ _ =>
          .fits hle_cap
            (deser_even_drop E hwireMod hbCtx allocPtr len _ _ _ _ _ _ _ hlive_mm
              (by
                rw [Nat.add_zero]
                have hw : allocRemW E.remW len.toNat = E.remW := by unfold allocRemW; simp [hsl]
                have hc : allocRemCnt E.remCnt len.toNat = E.remCnt := by unfold allocRemCnt; simp [hsl]
                have h1 : freeLiveMp (allocLiveMp E.liveMp len.toNat) len.toNat = E.liveMp := by
                  unfold freeLiveMp allocLiveMp; simp only [hsl, hm_len, ↓reduceIte]; omega
                have h2 : freeRemMp (allocRemMp E.remMp len.toNat) len.toNat = E.remMp := by
                  unfold freeRemMp allocRemMp; simp only [hsl, hm_len, ↓reduceIte]; omega
                have h3 : freeLiveMc (allocLiveMc E.liveMc len.toNat) len.toNat = E.liveMc := by
                  unfold freeLiveMc allocLiveMc; simp only [hsl, hm_len, ↓reduceIte]; omega
                have h4 : freeRemMc (allocRemMc E.remMc len.toNat) len.toNat = E.remMc := by
                  unfold freeRemMc allocRemMc; simp only [hsl, hm_len, ↓reduceIte]; omega
                rw [hw, hc, h1, h2, h3, h4]; exact Entails.rfl))
      }

theorem prost_bytes_merge_vec_deser_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (oldCap gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecDeserSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        oldCap gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc) := by
  let mG := mkPlainGuardIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 uCap wCap maxExtra (paFloor - mallocPhysCost 72) (saFloor - 64)
    remW remCnt remSlack liveMp remMp liveMc remMc
  have hwireG : ProtocolExtWire onExit pl ctx mG :=
    protocolExtWire_reheap hwire hwireMod hwireCtx hpl.runtime hrt (by simpa [mG] using hm) (by simp [mG])
  have hslowG : DecodeVarintSlowOk onExit pl ctx mG :=
    decodeVarintSlowOk_of_atom hwireG hslowCode hslowSym hslowVen
  have hsub_eq : prostBytesMergeSubStack mG = prostBytesMergeDeserSubStack := by
    simp [mG, prostBytesMergeSubStack, prostBytesMergeDeserSubStack]
  have hblk_eq : mG.Block = MallocngBlock γ := by simp [mG]
  have hm72_p := m72_phys_eq
  have hm72_s : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  let heapIn := DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  let heapOk : Nat → SepProp := fun len =>
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      (bmRemW remW oldCap len) (bmRemCnt remCnt oldCap len) (bmRemSlack remSlack oldCap len)
      (bmLiveMp liveMp oldCap len) (bmRemMp remMp oldCap len)
      (bmLiveMc liveMc oldCap len) (bmRemMc remMc oldCap len) 0 0
  let heapErr : SepProp :=
    ∃ₛ paOut saOut : Nat,
      ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut
  intro rb cap hsp hstack
  dsimp only [prostBytesMergeVecDeserSpec]
  refine Reaches.mono_pre (show _ ⊢
      ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
        bs.length ≤ 2097152 ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
        (∀ valBs bs', mergeBytes wt bs = some (valBs, bs') →
          BytesMergeDeserBudgetOk oldCap valBs.length paFloor saFloor
            remW remCnt remSlack liveMp remMp liveMc remMc)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        RustVecU8CapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn) by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0_wt, hx1, hx2, hbs_cap, hpa, hsa, hbud_ok⟩ => ?_
  let B : BytesMergeBackend ctx mG wt vecPtr oldCap bs heapIn heapOk heapErr := {
    paErr := mallocPhysCost 72
    saErr := 64
    hpaErr := Nat.le_refl _
    hsaErr := by omega
    hwireErr := hwireG
    h_to_err := by
      simpa [mG, heapIn] using deserPoolHeap_to_plainGuard γ pl
        (gid0 := gid0) (uCap := uCap) (wCap := wCap) (maxExtra := maxExtra)
        (paExit := paFloor - mallocPhysCost 72) (saExit := saFloor - 64)
        (paDeser := paFloor) (saDeser := saFloor)
        (remW := remW) (remCnt := remCnt) (remSlack := remSlack)
        (liveMmapPhys := liveMp) (remMmapPhys := remMp) (liveMmapCnt := liveMc) (remMmapCnt := remMc)
        (by omega) (by omega)
    h_from_err := by
      have h := plainGuard_to_deserPoolHeap γ pl gid0 uCap wCap maxExtra
        (paFloor - mallocPhysCost 72) (saFloor - 64) remW remCnt remSlack liveMp remMp liveMc remMc
      rw [show (paFloor - mallocPhysCost 72) + mallocPhysCost 72 = paFloor by omega,
          show (saFloor - 64) + 64 = saFloor by omega] at h
      simpa [mG, heapIn] using h
    h_err_out := fun pa sa hpa_o hsa_o => by
      dsimp only [heapErr, mG]; rw [mkPlainGuardIface_heap]
      refine Entails.trans (plainGuard_exit γ pl gid0 uCap wCap maxExtra
        (paFloor - mallocPhysCost 72) (saFloor - 64) remW remCnt remSlack liveMp remMp liveMc remMc pa sa) ?_
      refine Entails.trans ?_ (sepExists_intro _ ((paFloor - mallocPhysCost 72) + pa))
      refine Entails.trans ?_ (sepExists_intro _ ((saFloor - 64) + sa))
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
    h_zero_heap := by
      dsimp only [heapIn, heapOk, bmRemW, bmRemCnt, bmRemSlack, bmLiveMp, bmRemMp, bmLiveMc, bmRemMc]
      simp only [Nat.not_lt_zero, ↓reduceIte]; exact Entails.rfl
    pos_plan := fun hwt len rest hdec hlen_ne hlen_le => by
      subst hwt
      have hbud := hbud_ok (rest.take len.toNat) (rest.drop len.toNat) (mergeBytes_of_ok hdec hlen_le)
      rw [List.length_take_of_le hlen_le] at hbud
      rw [hblk_eq, hsub_eq]
      exact deser_pos_plan
        ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, γ, hpl, hrt, hm,
          gid0, uCap, wCap, maxExtra, paFloor, saFloor, remW, remCnt, remSlack, liveMp, remMp, liveMc, remMc⟩
        halloc hwireMod hwireCtx vecPtr len oldCap hlen_ne hbud
  }
  have hgen := prost_bytes_merge_vec_gen_atom_ok mG wt vecPtr bufPtrPtr slicePtr dataPtr dq
    oldBs bs oldCap heapIn heapOk heapErr B hpl hcodecs hrt hslowG
    rb cap hsp (by dsimp only [prostBytesMergeVecGenSpec]; rw [hsub_eq]; exact hstack)
  dsimp only [prostBytesMergeVecGenSpec] at hgen
  rw [hblk_eq] at hgen
  have hcap_eq : RustVecU8CapOwn = BmVecCapOwn := rfl
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hgen)
  · rw [hcap_eq]
    refine Entails.trans (show _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗
        (BmVecCapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn) by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left
      (φ := rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ bs.length < 2 ^ 62)
      ⟨hx0_wt, hx1, hx2, by omega⟩ Entails.rfl)) ?_
    sep_perm
  · intro pc'
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases mergeBytes wt bs with
    | none =>
      dsimp only [heapErr]
      refine Entails.trans (show _ ⊢
          (∃ₛ paOut saOut : Nat, ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) ∗
          (RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own (MallocngBlock γ) rb'.x0) by sep_perm) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_mono fun _ => ?_
      rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_mono fun _ => by sep_perm
    | some _ => exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.PoolAlloc4e5
