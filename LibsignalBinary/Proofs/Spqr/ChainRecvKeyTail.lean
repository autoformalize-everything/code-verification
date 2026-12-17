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
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# SPQR v1.6.0 `Chain::recv_key` Shared Exits & Post-Advance Tail (`LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail`)

Proves the shared 128-byte epilogue (`0x0f8 .. 0x110`) and post-advance GC + final key derivation tail
(`0x268 .. 0x2d8 -> 0x0f8 .. 0x110`) of `Chain::recv_key` (`chainRecvKeyAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (KeyHistory ChainEpochDirection ChainEpoch Chain chainNextInfo spqrHkdfWith)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn VecDequeChainEpochOwn ChainOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom cst32Off0Atom cst16Off100Atom
  SpqrChainPlacement SpqrChainCodeCtx cst16Off100Atom_bytes128 hkdfToSliceCallSpec sliceConcat2CallSpec add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit decide_ofNat64_le_iff)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_split_uninit reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.KeyHistory (reaches_with_rodata next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (split_bytes32_as_u128x2 VecDequeAt pack_vecDequeOwn_of_at)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (rev32U32 pack_recvKey_ok_32)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet (recv_gc_loop)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (bv64_umulh_eq)

/-! ## 1. Saved Callee-Saved Frame & Shared Epilogue (`0x0f8 .. 0x110`) -/

/-- Saved callee-saved GPR slots `[spF + 0x30 .. spF + 0x80)` of `Chain::recv_key`'s 128-byte
stack frame (including the 8-byte uninitialized gap at `[spF + 0x48 .. spF + 0x50)`). -/
@[expose] def CalleeSavedSlotsRecv128 (rb0 : AtomSep.MachineRegs) : SepProp :=
  let spF := rb0.sp - 128#64
  ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗
  ptsToUninit (spF + 0x48#64) 8 ∗
  ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Shared epilogue (`0x0f8 .. 0x110`): restores `x19..x25, x29, x30`, frees the 128-byte stack
frame, and returns to `rb0.x30` preserving any spatial postcondition `P`. -/
theorem recv_epilogue_f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl) (P : SepProp) (rb0 rb : AtomSep.MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat) (hsn_ge : 128 ≤ stackNeed)
    (hsp : rb.sp = rb0.sp - 128#64) (hcs : RecvCsPreserved rb0 rb) :
    let spF := rb0.sp - 128#64
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xf8#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
        ptsToUninit spF 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb0.sp stackNeed ∗ P) := by
  intro spF
  have _hcs_raw : AtomSep.CalleeSavedPreserved rb0 { rb0 with x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, simd := rb.simd } := hcs
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only [spF] at *; simp only [hsp]
  conv in regsOwn rb => rw [hrb]
  dsimp only [CalleeSavedSlotsRecv128, spF]; sym_steps to 0x110; sym_stack_free; sym_ret

/-! ## 2. Post-GC Final Key Derivation (`0x294 .. 0x2d8 -> 0x0f8 .. 0x110`) -/

section RecvKeyTailProof
attribute [local irreducible] spqrHkdfWith

private theorem cst16Off100_split_u64 :
    leBytes128 0x0000000000000020_0000000000000000#128 = leBytes64 0#64 ++ leBytes64 32#64 := by decide

private theorem spqrHkdfWith_salt0_eq (F : ShaState → List (BitVec 8) → ShaState) (ikm info : List (BitVec 8)) (len : Nat) :
    spqrHkdfWith F [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
      0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ikm info len =
    spqrHkdfWith F (List.replicate 32 0#8) ikm info len := congrArg (fun s => spqrHkdfWith F s ikm info len) rfl

private theorem bv_umulh_trimSize_mul36_eq (p : CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    36#64 + BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.zeroExtend 64 p.maxOooKeysOrDefault * 11#64) *
        1844674407370955162#128) >>> 64) * 36#64 = BitVec.ofNat 64 (p.trimSize * 36) := by
  rw [show (1844674407370955162#128 : BitVec 128) = BitVec.zeroExtend 128 (0x9999999999999999#64 ^^^ 0x8000000000000003#64) by decide,
    bv64_umulh_eq]; exact ChainRecvKeyPure.bv_trimSize_mul36_eq p

private theorem gcLoop_length_le {self prevGc : KeyHistory} {h : List (BitVec 8)}
    {params : CryptoVerification.LibsignalSpqrV1.ChainParamsPB} {i : Nat}
    (hok : KeyHistory.gcLoop self h params i = .ok prevGc) : prevGc.data.length ≤ self.data.length := by
  induction hk : self.data.length - i using Nat.strong_induction_on generalizing i self with
  | ind d ih =>
    by_cases hj : i < self.data.length
    · rw [ChainRecvKeyGet.gcLoop_step hj] at hok; split at hok; · cases hok
      · split at hok
        · have hr : (self.remove i params).data.length < self.data.length := by
            unfold KeyHistory.remove KeyHistory.KEY_SIZE; split <;> simp [List.length_take] <;> omega
          exact Nat.le_trans (ih ((self.remove i params).data.length - i) (by omega) hok rfl) (by omega)
        · exact ih (self.data.length - (i + 36)) (by omega) hok rfl
    · rw [ChainRecvKeyGet.gcLoop_done hj] at hok; cases hok; exact Nat.le_refl _

@[expose] def RecvTailPost (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (epochIndex paRem saRem stackNeed : Nat)
    (ch : Chain) (targetLink : ChainEpoch) (self1 : ChainEpochDirection) (prevGc : KeyHistory)
    (rb0 : AtomSep.MachineRegs) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
      AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb0.sp stackNeed ∗
      (∃ₛ (next' outKey : List (BitVec 8)) (ctr' : BitVec 32),
        ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr =
          .ok (next', ctr', (ctr', outKey))⌝ ∗
        ChainOwn block selfPtr .full
          { ch with
            links := ch.links.set epochIndex
              { targetLink with recv := { ctr := ctr', next := next', prev := prevGc } } } ∗
        ByteVecResultOwn block sretPtr .full (.ok outKey) ∗
        heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32))
          (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32)))

set_option maxHeartbeats 800000 in
private theorem recv_key_derive_294 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed stackNeed : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl) (hro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ ptr req pa sa, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (sretPtr selfPtr bufPtr linkPtr nextPtr prevPtr' : BitVec 64) (cap head epochIndex capN capP' paRem saRem : Nat)
    (ch : Chain) (targetLink : ChainEpoch) (self1 : ChainEpochDirection) (prevGc : KeyHistory)
    (padSelf padR : List (BitVec 8)) (Rfocus : SepProp) (rb0 rb : AtomSep.MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat)
    (hsn_nki : 304 + concatStackNeed + hkdfStackNeed + freeStackNeed ≤ stackNeed) (hsn_al : 128 + allocStackNeed ≤ stackNeed)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64) (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hnext_ne : nextPtr ≠ 0#64) (hcapN_ge : 32 ≤ capN) (hcapN_lt63 : capN < 2 ^ 63)
    (hnext_cap_bnd : nextPtr.toNat + capN ≤ 2 ^ 64) (hnext_len : self1.next.length = 32)
    (hctr_ne : self1.ctr ≠ 0xffffffff#32) (hgc_le : prevGc.data.length ≤ capP')
    (hcapP_lt63 : capP' < 2 ^ 63) (hprev_ne : prevPtr' ≠ 0#64) (hprev_bnd : prevPtr'.toNat + capP' ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4) (hpadR : padR.length = 4)
    (hrep_focus : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ Rfocus ⊢ VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep'))
    (hpa : mallocPhysCost 35 + mallocPhysCost 32 ≤ paRem) (hsa : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saRem)
    (hsp : rb.sp = rb0.sp - 128#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = linkPtr + 0x68#64) (hx22 : rb.x22 = linkPtr) (hcs : RecvCsPreserved rb0 rb) :
    let spF := rb0.sp - 128#64
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 36 ∗ ptsToUninit (spF + 44#64) 4 ∗
        CalleeSavedSlotsRecv128 rb0 ∗ ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗
        ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗ ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
        ptsTo nextPtr .full self1.next ∗ VecTail m.Block capN nextPtr 32 ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗ ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
        ptsTo (linkPtr + 0x6c#64) .full padR ∗
        (if capP' = 0 then emp else ptsTo prevPtr' .full prevGc.data ∗ ptsToUninit (prevPtr' + BitVec.ofNat 64 prevGc.data.length) (capP' - prevGc.data.length) ∗ m.Block prevPtr' capP') ∗
        Rfocus ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paRem saRem)
      (RecvTailPost F m.Heap m.Block sretPtr selfPtr epochIndex paRem saRem stackNeed ch targetLink self1 prevGc rb0) := by
  intro spF
  have hven_nki := hpl.ven_recv_nki2; have hven_sh := hpl.ven_recv_shim1; have hven_al := hpl.ven_recv_alloc1; have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd48 : spF.toNat + 48 ≤ 2 ^ 64 := by omega
  have houtPair_bnd : (spF + 8#64).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 36) (by omega)
  have hctr_bnd : (linkPtr + 0x68#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 104) (n2 := 4) (by omega)
  have hrb : rb = { rb with sp := spF, x19 := sretPtr, x21 := linkPtr + 0x68#64, x22 := linkPtr } := by
    cases rb; dsimp only [spF] at *; simp only [hsp, hx19, hx21, hx22]
  conv in regsOwn rb => rw [hrb]
  sym_steps to 0x2a0
  sym_call (AbiCallOk.mono_stackNeed (need' := stackNeed - 128) (by dsimp only [KeyHistory.nextKeyInternalSpec]; omega)
    (next_key_internal_atom_ok F m (spF + 8#64) nextPtr (linkPtr + 0x68#64) self1.next self1.ctr paRem saRem concatStackNeed hkdfStackNeed freeStackNeed hpl hctx hro_cst32 hconcat hhkdf hdealloc))
  sym_open_inv as ⟨hnki_eq, hnext'_len, houtKey_len⟩
  rw [spqrHkdfWith_salt0_eq] at hnki_eq hnext'_len houtKey_len ⊢
  generalize (spqrHkdfWith F (List.replicate 32 0#8) self1.next (toBEBytes 4 (self1.ctr + 1#32) ++ chainNextInfo) 64) = genr8r at hnki_eq hnext'_len houtKey_len ⊢
  let ctr' := self1.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
  let recv' : ChainEpochDirection := { ctr := ctr', next := next', prev := prevGc }
  let ch' : Chain := { ch with links := ch.links.set epochIndex { targetLink with recv := recv' } }
  refine reaches_split_ptsTo (linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 64 8]
  have hpack_ce :
      (ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗ ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗
        ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr) ∗ ptsTo (linkPtr + 0x48#64) .full (leBytes64 32#64) ∗
        ptsTo nextPtr .full next' ∗ VecTail m.Block capN nextPtr 32 ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗
        ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗ ptsTo (linkPtr + 0x6c#64) .full padR ∗
        (if capP' = 0 then emp else ptsTo prevPtr' .full prevGc.data ∗ ptsToUninit (prevPtr' + BitVec.ofNat 64 prevGc.data.length) (capP' - prevGc.data.length) ∗ m.Block prevPtr' capP')) ⊢
      ChainEpochOwn m.Block linkPtr .full { targetLink with recv := recv' } := by
    have hnext'_le : next'.length ≤ capN := by rw [hnext'_len]; omega
    have hnext_pack : (ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗ ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr) ∗
        ptsTo (linkPtr + 0x48#64) .full (leBytes64 32#64) ∗ ptsTo nextPtr .full next' ∗ VecTail m.Block capN nextPtr 32) ⊢ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' := by
      unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ capN); apply Entails.trans _ (sepExists_intro _ nextPtr)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 56) (n2 := 24) (by omega), hnext'_le, hcapN_lt63, hnext_ne, hnext_cap_bnd⟩ Entails.rfl)
      rw [spqrByteVec_body_eq m.Block hnext'_le, hnext'_len, addr_add_nat_add linkPtr 56 8, addr_add_nat_add linkPtr 56 16, show BitVec.ofNat 64 32 = 32#64 from rfl]; sep_perm
    have hprev_pack : (ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗
        (if capP' = 0 then emp else ptsTo prevPtr' .full prevGc.data ∗ ptsToUninit (prevPtr' + BitVec.ofNat 64 prevGc.data.length) (capP' - prevGc.data.length) ∗ m.Block prevPtr' capP')) ⊢
        SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full prevGc.data := by
      unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ capP'); apply Entails.trans _ (sepExists_intro _ prevPtr')
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 80) (n2 := 24) (by omega), hgc_le, hcapP_lt63, hprev_ne, hprev_bnd⟩ Entails.rfl)
      simp only [ite_true, addr_add_nat_add linkPtr 80 8, addr_add_nat_add linkPtr 80 16]; sep_perm
    unfold ChainEpochOwn; dsimp only; refine Entails.trans ?_ (pure_sepConj_intro_left hlink_bnd Entails.rfl)
    refine sepConj_mono_right _ ?_; unfold ChainEpochDirOwn; apply Entails.trans _ (sepExists_intro _ padR)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 56) (n2 := 56) hlink_bnd, hpadR⟩ Entails.rfl)
    rw [addr_add_nat_add linkPtr 56 24, addr_add_nat_add linkPtr 56 48, addr_add_nat_add linkPtr 56 52]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (AtomSep.sepConj_mono hnext_pack hprev_pack)) (by sep_perm))
  sep_rw [hpack_ce]; sep_rw [hrep_focus { targetLink with recv := recv' }]; sep_rw [pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch'.links]
  have hpack_chain :
      (VecDequeChainEpochOwn m.Block selfPtr .full ch'.links ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf) ⊢ ChainOwn m.Block selfPtr .full ch' := by
    unfold ChainOwn; apply Entails.trans _ (sepExists_intro _ padSelf); exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
  sep_rw [hpack_chain]
  have houtKey_split := split_bytes32_as_u128x2 houtKey_len
  conv in ptsTo (spF + 0xc#64) .full outKey => rw [houtKey_split]
  refine reaches_split_ptsTo (spF + 0xc#64) (leBytes128 (word128OfBytesLE outKey 0)) (leBytes128 (word128OfBytesLE outKey 16)) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show spF + 0xc#64 + BitVec.ofNat 64 (leBytes128 (word128OfBytesLE outKey 0)).length = spF + 0x1c#64 from addr_add_nat_add spF 12 16]
  sym_call hshim; sym_steps to 0x2b0
  sym_call (AbiCallOk.mono_stackNeed (need' := stackNeed - 128) (by dsimp only [rdlAllocSpec]; omega) (halloc (paRem - mallocPhysCost 35) (saRem - mallocSlotsCost 35)))
  sym_bind_regs rb_out; let outPtr := rb_out.x0; sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
  change outPtr ≠ 0#64 at hout_ne; have hcbz_out := beq_false_of_ne hout_ne; dsimp only [outPtr, rb_out] at hcbz_out
  refine reaches_with_rodata cst16Off100Atom hro_cst16_100 fun _ => ?_; rw [cst16Off100Atom_bytes128]
  have hcode_ra : (ctx ∗ ptsTo (pl.atomAddr cst16Off100Atom.id) .discarded (leBytes128 0x0000000000000020_0000000000000000#128)) ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _) hcode
  refine reaches_split_uninit sretPtr 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show sretPtr + BitVec.ofNat 64 16 = sretPtr + 0x10#64 from rfl]
  have hreq32 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  rw [hreq32] at hout_bnd ⊢; sym_steps to 0xf8; rw [← houtKey_split]
  conv in ptsTo sretPtr _ _ => rw [cst16Off100_split_u64]
  refine reaches_split_ptsTo sretPtr (leBytes64 0#64) (leBytes64 32#64) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl]
  sep_rw [pack_recvKey_ok_32 m.Block sretPtr outPtr outKey hsret_bnd houtKey_len hout_ne hout_bnd]
  refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0xc#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x1c#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  have hsp_mg := ptsToUninit_eq_segments [8, 4, 16, 16, 4] spF (by decide)
  dsimp only [listNatSum, UninitSegments] at hsp_mg; simp only [BitVec.add_assoc] at hsp_mg; rw [Nat.sub_sub paRem, Nat.sub_sub saRem]
  have hpack_ex :
      (ChainOwn m.Block selfPtr .full ch' ∗ ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
        m.Heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32)) (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32))) ⊢
      (∃ₛ (n' ok' : List (BitVec 8)) (c' : BitVec 32),
        ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr = .ok (n', c', (c', ok'))⌝ ∗
        ChainOwn m.Block selfPtr .full { ch with links := ch.links.set epochIndex { targetLink with recv := { ctr := c', next := n', prev := prevGc } } } ∗
        ByteVecResultOwn m.Block sretPtr .full (.ok ok') ∗
        m.Heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32)) (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32))) := by
    apply Entails.trans _ (sepExists_intro _ next'); apply Entails.trans _ (sepExists_intro _ outKey)
    apply Entails.trans _ (sepExists_intro _ ctr'); exact Entails.trans (by sep_perm) (pure_sepConj_intro_left hnki_eq Entails.rfl)
  sep_rw [hpack_ex]; sym_bind_regs rbf8
  exact Reaches.mono_pre (by rw [hsp_mg]; sep_perm) (recv_epilogue_f8 hcode_ra _ rb0 rbf8 hsp0 hsp_ge (by omega) rfl (by by_recv_cs))

/-! ## 3. Full Post-Advance Tail (`0x268 .. 0x2d8 -> 0x0f8 .. 0x110`) -/

set_option maxHeartbeats 800000 in
/-- Executes the post-advance tail (`0x268 .. 0x2d8 -> 0x0f8 .. 0x110`): checks the `trimSize * 36`
threshold, runs `KeyHistory::gc` (`0x390 .. 0x3b8` + `recv_gc_loop`) when needed, derives the
target key via `next_key_internal`, allocates the 32-byte output `Vec<u8>`, and returns. -/
theorem recv_key_tail_268 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed stackNeed : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl) (hro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (hconcat : ∀ (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64) (bs0 bs1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64) (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat), AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (sretPtr selfPtr bufPtr linkPtr nextPtr prevPtr' : BitVec 64) (cap head epochIndex capN capP' paRem saRem : Nat)
    (ch : Chain) (targetLink : ChainEpoch) (idx : BitVec 32) (self1 : ChainEpochDirection) (prevGc : KeyHistory)
    (padSelf padR : List (BitVec 8)) (Rfocus : SepProp) (rb0 rb : AtomSep.MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat)
    (hsn_nki : 304 + concatStackNeed + hkdfStackNeed + freeStackNeed ≤ stackNeed) (hsn_al : 128 + allocStackNeed ≤ stackNeed)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64) (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hnext_ne : nextPtr ≠ 0#64) (hcapN_ge : 32 ≤ capN) (hcapN_lt63 : capN < 2 ^ 63) (hnext_cap_bnd : nextPtr.toNat + capN ≤ 2 ^ 64)
    (hnext_len : self1.next.length = 32) (hctr_step : self1.ctr.toNat + 1 = idx.toNat)
    (hprev_le : self1.prev.data.length ≤ capP') (hcapP_lt63 : capP' < 2 ^ 63) (hprev_ne : prevPtr' ≠ 0#64) (hprev_bnd : prevPtr'.toNat + capP' ≤ 2 ^ 64)
    (hgc_ok : KeyHistory.gc self1.prev self1.ctr ch.params = .ok prevGc) (hpadSelf : padSelf.length = 4) (hpadR : padR.length = 4)
    (hrep_focus : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ Rfocus ⊢ VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep'))
    (hpa : mallocPhysCost 35 + mallocPhysCost 32 ≤ paRem) (hsa : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saRem)
    (hsp : rb.sp = rb0.sp - 128#64) (hx29 : rb.x29 = rb0.sp - 128#64 + 0x30#64) (hx8 : rb.x8.truncate 32 = self1.ctr)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = linkPtr + 0x68#64) (hx22 : rb.x22 = linkPtr)
    (hx23 : rb.x23 = BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault) (hcs : RecvCsPreserved rb0 rb) :
    let spF := rb0.sp - 128#64
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x268#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 36 ∗ ptsToUninit (spF + 44#64) 4 ∗ CalleeSavedSlotsRecv128 rb0 ∗
        ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗ ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗
        ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗ ptsTo nextPtr .full self1.next ∗ VecTail m.Block capN nextPtr 32 ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗ ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
        ptsTo (linkPtr + 0x6c#64) .full padR ∗
        (if capP' = 0 then emp else ptsTo prevPtr' .full self1.prev.data ∗ ptsToUninit (prevPtr' + BitVec.ofNat 64 self1.prev.data.length) (capP' - self1.prev.data.length) ∗ m.Block prevPtr' capP') ∗
        Rfocus ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paRem saRem)
      (RecvTailPost F m.Heap m.Block sretPtr selfPtr epochIndex paRem saRem stackNeed ch targetLink self1 prevGc rb0) := by
  intro spF
  have hctr_ne : self1.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd48 : spF.toNat + 0x30 ≤ 2 ^ 64 := by omega
  let w8Full := rb.x8; have hw8_tr : w8Full.truncate 32 = self1.ctr := hx8
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretPtr,
      x21 := linkPtr + 0x68#64, x22 := linkPtr, x23 := BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault } := by
    cases rb; dsimp only [spF, w8Full] at *; simp only [hsp, hx29, hx19, hx21, hx22, hx23]
  conv in regsOwn rb => rw [hrb]
  have hmax_lt32 := ch.params.maxOooKeysOrDefault.isLt
  have htrim_lt64 : ch.params.trimSize * 36 < 2 ^ 64 := by dsimp only [CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize]; omega
  sym_steps to 0x28c
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [
      show (BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault).truncate 32 = ch.params.maxOooKeysOrDefault by simp,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 11#64) = 11#64 from rfl, show BitVec.zeroExtend 64 (BitVec.truncate 32 36#64) = 36#64 from rfl]
    rw [bv_umulh_trimSize_mul36_eq ch.params]
  have hcall_derive := fun prev' rb294 hle hsp' hx19' hx21' hx22' hcs' =>
    recv_key_derive_294 F m hpl hctx hcode hro_cst32 hro_cst16_100 hconcat hhkdf hshim halloc hdealloc sretPtr selfPtr bufPtr linkPtr nextPtr prevPtr'
      cap head epochIndex capN capP' paRem saRem ch targetLink self1 prev' padSelf padR Rfocus rb0 rb294 hsp0 hsp_ge hsn_nki hsn_al hsret_bnd hself_bnd
      hlink_bnd hnext_bnd hnext_ne hcapN_ge hcapN_lt63 hnext_cap_bnd hnext_len hctr_ne hle hcapP_lt63 hprev_ne hprev_bnd hpadSelf hpadR hrep_focus hpa hsa hsp' hx19' hx21' hx22' hcs'
  by_cases htrim : ch.params.trimSize * 36 ≤ self1.prev.data.length
  · have hbhs_trim : decide (BitVec.ofNat 64 (ch.params.trimSize * 36) ≤ BitVec.ofNat 64 self1.prev.data.length) = true := by
      rw [decide_ofNat64_le_iff htrim_lt64 (by omega), decide_eq_true_iff]; exact htrim
    have htrim_pos : 0 < self1.prev.data.length := by
      have : 1 ≤ ch.params.trimSize := by dsimp only [CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize]; omega
      omega
    have hcapP_ne0 : capP' ≠ 0 := by omega
    unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
    simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl, htrim, ↓reduceIte] at hgc_ok
    have hctr_ge_ooo : ¬ (self1.ctr < ch.params.maxOooKeysOrDefault) := fun hlt => by simp [hlt] at hgc_ok
    simp only [hctr_ge_ooo, ↓reduceIte] at hgc_ok
    have hblo_ooo : decide (w8Full.truncate 32 < ch.params.maxOooKeysOrDefault) = false := by rw [hw8_tr, decide_eq_false_iff_not]; exact hctr_ge_ooo
    simp only [hcapP_ne0, ↓reduceIte]
    refine reaches_split_uninit (spF + 8#64) 4 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    rw [show spF + 8#64 + BitVec.ofNat 64 4 = spF + 0xc#64 from addr_add_nat_add spF 8 4]
    sym_steps to 0x3b8; let horizon := self1.ctr - ch.params.maxOooKeysOrDefault
    conv in ptsTo (spF + 8#64) _ _ => rw [show (rev32_64 (BitVec.zeroExtend 64 (w8Full.truncate 32 - ch.params.maxOooKeysOrDefault))).truncate 32 = rev32U32 horizon by rw [hw8_tr]; rfl]
    sym_bind_regs rb3b8
    have hgc_loop := recv_gc_loop m hcode spF sretPtr linkPtr prevPtr' capP' horizon ch.params prevGc rb0 hspF_al hspF_bnd48 hlink_bnd hcapP_lt63 hprev_bnd
      self1.prev.data.length 0 self1.prev rb3b8 (by omega) htrim_pos hprev_le hgc_ok rfl rfl rfl rfl rfl rfl rfl rfl (by by_recv_cs)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hgc_loop ?_
    sym_open_inv as ⟨rb294, hsp294, _, hx19_294, hx21_294, hx22_294, hcs_294⟩
    refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit (spF + 8#64) 4 32 (by decide)
      (by rw [show spF + 8#64 + BitVec.ofNat 64 4 = spF + 0xc#64 from addr_add_nat_add spF 8 4]; sep_frame; exact Entails.rfl) ?_
    have hd := hcall_derive prevGc rb294 (Nat.le_trans (gcLoop_length_le hgc_ok) hprev_le) hsp294 hx19_294 hx21_294 hx22_294 hcs_294
    dsimp only at hd; simp only [hcapP_ne0, ↓reduceIte] at hd; exact Reaches.mono_pre (by sep_cancel) hd
  · have hbhs_trim : decide (BitVec.ofNat 64 (ch.params.trimSize * 36) ≤ BitVec.ofNat 64 self1.prev.data.length) = false := by
      rw [decide_ofNat64_le_iff htrim_lt64 (by omega), decide_eq_false_iff_not]; exact htrim
    have hgc_eq : self1.prev = prevGc := by
      unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
      simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl, htrim, ↓reduceIte] at hgc_ok; exact Except.ok.inj hgc_ok
    subst hgc_eq; sym_steps to 0x294; sym_bind_regs rb294
    have hd := hcall_derive self1.prev rb294 hprev_le rfl rfl rfl rfl (by by_recv_cs)
    dsimp only at hd; exact Reaches.mono_pre (by sep_perm) hd

end RecvKeyTailProof

end LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail
