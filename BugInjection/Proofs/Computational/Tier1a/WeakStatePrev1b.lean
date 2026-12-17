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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos
import LibsignalBinary.Proofs.Cli.HandshakeRawVec
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f

/-!
# `WeakState` `prost::encoding::bytes::merge` Contracts (`WeakStatePrev1b`)

Proves `handshake_bytes_merge_fresh_nonempty_ok` and
`handshake_bytes_merge_small64_nonempty_ok` for `handshakeBytesMergeAtom`
under `WeakStatePlacement` / `WeakStateDecryptPrekeyCtx`, reusing the upstream
specs from `LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b`.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b

open Arm64 AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng
  VerifiedLibraries.Mallocng.Pure VerifiedLibraries.MuslRust
  VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
  CryptoVerification.LibsignalProtoCodec
  LibsignalBinary.Proofs.Runtime.Spec LibsignalBinary.Proofs.Protocol.DefsLayout
  LibsignalBinary.Proofs.Protocol.DefsSpecsWire
  LibsignalBinary.Proofs.Cli.HandshakeBase
  LibsignalBinary.Proofs.Cli.HandshakeRawVec
  LibsignalBinary.Proofs.Cli.SmallDeserPool3
  LibsignalBinary.Proofs.Cli.ParseProstVarint1
  LibsignalBinary.Proofs.Cli.ParseProstBytes1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym bytesFromVecSym)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos (
  reaches_forget_ptsTo_keep_front reaches_split_pair_u64
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (
  reaches_cursor_bd bv64_sub_ofNat_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f (
  and_ff_u32_eq_two reaches_stack_bd
)

attribute [local irreducible] cliBytesMergeSubStack

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30
  promotableEvenDropInlineCallSpec_frameX16 promotableEvenDropInlineCallSpec_frameX30
  handshakeDoReserveFreshSpec_frameX16 handshakeDoReserveFreshSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30

/-- Shared `decode_varint_slow` callee assumption reused across `WeakStatePrev*`. -/
abbrev SlowVarintDep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∀ p s d dqO dqD b pa sa,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))

/-- Right-associated chain of adjacent `ptsToUninit` chunks starting at `p`. -/
def uninitChunks (p : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [k] => ptsToUninit p k
  | k :: ks => ptsToUninit p k ∗ uninitChunks (p + BitVec.ofNat 64 k) ks

theorem ptsToUninit_eq_chunks (p : BitVec 64) :
    ∀ (ks : List Nat), ks ≠ [] → p.toNat + ks.sum ≤ 2 ^ 64 →
      ptsToUninit p ks.sum = uninitChunks p ks
  | [], hne, _ => absurd rfl hne
  | [k], _, _ => by simp [uninitChunks]
  | k :: k' :: ks, _, hbd => by
    have hsum : (k :: k' :: ks).sum = k + (k' :: ks).sum := rfl
    have hbd' : p.toNat + (k + (k' :: ks).sum) ≤ 2 ^ 64 := hsum ▸ hbd
    have h1 := uninit_split_at p 0 k (k + (k' :: ks).sum) (by omega) hbd'
    simp only [BitVec.add_zero, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left] at h1
    have hbd2 : (p + BitVec.ofNat 64 k).toNat + (k' :: ks).sum ≤ 2 ^ 64 := by
      have ha : (p + BitVec.ofNat 64 k).toNat ≤ p.toNat + (BitVec.ofNat 64 k).toNat := by
        rw [BitVec.toNat_add]; exact Nat.mod_le _ _
      have hb : (BitVec.ofNat 64 k).toNat ≤ k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      omega
    rw [hsum, h1, ptsToUninit_eq_chunks _ (k' :: ks) (by simp) hbd2]; rfl

/-- Empty `Vec<u8>` header `(cap = 0, ptr = 1, len = 0)` at `p`. -/
abbrev EmptyVecU8 (p : BitVec 64) : SepProp :=
  ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64

private theorem abi_conseq_pre {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec}
    (hpre : ∀ rb, s2.pre rb ⊢ s1.pre rb) (h : AbiCallOk onExit addr ctx s1)
    (hst : s1.stackNeed ≤ s2.stackNeed := by exact Nat.le_refl _)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.post rb rb' := by exact fun _ _ => Entails.rfl) :
    AbiCallOk onExit addr ctx s2 :=
  AbiCallOk.conseq hst hpre hpost h

private def callRetRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) :
    MachineRegs := r1

private def bmAllocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (targetReq pa sa : Nat) (c1P c1S : Nat → Nat) :
    AbiSpec where
  stackNeed := m.mallocStackNeed
  pre := fun rb => ⌜rb.x0.toNat = targetReq ∧ rb.x1 = 1#64⌝ ∗ m.Heap pa sa
  post := fun rb rb' =>
    let ptr := rb'.x0; let req := rb.x0.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap (pa - c1P req) (sa - c1S req)

private #derive_abi_frames bmAllocSpec

private def bmReserveSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (targetReq pa1 sa1 : Nat) (c2P c2S : Nat → Nat) : AbiSpec where
  stackNeed := 112 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.toNat + rb.x2.toNat = targetReq ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ m.Heap pa1 sa1
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ m.Block newPtr newCap ∗
      m.Heap (pa1 - c2P newCap) (sa1 - c2S newCap)

private #derive_abi_frames bmReserveSpec

attribute [local simp]
  bmAllocSpec_frameX16 bmAllocSpec_frameX30 bmReserveSpec_frameX16 bmReserveSpec_frameX30

private abbrev HsBytesGenPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (paEnd saEnd : Nat) (rb : MachineRegs) :
    BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (224 + cliBytesMergeSubStack m) ∗
    (⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64
          ((encodeVarint (BitVec.ofNat 64 payload.length)).length + payload.length)) rest ∗
      ptsTo dataPtr dq (encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)) ∗
      m.Heap paEnd saEnd)

private structure BmEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (payload rest : List (BitVec 8)) (pa sa paSub saSub : Nat)
  (c1P c1S c2P c2S : Nat → Nat) (rb : MachineRegs)
  (hsp : rb.sp.toNat % 16 = 0) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
  (hpos : 1 ≤ payload.length) (hmax : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ)
  (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
  (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
  (hres_call : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
    (bmReserveSpec m vecPtr oldPtr payload.length
      (pa - c1P payload.length) (sa - c1S payload.length) c2P c2S))
  (hpa_end : pa - paSub ≤ pa - c1P payload.length -
    c2P (rawVecGrowCap 0 payload.length) + freePhysRefund (payload.length + 0))
  (hsa_end : sa - saSub ≤ sa - c1S payload.length -
    c2S (rawVecGrowCap 0 payload.length))

private abbrev BmEnv.vBs {onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : BmEnv (ctx := ctx) m) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 e.payload.length)

private abbrev BmEnv.bs {onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : BmEnv (ctx := ctx) m) : List (BitVec 8) := e.vBs ++ (e.payload ++ e.rest)

private abbrev BmEnv.len {onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : BmEnv (ctx := ctx) m) : BitVec 64 := BitVec.ofNat 64 e.payload.length


private theorem BmEnv.len_props {onExit pl ctx} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (e : BmEnv (ctx := ctx) m) :
    e.payload.length ≤ rawVecGrowCap 0 e.payload.length ∧
    rawVecGrowCap 0 e.payload.length < 2 ^ 63 ∧
    e.payload.length < 2 ^ 63 ∧ e.len.toNat = e.payload.length ∧ e.len ≠ 0#64 := by
  have hge := rawVecGrowCap_ge_req 0 e.payload.length
  have h63 := Nat.lt_of_le_of_lt e.hmax max_malloc_req_lt_pow63
  have htn : e.len.toNat = e.payload.length := by
    dsimp only [BmEnv.len]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hge, h63, by omega, htn, fun hz => ?_⟩
  have ht := congrArg BitVec.toNat hz; rw [htn] at ht
  change e.payload.length = 0 at ht; have := e.hpos; omega

/-! ## Stage 2 (`+0x1f4..+0x280`): Reserve Fresh + Copy-Out + Drop `Bytes` -/

private theorem hs_bytes_merge_out_at_1f4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r2 : MachineRegs}
    {m : MallocngIface onExit pl} (e : BmEnv (ctx := ctx) m)
    (vtEven fnDropEven allocPtr : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hdrop_even : ∀ dataVal slicePtr off len pa sa,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed)
          dataVal slicePtr off len pa sa))
    (hsp224 : 224 + cliBytesMergeSubStack m ≤ e.rb.sp.toNat)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + e.payload.length ≤ 2 ^ 64)
    (hs : BytesMergeSavedRegs e.rb r2) (hx19 : r2.x19 = e.vecPtr) (hx23 : r2.x23 = 0#64) :
    Reaches onExit (pl.atomAddr handshakeBytesMergeAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea e.rb (cliBytesMergeSubStack m) ∗
        ptsToUninit (e.rb.sp - 224#64) 56 ∗
        ptsToUninit ((e.rb.sp - 224#64) + 56#64) 16 ∗ ptsToUninit ((e.rb.sp - 224#64) + 72#64) 16 ∗
        ptsToU64 ((e.rb.sp - 224#64) + 88#64) .full e.len ∗
        ptsToU64 ((e.rb.sp - 224#64) + 96#64) .full allocPtr ∗
        ptsToU64 ((e.rb.sp - 224#64) + 104#64) .full e.len ∗
        ptsTo ((e.rb.sp - 224#64) + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 ((e.rb.sp - 224#64) + 128#64) .full e.len ∗
        ptsToU64 ((e.rb.sp - 224#64) + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsToUninit ((e.rb.sp - 224#64) + 144#64) 8 ∗ ptsToUninit ((e.rb.sp - 224#64) + 152#64) 8 ∗
        ptsToU64 e.vecPtr .full 0#64 ∗ ptsToU64 (e.vecPtr + 8#64) .full e.oldPtr ∗
        ptsToU64 (e.vecPtr + 16#64) .full 0#64 ∗
        ptsTo allocPtr .full e.payload ∗ m.Block allocPtr e.payload.length ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
          (e.dataPtr + BitVec.ofNat 64 (e.vBs.length + e.payload.length)) e.rest ∗
        ptsTo e.dataPtr e.dq e.bs ∗
        m.Heap (e.pa - e.c1P e.payload.length) (e.sa - e.c1S e.payload.length))
      (HsBytesGenPost m e.vecPtr e.bufPtrPtr e.slicePtr e.dataPtr e.dq
        e.payload e.rest (e.pa - e.paSub) (e.sa - e.saSub) e.rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := ws_ctx_bytes_merge e.hctx
  have hv2a8 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0x2a8
  have hv244 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0x244
  have hsp0_224 : (e.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hres_stack := (cliBytesMergeSubStack_bounds m).2.2.2.1
  have hdrop_stack := (cliBytesMergeSubStack_bounds m).2.2.2.2.2.1
  obtain ⟨hnew_ge, hnew63, hlen63, hlen_toNat, hlen_ne⟩ := e.len_props
  rcases sp_off_eq (e.rb.sp - 224#64) with ⟨_, _, _, _, _, _, h88_8, _, _, _, _⟩
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr2 : r2 = { r2 with
      x19 := e.vecPtr, x23 := 0#64, x29 := (e.rb.sp - 224#64) + 160#64, sp := (e.rb.sp - 224#64) } := by
    cases r2; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl
  rw [hr2]; sym_steps; sym_branch hblo_dead
  · exfalso; simp [BitVec.not_lt_zero] at hblo_dead
  sym_steps; sym_branch hbhi_cap
  swap
  · exfalso; have hnot : ¬ (0#64 < e.len - 0#64) := by simpa using hbhi_cap
    exact hnot (by rw [BitVec.sub_zero, BitVec.lt_def, hlen_toNat]; exact e.hpos)
  sym_steps
  have h0_sub : (e.len - 0#64).toNat = e.payload.length := by rw [BitVec.sub_zero, hlen_toNat]
  have hres1 : 0 + e.len.toNat = e.payload.length := by rw [Nat.zero_add, hlen_toNat]
  have hres2 : e.vecPtr.toNat + 16 ≤ 2 ^ 64 := by have := e.hvec24; omega
  sym_call e.hres_call
  have hcs_res : CalleeSavedPreserved _ _ := ‹_›
  have hs_res := bmSavedRegs_after_call hs hcs_res
  sym_open_inv as ⟨dstPtr, hdstNe, _, _, hdstBd⟩
  simp only [Nat.zero_add, hlen_toNat] at hdstBd ⊢
  let newCap := rawVecGrowCap 0 e.payload.length
  sym_steps; sym_branch hbls_fit
  swap
  · exfalso; have hnot : ¬ (e.len - 0#64 ≤ BitVec.ofNat 64 newCap - 0#64) := by simpa using hbls_fit
    exact hnot (by rw [BitVec.sub_zero, BitVec.sub_zero, BitVec.le_def, hlen_toNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]; exact hnew_ge)
  sym_branch hcbz_len
  · exfalso; exact hlen_ne (eq_of_beq hcbz_len)
  have hd0 : ptsToUninit dstPtr newCap = ptsToUninit (dstPtr + 0#64) (newCap - 0) := by
    rw [BitVec.add_zero, Nat.sub_zero]
  rw [hd0, uninit_split_at dstPtr 0 e.payload.length newCap (by dsimp [newCap]; omega) hdstBd,
    BitVec.add_zero]
  sym_steps
  have hmout1 : e.payload.length = (e.len - 0#64).toNat := h0_sub.symm
  have hmout2 : (dstPtr + 0#64).toNat + (e.len - 0#64).toNat ≤ 2 ^ 64 := by
    rw [BitVec.add_zero, h0_sub]; omega
  have hmout3 : (allocPtr + 0#64).toNat + (e.len - 0#64).toNat ≤ 2 ^ 64 := by
    rw [BitVec.add_zero, h0_sub]; exact hallocBd
  sym_call (ws_memcpy_uninit_ok (onExit := onExit) .full e.payload e.hpl e.hrt_ctx)
  have hcs_m : CalleeSavedPreserved _ _ := ‹_›
  have hs_m := bmSavedRegs_after_call hs_res hcs_m
  sym_open_inv as ⟨_⟩; sym_steps to 0x254
  refine reaches_forget_ptsTo_keep_front allocPtr e.payload e.payload.length rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_vtable_slot hvt_even ?_
  sym_steps; apply reaches_drop_vtable_slot
  have hor1 := even_ptr_or1_props hallocEven
  have h_u : ptsToUninit allocPtr e.payload.length ⊢
      ptsToUninit ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (e.payload.length + 0) := by
    rw [hor1.2, Nat.add_zero]; exact Entails.rfl
  have h_b : m.Block allocPtr e.payload.length ⊢
      m.Block ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (e.payload.length + 0) := by
    rw [hor1.2, Nat.add_zero]; exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [h_u]; sep_rw [h_b]; exact Entails.rfl) ?_
  have hd2 : allocPtr + e.len =
      ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 e.payload.length := by
    rw [hor1.2]
  have hd3 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  have hd4 : (allocPtr ||| 1#64).getLsbD 0 = true := hor1.1
  have hd5 : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) ≠ 0#64 := by rw [hor1.2]; exact hallocNe
  have hd7 : 1 ≤ e.payload.length + 0 := by have := e.hpos; omega
  have hd8 : e.payload.length + 0 < 2 ^ 63 := by omega
  have hd9 : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64).toNat + (e.payload.length + 0) ≤
      2 ^ 64 := by rw [hor1.2, Nat.add_zero]; exact hallocBd
  sym_call (hdrop_even (allocPtr ||| 1#64) (allocPtr + e.len) e.payload.length 0
    (e.pa - e.c1P e.payload.length - e.c2P newCap) (e.sa - e.c1S e.payload.length - e.c2S newCap))
  have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
  have hs_drop := bmSavedRegs_after_call hs_m hcs_drop
  sym_steps
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 88#64) e.len allocPtr h88_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 128#64) e.len (allocPtr ||| 1#64)
    (by rw [BitVec.add_assoc]) (by sep_frame; exact Entails.rfl) ?_
  refine bm_reaches_forget_scratch (e.rb.sp - 224#64)
    (leBytes64 e.len ++ leBytes64 allocPtr) (leBytes64 e.len)
    (leBytes64 vtEven ++ leBytes64 allocPtr) (leBytes64 e.len ++ leBytes64 (allocPtr ||| 1#64))
    (leBytes64 0#64) (by omega) (by simp [leBytes64]) (by simp [leBytes64])
    (by simp [leBytes64]) (by simp [leBytes64]) (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_stack_free; sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun rb' =>
    StackBelow e.rb.sp (224 + cliBytesMergeSubStack m) ∗
    (⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block e.vecPtr .full e.payload ∗
      CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
        (e.dataPtr + BitVec.ofNat 64 (e.vBs.length + e.payload.length)) e.rest ∗
      ptsTo e.dataPtr e.dq e.bs ∗ m.Heap (e.pa - e.paSub) (e.sa - e.saSub)))
    rfl (csp_of_epilogue (rEnd := rEnd) hs_drop) ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left rfl Entails.rfl)))
  rw [Nat.zero_add, Nat.add_comm (cliBytesMergeSubStack m) 224]
  sep_rw [pack_rustVecU8Own m.Block e.vecPtr dstPtr newCap e.payload
    (by have := e.hpos; omega) e.hvec24 hnew_ge hnew63 hdstNe hdstBd]
  sep_rw [m.Heap_mono e.hpa_end e.hsa_end]; sep_frame

/-! ## Stage 1 (`+0x00..+0x1f4`) & Public Fresh / Small64 Contracts -/

private theorem hs_bytes_merge_mid_to_1f4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rA : MachineRegs}
    {m : MallocngIface onExit pl} (e : BmEnv (ctx := ctx) m)
    (vtEven fnDropEven allocPtr : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hfrom_even : ∀ vecPtr bufPtr sretPtr len dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenCallSpec vtEven 48 vecPtr bufPtr sretPtr len dq))
    (hdrop_even : ∀ dataVal slicePtr off len pa sa,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed)
          dataVal slicePtr off len pa sa))
    (hbs62 : e.bs.length < 2 ^ 62)
    (hsp224 : 224 + cliBytesMergeSubStack m ≤ e.rb.sp.toNat)
    (hbpp_bd : e.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : e.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata_bd : e.dataPtr.toNat + e.bs.length ≤ 2 ^ 64)
    (hrem_bd : (e.dataPtr + BitVec.ofNat 64 e.vBs.length).toNat +
      (e.payload ++ e.rest).length ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (halloc16 : allocPtr.toNat % 16 = 0)
    (hallocBd : allocPtr.toNat + e.payload.length ≤ 2 ^ 64)
    (hs_a : BytesMergeSavedRegs e.rb rA)
    (hx0_a : rA.x0 = allocPtr) (hx19_a : rA.x19 = e.vecPtr)
    (hx20_a : rA.x20 = e.len) (hx21_a : rA.x21 = e.len)
    (hx22_a : rA.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))
    (hx24_a : rA.x24 = e.slicePtr) :
    Reaches onExit (pl.atomAddr handshakeBytesMergeAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rA ∗ BytesMergeSavedArea e.rb (cliBytesMergeSubStack m) ∗
        ptsToUninit (e.rb.sp - 224#64) 160 ∗
        ptsToU64 e.vecPtr .full 0#64 ∗ ptsToU64 (e.vecPtr + 8#64) .full e.oldPtr ∗
        ptsToU64 (e.vecPtr + 16#64) .full 0#64 ∗
        ptsToU64 e.bufPtrPtr .full e.slicePtr ∗
        ptsToU64 e.slicePtr .full (e.dataPtr + BitVec.ofNat 64 e.vBs.length) ∗
        ptsToU64 (e.slicePtr + 8#64) .full (BitVec.ofNat 64 (e.payload ++ e.rest).length) ∗
        ptsTo e.dataPtr e.dq e.bs ∗
        ptsToUninit allocPtr e.payload.length ∗ m.Block allocPtr e.payload.length ∗
        m.Heap (e.pa - e.c1P e.payload.length) (e.sa - e.c1S e.payload.length))
      (HsBytesGenPost m e.vecPtr e.bufPtrPtr e.slicePtr e.dataPtr e.dq
        e.payload e.rest (e.pa - e.paSub) (e.sa - e.saSub) e.rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := ws_ctx_bytes_merge e.hctx
  have hv164 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0x164
  have hv1f0 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0x1f0
  have hfrom_stack := (cliBytesMergeSubStack_bounds m).1
  have hsp0_bd : (e.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  obtain ⟨_, _, hlen63, hlen_toNat, hlen_ne⟩ := e.len_props
  have hrem_len : (e.payload ++ e.rest).length = e.payload.length + e.rest.length :=
    List.length_append
  have hbs_len : e.bs.length = e.vBs.length + (e.payload.length + e.rest.length) := by
    dsimp only [BmEnv.bs]; rw [List.length_append, hrem_len]
  let restPtr := e.dataPtr + BitVec.ofNat 64 e.vBs.length
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs_a.1; have hx29_r := hs_a.2.1
  have hrA : rA = { rA with
      x0 := allocPtr, x19 := e.vecPtr, x20 := e.len, x21 := e.len,
      x22 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64), x24 := e.slicePtr,
      x29 := (e.rb.sp - 224#64) + 160#64, sp := (e.rb.sp - 224#64) } := by
    cases rA; dsimp at hx0_a hx19_a hx20_a hx21_a hx22_a hx24_a hsp_r hx29_r
    subst hx0_a hx19_a hx20_a hx21_a hx22_a hx24_a hsp_r hx29_r; rfl
  rw [hrA]; sym_branch hcbz_ptr
  · exfalso; exact hallocNe (eq_of_beq hcbz_ptr)
  rw [bm_scratch_split (e.rb.sp - 224#64) (by omega)]
  have hmin_eq : (if decide (e.len < BitVec.ofNat 64 (e.payload.length + e.rest.length)) = true
      then e.len else BitVec.ofNat 64 (e.payload.length + e.rest.length)) = e.len := by
    simp only [decide_eq_true_eq]
    exact csel_min_eq_left (by rw [hlen_toNat]; omega) (by omega)
  sym_steps; sym_branch hcbz_23
  · exfalso; have hz := eq_of_beq hcbz_23; rw [hmin_eq] at hz; exact hlen_ne hz
  sym_steps; sym_branch hblo_2c
  · exfalso; simp [BitVec.not_lt_zero] at hblo_2c
  sym_steps; sym_branch hbls_34
  swap
  · exfalso; rw [hmin_eq] at hbls_34; simp at hbls_34
  let raw9 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then e.len >>> 10
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then e.len.sshiftRight 10
    else e.len >>> 10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 54 - 1)
  let sub9 := BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) -
    BitVec.ofNat 64 (countLeadingZeros raw9)
  let dWord := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) |||
    ((if decide (sub9 < 7#64) = true then sub9
      else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) <<< 2)
  have hd_eq : dWord = 1#64 ||| ((if sub9 < 7#64 then sub9 else 7#64) <<< 2) := by
    dsimp only [dWord]; simp only [decide_eq_true_eq]; rfl
  have hd_props := bytesMut_data_props sub9
  rcases sp_off_eq (e.rb.sp - 224#64) with
    ⟨hoff72, _, hoff48, _, _, _, h88_8, h88_16, h112_8, h112_16, h112_24⟩
  have h56_8 : ((e.rb.sp - 224#64) + 56#64) + 8#64 = (e.rb.sp - 224#64) + 64#64 := by bv_omega
  have h64_8 : ((e.rb.sp - 224#64) + 64#64) + 8#64 = (e.rb.sp - 224#64) + 72#64 := by bv_omega
  have h72_8 : ((e.rb.sp - 224#64) + 72#64) + 8#64 = (e.rb.sp - 224#64) + 80#64 := by bv_omega
  refine reaches_split_pair_u64 ((e.rb.sp - 224#64) + 56#64) allocPtr 0#64 h56_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_pair_u64 ((e.rb.sp - 224#64) + 72#64) e.len dWord h72_8
    (by sep_frame; exact Entails.rfl) ?_
  have hsplit_bs : ptsTo e.dataPtr e.dq e.bs =
      (ptsTo e.dataPtr e.dq e.vBs ∗
        (ptsTo restPtr e.dq e.payload ∗
          ptsTo (restPtr + BitVec.ofNat 64 e.payload.length) e.dq e.rest)) := by
    dsimp only [BmEnv.bs, restPtr, BmEnv.vBs] at hbs_len hdata_bd hrem_bd ⊢
    rw [ptsTo_append (by rw [hrem_len]; omega), ptsTo_append (by omega)]
  rw [hsplit_bs]; sym_steps; rw [hmin_eq]
  have hmin1 : e.payload.length = e.len.toNat := hlen_toNat.symm
  have hmin2 : allocPtr.toNat + e.len.toNat ≤ 2 ^ 64 := by rw [hlen_toNat]; exact hallocBd
  have hmin3 : restPtr.toNat + e.len.toNat ≤ 2 ^ 64 := by
    rw [hlen_toNat]; dsimp only [restPtr] at hrem_bd ⊢; omega
  rw [show ∀ p, ptsToUninit p e.payload.length = ptsToUninit p e.len.toNat from
    fun _ => by rw [hlen_toNat]]
  sym_call (ws_memcpy_uninit_ok (onExit := onExit) e.dq e.payload e.hpl e.hrt_ctx)
  have hcs_m : CalleeSavedPreserved _ _ := ‹_›
  have hs_m := bmSavedRegs_after_call hs_a hcs_m
  sym_open_inv as ⟨_⟩
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (show _ ⊢ (ptsTo e.dataPtr e.dq e.vBs ∗
      (ptsTo restPtr e.dq e.payload ∗
        ptsTo (restPtr + BitVec.ofNat 64 e.payload.length) e.dq e.rest)) ∗ _ by
      sep_frame; exact Entails.rfl))) ?_
  rw [← hsplit_bs]
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 64#64) 0#64 e.len h64_8
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hblo_6c
  · exfalso; simp at hblo_6c
  sym_steps; sym_branch hbhs_80
  · exfalso; have hhs : 2 ^ 64 ≤ (0#64 : BitVec 64).toNat + e.len.toNat := by simpa using hbhs_80
    simp [hlen_toNat] at hhs; omega
  sym_steps; sym_branch hblo_90
  · exfalso; have hlt : BitVec.ofNat 64 (e.payload ++ e.rest).length < e.len := by simpa using hblo_90
    rw [BitVec.lt_def, hlen_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (e.payload ++ e.rest).length < 2 ^ 64), hrem_len] at hlt; omega
  refine reaches_split_pair_u64 ((e.rb.sp - 224#64) + 64#64) e.len e.len h64_8
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1a8
  refine reaches_pair_u64 e.slicePtr restPtr (BitVec.ofNat 64 (e.payload ++ e.rest).length) rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcbnz_ac
  · exfalso; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, csel_zero_min_eq_zero] at hcbnz_ac
    exact hcbnz_ac trivial
  sym_steps; sym_branch htbnz_b8
  swap
  · exfalso; have hd0 : dWord.getLsbD 0 = true := by rw [hd_eq]; simp
    rw [hd0] at htbnz_b8; cases htbnz_b8
  sym_steps to 0x1cc
  apply reaches_set_x23 0#64 (by rw [hd_eq]; exact hd_props.2)
  sym_steps to 0x1f0
  refine reaches_prep_vec88 (e.rb.sp - 224#64) (a' := e.len) (b' := allocPtr) (c' := e.len)
    (by sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
  have hf1 := hoff72; have hf2 := hoff48; have hf3 := hlen_ne
  have hf4 := even_ptr_lsb_false halloc16
  have hf5 : ((e.rb.sp - 224#64) + 88#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hf6 : ((e.rb.sp - 224#64) + 112#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  sym_call (hfrom_even ((e.rb.sp - 224#64) + 88#64) allocPtr ((e.rb.sp - 224#64) + 112#64) e.len .full)
  have hcs_from : CalleeSavedPreserved _ _ := ‹_›
  have hs_from := bmSavedRegs_after_call hs_m hcs_from
  dsimp only [VecU8HeaderOwn, BytesValOwn]
  rw [h88_8, h88_16, h112_16, h112_24]
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 112#64) vtEven allocPtr h112_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 56#64) allocPtr _ h56_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair_u64 ((e.rb.sp - 224#64) + 56#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pair_u64 ((e.rb.sp - 224#64) + 72#64) e.len dWord h72_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair_u64 ((e.rb.sp - 224#64) + 72#64) (by sep_frame; exact Entails.rfl) ?_
  have hsub_rem : BitVec.ofNat 64 (e.payload.length + e.rest.length) - e.len =
      BitVec.ofNat 64 e.rest.length := by
    rw [BmEnv.len, bv64_sub_ofNat_eq (by omega) (by omega)]; simp
  have hnew_cur_bd : (e.dataPtr + BitVec.ofNat 64 (e.vBs.length + e.payload.length)).toNat +
      e.rest.length ≤ 2 ^ 64 := by
    have hcb := cursor_advance_bound hdata_bd (k := e.vBs.length + e.payload.length) (by omega)
    rwa [show e.bs.length - (e.vBs.length + e.payload.length) = e.rest.length by omega] at hcb
  have hpack_cur :
      (ptsToU64 e.bufPtrPtr .full e.slicePtr ∗
        ptsTo e.slicePtr .full
          (leBytes64 (e.dataPtr + BitVec.ofNat 64 (e.vBs.length + e.payload.length)) ++
            leBytes64 (BitVec.ofNat 64 (e.payload.length + e.rest.length) - e.len))) ⊢
      CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
        (e.dataPtr + BitVec.ofNat 64 (e.vBs.length + e.payload.length)) e.rest := by
    rw [hsub_rem, LibsignalBinary.Proofs.Cli.ParseProstVarint1.ptsToU64_pair_eq]
    unfold CliProstBufCursorOwn
    exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_cur_bd⟩ (by sep_perm)
  apply reaches_perm_from_2nd
  · exact hs_bytes_merge_out_at_1f4 e vtEven fnDropEven allocPtr hvt_even hdrop_even
      hsp224 hallocNe (even_ptr_lsb_false halloc16) hallocBd hs_from rfl rfl
  · dsimp only [BytesMergeSavedArea]
    exact Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))

private theorem handshake_bytes_merge_gen_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (e : BmEnv (ctx := ctx) m)
    (hx0_wt : e.rb.x0.truncate 8 = 2#8) (hx1 : e.rb.x1 = e.vecPtr)
    (hx2 : e.rb.x2 = e.bufPtrPtr) (hbs62 : e.bs.length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ e.pa) (hs72 : mallocSlotsCost 72 ≤ e.sa)
    (hrt : RuntimeSatisfiesModule pl) (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : SlowVarintDep ctx m)
    (ha_call : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (bmAllocSpec m e.payload.length e.pa e.sa e.c1P e.c1S)) :
    Reaches onExit (pl.atomAddr handshakeBytesMergeAtom.id)
      (ctx ∗ regsOwn e.rb ∗ StackBelow e.rb.sp (224 + cliBytesMergeSubStack m) ∗
        (ptsToU64 e.vecPtr .full 0#64 ∗ ptsToU64 (e.vecPtr + 8#64) .full e.oldPtr ∗
          ptsToU64 (e.vecPtr + 16#64) .full 0#64 ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr e.dataPtr e.bs ∗
          ptsTo e.dataPtr e.dq e.bs ∗ m.Heap e.pa e.sa))
      (HsBytesGenPost m e.vecPtr e.bufPtrPtr e.slicePtr e.dataPtr e.dq
        e.payload e.rest (e.pa - e.paSub) (e.sa - e.saSub) e.rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := ws_ctx_bytes_merge e.hctx
  have hv30 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0x30
  have hvb4 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0xb4
  have hvc8 := e.hpl.no_veneers handshakeBytesMergeAtom.id 0xc8
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ :=
    hwire.bytes_empty_and_even
  have hsub_dec := (cliBytesMergeSubStack_bounds m).2.2.1
  have halloc_stack := (cliBytesMergeSubStack_bounds m).2.2.2.2.2.2
  obtain ⟨_, _, hlen63, hlen_toNat, hlen_ne⟩ := e.len_props
  have hrem_len : (e.payload ++ e.rest).length = e.payload.length + e.rest.length :=
    List.length_append
  have hbs64 : e.bs.length < 2 ^ 64 := by omega
  refine reaches_stack_bd (by sep_frame; exact Entails.rfl) fun hsp224 => ?_
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp_bd hsl_bd hdata_bd => ?_
  have hsp0_bd : (e.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hsp_rb := e.hsp
  sym_stack_alloc 224
  have hu224 := ptsToUninit_eq_chunks (e.rb.sp - 224#64) [160, 16, 16, 16, 16] (by decide) hsp0_bd
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hu224
  rw [show 224 + cliBytesMergeSubStack m - 224 = cliBytesMergeSubStack m by omega, hu224]
  have hs0 : BytesMergeSavedRegs e.rb
      { e.rb with x29 := (e.rb.sp - 224#64) + 160#64, sp := (e.rb.sp - 224#64) } :=
    ⟨rfl, rfl, CalleeSavedPreserved.refl _⟩
  have hwmask_eq := and_ff_u32_eq_two hx0_wt
  sym_steps; sym_branch hbne_wt
  · exfalso; rw [hwmask_eq] at hbne_wt; simp at hbne_wt
  sym_steps
  have hdec_len2 : (encodeVarint e.len).length + (e.payload.length + e.rest.length) < 2 ^ 64 := by
    have h1 : ((encodeVarint e.len) ++ (e.payload ++ e.rest)).length < 2 ^ 64 := hbs64
    simpa only [List.length_append] using h1
  sym_call (ws_handshake_decode_varint_encode_ok m e.bufPtrPtr e.slicePtr e.dataPtr e.dq
    e.len (e.payload ++ e.rest) e.pa e.sa e.hpl e.hctx hwire
    (hslow e.bufPtrPtr e.slicePtr e.dataPtr .full e.dq e.bs e.pa e.sa))
  have hcs_d : CalleeSavedPreserved _ _ := ‹_›
  have hs_d := bmSavedRegs_after_call hs0 hcs_d
  sym_open_inv as ⟨hx0_0, hx1_len⟩
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
  sym_steps; rw [hx0_0, hx1_len]
  sym_steps; sym_branch hbhs_rem
  swap
  · exfalso; have hnot : ¬ (e.len ≤ BitVec.ofNat 64 (e.payload ++ e.rest).length) := by
      simpa using hbhs_rem
    exact hnot (by rw [BitVec.le_def, hlen_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (e.payload ++ e.rest).length < 2 ^ 64), hrem_len]; omega)
  sym_branch htbz_63
  swap
  · exfalso; rw [getLsbD_63_false_of_toNat_lt (by rw [hlen_toNat]; exact hlen63)] at htbz_63
    cases htbz_63
  sym_branch hcbz_ac
  · exfalso; exact hlen_ne (eq_of_beq hcbz_ac)
  sym_steps; sym_call (hrt.rust_no_alloc_shim_ok (onExit := onExit) e.hrt_ctx)
  have hcs_s : CalleeSavedPreserved _ _ := ‹_›
  have hs_s := bmSavedRegs_after_call hs_d hcs_s
  sym_steps
  have ha1 : e.len.toNat = e.payload.length := hlen_toNat
  have ha2 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  sym_call ha_call
  have hcs_a : CalleeSavedPreserved _ _ := ‹_›
  have hs_a := bmSavedRegs_after_call hs_s hcs_a
  rw [hlen_toNat]; sym_open_inv as ⟨hallocNe, halloc16, _, hallocBd⟩
  let allocPtr := (callRetRegs hcs_a).x0
  sym_bind_regs rA
  have hs_rA : BytesMergeSavedRegs e.rb rA :=
    ⟨rfl, rfl, { hs_a.2.2 with
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
      x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
      x29_eq := rfl, sp_eq := rfl }⟩
  refine Reaches.mono_pre (by dsimp only [BytesMergeSavedArea]; sep_frame)
    (hs_bytes_merge_mid_to_1f4 e vtEven fnDropEven allocPtr hvt_even hfrom_even hdrop_even
      hbs62 hsp224 hbpp_bd hsl_bd hdata_bd hrem_bd hallocNe halloc16 hallocBd
      hs_rA rfl hx1 rfl rfl rfl rfl)

theorem handshake_bytes_merge_fresh_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : SlowVarintDep ctx m) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeFreshSpec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeBytesMergeFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hvec24, hpos, hbs62, hmax, hp72, hs72, hpa_in, hsa_in⟩ => ?_
  have hnew_ge := rawVecGrowCap_ge_req 0 payload.length
  dsimp only [bytesMergeFreshPhys, bytesMergeFreshSlots] at hpa_in hsa_in
  let e : BmEnv (ctx := ctx) m :=
    ⟨vecPtr, oldPtr, bufPtrPtr, slicePtr, dataPtr, dq, payload, rest,
     physAvail, slotsAvail, bytesMergeFreshPhys payload.length, bytesMergeFreshSlots payload.length,
     mallocPhysCost, mallocSlotsCost, mallocPhysCost, mallocSlotsCost,
     rb, hsp, hvec24, hpos, hmax, hpl, hctx, hrt_ctx,
     abi_conseq_pre (fun _ => pure_sepConj_elim_left fun ⟨hr0, hreq, h16⟩ =>
       pure_sepConj_intro_left ⟨hr0, h16, by rw [hreq]; exact hmax,
         by rw [hreq]; omega, by rw [hreq]; omega⟩ Entails.rfl)
       (ws_handshake_do_reserve_fresh_ok m vecPtr oldPtr
         (physAvail - mallocPhysCost payload.length)
         (slotsAvail - mallocSlotsCost payload.length) hpl hctx hrt_ctx hm hrt)
       (hst := by dsimp only [handshakeDoReserveFreshSpec, bmReserveSpec]; omega),
     by dsimp only [bytesMergeFreshPhys]; omega, by dsimp only [bytesMergeFreshSlots]; omega⟩
  exact handshake_bytes_merge_gen_ok e hx0 hx1 hx2 hbs62 hp72 hs72 hrt hwire hslow
    (abi_conseq_pre (fun r => pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => by
      dsimp only [e] at hr0
      exact pure_sepConj_intro_left ⟨by omega, by omega, by rw [hr1]; decide,
        by rw [hr1]; change 1 ≤ r.x0.toNat; omega, by rw [hr0]; omega, by rw [hr0]; omega⟩ Entails.rfl)
      (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm))

theorem handshake_bytes_merge_small64_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : SlowVarintDep ctx m) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeSmall64Spec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeBytesMergeSmall64Spec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hvec24, hpos, h64, hbs62, hp72, hs72, hpa_in, hsa_in⟩ => ?_
  have hcap64 := rawVecGrowCap_zero_le_64 h64
  have hmax : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hcap64 (by unfold MAX_MALLOC_REQ; decide)
  let e : BmEnv (ctx := ctx) m :=
    ⟨vecPtr, oldPtr, bufPtrPtr, slicePtr, dataPtr, dq, payload, rest,
     physAvail, slotsAvail, 4424, 4,
     (fun _ => DESER_SMALL_ALLOC_PHYS), (fun _ => DESER_SMALL_ALLOC_SLOTS),
     (fun _ => DESER_SMALL_ALLOC_PHYS), (fun _ => DESER_SMALL_ALLOC_SLOTS),
     rb, hsp, hvec24, hpos, hmax, hpl, hctx, hrt_ctx,
     abi_conseq_pre (fun _ => pure_sepConj_elim_left fun ⟨hr0, hreq, h16⟩ =>
       pure_sepConj_intro_left ⟨hr0, h16, by rw [hreq]; exact hcap64,
         by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩ Entails.rfl)
       (ws_handshake_do_reserve_small64_ok m.Heap m.Block vecPtr oldPtr
         (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
         m.mallocStackNeed hpl hctx hrt_ctx hrt (halloc64 _ _)),
     by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩
  exact handshake_bytes_merge_gen_ok e hx0 hx1 hx2 hbs62 hp72 hs72 hrt hwire hslow
    (abi_conseq_pre (fun _ => pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => by
      dsimp only [e] at hr0
      exact pure_sepConj_intro_left ⟨by omega, by omega, hr1,
        by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩ Entails.rfl)
      (halloc64 physAvail slotsAvail))

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b
