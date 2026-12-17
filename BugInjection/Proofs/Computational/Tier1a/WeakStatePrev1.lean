/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.SmallDeserPool3
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b

/-!
# `WeakState` `Chain::merge` Contract (`WeakStatePrev1`)

Proves `handshake_chain_merge_fresh_ok` (`handshakeChainMergeFreshSpec`) for
`handshakeMessageMergeChainAtom` (`352i`) under `WeakStatePlacement` /
`WeakStateDecryptPrekeyCtx`, reusing upstream pure definitions and specs from
`LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1*`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1

open Arm64 AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng
  VerifiedLibraries.Mallocng.Pure VerifiedLibraries.RustStd
  CryptoGames.LibsignalSession CryptoVerification.LibsignalProtoCodec
  LibsignalBinary.Proofs.Runtime.Spec LibsignalBinary.Proofs.Protocol.DefsLayout
  LibsignalBinary.Proofs.Protocol.DefsSpecsWire
  LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol
  LibsignalBinary.Proofs.Cli.HandshakeBase
  LibsignalBinary.Proofs.Cli.HandshakeClone0
  LibsignalBinary.Proofs.Cli.SmallDeserPool3
  LibsignalBinary.Proofs.Cli.ParseProstVarint1
  LibsignalBinary.Proofs.Cli.ParseProstBytes1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
  BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b
open Arm64.Process (ProcessOutcome)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (
  mem_recomb_seg reaches_cursor_bd bv64_ule_ofNat_false bv64_sub_ofNat_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e (
  VecProtoMessageKeyCapOwn ProtoChainCapOwn protoChainCapOwn_to_own
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f (
  and_ff_u32_eq_two reaches_stack_bd
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement ws_ctx_merge_chain
  ws_handshake_decode_varint_some_ok ws_handshake_decode_varint_encode_ok
)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeSmall64Spec_frameX16 handshakeBytesMergeSmall64Spec_frameX30
  rawVecGrowOneExactSpec_frameX16 rawVecGrowOneExactSpec_frameX30
attribute [local irreducible]
  mallocPhysCost mallocSlotsCost WeakStateDecryptPrekeyCtx RuntimeLoadedCtx

/-! ## 1. Shared Environment & Cursor/Vec Packing Helpers -/

private structure ChainEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) where
  (chainPtr bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac) (rb : MachineRegs)
  (hsp : rb.sp.toNat % 16 = 0)
  (hsp240 : 240 + chainMergeSubStack m pops ≤ rb.sp.toNat)
  (hch_al : chainPtr.toNat % 8 = 0) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
  (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
  (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
  (hcode : ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl)
  (hwire : ProtocolExtWire onExit pl ctx m)
  (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
    (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
  (hgrow_mk : ∀ hdrPtr oldBuf c used pa sa,
    AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
      (rawVecGrowOneExactSpec 104 m.Heap m.Block hdrPtr oldBuf c used pa sa
        (112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed))))
  (hslow : SlowVarintDep ctx m)

private abbrev ChainEnv.sp0 {onExit pl ctx} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (e : ChainEnv (ctx := ctx) m pops) : BitVec 64 := e.rb.sp - 240#64

private abbrev ChainRegs19_24 (r r' : MachineRegs) : Prop :=
  r'.x19 = r.x19 ∧ r'.x20 = r.x20 ∧ r'.x21 = r.x21 ∧
  r'.x22 = r.x22 ∧ r'.x23 = r.x23 ∧ r'.x24 = r.x24

private theorem ChainRegs19_24.refl (r : MachineRegs) : ChainRegs19_24 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ChainRegs19_24.trans {a b c : MachineRegs}
    (hab : ChainRegs19_24 a b) (hbc : ChainRegs19_24 b c) : ChainRegs19_24 a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.1.trans hab.2.2.1,
   hbc.2.2.2.1.trans hab.2.2.2.1, hbc.2.2.2.2.1.trans hab.2.2.2.2.1,
   hbc.2.2.2.2.2.trans hab.2.2.2.2.2⟩


private theorem bv64_not_le_add {a b : Nat} (hab : a + b < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 (a + b))) : False :=
  h (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt hab]; omega)

private theorem bv64_sub_add_ofNat {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
  rw [bv64_sub_ofNat_eq (by omega) hab]; simp

private theorem delim_recomb (curPtr bodyPtr : BitVec 64) (dq : Dfrac) (tag : BitVec 8)
    (vLen body : List (BitVec 8)) (hv : vLen = encodeVarint (BitVec.ofNat 64 body.length))
    (hbp : bodyPtr = curPtr + BitVec.ofNat 64 (1 + vLen.length))
    (h : 1 + vLen.length + body.length < 2 ^ 64) :
    bodyPtr + BitVec.ofNat 64 body.length = curPtr + BitVec.ofNat 64 (encodeDelimited tag body).length ∧
    (ptsTo curPtr dq [tag] ∗ ptsTo (curPtr + 1#64) dq vLen ∗ ptsTo bodyPtr dq body) =
      ptsTo curPtr dq (encodeDelimited tag body) := by
  have hseg : encodeDelimited tag body = [tag] ++ (vLen ++ body) := by simp [encodeDelimited, hv]
  have hsl : (encodeDelimited tag body).length = 1 + vLen.length + body.length := by
    rw [hseg]; simp; omega
  have hbp' : (curPtr + 1#64) + BitVec.ofNat 64 vLen.length = bodyPtr := by
    rw [hbp]; exact bv_add_ofNat_assoc curPtr 1 vLen.length (by omega)
  have h1 : (ptsTo (curPtr + 1#64) dq vLen ∗ ptsTo bodyPtr dq body) =
      ptsTo (curPtr + 1#64) dq (vLen ++ body) := by
    rw [← hbp']; exact (ptsTo_append (by simp; omega)).symm
  have h2 : (ptsTo curPtr dq [tag] ∗ ptsTo (curPtr + 1#64) dq (vLen ++ body)) =
      ptsTo curPtr dq (encodeDelimited tag body) := by
    rw [hseg]; exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag]) (bs2 := vLen ++ body)
      (by simp [List.length_append]; omega)).symm
  exact ⟨by rw [hbp, bv_add_ofNat_assoc curPtr _ _ (by omega), hsl], by rw [h1, h2]⟩

private theorem pack_cursor {b s c : BitVec 64} {bs : List (BitVec 8)}
    (hb : b.toNat + 8 ≤ 2 ^ 64) (hs : s.toNat + 16 ≤ 2 ^ 64)
    (hc : c.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 b .full s ∗ ptsToU64 s .full c ∗
      ptsToU64 (s + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      CliProstBufCursorOwn b s c bs :=
  pure_sepConj_intro_left ⟨hb, hs, hc⟩ Entails.rfl

private theorem pack_empty_vec_mk_cap0 (block : BitVec 64 → Nat → SepProp)
    {hdrPtr : BitVec 64} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 8#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      VecProtoMessageKeyCapOwn block 0 hdrPtr .full [] := by
  unfold VecProtoMessageKeyCapOwn
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [List.length_nil, Nat.mul_zero, ↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hhdr, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩ Entails.rfl

private theorem pack_nonempty_vec_mk_cap (block : BitVec 64 → Nat → SepProp)
    {chainPtr bufPtr' : BitVec 64} {cap' : Nat} {mks : List ProtoMessageKeyData}
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) (hle : mks.length ≤ cap')
    (hcne : cap' ≠ 0) (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64) :
    (ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
      ptsTo (chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 mks.length)) ∗
      ProtoMessageKeySliceOwn block bufPtr' .full mks ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap' - mks.length)) ∗
      block bufPtr' (104 * cap')) ⊢
      VecProtoMessageKeyCapOwn block cap' (chainPtr + 48#64) .full mks := by
  unfold VecProtoMessageKeyCapOwn
  have hhdr24 : (chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  refine Entails.trans ?_ (sepExists_intro _ bufPtr')
  simp only [hcne, ↓reduceIte, show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
    show (chainPtr + 48#64) + 16#64 = chainPtr + 64#64 by bv_omega]
  exact pure_sepConj_intro_left ⟨hhdr24, hle, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
    (by dsimp only [ptsToU64]; sep_frame)

/-! ## 2. Unified Loop-Head Tag, `u32`, & `bytes` Steps (`+0x368`, `+0x244`, `+0xa8`) -/

private inductive MergeLoop | ck368 | mk244 | chainA8 deriving DecidableEq

private def MergeLoop.entryOff : MergeLoop → BitVec 64
  | .ck368 => 0x368#64 | .mk244 => 0x244#64 | .chainA8 => 0xa8#64
private def MergeLoop.callOff : MergeLoop → Nat
  | .ck368 => 0x37c | .mk244 => 0x258 | .chainA8 => 0xbc
private def MergeLoop.postOff : MergeLoop → BitVec 64
  | .ck368 => 0x380#64 | .mk244 => 0x25c#64 | .chainA8 => 0xc0#64
private def MergeLoop.remReg (r : MachineRegs) : MergeLoop → BitVec 64
  | .ck368 => r.x25 | .mk244 => r.x25 | .chainA8 => r.x21

private theorem regs_eq_loop25 (r : MachineRegs) {v19 v20 v25 v29 vsp : BitVec 64}
    (h19 : r.x19 = v19) (h20 : r.x20 = v20) (h25 : r.x25 = v25)
    (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with x19 := v19, x20 := v20, x25 := v25, x29 := v29, sp := vsp } := by
  cases r; dsimp at h19 h20 h25 h29 hsp; subst h19 h20 h25 h29 hsp; rfl

private theorem regs_eq_loop21 (r : MachineRegs) {v19 v20 v21 v29 vsp : BitVec 64}
    (h19 : r.x19 = v19) (h20 : r.x20 = v20) (h21 : r.x21 = v21)
    (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with x19 := v19, x20 := v20, x21 := v21, x29 := v29, sp := vsp } := by
  cases r; dsimp at h19 h20 h21 h29 hsp; subst h19 h20 h21 h29 hsp; rfl

private theorem regs_eq_tag_ck (r : MachineRegs) {v0 v1 v19 v20 v25 v29 vsp : BitVec 64}
    (h0 : r.x0 = v0) (h1 : r.x1 = v1) (h19 : r.x19 = v19) (h20 : r.x20 = v20)
    (h25 : r.x25 = v25) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
        x0 := v0, x1 := v1, x19 := v19, x20 := v20, x25 := v25, x29 := v29, sp := vsp } := by
  cases r; dsimp at h0 h1 h19 h20 h25 h29 hsp; subst h0 h1 h19 h20 h25 h29 hsp; rfl

private theorem regs_eq_tag_mk (r : MachineRegs) {v0 v1 v19 v20 v22 v25 v29 vsp : BitVec 64}
    (h0 : r.x0 = v0) (h1 : r.x1 = v1) (h19 : r.x19 = v19) (h20 : r.x20 = v20)
    (h22 : r.x22 = v22) (h25 : r.x25 = v25) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
        x0 := v0, x1 := v1, x19 := v19, x20 := v20,
        x22 := v22, x25 := v25, x29 := v29, sp := vsp } := by
  cases r; dsimp at h0 h1 h19 h20 h22 h25 h29 hsp; subst h0 h1 h19 h20 h22 h25 h29 hsp; rfl

private theorem regs_eq_tag_ch (r : MachineRegs) {v0 v1 v19 v20 v21 v29 vsp : BitVec 64}
    (h0 : r.x0 = v0) (h1 : r.x1 = v1) (h19 : r.x19 = v19) (h20 : r.x20 = v20)
    (h21 : r.x21 = v21) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
        x0 := v0, x1 := v1, x19 := v19, x20 := v20, x21 := v21, x29 := v29, sp := vsp } := by
  cases r; dsimp at h0 h1 h19 h20 h21 h29 hsp; subst h0 h1 h19 h20 h21 h29 hsp; rfl

private theorem loop_decode_tag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops) (lp : MergeLoop)
    (tagByte : BitVec 8) (tagVal : BitVec 64) (curPtr : BitVec 64)
    (afterTag : List (BitVec 8)) (remBound pa sa : Nat)
    (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (htag_lt : tagByte.toNat < 128) (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hrem_le : remBound ≤ afterTag.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r)
    (hx19 : r.x19 = e.bufPtrPtr) (hx20 : r.x20 = e.chainPtr)
    (hremR : lp.remReg r = BitVec.ofNat 64 remBound)
    (hk : ∀ r1 : MachineRegs,
      ChainMergeSavedRegs e.rb r1 → r1.x0 = 0#64 → r1.x1 = tagVal →
      ChainRegs19_24 r r1 → r1.x25 = r.x25 →
      e.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 → e.slicePtr.toNat + 16 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + lp.postOff)
        (ctx ∗ regsOwn r1 ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) e.dq afterTag ∗ m.Heap pa sa ∗
          (ptsTo curPtr e.dq [tagByte] ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + lp.entryOff)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr (tagByte :: afterTag) ∗
        ptsTo curPtr e.dq (tagByte :: afterTag) ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := e.hcode; have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hv := e.hpl.no_veneers handshakeMessageMergeChainAtom.id lp.callOff
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  have hd_tag : decodeVarint (tagByte :: afterTag) = some (tagVal, afterTag) := by
    rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt _
  have hlen_c0 : afterTag.length + 1 < 2 ^ 64 := by simp at hlen62; omega
  have hsplit1 : ptsTo curPtr e.dq (tagByte :: afterTag) =
      (ptsTo curPtr e.dq [tagByte] ∗ ptsTo (curPtr + 1#64) e.dq afterTag) := by
    simpa using ptsTo_append (addr := curPtr) (dq := e.dq) (bs1 := [tagByte]) (bs2 := afterTag)
      (by simp at hcur_bd ⊢; omega)
  have hdv := ws_handshake_decode_varint_some_ok m e.bufPtrPtr e.slicePtr curPtr e.dq
    (tagByte :: afterTag) afterTag tagVal pa sa e.hpl e.hctx e.hwire
    (e.hslow e.bufPtrPtr e.slicePtr curPtr .full e.dq (tagByte :: afterTag) pa sa)
  cases lp <;> (
    dsimp only [MergeLoop.entryOff, MergeLoop.callOff, MergeLoop.postOff, MergeLoop.remReg] at hv hremR hk ⊢
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    first
      | rw [regs_eq_loop25 r hx19 hx20 hremR hs.2.1 hs.1]
      | rw [regs_eq_loop21 r hx19 hx20 hremR hs.2.1 hs.1]
    dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
    sym_steps; sym_branch hls
    · exfalso; exact bv64_ule_ofNat_false (a := afterTag.length + 1) (b := remBound)
        (by omega) (by simp at hlen62; omega) (by simpa using hls)
    sep_rw [pack_cursor hbpp hsl hcur_bd]; sym_steps; sym_call hdv
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›; have hs1 := chainMergeSavedRegs_after_call hs hcs1
    sym_open_inv as ⟨hx0_1, hx1_1⟩
    rw [show afterTag.length + 1 - afterTag.length = 1 by omega, show BitVec.ofNat 64 1 = 1#64 from rfl,
      hsplit1, hx0_1, hx1_1]; sym_bind_regs r1
    exact Reaches.mono_pre (by dsimp only [ChainMergeSavedArea]; sep_frame)
      (hk r1 (chainMergeSavedRegs_upd r1 hs1
        (hx26 := hcs1.x26_eq.symm) (hx27 := hcs1.x27_eq.symm) (hx28 := hcs1.x28_eq.symm))
        rfl rfl ⟨hx19.symm, hx20.symm, by first | rfl | exact hremR.symm, rfl, rfl, rfl⟩
        (by first | rfl | exact hremR.symm) hbpp hsl))

private theorem loop_step_u32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops) (isMk : Bool)
    (curPtr : BitVec 64) (idx : BitVec 32) (rem : List (BitVec 8))
    (targetRem pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlen62 : (encodeProto3U32 0x08#8 idx ++ rem).length < 2 ^ 62)
    (htarget_le : targetRem ≤ rem.length)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r)
    (hx19 : r.x19 = e.bufPtrPtr) (hx20 : r.x20 = e.chainPtr)
    (hx22 : isMk = true → r.x22 = e.sp0 + 8#64) (hx25 : r.x25 = BitVec.ofNat 64 targetRem)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs e.rb r' → ChainRegs19_24 r r' → r'.x25 = r.x25 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + (if isMk then 0x244#64 else 0x368#64))
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToU32 (if isMk then e.sp0 + 104#64 else e.chainPtr + 96#64) .full idx ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 idx).length) e.dq rem ∗
          m.Heap pa sa ∗ (ptsTo curPtr e.dq (encodeProto3U32 0x08#8 idx) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + (if isMk then 0x244#64 else 0x368#64))
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        ptsToU32 (if isMk then e.sp0 + 104#64 else e.chainPtr + 96#64) .full 0#32 ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr (encodeProto3U32 0x08#8 idx ++ rem) ∗
        ptsTo curPtr e.dq (encodeProto3U32 0x08#8 idx ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  by_cases hidx0 : idx = 0#32
  · subst hidx0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil,
      BitVec.add_zero] at hk ⊢
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame) (hk r hs (.refl r) rfl)
  have hcode := e.hcode; have hsp0_bd := sp_sub240_bound e.hsp240
  have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hseg_eq : encodeProto3U32 0x08#8 idx = [0x08#8] ++ encodeVarint (idx.zeroExtend 64) := by
    simp [encodeProto3U32, hidx0]
  have hlist_eq : encodeProto3U32 0x08#8 idx ++ rem =
      0x08#8 :: (encodeVarint (idx.zeroExtend 64) ++ rem) := by rw [hseg_eq]; rfl
  obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr e.dq hidx0 hlen62
  rw [hlist_eq] at hlen62 ⊢
  have hlen_c1 : (encodeVarint (idx.zeroExtend 64)).length + rem.length < 2 ^ 64 := by
    simp only [List.length_cons, List.length_append] at hlen62; omega
  have hdv := ws_handshake_decode_varint_encode_ok m e.bufPtrPtr e.slicePtr (curPtr + 1#64) e.dq
    (idx.zeroExtend 64) rem pa sa e.hpl e.hctx e.hwire
    (e.hslow e.bufPtrPtr e.slicePtr (curPtr + 1#64) .full e.dq
      (encodeVarint (idx.zeroExtend 64) ++ rem) pa sa)
  let lp : MergeLoop := if isMk then .mk244 else .ck368
  have hpc_eq : (if isMk then 0x244#64 else 0x368#64) = lp.entryOff := by cases isMk <;> rfl
  rw [hpc_eq] at hk ⊢
  refine Reaches.mono_pre (by sep_frame) <|
    loop_decode_tag e lp 0x08#8 8#64 curPtr (encodeVarint (idx.zeroExtend 64) ++ rem)
      targetRem pa sa r
      (ptsToU32 (if isMk then e.sp0 + 104#64 else e.chainPtr + 96#64) .full 0#32 ∗ Frame) post
      (by decide) rfl hlen62 (by simp; omega) hp72 hs72 hs hx19 hx20
      (by cases isMk <;> exact hx25)
      fun r1 hs1 hx0_1 hx1_1 h19_24_1 hx25_1 hbpp hsl => ?_
  have hx25_1' := hx25_1.trans hx25
  cases isMk <;> (
    dsimp only [lp, MergeLoop.entryOff, MergeLoop.postOff, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    first
      | (have _ := e.hpl.no_veneers handshakeMessageMergeChainAtom.id 0x304
         have h104_bd : (e.sp0 + 104#64).toNat + 4 ≤ 2 ^ 64 := by dsimp [ChainEnv.sp0]; bv_omega
         rw [regs_eq_tag_mk r1 hx0_1 hx1_1 (h19_24_1.1.trans hx19) (h19_24_1.2.1.trans hx20)
           (h19_24_1.2.2.2.1.trans (hx22 rfl)) hx25_1' hs1.2.1 hs1.1])
      | (have _ := e.hpl.no_veneers handshakeMessageMergeChainAtom.id 0x3cc
         have h96_bd : (e.chainPtr + 96#64).toNat + 4 ≤ 2 ^ 64 := by have := e.hch104; bv_omega
         rw [regs_eq_tag_ck r1 hx0_1 hx1_1 (h19_24_1.1.trans hx19) (h19_24_1.2.1.trans hx20)
           hx25_1' hs1.2.1 hs1.1])
    dsimp only [ChainMergeSavedArea, ChainEnv.sp0]; sym_steps; sym_call hdv
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
    sym_open_inv as ⟨hx0_2, hx1_2⟩; sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
    rw [hlen_seg] at hrem_bd ⊢; rw [hsplit2, hx0_2, hx1_2])
  on_goal 1 => sym_steps to 0x368
  on_goal 2 => sym_steps to 0x244
  all_goals (
    sym_bind_regs rOut; sep_rw [pack_cursor hbpp hsl hrem_bd]
    refine Reaches.mono_pre (by dsimp only [ChainMergeSavedArea, ptsToU32]; rw [← hcomb_seg]; sep_frame)
      (hk rOut (chainMergeSavedRegs_upd rOut hs2
        (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
        ⟨hx19.symm, hx20.symm, h19_24_1.2.2.1,
         by first | exact h19_24_1.2.2.2.1 | exact (hx22 rfl).symm,
         h19_24_1.2.2.2.2.1, h19_24_1.2.2.2.2.2⟩ hx25.symm))

private inductive ChainBytesSlot
  | ckKey | mkCipher | mkMac | mkIv | mkSeed | chainPub | chainPriv
  deriving DecidableEq

private def ChainBytesSlot.loop : ChainBytesSlot → MergeLoop
  | .ckKey => .ck368 | .mkCipher | .mkMac | .mkIv | .mkSeed => .mk244
  | .chainPub | .chainPriv => .chainA8
private def ChainBytesSlot.tagByte : ChainBytesSlot → BitVec 8
  | .ckKey => 0x12#8 | .mkCipher => 0x12#8 | .mkMac => 0x1a#8
  | .mkIv => 0x22#8 | .mkSeed => 0x2a#8 | .chainPub => 0x0a#8 | .chainPriv => 0x12#8
private def ChainBytesSlot.tagVal : ChainBytesSlot → BitVec 64
  | .ckKey => 18#64 | .mkCipher => 18#64 | .mkMac => 26#64
  | .mkIv => 34#64 | .mkSeed => 42#64 | .chainPub => 10#64 | .chainPriv => 18#64
private def ChainBytesSlot.vecPtr {onExit pl ctx} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (e : ChainEnv (ctx := ctx) m pops) : ChainBytesSlot → BitVec 64
  | .ckKey => e.chainPtr + 72#64
  | .mkCipher => e.sp0 + 8#64 | .mkMac => e.sp0 + 32#64
  | .mkIv => e.sp0 + 56#64 | .mkSeed => e.sp0 + 80#64
  | .chainPub => e.chainPtr | .chainPriv => e.chainPtr + 24#64
private def ChainBytesSlot.callOff : ChainBytesSlot → Nat
  | .ckKey => 0x3b8 | .mkCipher => 0x2c8 | .mkMac => 0x2dc
  | .mkIv => 0x2f0 | .mkSeed => 0x2a4 | .chainPub => 0x1ec | .chainPriv => 0x10c

private theorem loop_bytes_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (slot : ChainBytesSlot) (curPtr : BitVec 64) (fieldBs rem : List (BitVec 8))
    (remBound pa sa : Nat) (r1 : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hnil : fieldBs.length ≠ 0) (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes slot.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpa_bm : 4424 ≤ pa) (hsa_bm : 4 ≤ sa)
    (hs1 : ChainMergeSavedRegs e.rb r1) (hx0 : r1.x0 = 0#64) (hx1 : r1.x1 = slot.tagVal)
    (hx19 : r1.x19 = e.bufPtrPtr) (hx20 : r1.x20 = e.chainPtr)
    (hx22 : slot.loop = .mk244 → r1.x22 = e.sp0 + 8#64)
    (hremR : slot.loop.remReg r1 = BitVec.ofNat 64 remBound)
    (hk : ∀ rOut : MachineRegs,
      ChainMergeSavedRegs e.rb rOut → ChainRegs19_24 r1 rOut → rOut.x25 = r1.x25 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + slot.loop.entryOff)
        (ctx ∗ regsOwn rOut ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          RustVecU8Own m.Block (slot.vecPtr e) .full fieldBs ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes slot.tagByte fieldBs).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes slot.tagByte fieldBs).length) e.dq rem ∗
          m.Heap (pa - 4424) (sa - 4) ∗
          (ptsTo curPtr e.dq (encodeProto3Bytes slot.tagByte fieldBs) ∗ Frame)) post) :
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + slot.loop.postOff)
      (ctx ∗ regsOwn r1 ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr (curPtr + 1#64) (vBs ++ (fieldBs ++ rem)) ∗
        ptsTo (curPtr + 1#64) e.dq (vBs ++ (fieldBs ++ rem)) ∗ m.Heap pa sa ∗
        ptsTo curPtr e.dq [slot.tagByte] ∗ EmptyVecU8 (slot.vecPtr e) ∗ Frame) post := by
  intro vBs
  have hcode := e.hcode; have hsp0_bd := sp_sub240_bound e.hsp240
  have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
  have hbm_st := (chainMergeSubStack_bounds m pops).2.1
  have hv := e.hpl.no_veneers handshakeMessageMergeChainAtom.id slot.callOff
  have hpos : 1 ≤ fieldBs.length := by omega
  have hvec24 : (slot.vecPtr e).toNat + 24 ≤ 2 ^ 64 := by
    have := e.hch104; cases slot <;> (dsimp [ChainBytesSlot.vecPtr, ChainEnv.sp0]; bv_omega)
  have hlen_bm : vBs.length + (fieldBs.length + rem.length) < 2 ^ 62 := by
    dsimp only [vBs]; simp [encodeProto3Bytes, hnil, List.length_append] at hlen62; omega
  obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr e.dq hnil hlen62
  have hbm := handshake_bytes_merge_small64_nonempty_ok m (slot.vecPtr e) 1#64
    e.bufPtrPtr e.slicePtr (curPtr + 1#64) e.dq fieldBs rem pa sa e.hpl e.hctx e.hrt_ctx e.hrt
    e.hwire e.halloc64 e.hslow
  cases slot <;> (
    dsimp only [ChainBytesSlot.loop, ChainBytesSlot.tagByte, ChainBytesSlot.tagVal,
      ChainBytesSlot.vecPtr, ChainBytesSlot.callOff, MergeLoop.entryOff, MergeLoop.postOff,
      MergeLoop.remReg] at hv hvec24 hlen_seg hsplit2 hcomb_seg hx1 hx22 hremR hbm hk ⊢
    first
      | rw [regs_eq_tag_mk r1 hx0 hx1 hx19 hx20 (hx22 rfl) hremR hs1.2.1 hs1.1]
      | rw [regs_eq_tag_ck r1 hx0 hx1 hx19 hx20 hremR hs1.2.1 hs1.1]
      | rw [regs_eq_tag_ch r1 hx0 hx1 hx19 hx20 hremR hs1.2.1 hs1.1]
    dsimp only [ChainMergeSavedArea, ChainEnv.sp0, EmptyVecU8]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec24 hbm hk ⊢
    sym_steps; sym_call hbm
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
    sym_open_inv as ⟨hx0_2⟩; rw [hlen_seg, hsplit2, hx0_2])
  on_goal 1 => sym_steps to 0x368
  on_goal 2 => sym_steps to 0x244
  on_goal 3 => sym_steps to 0x244
  on_goal 4 => sym_steps to 0x244
  on_goal 5 => sym_steps to 0x244
  on_goal 6 => sym_steps to 0xa8
  on_goal 7 => sym_steps to 0xa8
  all_goals (
    sym_bind_regs rOut
    refine Reaches.mono_pre (by dsimp only [ChainMergeSavedArea]; rw [← hcomb_seg]; sep_frame) (hk rOut (chainMergeSavedRegs_upd rOut hs2
      (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
      ⟨hx19.symm, hx20.symm, by first | rfl | exact hremR.symm,
       by first | rfl | exact (hx22 rfl).symm, rfl, rfl⟩
      (by first | rfl | exact hremR.symm)))

private theorem loop_step_bytes {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (slot : ChainBytesSlot) (curPtr : BitVec 64) (fieldBs rem : List (BitVec 8))
    (remBound pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (h64 : fieldBs.length ≤ 64)
    (hlen62 : (encodeProto3Bytes slot.tagByte fieldBs ++ rem).length < 2 ^ 62)
    (hrem_le : remBound ≤ rem.length)
    (hpa : mallocPhysCost 72 + small64BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + small64BytesDecodeSlots fieldBs ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r)
    (hx19 : r.x19 = e.bufPtrPtr) (hx20 : r.x20 = e.chainPtr)
    (hx22 : slot.loop = .mk244 → r.x22 = e.sp0 + 8#64)
    (hremR : slot.loop.remReg r = BitVec.ofNat 64 remBound)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs e.rb r' → ChainRegs19_24 r r' → r'.x25 = r.x25 →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + slot.loop.entryOff)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          RustVecU8Own m.Block (slot.vecPtr e) .full fieldBs ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes slot.tagByte fieldBs).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes slot.tagByte fieldBs).length) e.dq rem ∗
          m.Heap (pa - small64BytesDecodePhys fieldBs) (sa - small64BytesDecodeSlots fieldBs) ∗
          (ptsTo curPtr e.dq (encodeProto3Bytes slot.tagByte fieldBs) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + slot.loop.entryOff)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        EmptyVecU8 (slot.vecPtr e) ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr
          (encodeProto3Bytes slot.tagByte fieldBs ++ rem) ∗
        ptsTo curPtr e.dq (encodeProto3Bytes slot.tagByte fieldBs ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hsp0_bd := sp_sub240_bound e.hsp240
  have hvec24 : (slot.vecPtr e).toNat + 24 ≤ 2 ^ 64 := by
    have := e.hch104; cases slot <;> (dsimp [ChainBytesSlot.vecPtr, ChainEnv.sp0]; bv_omega)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil; subst hf0
    simp only [encodeProto3Bytes, small64BytesDecodePhys, small64BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    dsimp only [EmptyVecU8]
    sep_rw [pack_empty_vec_u8 (block := m.Block) (hdrPtr := slot.vecPtr e) (bufPtr := 1#64)
      hvec24 (by decide)]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame) (hk r hs (.refl r) rfl)
  let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
  have hseg_eq : encodeProto3Bytes slot.tagByte fieldBs = [slot.tagByte] ++ (vBs ++ fieldBs) := by
    simp [encodeProto3Bytes, hnil, vBs]
  have hlist_eq : encodeProto3Bytes slot.tagByte fieldBs ++ rem =
      slot.tagByte :: (vBs ++ (fieldBs ++ rem)) := by rw [hseg_eq]; simp
  simp only [small64BytesDecodePhys, small64BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
  have hlen62' : (encodeProto3Bytes slot.tagByte fieldBs ++ rem).length < 2 ^ 62 := hlen62
  rw [hlist_eq] at hlen62 ⊢
  refine Reaches.mono_pre (by sep_frame) <|
    loop_decode_tag e slot.loop slot.tagByte slot.tagVal curPtr (vBs ++ (fieldBs ++ rem))
      remBound pa sa r (EmptyVecU8 (slot.vecPtr e) ∗ Frame) post
      (by cases slot <;> decide) (by cases slot <;> rfl) hlen62 (by simp; omega)
      (by omega) (by omega) hs hx19 hx20 hremR
      fun r1 hs1 hx0_1 hx1_1 h19_24_1 hx25_1 _ _ =>
        Reaches.mono_pre (by sep_frame) <|
          loop_bytes_call e slot curPtr fieldBs rem remBound pa sa r1 Frame post
            hnil h64 hlen62' (by omega) (by omega) (by omega) (by omega)
            hs1 hx0_1 hx1_1 (h19_24_1.1.trans hx19) (h19_24_1.2.1.trans hx20)
            (fun hm => h19_24_1.2.2.2.1.trans (hx22 hm))
            (by cases slot <;> dsimp [ChainBytesSlot.loop, MergeLoop.remReg] at hremR ⊢ <;>
                  first | exact hx25_1.trans hremR | exact h19_24_1.2.2.1.trans hremR)
            fun rOut hsO h19_24_O h25O => hk rOut hsO (h19_24_1.trans h19_24_O) (h25O.trans hx25_1)

/-! ## 3. Optional `ChainKey` Step (`+0xa8`) -/

private theorem chain_opt_ck_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (curPtr : BitVec 64) (optCk : Option ProtoChainKeyData) (rem : List (BitVec 8))
    (outerRestLen pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hck64 : ∀ ck, optCk = some ck → ck.key.length ≤ 64)
    (hlen62 : (encodeOptChainKey optCk ++ rem).length < 2 ^ 62)
    (houter_le : outerRestLen ≤ rem.length)
    (hpa : mallocPhysCost 72 + optChainKeyDecodePhys optCk ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainKeyDecodeSlots optCk ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r)
    (hx19 : r.x19 = e.bufPtrPtr) (hx20 : r.x20 = e.chainPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 outerRestLen) (hx23 : r.x23 = 1#64)
    (hk : ∀ r' : MachineRegs,
      ChainMergeSavedRegs e.rb r' → ChainRegs19_24 r r' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full optCk ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChainKey optCk).length) e.dq rem ∗
          m.Heap (pa - optChainKeyDecodePhys optCk) (sa - optChainKeyDecodeSlots optCk) ∗
          (ptsTo curPtr e.dq (encodeOptChainKey optCk) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full none ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr (encodeOptChainKey optCk ++ rem) ∗
        ptsTo curPtr e.dq (encodeOptChainKey optCk ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  cases optCk with
  | none =>
    simp only [encodeOptChainKey, optChainKeyDecodePhys, optChainKeyDecodeSlots,
      List.nil_append, List.length_nil, BitVec.add_zero, Nat.sub_zero] at hk ⊢
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame) (hk r hs (.refl r))
  | some ck =>
    have hcode := e.hcode; have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
    have hdec_st := (chainMergeSubStack_bounds m pops).1
    have hv220 := e.hpl.no_veneers handshakeMessageMergeChainAtom.id 0x220
    let body := encodeChainKey ck; let vLen := encodeVarint (BitVec.ofNat 64 body.length)
    have hseg_eq : encodeOptChainKey (some ck) = [0x1a#8] ++ (vLen ++ body) := by
      simp [encodeOptChainKey, encodeDelimited, body, vLen]
    have hlist_eq : encodeOptChainKey (some ck) ++ rem = 0x1a#8 :: (vLen ++ (body ++ rem)) := by
      rw [hseg_eq]; simp
    simp only [optChainKeyDecodePhys, optChainKeyDecodeSlots] at hpa hsa hk ⊢
    have hlen62' := hlen62; rw [hlist_eq] at hlen62 ⊢
    dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail24, h72_32, htail24⟩
    have htake20 : (tail24.take 20).length = 20 := by simp [htail24]
    have hdrop4 : (tail24.drop 20).length = 4 := by simp [htail24]
    rw [(List.take_append_drop 20 tail24).symm,
      show (e.chainPtr + 72#64) + 8#64 = e.chainPtr + 80#64 by bv_omega,
      ptsTo_append (by simp [htake20, hdrop4]), htake20,
      show (e.chainPtr + 80#64) + 20#64 = e.chainPtr + 100#64 by bv_omega]
    refine reaches_forget_ptsTo (e.chainPtr + 80#64) 20 (by sep_frame; exact Entails.rfl) htake20 ?_
    have h80_bd : (e.chainPtr + 80#64).toNat + 20 ≤ 2 ^ 64 := by have := e.hch104; bv_omega
    have hu20 := ptsToUninit_eq_chunks (e.chainPtr + 80#64) [8, 8, 4] (by decide) h80_bd
    simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at hu20
    rw [hu20]
    refine Reaches.mono_pre (by sep_frame) <|
      loop_decode_tag e .chainA8 0x1a#8 26#64 curPtr (vLen ++ (body ++ rem)) outerRestLen pa sa r
        (ptsToU64 (e.chainPtr + 72#64) .full vecNoneNicheWord ∗
          ptsToUninit (e.chainPtr + 80#64) 8 ∗ ptsToUninit (e.chainPtr + 88#64) 8 ∗
          ptsToUninit (e.chainPtr + 96#64) 4 ∗ ptsTo (e.chainPtr + 100#64) .full (tail24.drop 20) ∗
          Frame) post (by decide) rfl hlen62 (by simp; omega) (by omega) (by omega) hs hx19 hx20 hx21
        fun r1 hs1 hx0_1 hx1_1 h19_24_1 _ hbpp hsl => ?_
    have hsp_1 := hs1.1; have hx29_1 := hs1.2.1
    have hx19_1 := h19_24_1.1.trans hx19; have hx20_1 := h19_24_1.2.1.trans hx20
    have hx21_1' := h19_24_1.2.2.1.trans hx21; have hx23_1' := h19_24_1.2.2.2.2.1.trans hx23
    have hr1 : r1 = { r1 with
        x0 := 0#64, x1 := 26#64, x19 := e.bufPtrPtr, x20 := e.chainPtr,
        x21 := BitVec.ofNat 64 outerRestLen, x23 := 1#64, x29 := e.sp0 + 160#64, sp := e.sp0 } := by
      cases r1; dsimp [ChainEnv.sp0] at hsp_1 hx29_1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1' hx23_1'
      subst hsp_1 hx29_1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1' hx23_1'; rfl
    rw [hr1]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
    have h96_bd : (e.chainPtr + 96#64).toNat + 4 ≤ 2 ^ 64 := by have := e.hch104; bv_omega
    sym_steps to 0x208
    refine reaches_forget_ptsTo (e.chainPtr + 72#64) 8
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit (e.chainPtr + 72#64) 8 8 (by decide)
      (by simp only [show (e.chainPtr + 72#64) + 8#64 = e.chainPtr + 80#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    sym_steps
    have hlen_c1 : vLen.length + (body.length + rem.length) < 2 ^ 64 := by
      simp [List.length_append] at hlen62; omega
    have hp72 : mallocPhysCost 72 ≤ pa := by omega
    have hs72 : mallocSlotsCost 72 ≤ sa := by omega
    sym_call (ws_handshake_decode_varint_encode_ok m e.bufPtrPtr e.slicePtr (curPtr + 1#64) e.dq
      (BitVec.ofNat 64 body.length) (body ++ rem) pa sa e.hpl e.hctx e.hwire
      (e.hslow e.bufPtrPtr e.slicePtr (curPtr + 1#64) .full e.dq (vLen ++ (body ++ rem)) pa sa))
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›
    have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
    sym_open_inv as ⟨hx0_2, hx1_2⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hbody_bd⟩
    let bodyPtr := curPtr + BitVec.ofNat 64 (1 + vLen.length)
    have hbp_eq : (curPtr + 1#64) + BitVec.ofNat 64 vLen.length = bodyPtr :=
      bv_add_ofNat_assoc curPtr 1 vLen.length (by omega)
    change (bodyPtr).toNat + (body ++ rem).length ≤ 2 ^ 64 at hbody_bd
    have hsplit2 : ptsTo (curPtr + 1#64) e.dq (vLen ++ (body ++ rem)) =
        (ptsTo (curPtr + 1#64) e.dq vLen ∗ ptsTo bodyPtr e.dq (body ++ rem)) := by
      rw [ptsTo_append (by simp [List.length_append]; omega), hbp_eq]
    rw [hsplit2, hx0_2, hx1_2]; sym_steps; sym_branch hbhs_sub
    swap
    · exfalso
      exact bv64_not_le_add (a := body.length) (b := rem.length) (by omega)
        (by simpa [List.length_append] using hbhs_sub)
    try simp only [List.length_append]
    rw [bv64_sub_add_ofNat (a := body.length) (b := rem.length) (by omega)]; sym_bind_regs r368
    have hbody_eq : body ++ rem =
        encodeProto3U32 0x08#8 ck.index ++ (encodeProto3Bytes 0x12#8 ck.key ++ rem) := by
      dsimp [body, encodeChainKey]; rw [List.append_assoc]
    have hbody_len : body.length + rem.length =
        (encodeProto3U32 0x08#8 ck.index ++ (encodeProto3Bytes 0x12#8 ck.key ++ rem)).length := by
      rw [← hbody_eq, List.length_append]
    rw [hbody_eq]
    have hpack_c2 := pack_cursor hbpp hsl (by rw [← hbody_len, ← List.length_append]; exact hbody_bd)
    rw [← hbody_len] at hpack_c2; sep_rw [hpack_c2]
    have hp80_pair : ptsTo (e.chainPtr + 72#64) .full (leBytes64 0#64 ++ leBytes64 1#64) =
        (ptsToU64 (e.chainPtr + 72#64) .full 0#64 ∗ ptsToU64 (e.chainPtr + 80#64) .full 1#64) := by
      rw [← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq,
        show (e.chainPtr + 72#64) + 8#64 = e.chainPtr + 80#64 by bv_omega]
    rw [hp80_pair]
    refine Reaches.mono_pre (by dsimp only [ChainMergeSavedArea, ptsToU64, ptsToU32]; sep_frame) <|
      loop_step_u32 e false bodyPtr ck.index (encodeProto3Bytes 0x12#8 ck.key ++ rem) rem.length
        pa sa r368 (ptsToU64 (e.chainPtr + 72#64) .full 0#64 ∗
          ptsToU64 (e.chainPtr + 80#64) .full 1#64 ∗ ptsToU64 (e.chainPtr + 88#64) .full 0#64 ∗
          ptsTo (e.chainPtr + 100#64) .full (tail24.drop 20) ∗
          ptsTo curPtr e.dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) e.dq vLen ∗ Frame) post
        (by rw [← hbody_eq]; simp [List.length_append] at hlen62 ⊢; omega) (by simp) hp72 hs72
        (chainMergeSavedRegs_upd r368 hs2
          (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
        rfl rfl (by simp) rfl fun rA hsA h19_24_A hx25A => ?_
    have h368 : ChainRegs19_24 r r368 :=
      ⟨hx19.symm, hx20.symm, hx21.symm, h19_24_1.2.2.2.1, hx23.symm, h19_24_1.2.2.2.2.2⟩
    let pAfterIdx := bodyPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index).length
    refine Reaches.mono_pre (by dsimp only [EmptyVecU8, ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) <|
      loop_step_bytes e .ckKey pAfterIdx ck.key rem rem.length pa sa rA
        (ptsToU32 (e.chainPtr + 96#64) .full ck.index ∗
          ptsTo (e.chainPtr + 100#64) .full (tail24.drop 20) ∗
          ptsTo bodyPtr e.dq (encodeProto3U32 0x08#8 ck.index) ∗
          ptsTo curPtr e.dq [0x1a#8] ∗ ptsTo (curPtr + 1#64) e.dq vLen ∗ Frame) post
        (hck64 ck rfl)
        (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, encodeChainKey, body] at hlen62 ⊢; omega)
        (Nat.le_refl _) hpa hsa hsA h19_24_A.1 h19_24_A.2.1 (by simp [ChainBytesSlot.loop]) hx25A
        fun rB hsB h19_24_B hx25B => ?_
    have hB := h368.trans (h19_24_A.trans h19_24_B)
    have hx19B := hB.1.trans hx19; have hx20B := hB.2.1.trans hx20
    have hx25B' := hx25B.trans hx25A
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hrem_bd => ?_
    have hsp_B := hsB.1; have hx29_B := hsB.2.1
    have hrB : rB = { rB with
        x19 := e.bufPtrPtr, x20 := e.chainPtr,
        x25 := BitVec.ofNat 64 rem.length, x29 := e.sp0 + 160#64, sp := e.sp0 } := by
      cases rB; dsimp [ChainEnv.sp0] at hsp_B hx29_B hx19B hx20B hx25B'
      subst hsp_B hx29_B hx19B hx20B hx25B'; rfl
    rw [hrB]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hls_end
    swap; · simp at hls_end
    sym_steps to 0xa8; sym_bind_regs rEnd
    have hb_len : body.length =
        (encodeProto3U32 0x08#8 ck.index).length + (encodeProto3Bytes 0x12#8 ck.key).length := by
      dsimp [body, encodeChainKey]; simp
    obtain ⟨hptr_d, hcomb_d⟩ := delim_recomb curPtr bodyPtr e.dq 0x1a#8 vLen body rfl rfl
      (by simp [List.length_append] at hlen62; omega)
    have hptr_end : pAfterIdx + BitVec.ofNat 64 (encodeProto3Bytes 0x12#8 ck.key).length =
        curPtr + BitVec.ofNat 64 (encodeOptChainKey (some ck)).length := by
      dsimp only [pAfterIdx]; rw [bv_add_ofNat_assoc _ _ _ (by rw [← hb_len]; omega), ← hb_len]; exact hptr_d
    have hcomb_body : (ptsTo bodyPtr e.dq (encodeProto3U32 0x08#8 ck.index) ∗
        ptsTo pAfterIdx e.dq (encodeProto3Bytes 0x12#8 ck.key)) = ptsTo bodyPtr e.dq body := by
      dsimp only [pAfterIdx, body, encodeChainKey]; exact (ptsTo_append (by omega)).symm
    have hpack_ck : (RustVecU8Own m.Block (e.chainPtr + 72#64) .full ck.key ∗
        ptsToU32 (e.chainPtr + 96#64) .full ck.index ∗
        ptsTo (e.chainPtr + 100#64) .full (tail24.drop 20)) ⊢
        OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full (some ck) := by
      unfold OptProtoChainKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ (tail24.drop 20))
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨h72_32, hdrop4⟩ Entails.rfl
    dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte] at hrem_bd ⊢
    rw [hptr_end] at hrem_bd ⊢
    sep_rw [pack_cursor hbpp hsl hrem_bd]; sep_rw [hpack_ck]
    refine Reaches.mono_pre ?_ (hk rEnd (chainMergeSavedRegs_upd rEnd hsB)
      ⟨hx19.symm, hx20.symm, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩)
    dsimp only [ChainMergeSavedArea, encodeOptChainKey]; rw [← hcomb_d, ← hcomb_body]; sep_frame

/-! ## 4. `MessageKey` `104`-Byte Push (`+0x160`), Inner Assembly (`+0x244`), & List Induction -/

private theorem copy_mk_at_178 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (cap' : Nat) (bufPtr' : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (pa' sa' : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlt_cap : ch.messageKeys.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hs : ChainMergeSavedRegs e.rb r) (hx20 : r.x20 = e.chainPtr) (hx24 : r.x24 = 104#64)
    (hx25 : r.x25 = BitVec.ofNat 64 ch.messageKeys.length)
    (hk : ∀ rNext : MachineRegs,
      ChainMergeSavedRegs e.rb rNext → ChainRegs19_24 r rNext →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rNext ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 160 ∗
          ProtoChainCapOwn m.Block cap' e.chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          m.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x178#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        ptsToUninit e.sp0 8 ∗ ProtoMessageKeyOwn m.Block (e.sp0 + 8#64) .full mk ∗
        ptsToUninit (e.sp0 + 112#64) 48 ∗
        RustVecU8Own m.Block e.chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (e.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        ptsToU64 (e.chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (e.chainPtr + 56#64) .full bufPtr' ∗
        ptsToU64 (e.chainPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn m.Block bufPtr' .full ch.messageKeys ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (cap' - ch.messageKeys.length)) ∗
        m.Block bufPtr' (104 * cap') ∗
        OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full ch.chainKey ∗
        m.Heap pa' sa' ∗ Frame) post := by
  have hcode := e.hcode; have hsp0_bd := sp_sub240_bound e.hsp240
  let len := ch.messageKeys.length; let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
      Nat.mod_eq_of_lt (by dsimp [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]
    dsimp [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split_at bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
         show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
         show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  sep_rw [reloc_protoMessageKey m.Block .full mk (e.sp0 + 8#64) dst hdst104]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mkRaw => ?_
  refine reaches_sep_pure_left fun hraw104 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ :=
    split_bytes_104 hraw104
  rw [hcat, ptsTo_chunks_104 (e.sp0 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
    hu_tail, uninit_chunks_104 dst hdst104]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := e.chainPtr, x24 := 104#64, x25 := BitVec.ofNat 64 len,
      x29 := e.sp0 + 160#64, sp := e.sp0 } := by
    cases r; dsimp [len, ChainEnv.sp0] at hsp_r hx29_r hx20 hx24 hx25
    subst hsp_r hx29_r hx20 hx24 hx25; rfl
  rw [hr_eq]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
  have hmadd : bufPtr' + BitVec.ofNat 64 len * 104#64 = dst := madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp [len]; omega
  sym_steps to 0x188; rw [hmadd]; sym_steps to 0xa8; sym_bind_regs rNext
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
    leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
    leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb := (ptsTo_chunks_104 (e.sp0 + 8#64) .full c0 c1 c2 c3 c4 c5 c6
    hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc_comb
  rw [← hcat] at hdst_comb hsrc_comb
  sep_rw [Entails.of_eq hdst_comb]; sep_rw [Entails.of_eq hsrc_comb]; rw [← hcat]
  sep_rw [sepImp_mp_symm (ptsTo dst .full mkRaw) (ProtoMessageKeyOwn m.Block dst .full mk)]
  sep_rw [Entails.of_eq (protoMessageKeySliceOwn_append m.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm]
  refine reaches_forget_ptsTo (e.sp0 + 8#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
  have hsp0_160 : e.sp0.toNat + 160 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 160 ≤ 240) _) (sp_sub240_bound e.hsp240)
  have hm160 := ptsToUninit_eq_chunks e.sp0 [8, 104, 48] (by decide) hsp0_160
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hm160
  have hlen_app : (ch.messageKeys ++ [mk]).length = len + 1 := by simp [len]
  have hpack_vec := pack_nonempty_vec_mk_cap m.Block (mks := ch.messageKeys ++ [mk])
    e.hch104 (by omega) (by omega) hc63 h104c63 hbp_ne hbp_al hbp_bd
  rw [hlen_app] at hpack_vec
  sep_rw [hpack_vec]
  have hpack_ch :
      (RustVecU8Own m.Block e.chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (e.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyCapOwn m.Block cap' (e.chainPtr + 48#64) .full (ch.messageKeys ++ [mk]) ∗
        OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full ch.chainKey) ⊢
      ProtoChainCapOwn m.Block cap' e.chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk] } :=
    pure_sepConj_intro_left e.hch104 Entails.rfl
  sep_rw [hpack_ch]
  refine Reaches.mono_pre ?_ (hk rNext (chainMergeSavedRegs_upd rNext hs)
    ⟨by simp [rNext], by simp [rNext, hx20], by simp [rNext],
     by simp [rNext], by simp [rNext], by simp [rNext, hx24]⟩)
  dsimp only [ChainMergeSavedArea]; sep_rw [Entails.of_eq hm160.symm]; sep_frame

private theorem mk_push_at_160 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (cap : Nat) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcap4096 : cap ≤ 4096)
    (hpa : mkPushGrowPhys ch.messageKeys.length cap ≤ pa)
    (hsa : mkPushGrowSlots ch.messageKeys.length cap ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r) (hx20 : r.x20 = e.chainPtr) (hx24 : r.x24 = 104#64)
    (hk : ∀ (rNext : MachineRegs) (pa' sa' : Nat),
      ChainMergeSavedRegs e.rb rNext → ChainRegs19_24 r rNext →
      pa - mkPushGrowPhys ch.messageKeys.length cap ≤ pa' →
      sa - mkPushGrowSlots ch.messageKeys.length cap ≤ sa' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rNext ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 160 ∗
          ProtoChainCapOwn m.Block (mkNextCap ch.messageKeys.length cap) e.chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          m.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x160#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        ptsToUninit e.sp0 8 ∗ ProtoMessageKeyOwn m.Block (e.sp0 + 8#64) .full mk ∗
        ptsToUninit (e.sp0 + 112#64) 48 ∗
        ProtoChainCapOwn m.Block cap e.chainPtr .full ch ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := e.hcode; have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
  have hgrow_st : 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤
      chainMergeSubStack m pops := by
    have hb1 := (cliBytesMergeSubStack_bounds m).2.2.2.1
    have hb2 := (cliBytesMergeSubStack_bounds m).2.2.2.2.1
    have hbm := (chainMergeSubStack_bounds m pops).2.1
    simp only [Nat.max_def] at hb2 ⊢; repeat split; all_goals (try split at hb2 <;> omega)
  have hv174 := e.hpl.no_veneers handshakeMessageMergeChainAtom.id 0x174
  sym_open_inv [ProtoChainCapOwn] as ⟨_⟩
  sym_open_inv [VecProtoMessageKeyCapOwn] as ⟨bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  simp only [show (e.chainPtr + 48#64) + 8#64 = e.chainPtr + 56#64 by bv_omega,
    show (e.chainPtr + 48#64) + 16#64 = e.chainPtr + 64#64 by bv_omega, ↓reduceIte]
  have h48_al : (e.chainPtr + 48#64).toNat % 8 = 0 := by have := e.hch_al; have := e.hch104; bv_omega
  have h48_16 : (e.chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 := by have := e.hch104; bv_omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := e.chainPtr, x24 := 104#64,
      x29 := e.sp0 + 160#64, sp := e.sp0 } := by
    cases r; dsimp [ChainEnv.sp0] at hsp_r hx29_r hx20 hx24; subst hsp_r hx29_r hx20 hx24; rfl
  rw [hr_eq]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
  sym_steps; sym_branch hbne_cap
  · have hlt_cap : ch.messageKeys.length < cap := by
      by_contra hge; have heq : ch.messageKeys.length = cap := by omega
      rw [heq] at hbne_cap; simp at hbne_cap
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    simp only [mkNextCap, mkPushGrowPhys, mkPushGrowSlots, hlt_cap, ↓reduceIte, Nat.sub_zero] at hk
    sym_bind_regs rCopy
    have hrc : ChainRegs19_24 r rCopy := ⟨rfl, hx20.symm, rfl, rfl, rfl, hx24.symm⟩
    refine Reaches.mono_pre (by dsimp only [ChainMergeSavedArea]; sep_frame) <|
      copy_mk_at_178 e cap bufPtr mk ch pa sa Frame post hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd
        (chainMergeSavedRegs_upd rCopy hs) rfl rfl rfl
        (fun rN hsN hN => hk rN pa sa hsN (hrc.trans hN) (Nat.le_refl _) (Nat.le_refl _))
  have heq_cap : ch.messageKeys.length = cap := by
    simp only [bne_eq_false_iff_eq] at hbne_cap
    have ht := congrArg BitVec.toNat hbne_cap
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht
  have hnot_lt : ¬ (ch.messageKeys.length < cap) := by omega
  simp only [mkNextCap, hnot_lt, ↓reduceIte] at hk
  let newCap := max 4 (2 * cap)
  have hpost_copy : ∀ (newBuf : BitVec 64) (pa' sa' : Nat) (rCopy : MachineRegs),
      newBuf ≠ 0#64 → newBuf.toNat % 8 = 0 → newBuf.toNat + 104 * newCap ≤ 2 ^ 64 →
      pa - mkPushGrowPhys ch.messageKeys.length cap ≤ pa' →
      sa - mkPushGrowSlots ch.messageKeys.length cap ≤ sa' →
      ChainMergeSavedRegs e.rb rCopy → ChainRegs19_24 r rCopy →
      rCopy.x20 = e.chainPtr → rCopy.x24 = 104#64 → rCopy.x25 = BitVec.ofNat 64 ch.messageKeys.length →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x178#64)
        (ctx ∗ regsOwn rCopy ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 8 ∗ ProtoMessageKeyOwn m.Block (e.sp0 + 8#64) .full mk ∗
          ptsToUninit (e.sp0 + 112#64) 48 ∗
          RustVecU8Own m.Block e.chainPtr .full ch.senderRatchetKey ∗
          RustVecU8Own m.Block (e.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
          ptsToU64 (e.chainPtr + 48#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (e.chainPtr + 56#64) .full newBuf ∗
          ptsToU64 (e.chainPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ProtoMessageKeySliceOwn m.Block newBuf .full ch.messageKeys ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (newCap - ch.messageKeys.length)) ∗
          m.Block newBuf (104 * newCap) ∗
          OptProtoChainKeyOwn m.Block (e.chainPtr + 72#64) .full ch.chainKey ∗
          m.Heap pa' sa' ∗ Frame) post :=
    fun newBuf pa' sa' rCopy hnb_ne hnb_al hnb_bd hpa' hsa' hsC hrc h20C h24C h25C =>
      copy_mk_at_178 e newCap newBuf mk ch pa' sa' Frame post (by dsimp [newCap]; omega)
        (by dsimp [newCap]; omega) (by dsimp [newCap]; omega) hnb_ne hnb_al hnb_bd
        hsC h20C h24C h25C fun rN hsN hN => hk rN pa' sa' hsN (hrc.trans hN) hpa' hsa'
  simp only [mkPushGrowPhys, mkPushGrowSlots, hnot_lt, ↓reduceIte] at hpa hsa hpost_copy
  by_cases hc0 : cap = 0
  · subst hc0
    have hmks_nil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero heq_cap
    simp only [↓reduceIte]; sym_steps
    have hg_max : 104 * max 4 (2 * 0) ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
    sym_call (e.hgrow_mk (e.chainPtr + 48#64) bufPtr 0 [] pa sa)
    have hcsG : CalleeSavedPreserved _ _ := ‹_›; have hsG := chainMergeSavedRegs_after_call hs hcsG
    sym_open_inv as ⟨newBuf, pa', sa', hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩
    simp only [Nat.sub_zero, ptsTo_nil, emp_sepConj]; sym_bind_regs rCopy
    refine Reaches.mono_pre ?_ <| hpost_copy newBuf pa' sa' rCopy hnb_ne hnb_al hnb_bd hpa' hsa'
      (chainMergeSavedRegs_upd rCopy hsG
        (hx26 := hcsG.x26_eq.symm) (hx27 := hcsG.x27_eq.symm) (hx28 := hcsG.x28_eq.symm))
      ⟨rfl, hx20.symm, rfl, rfl, rfl, hx24.symm⟩ rfl rfl rfl
    dsimp only [ChainMergeSavedArea, newCap]
    rw [hmks_nil, protoMessageKeySliceOwn_nil m.Block newBuf .full]; dsimp only [List.length_nil]
    rw [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj]
    sep_frame
  simp only [hc0, ↓reduceIte]
  sep_rw [relocAny_mkSlice m.Block .full ch.messageKeys (by omega) bufPtr]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun usedBytes => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
  refine reaches_sep_pure_left fun ⟨hub_len, hreconst⟩ => ?_
  sym_steps
  rw [← hub_len, heq_cap, show 104 * (cap - cap) = 104 * cap - usedBytes.length by omega]
  have hif_pre : (ptsTo bufPtr .full usedBytes ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
      m.Block bufPtr (104 * cap)) =
      (if cap = 0 then emp else ptsTo bufPtr .full usedBytes ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
        m.Block bufPtr (104 * cap)) := by simp [hc0]
  sep_rw [Entails.of_eq hif_pre]
  have hg_le : usedBytes.length ≤ 104 * cap := by omega
  have hg_max : 104 * max 4 (2 * cap) ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
  have _ : cap ≠ 0 → bufPtr ≠ 0#64 := fun _ => hbp_ne
  sym_call (e.hgrow_mk (e.chainPtr + 48#64) bufPtr cap usedBytes pa sa)
  have hcsG : CalleeSavedPreserved _ _ := ‹_›; have hsG := chainMergeSavedRegs_after_call hs hcsG
  sym_open_inv as ⟨newBuf, pa', sa', hnb_ne, hnb_al, hnb_bd, hpa', hsa'⟩
  rw [hub_len]; sep_rw [hreconst newBuf (by omega)]; sym_bind_regs rCopy
  refine Reaches.mono_pre ?_ <| hpost_copy newBuf pa' sa' rCopy hnb_ne hnb_al hnb_bd hpa' hsa'
    (chainMergeSavedRegs_upd rCopy hsG
      (hx26 := hcsG.x26_eq.symm) (hx27 := hcsG.x27_eq.symm) (hx28 := hcsG.x28_eq.symm))
    ⟨rfl, hx20.symm, rfl, rfl, rfl, hx24.symm⟩ rfl rfl (by simp [rCopy, heq_cap])
  dsimp only [ChainMergeSavedArea, newCap]
  rw [heq_cap, show 104 * max 4 (2 * cap) - 104 * cap = 104 * (max 4 (2 * cap) - cap) by omega]
  sep_frame

/-! ## 5. Single/List `MessageKey` & Top-Level `handshake_chain_merge_fresh_ok` -/

attribute [local irreducible] encodeProto3U32 encodeProto3Bytes in
private theorem mk_fields_and_push_at_244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (cap : Nat) (bodyPtr : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (rem : List (BitVec 8)) (pa sa : Nat) (r244 : MachineRegs) (pad4 : List (BitVec 8))
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcap4096 : cap ≤ 4096) (hpad4 : pad4.length = 4)
    (hmk64 : mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
      mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64)
    (hlen62 : (encodeMessageKey mk ++ rem).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap ≤ pa)
    (hsa : mallocSlotsCost 72 + messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r244)
    (hx19 : r244.x19 = e.bufPtrPtr) (hx20 : r244.x20 = e.chainPtr)
    (hx22 : r244.x22 = e.sp0 + 8#64) (hx24 : r244.x24 = 104#64)
    (hx25 : r244.x25 = BitVec.ofNat 64 rem.length)
    (hk : ∀ (rNext : MachineRegs) (pa' sa' : Nat),
      ChainMergeSavedRegs e.rb rNext → ChainRegs19_24 r244 rNext →
      pa - (messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap) ≤ pa' →
      sa - (messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap) ≤ sa' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn rNext ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 160 ∗
          ProtoChainCapOwn m.Block (mkNextCap ch.messageKeys.length cap) e.chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (bodyPtr + BitVec.ofNat 64 (encodeMessageKey mk).length) rem ∗
          ptsTo (bodyPtr + BitVec.ofNat 64 (encodeMessageKey mk).length) e.dq rem ∗
          m.Heap pa' sa' ∗ (ptsTo bodyPtr e.dq (encodeMessageKey mk) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0x244#64)
      (ctx ∗ regsOwn r244 ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        ptsToUninit e.sp0 8 ∗ EmptyVecU8 (e.sp0 + 8#64) ∗ EmptyVecU8 (e.sp0 + 32#64) ∗
        EmptyVecU8 (e.sp0 + 56#64) ∗ EmptyVecU8 (e.sp0 + 80#64) ∗
        ptsToU32 (e.sp0 + 104#64) .full 0#32 ∗ ptsTo (e.sp0 + 108#64) .full pad4 ∗
        ptsToUninit (e.sp0 + 112#64) 48 ∗ ProtoChainCapOwn m.Block cap e.chainPtr .full ch ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr bodyPtr (encodeMessageKey mk ++ rem) ∗
        ptsTo bodyPtr e.dq (encodeMessageKey mk ++ rem) ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := e.hcode; have hsp0_bd := sp_sub240_bound e.hsp240
  rcases hmk64 with ⟨hc64, hm64, hi64, hs64⟩
  let f0 := encodeProto3U32 0x08#8 mk.index; let f1 := encodeProto3Bytes 0x12#8 mk.cipherKey
  let f2 := encodeProto3Bytes 0x1a#8 mk.macKey; let f3 := encodeProto3Bytes 0x22#8 mk.iv
  let f4 := encodeProto3Bytes 0x2a#8 mk.seed
  have hbody_eq : encodeMessageKey mk ++ rem = f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem)))) := by
    dsimp [encodeMessageKey, f0, f1, f2, f3, f4]; simp [List.append_assoc]
  rw [hbody_eq] at hlen62 ⊢
  dsimp only [messageKeyDecodePhys, messageKeyDecodeSlots] at hpa hsa hk ⊢
  let baseF : SepProp :=
    ptsTo (e.sp0 + 108#64) .full pad4 ∗ ptsToUninit e.sp0 8 ∗ ptsToUninit (e.sp0 + 112#64) 48 ∗
    ProtoChainCapOwn m.Block cap e.chainPtr .full ch ∗ Frame
  refine Reaches.mono_pre (by dsimp only [baseF]; sep_frame) <|
    loop_step_u32 e true bodyPtr mk.index (f1 ++ (f2 ++ (f3 ++ (f4 ++ rem)))) rem.length pa sa r244
      (EmptyVecU8 (e.sp0 + 8#64) ∗ EmptyVecU8 (e.sp0 + 32#64) ∗ EmptyVecU8 (e.sp0 + 56#64) ∗
        EmptyVecU8 (e.sp0 + 80#64) ∗ baseF) post hlen62 (by simp [List.length_append]; omega)
      (by omega) (by omega) hs hx19 hx20 (fun _ => hx22) hx25
      fun rA hsA hA h25A => ?_
  let p1 := bodyPtr + BitVec.ofNat 64 f0.length
  refine Reaches.mono_pre (by dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte]; sep_frame) <|
    loop_step_bytes e .mkCipher p1 mk.cipherKey (f2 ++ (f3 ++ (f4 ++ rem))) rem.length pa sa rA
      (ptsToU32 (e.sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr e.dq f0 ∗
        EmptyVecU8 (e.sp0 + 32#64) ∗ EmptyVecU8 (e.sp0 + 56#64) ∗ EmptyVecU8 (e.sp0 + 80#64) ∗ baseF) post hc64
      (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, f1, f2, f3, f4] at hlen62 ⊢; omega)
      (by simp [List.length_append]; omega) (by omega) (by omega) hsA (hA.1.trans hx19) (hA.2.1.trans hx20)
      (fun _ => hA.2.2.2.1.trans hx22) (h25A.trans hx25) fun rB hsB hB h25B => ?_
  have hAB := hA.trans hB; have h25B' := h25B.trans h25A
  let p2 := p1 + BitVec.ofNat 64 f1.length
  let pa1 := pa - small64BytesDecodePhys mk.cipherKey; let sa1 := sa - small64BytesDecodeSlots mk.cipherKey
  refine Reaches.mono_pre (by dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte, f1, pa1, sa1]; sep_frame) <|
    loop_step_bytes e .mkMac p2 mk.macKey (f3 ++ (f4 ++ rem)) rem.length pa1 sa1 rB
      (ptsToU32 (e.sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr e.dq f0 ∗
        RustVecU8Own m.Block (e.sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 e.dq f1 ∗
        EmptyVecU8 (e.sp0 + 56#64) ∗ EmptyVecU8 (e.sp0 + 80#64) ∗ baseF) post hm64
      (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, f2, f3, f4] at hlen62 ⊢; omega)
      (by simp [List.length_append]; omega) (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
      hsB (hAB.1.trans hx19) (hAB.2.1.trans hx20) (fun _ => hAB.2.2.2.1.trans hx22) (h25B'.trans hx25)
      fun rC hsC hC h25C => ?_
  have hAC := hAB.trans hC; have h25C' := h25C.trans h25B'
  let p3 := p2 + BitVec.ofNat 64 f2.length
  let pa2 := pa1 - small64BytesDecodePhys mk.macKey; let sa2 := sa1 - small64BytesDecodeSlots mk.macKey
  refine Reaches.mono_pre (by dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte, f2, pa2, sa2]; sep_frame) <|
    loop_step_bytes e .mkIv p3 mk.iv (f4 ++ rem) rem.length pa2 sa2 rC
      (ptsToU32 (e.sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr e.dq f0 ∗
        RustVecU8Own m.Block (e.sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 e.dq f1 ∗
        RustVecU8Own m.Block (e.sp0 + 32#64) .full mk.macKey ∗ ptsTo p2 e.dq f2 ∗
        EmptyVecU8 (e.sp0 + 80#64) ∗ baseF) post hi64
      (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, f3, f4] at hlen62 ⊢; omega)
      (by simp [List.length_append]) (by dsimp [pa2, pa1]; omega) (by dsimp [sa2, sa1]; omega)
      hsC (hAC.1.trans hx19) (hAC.2.1.trans hx20) (fun _ => hAC.2.2.2.1.trans hx22) (h25C'.trans hx25)
      fun rD hsD hD h25D => ?_
  have hAD := hAC.trans hD; have h25D' := h25D.trans h25C'
  let p4 := p3 + BitVec.ofNat 64 f3.length
  let pa3 := pa2 - small64BytesDecodePhys mk.iv; let sa3 := sa2 - small64BytesDecodeSlots mk.iv
  refine Reaches.mono_pre (by dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte, f3, pa3, sa3]; sep_frame) <|
    loop_step_bytes e .mkSeed p4 mk.seed rem rem.length pa3 sa3 rD
      (ptsToU32 (e.sp0 + 104#64) .full mk.index ∗ ptsTo bodyPtr e.dq f0 ∗
        RustVecU8Own m.Block (e.sp0 + 8#64) .full mk.cipherKey ∗ ptsTo p1 e.dq f1 ∗
        RustVecU8Own m.Block (e.sp0 + 32#64) .full mk.macKey ∗ ptsTo p2 e.dq f2 ∗
        RustVecU8Own m.Block (e.sp0 + 56#64) .full mk.iv ∗ ptsTo p3 e.dq f3 ∗ baseF) post hs64
      (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, f4] at hlen62 ⊢; omega)
      (Nat.le_refl _) (by dsimp [pa3, pa2, pa1]; omega) (by dsimp [sa3, sa2, sa1]; omega)
      hsD (hAD.1.trans hx19) (hAD.2.1.trans hx20) (fun _ => hAD.2.2.2.1.trans hx22) (h25D'.trans hx25)
      fun rE hsE hE h25E => ?_
  have hAE := hAD.trans hE; have h19E := hAE.1.trans hx19; have h20E := hAE.2.1.trans hx20
  have h25E' := h25E.trans (h25D'.trans hx25)
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hrem_bd => ?_
  have hsp_E := hsE.1; have hx29_E := hsE.2.1
  have hrE : rE = { rE with
      x19 := e.bufPtrPtr, x20 := e.chainPtr,
      x25 := BitVec.ofNat 64 rem.length, x29 := e.sp0 + 160#64, sp := e.sp0 } := by
    cases rE; dsimp [ChainEnv.sp0] at hsp_E hx29_E h19E h20E h25E'
    subst hsp_E hx29_E h19E h20E h25E'; rfl
  rw [hrE]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  sym_steps; sym_branch hls_end
  swap; · simp at hls_end
  sym_steps to 0x160; sym_bind_regs r160
  dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte] at hrem_bd ⊢
  have hb_len : (encodeMessageKey mk).length =
      f0.length + (f1.length + (f2.length + (f3.length + f4.length))) := by
    dsimp [encodeMessageKey, f0, f1, f2, f3, f4]; simp
  have hlen_b : (encodeMessageKey mk).length < 2 ^ 64 := by
    simp [List.length_append] at hlen62; omega
  have hptr_end : p4 + BitVec.ofNat 64 f4.length =
      bodyPtr + BitVec.ofNat 64 (encodeMessageKey mk).length := by
    dsimp only [p4, p3, p2, p1]
    rw [bv_add_ofNat_assoc _ f0.length f1.length (by omega),
      bv_add_ofNat_assoc _ _ f2.length (by omega),
      bv_add_ofNat_assoc _ _ f3.length (by omega),
      bv_add_ofNat_assoc _ _ f4.length (by omega), hb_len]
    congr 2; omega
  have hcomb : (ptsTo bodyPtr e.dq f0 ∗ ptsTo p1 e.dq f1 ∗ ptsTo p2 e.dq f2 ∗
      ptsTo p3 e.dq f3 ∗ ptsTo p4 e.dq f4) = ptsTo bodyPtr e.dq (encodeMessageKey mk) := by
    have c4 : (ptsTo p3 e.dq f3 ∗ ptsTo p4 e.dq f4) = ptsTo p3 e.dq (f3 ++ f4) :=
      (ptsTo_append (by simp [List.length_append] at hlen62 ⊢; omega)).symm
    have c3 : (ptsTo p2 e.dq f2 ∗ ptsTo p3 e.dq (f3 ++ f4)) = ptsTo p2 e.dq (f2 ++ (f3 ++ f4)) :=
      (ptsTo_append (by simp [List.length_append] at hlen62 ⊢; omega)).symm
    have c2 : (ptsTo p1 e.dq f1 ∗ ptsTo p2 e.dq (f2 ++ (f3 ++ f4))) =
        ptsTo p1 e.dq (f1 ++ (f2 ++ (f3 ++ f4))) :=
      (ptsTo_append (by simp [List.length_append] at hlen62 ⊢; omega)).symm
    have c1 : (ptsTo bodyPtr e.dq f0 ∗ ptsTo p1 e.dq (f1 ++ (f2 ++ (f3 ++ f4)))) =
        ptsTo bodyPtr e.dq (encodeMessageKey mk) := by
      have h := (ptsTo_append (addr := bodyPtr) (dq := e.dq) (bs1 := f0)
        (bs2 := f1 ++ (f2 ++ (f3 ++ f4))) (by simp [List.length_append] at hlen62 ⊢; omega)).symm
      have heq : f0 ++ (f1 ++ (f2 ++ (f3 ++ f4))) = encodeMessageKey mk := by
        dsimp [encodeMessageKey, f0, f1, f2, f3, f4]; simp [List.append_assoc]
      rwa [heq] at h
    rw [c4, c3, c2, c1]
  have hpack_mk : (RustVecU8Own m.Block (e.sp0 + 8#64) .full mk.cipherKey ∗
      RustVecU8Own m.Block (e.sp0 + 32#64) .full mk.macKey ∗
      RustVecU8Own m.Block (e.sp0 + 56#64) .full mk.iv ∗
      RustVecU8Own m.Block (e.sp0 + 80#64) .full mk.seed ∗
      ptsToU32 (e.sp0 + 104#64) .full mk.index ∗ ptsTo (e.sp0 + 108#64) .full pad4) ⊢
      ProtoMessageKeyOwn m.Block (e.sp0 + 8#64) .full mk := by
    unfold ProtoMessageKeyOwn
    have hsp8 : (e.sp0 + 8#64).toNat + 104 ≤ 2 ^ 64 := by dsimp [ChainEnv.sp0]; bv_omega
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hsp8, hpad4⟩ Entails.rfl
  change _ at hrem_bd; rw [show encodeProto3Bytes 0x2a#8 mk.seed = f4 from rfl, hptr_end] at hrem_bd ⊢
  dsimp only [baseF, ChainEnv.sp0] at hpack_mk ⊢
  sep_rw [pack_cursor hbpp hsl hrem_bd]; sep_rw [hpack_mk]
  let pa4 := pa3 - small64BytesDecodePhys mk.seed; let sa4 := sa3 - small64BytesDecodeSlots mk.seed
  have h160 : ChainRegs19_24 r244 r160 :=
    ⟨hx19.symm, hx20.symm, hAE.2.2.1, hAE.2.2.2.1, hAE.2.2.2.2.1, hAE.2.2.2.2.2⟩
  refine Reaches.mono_pre (by dsimp only [ChainMergeSavedArea, ChainEnv.sp0, pa4, sa4, f4]; sep_frame) <|
    mk_push_at_160 e cap mk ch pa4 sa4 r160
      (CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
          (bodyPtr + BitVec.ofNat 64 (encodeMessageKey mk).length) rem ∗
        ptsTo (bodyPtr + BitVec.ofNat 64 (encodeMessageKey mk).length) e.dq rem ∗
        ptsTo bodyPtr e.dq f0 ∗ ptsTo p1 e.dq f1 ∗ ptsTo p2 e.dq f2 ∗
        ptsTo p3 e.dq f3 ∗ ptsTo p4 e.dq f4 ∗ Frame) post hcap4096
      (by dsimp [pa4, pa3, pa2, pa1]; omega) (by dsimp [sa4, sa3, sa2, sa1]; omega)
      (chainMergeSavedRegs_upd r160 hsE) rfl (hAE.2.2.2.2.2.trans hx24)
      fun rNext pa' sa' hsN hN hpa' hsa' => ?_
  refine Reaches.mono_pre (by rw [← hcomb]; sep_frame)
    (hk rNext pa' sa' hsN (h160.trans hN)
      (by dsimp [pa4, pa3, pa2, pa1] at hpa' ⊢; omega)
      (by dsimp [sa4, sa3, sa2, sa1] at hsa' ⊢; omega))

private theorem chain_step_one_mk_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (cap : Nat) (curPtr : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (rem : List (BitVec 8)) (outerRestLen pa sa : Nat) (r : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcap4096 : cap ≤ 4096)
    (hmk64 : mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
      mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64)
    (hlen62 : (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem).length < 2 ^ 62)
    (houter_le : outerRestLen ≤ rem.length)
    (hpa : mallocPhysCost 72 + messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap ≤ pa)
    (hsa : mallocSlotsCost 72 + messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap ≤ sa)
    (hs : ChainMergeSavedRegs e.rb r)
    (hx19 : r.x19 = e.bufPtrPtr) (hx20 : r.x20 = e.chainPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 outerRestLen) (hx22 : r.x22 = e.sp0 + 8#64)
    (hx23 : r.x23 = 1#64) (hx24 : r.x24 = 104#64)
    (hk : ∀ (r' : MachineRegs) (pa' sa' : Nat),
      ChainMergeSavedRegs e.rb r' → ChainRegs19_24 r r' →
      pa - (messageKeyDecodePhys mk + mkPushGrowPhys ch.messageKeys.length cap) ≤ pa' →
      sa - (messageKeyDecodeSlots mk + mkPushGrowSlots ch.messageKeys.length cap) ≤ sa' →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 160 ∗
          ProtoChainCapOwn m.Block (mkNextCap ch.messageKeys.length cap) e.chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) rem ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x22#8 (encodeMessageKey mk)).length) e.dq rem ∗
          m.Heap pa' sa' ∗
          (ptsTo curPtr e.dq (encodeDelimited 0x22#8 (encodeMessageKey mk)) ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
        ptsToUninit e.sp0 160 ∗ ProtoChainCapOwn m.Block cap e.chainPtr .full ch ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr
          (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
        ptsTo curPtr e.dq (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) ∗
        m.Heap pa sa ∗ Frame) post := by
  have hcode := e.hcode; have hsp0_bd := sp_sub240_bound e.hsp240
  have hsp0_al := sp_sub240_aligned e.hsp e.hsp240
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  have hv154 := e.hpl.no_veneers handshakeMessageMergeChainAtom.id 0x154
  let body := encodeMessageKey mk; let vLen := encodeVarint (BitVec.ofNat 64 body.length)
  let seg := encodeDelimited 0x22#8 body
  have hseg_eq : seg = [0x22#8] ++ (vLen ++ body) := by simp [seg, encodeDelimited, body, vLen]
  have hlist_eq : seg ++ rem = 0x22#8 :: (vLen ++ (body ++ rem)) := by rw [hseg_eq]; simp
  change (seg ++ rem).length < 2 ^ 62 at hlen62; rw [hlist_eq] at hlen62
  have hsp0_160 : e.sp0.toNat + 160 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 160 ≤ 240) _) (sp_sub240_bound e.hsp240)
  have hu160 := ptsToUninit_eq_chunks e.sp0 [8, 16, 16, 8, 16, 8, 16, 16, 4, 4, 48] (by decide) hsp0_160
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hu160
  rw [hu160]
  refine reaches_mat_uninit (e.sp0 + 108#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  have hpts_c0 : ptsTo curPtr e.dq (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) =
      ptsTo curPtr e.dq (0x22#8 :: (vLen ++ (body ++ rem))) := congrArg (ptsTo curPtr e.dq) hlist_eq
  have hcur_c0 : CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr
      (encodeDelimited 0x22#8 (encodeMessageKey mk) ++ rem) =
      CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr (0x22#8 :: (vLen ++ (body ++ rem))) :=
    congrArg (CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr) hlist_eq
  rw [hpts_c0, hcur_c0]
  refine Reaches.mono_pre (by sep_frame) <|
    loop_decode_tag e .chainA8 0x22#8 34#64 curPtr (vLen ++ (body ++ rem)) outerRestLen pa sa r
      (ptsToUninit e.sp0 8 ∗ ptsToUninit (e.sp0 + 8#64) 16 ∗ ptsToUninit (e.sp0 + 24#64) 16 ∗
        ptsToUninit (e.sp0 + 40#64) 8 ∗ ptsToUninit (e.sp0 + 48#64) 16 ∗
        ptsToUninit (e.sp0 + 64#64) 8 ∗ ptsToUninit (e.sp0 + 72#64) 16 ∗
        ptsToUninit (e.sp0 + 88#64) 16 ∗ ptsToUninit (e.sp0 + 104#64) 4 ∗
        ptsTo (e.sp0 + 108#64) .full pad4 ∗ ptsToUninit (e.sp0 + 112#64) 48 ∗
        ProtoChainCapOwn m.Block cap e.chainPtr .full ch ∗ Frame) post
      (by decide) rfl hlen62 (by simp; omega) (by omega) (by omega) hs hx19 hx20 hx21
      fun r1 hs1 hx0_1 hx1_1 h19_24_1 _ hbpp hsl => ?_
  have hsp_1 := hs1.1; have hx29_1 := hs1.2.1
  have hx19_1 := h19_24_1.1.trans hx19; have hx20_1 := h19_24_1.2.1.trans hx20
  have hx21_1' := h19_24_1.2.2.1.trans hx21; have hx22_1' := h19_24_1.2.2.2.1.trans hx22
  have hx23_1' := h19_24_1.2.2.2.2.1.trans hx23; have hx24_1' := h19_24_1.2.2.2.2.2.trans hx24
  have hr1 : r1 = { r1 with
      x0 := 0#64, x1 := 34#64, x19 := e.bufPtrPtr, x20 := e.chainPtr,
      x21 := BitVec.ofNat 64 outerRestLen, x22 := e.sp0 + 8#64, x23 := 1#64, x24 := 104#64,
      x29 := e.sp0 + 160#64, sp := e.sp0 } := by
    cases r1; dsimp [ChainEnv.sp0] at hsp_1 hx29_1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1' hx22_1' hx23_1' hx24_1'
    subst hsp_1 hx29_1 hx0_1 hx1_1 hx19_1 hx20_1 hx21_1' hx22_1' hx23_1' hx24_1'; rfl
  rw [hr1]; dsimp only [ChainMergeSavedArea, ChainEnv.sp0]; sym_steps
  have hlen_c1 : vLen.length + (body.length + rem.length) < 2 ^ 64 := by
    simp [List.length_append] at hlen62; omega
  have hp72 : mallocPhysCost 72 ≤ pa := by omega
  have hs72 : mallocSlotsCost 72 ≤ sa := by omega
  sym_call (ws_handshake_decode_varint_encode_ok m e.bufPtrPtr e.slicePtr (curPtr + 1#64) e.dq
    (BitVec.ofNat 64 body.length) (body ++ rem) pa sa e.hpl e.hctx e.hwire
    (e.hslow e.bufPtrPtr e.slicePtr (curPtr + 1#64) .full e.dq (vLen ++ (body ++ rem)) pa sa))
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›
  have hs2 := chainMergeSavedRegs_after_call hs1 hcs2
  sym_open_inv as ⟨hx0_2, hx1_2⟩
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hbody_bd⟩
  let bodyPtr := curPtr + BitVec.ofNat 64 (1 + vLen.length)
  have hbp_eq : (curPtr + 1#64) + BitVec.ofNat 64 vLen.length = bodyPtr :=
    bv_add_ofNat_assoc curPtr 1 vLen.length (by omega)
  change bodyPtr.toNat + (body ++ rem).length ≤ 2 ^ 64 at hbody_bd
  have hsplit2 : ptsTo (curPtr + 1#64) e.dq (vLen ++ (body ++ rem)) =
      (ptsTo (curPtr + 1#64) e.dq vLen ∗ ptsTo bodyPtr e.dq (body ++ rem)) := by
    rw [ptsTo_append (by simp [List.length_append]; omega), hbp_eq]
  rw [hsplit2, hx0_2, hx1_2]; sym_steps; sym_branch hblo_sub
  · exfalso
    have hlt : BitVec.ofNat 64 (body.length + rem.length) < BitVec.ofNat 64 body.length := by
      simpa [List.length_append] using hblo_sub
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : body.length + rem.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)] at hlt; omega
  try simp only [List.length_append]
  rw [bv64_sub_add_ofNat (a := body.length) (b := rem.length) (by omega)]; sym_bind_regs r244
  have h244 : ChainRegs19_24 r r244 := ⟨hx19.symm, hx20.symm, hx21.symm, hx22.symm, hx23.symm, hx24.symm⟩
  have hpair8 := (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq (e.sp0 + 8#64) 0#64 1#64).symm
  have hpair24 := (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq (e.sp0 + 24#64) 0#64 0#64).symm
  have hpair48 := (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq (e.sp0 + 48#64) 0#64 0#64).symm
  have hpair72 := (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq (e.sp0 + 72#64) 0#64 0#64).symm
  have hpair88 := (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq (e.sp0 + 88#64) 1#64 0#64).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair8 hpair24 hpair48 hpair72 hpair88
  rw [hpair8, hpair24, hpair48, hpair72, hpair88]
  have hpack_c2 := pack_cursor hbpp hsl hbody_bd
  rw [List.length_append] at hpack_c2; sep_rw [hpack_c2]
  refine Reaches.mono_pre ?_ <|
    mk_fields_and_push_at_244 e cap bodyPtr mk ch rem pa sa r244 pad4
      (ptsTo curPtr e.dq [0x22#8] ∗ ptsTo (curPtr + 1#64) e.dq vLen ∗ Frame) post
      hcap4096 hpad4 hmk64 (by dsimp only [body] at hlen62; simp [List.length_append] at hlen62 ⊢; omega) hpa hsa
      (chainMergeSavedRegs_upd r244 hs2
        (hx26 := hcs2.x26_eq.symm) (hx27 := hcs2.x27_eq.symm) (hx28 := hcs2.x28_eq.symm))
      rfl rfl rfl rfl rfl fun rNext pa' sa' hsN hN hpa' hsa' => ?_
  · dsimp only [ChainMergeSavedArea, EmptyVecU8, ptsToU64, ptsToU32, ChainEnv.sp0]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  obtain ⟨hptr_end, hcomb⟩ := delim_recomb curPtr bodyPtr e.dq 0x22#8 vLen body rfl rfl
    (by simp [List.length_append] at hlen62; omega)
  refine Reaches.mono_pre (by rw [hptr_end, ← hcomb]; sep_frame)
    (hk rNext pa' sa' hsN (h244.trans hN) hpa' hsa')

private theorem chain_step_mks_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m pops)
    (dataPtr : BitVec 64) (bs rem : List (BitVec 8)) {post : BitVec 64 → SepProp} :
    ∀ (mks : List ProtoMessageKeyData) (cap : Nat) (chAcc : ProtoChainData)
      (curPtr : BitVec 64) (preMem : SepProp) (pa sa : Nat) (r : MachineRegs),
      (∀ mk ∈ mks, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) →
      (cap ≤ 4096 ∧ chAcc.messageKeys.length ≤ cap ∧ chAcc.messageKeys.length + mks.length ≤ 2048) →
      (encodeMessageKeyList mks ++ rem).length < 2 ^ 62 →
      mallocPhysCost 72 + messageKeyListDecodePhys mks +
        mkListGrowPhys mks.length chAcc.messageKeys.length cap ≤ pa →
      mallocSlotsCost 72 + messageKeyListDecodeSlots mks +
        mkListGrowSlots mks.length chAcc.messageKeys.length cap ≤ sa →
      (preMem ∗ ptsTo curPtr e.dq (encodeMessageKeyList mks ++ rem) ⊢ ptsTo dataPtr e.dq bs) →
      ChainMergeSavedRegs e.rb r →
      r.x19 = e.bufPtrPtr → r.x20 = e.chainPtr → r.x21 = BitVec.ofNat 64 rem.length →
      r.x22 = e.sp0 + 8#64 → r.x23 = 1#64 → r.x24 = 104#64 →
      (∀ (r' : MachineRegs) (preMem' : SepProp) (pa' sa' : Nat),
        ChainMergeSavedRegs e.rb r' → ChainRegs19_24 r r' →
        pa - (messageKeyListDecodePhys mks +
          mkListGrowPhys mks.length chAcc.messageKeys.length cap) ≤ pa' →
        sa - (messageKeyListDecodeSlots mks +
          mkListGrowSlots mks.length chAcc.messageKeys.length cap) ≤ sa' →
        (preMem' ∗ ptsTo (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) e.dq rem ⊢
          ptsTo dataPtr e.dq bs) →
        Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
          (ctx ∗ regsOwn r' ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
            ptsToUninit e.sp0 160 ∗
            ProtoChainCapOwn m.Block (mkEndCap mks.length chAcc.messageKeys.length cap)
              e.chainPtr .full { chAcc with messageKeys := chAcc.messageKeys ++ mks } ∗
            CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
              (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) rem ∗
            ptsTo (curPtr + BitVec.ofNat 64 (encodeMessageKeyList mks).length) e.dq rem ∗
            m.Heap pa' sa' ∗ preMem') post) →
      Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
        (ctx ∗ regsOwn r ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m pops) ∗
          ptsToUninit e.sp0 160 ∗ ProtoChainCapOwn m.Block cap e.chainPtr .full chAcc ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr curPtr (encodeMessageKeyList mks ++ rem) ∗
          ptsTo curPtr e.dq (encodeMessageKeyList mks ++ rem) ∗ m.Heap pa sa ∗ preMem) post
  | [], cap, chAcc, curPtr, preMem, pa, sa, r, _, _, _, _, _, hrec, hs, _, _, _, _, _, _, hk => by
    simp only [encodeMessageKeyList, messageKeyListDecodePhys, messageKeyListDecodeSlots,
      mkEndCap, mkListGrowPhys, mkListGrowSlots, List.nil_append, List.append_nil,
      List.length_nil, Nat.add_zero, Nat.sub_zero] at hrec hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact hk r preMem pa sa hs (.refl r) (Nat.le_refl _) (Nat.le_refl _) hrec
  | mk :: mks, cap, chAcc, curPtr, preMem, pa, sa, r, hmk64, hcap, hlen62, hpa, hsa, hrec,
      hs, h19, h20, h21, h22, h23, h24, hk => by
    let seg := encodeDelimited 0x22#8 (encodeMessageKey mk); let tail := encodeMessageKeyList mks
    have hlist_eq : encodeMessageKeyList (mk :: mks) ++ rem = seg ++ (tail ++ rem) := by
      dsimp [encodeMessageKeyList, seg, tail]; rw [List.append_assoc]
    rcases hcap with ⟨hc4096, hlen_le_cap, hsum2048⟩
    simp only [List.length_cons, messageKeyListDecodePhys, messageKeyListDecodeSlots,
      mkListGrowPhys, mkListGrowSlots] at hsum2048 hpa hsa
    rw [hlist_eq] at hlen62 hrec ⊢
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hcur_bd => ?_
    refine Reaches.mono_pre (by sep_frame) <|
      chain_step_one_mk_at_a8 e cap curPtr mk chAcc (tail ++ rem) rem.length pa sa r preMem post
        hc4096 (hmk64 mk List.mem_cons_self) hlen62 (by simp [List.length_append])
        (by omega) (by omega) hs h19 h20 h21 h22 h23 h24
        fun r1 pa1 sa1 hs1 h1 hpa1 hsa1 => ?_
    let chNext : ProtoChainData := { chAcc with messageKeys := chAcc.messageKeys ++ [mk] }
    have hchNext_len : chNext.messageKeys.length = chAcc.messageKeys.length + 1 := by simp [chNext]
    have hcap_next : mkNextCap chAcc.messageKeys.length cap ≤ 4096 ∧
        chNext.messageKeys.length ≤ mkNextCap chAcc.messageKeys.length cap ∧
        chNext.messageKeys.length + mks.length ≤ 2048 := by
      rw [hchNext_len]; unfold mkNextCap; split_ifs <;> omega
    refine Reaches.mono_pre (by rw [sepConj_comm (ptsTo curPtr e.dq seg) preMem]; sep_frame) <|
      chain_step_mks_at_a8 e dataPtr bs rem mks (mkNextCap chAcc.messageKeys.length cap) chNext
        (curPtr + BitVec.ofNat 64 seg.length) (preMem ∗ ptsTo curPtr e.dq seg) pa1 sa1 r1
        (fun x hx => hmk64 x (List.mem_cons_of_mem _ hx)) hcap_next
        (by dsimp only [tail] at hlen62; simp only [List.length_append] at hlen62 ⊢; omega)
        (by rw [hchNext_len]; omega) (by rw [hchNext_len]; omega)
        (mem_recomb_seg hcur_bd hrec) hs1 (h1.1.trans h19) (h1.2.1.trans h20) (h1.2.2.1.trans h21)
        (h1.2.2.2.1.trans h22) (h1.2.2.2.2.1.trans h23) (h1.2.2.2.2.2.trans h24)
        fun r2 preMem2 pa2 sa2 hs2 h2 hpa2 hsa2 hrec2 => ?_
    rw [hchNext_len] at hpa2 hsa2 ⊢
    have hptr_eq : (curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 tail.length =
        curPtr + BitVec.ofNat 64 (encodeMessageKeyList (mk :: mks)).length := by
      have hl : (encodeMessageKeyList (mk :: mks)).length = seg.length + tail.length := by
        dsimp [encodeMessageKeyList, seg, tail]; simp
      rw [hl]; exact bv_add_ofNat_assoc curPtr seg.length tail.length
        (by simp [List.length_append] at hlen62; omega)
    have hch_eq : ({ chNext with messageKeys := chNext.messageKeys ++ mks } : ProtoChainData) =
        { chAcc with messageKeys := chAcc.messageKeys ++ (mk :: mks) } := by simp [chNext]
    rw [hptr_eq] at hrec2 ⊢; rw [hch_eq]
    exact hk r2 preMem2 pa2 sa2 hs2 (h1.trans h2)
      (by simp only [messageKeyListDecodePhys, mkListGrowPhys, List.length_cons]; omega)
      (by simp only [messageKeyListDecodeSlots, mkListGrowSlots, List.length_cons]; omega) hrec2

private theorem chain_body_at_a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m m' : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : ChainEnv (ctx := ctx) m' pops)
    (dataPtr : BitVec 64) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail pa0 sa0 : Nat) (rA8 : MachineRegs)
    (hexit : ∀ pa sa, m'.Heap pa sa ⊢ m.Heap pa sa)
    (hch_b : ProtoChainSmall64Bounded ch)
    (hbs62 : (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++
      (encodeChainRaw ch ++ rest)).length < 2 ^ 62)
    (hpa_in : mallocPhysCost 72 + chainInnerDecodePhys ch ≤ pa0)
    (hsa_in : mallocSlotsCost 72 + chainInnerDecodeSlots ch ≤ sa0)
    (hpa_eq : DESER_POOL_WARMUP_PHYS + pa0 = physAvail)
    (hsa_eq : DESER_POOL_WARMUP_SLOTS + sa0 = slotsAvail)
    (hsA8 : ChainMergeSavedRegs e.rb rA8)
    (hx19 : rA8.x19 = e.bufPtrPtr) (hx20 : rA8.x20 = e.chainPtr)
    (hx21 : rA8.x21 = BitVec.ofNat 64 rest.length) (hx22 : rA8.x22 = e.sp0 + 8#64)
    (hx23 : rA8.x23 = 1#64) (hx24 : rA8.x24 = 104#64) :
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    let p0 := dataPtr + BitVec.ofNat 64 vBs.length
    Reaches onExit (pl.atomAddr handshakeMessageMergeChainAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rA8 ∗ ChainMergeSavedArea e.rb (chainMergeSubStack m' pops) ∗
        ptsToUninit e.sp0 160 ∗ EmptyProtoChainHdrOwn m'.Block e.chainPtr ∗
        CliProstBufCursorOwn e.bufPtrPtr e.slicePtr p0 (body ++ rest) ∗
        ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq (body ++ rest) ∗ m'.Heap pa0 sa0)
      (fun pc' => ⌜pc' = e.rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved e.rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow e.rb.sp (240 + chainMergeSubStack m' pops) ∗
        ∃ₛ pa sa : Nat,
          ⌜rb'.x0 = 0#64 ∧ physAvail - chainDecodePhys pops ch ≤ pa ∧
            slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
          ProtoChainOwn m'.Block e.chainPtr .full ch ∗
          CliProstBufCursorOwn e.bufPtrPtr e.slicePtr
            (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
          ptsTo dataPtr e.dq bs ∗ m.Heap pa sa) := by
  intro body vBs bs p0
  have hcode := e.hcode
  obtain ⟨hsrk64, hsrkp64, hck64, hmk2000, hmk_fields⟩ := hch_b
  dsimp only [chainInnerDecodePhys, chainInnerDecodeSlots] at hpa_in hsa_in
  sym_open_inv [EmptyProtoChainHdrOwn] as ⟨_⟩
  let s1 := encodeProto3Bytes 0x0a#8 ch.senderRatchetKey
  let s2 := encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate
  let s3 := encodeOptChainKey ch.chainKey; let s4 := encodeMessageKeyList ch.messageKeys
  have hbody_eq : body ++ rest = s1 ++ (s2 ++ (s3 ++ (s4 ++ rest))) := by
    dsimp [body, encodeChainRaw, s1, s2, s3, s4]; simp [List.append_assoc]
  have hbody_len62 : (s1 ++ (s2 ++ (s3 ++ (s4 ++ rest)))).length < 2 ^ 62 := by
    rw [← hbody_eq]; dsimp only [body]; simp only [List.length_append] at hbs62 ⊢; omega
  rw [hbody_eq]
  have h48_24 : (e.chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by have := e.hch104; bv_omega
  have hpack_mk0 := pack_empty_vec_mk_cap0 m'.Block h48_24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_mk0; sep_rw [hpack_mk0]
  simp only [show e.chainPtr + 32#64 = (e.chainPtr + 24#64) + 8#64 by bv_omega,
    show e.chainPtr + 40#64 = (e.chainPtr + 24#64) + 16#64 by bv_omega]
  refine Reaches.mono_pre (by dsimp only [EmptyVecU8, ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte]; sep_frame) <|
    loop_step_bytes e .chainPub p0 ch.senderRatchetKey (s2 ++ (s3 ++ (s4 ++ rest)))
      rest.length pa0 sa0 rA8 (ptsToUninit e.sp0 160 ∗ ptsTo dataPtr e.dq vBs ∗
        EmptyVecU8 (e.chainPtr + 24#64) ∗
        VecProtoMessageKeyCapOwn m'.Block 0 (e.chainPtr + 48#64) .full [] ∗
        OptProtoChainKeyOwn m'.Block (e.chainPtr + 72#64) .full none) _ hsrk64
      hbody_len62 (by simp [List.length_append]; omega) (by omega) (by omega) hsA8 hx19 hx20
      (by simp [ChainBytesSlot.loop]) hx21 fun r1 hs1 h1 _ => ?_
  dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte]
  let p1 := p0 + BitVec.ofNat 64 s1.length
  let pa1 := pa0 - small64BytesDecodePhys ch.senderRatchetKey
  let sa1 := sa0 - small64BytesDecodeSlots ch.senderRatchetKey
  refine Reaches.mono_pre (by dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte, s1, pa1, sa1]; sep_frame) <|
    loop_step_bytes e .chainPriv p1 ch.senderRatchetKeyPrivate (s3 ++ (s4 ++ rest))
      rest.length pa1 sa1 r1 (ptsToUninit e.sp0 160 ∗ ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq s1 ∗
        RustVecU8Own m'.Block e.chainPtr .full ch.senderRatchetKey ∗
        VecProtoMessageKeyCapOwn m'.Block 0 (e.chainPtr + 48#64) .full [] ∗
        OptProtoChainKeyOwn m'.Block (e.chainPtr + 72#64) .full none) _ hsrkp64
      (by dsimp [ChainBytesSlot.tagByte]; simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
      (by simp [List.length_append]; omega) (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
      hs1 (h1.1.trans hx19) (h1.2.1.trans hx20) (by simp [ChainBytesSlot.loop]) (h1.2.2.1.trans hx21)
      fun r2 hs2 h2 _ => ?_
  have h12 := h1.trans h2
  dsimp only [ChainBytesSlot.vecPtr, ChainBytesSlot.tagByte]
  let p2 := p1 + BitVec.ofNat 64 s2.length
  let pa2 := pa1 - small64BytesDecodePhys ch.senderRatchetKeyPrivate
  let sa2 := sa1 - small64BytesDecodeSlots ch.senderRatchetKeyPrivate
  refine Reaches.mono_pre (by dsimp only [s2, pa2, sa2]; sep_frame) <|
    chain_opt_ck_at_a8 e p2 ch.chainKey (s4 ++ rest) rest.length pa2 sa2 r2
      (ptsToUninit e.sp0 160 ∗ ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq s1 ∗ ptsTo p1 e.dq s2 ∗
        RustVecU8Own m'.Block e.chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own m'.Block (e.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyCapOwn m'.Block 0 (e.chainPtr + 48#64) .full []) _ hck64
      (by simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
      (by simp [List.length_append]) (by dsimp [pa2, pa1]; omega) (by dsimp [sa2, sa1]; omega)
      hs2 (h12.1.trans hx19) (h12.2.1.trans hx20) (h12.2.2.1.trans hx21) (h12.2.2.2.2.1.trans hx23)
      fun r3 hs3 h3 => ?_
  have h13 := h12.trans h3
  let p3 := p2 + BitVec.ofNat 64 s3.length
  let pa3 := pa2 - optChainKeyDecodePhys ch.chainKey; let sa3 := sa2 - optChainKeyDecodeSlots ch.chainKey
  let chMid : ProtoChainData :=
    { senderRatchetKey := ch.senderRatchetKey, senderRatchetKeyPrivate := ch.senderRatchetKeyPrivate,
      messageKeys := [], chainKey := ch.chainKey }
  have hpack_mid : (RustVecU8Own m'.Block e.chainPtr .full ch.senderRatchetKey ∗
      RustVecU8Own m'.Block (e.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyCapOwn m'.Block 0 (e.chainPtr + 48#64) .full [] ∗
      OptProtoChainKeyOwn m'.Block (e.chainPtr + 72#64) .full ch.chainKey) ⊢
      ProtoChainCapOwn m'.Block 0 e.chainPtr .full chMid :=
    pure_sepConj_intro_left e.hch104 Entails.rfl
  have hrec_p3 : ((ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq s1 ∗ ptsTo p1 e.dq s2 ∗ ptsTo p2 e.dq s3) ∗
      ptsTo p3 e.dq (s4 ++ rest)) ⊢ ptsTo dataPtr e.dq bs := by
    have hc3 : (ptsTo p2 e.dq s3 ∗ ptsTo p3 e.dq (s4 ++ rest)) = ptsTo p2 e.dq (s3 ++ (s4 ++ rest)) :=
      (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
    have hc2 : (ptsTo p1 e.dq s2 ∗ ptsTo p2 e.dq (s3 ++ (s4 ++ rest))) =
        ptsTo p1 e.dq (s2 ++ (s3 ++ (s4 ++ rest))) :=
      (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
    have hc1 : (ptsTo p0 e.dq s1 ∗ ptsTo p1 e.dq (s2 ++ (s3 ++ (s4 ++ rest)))) =
        ptsTo p0 e.dq (body ++ rest) := by
      rw [hbody_eq]; exact (ptsTo_append (by simp [List.length_append] at hbody_len62 ⊢; omega)).symm
    have hsplit_v : ptsTo dataPtr e.dq bs = (ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq (body ++ rest)) :=
      ptsTo_append (by dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62 ⊢; omega)
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, hc3, hc2, hc1, ← hsplit_v]; exact Entails.rfl
  sep_rw [hpack_mid]
  refine Reaches.mono_pre (by dsimp only [s3, pa3, sa3]; sep_frame) <|
    chain_step_mks_at_a8 e dataPtr bs rest ch.messageKeys 0 chMid p3
      (ptsTo dataPtr e.dq vBs ∗ ptsTo p0 e.dq s1 ∗ ptsTo p1 e.dq s2 ∗ ptsTo p2 e.dq s3) pa3 sa3 r3
      (fun mk hmem => by rcases hmk_fields mk hmem with ⟨hc, hm0, hi, hsm⟩; simp [hc, hm0, hi, hsm])
      (by simp [chMid]; omega) (by simp [List.length_append, s1, s2, s3, s4] at hbody_len62 ⊢; omega)
      (by dsimp only [chMid, List.length_nil, pa3, pa2, pa1]; omega)
      (by dsimp only [chMid, List.length_nil, sa3, sa2, sa1]; omega)
      hrec_p3 hs3 (h13.1.trans hx19) (h13.2.1.trans hx20) (h13.2.2.1.trans hx21)
      (h13.2.2.2.1.trans hx22) (h13.2.2.2.2.1.trans hx23) (h13.2.2.2.2.2.trans hx24)
      fun r4 preMem4 pa4 sa4 hs4 h4 hpa4 hsa4 hrec4 => ?_
  have h14 := h13.trans h4
  have h19_4 := h14.1.trans hx19; have h21_4 := h14.2.2.1.trans hx21
  have hch_done : { chMid with messageKeys := chMid.messageKeys ++ ch.messageKeys } = ch := by
    cases ch; rfl
  have hptr_done : p3 + BitVec.ofNat 64 s4.length =
      dataPtr + BitVec.ofNat 64 (vBs.length + body.length) := by
    dsimp only [p3, p2, p1, p0]
    have hb_len : body.length = s1.length + s2.length + s3.length + s4.length := by
      dsimp [body, encodeChainRaw, s1, s2, s3, s4]; simp [Nat.add_assoc]
    have hsum64 : vBs.length + s1.length + s2.length + s3.length + s4.length < 2 ^ 64 := by
      dsimp only [vBs, body] at hb_len ⊢; simp only [List.length_append] at hbs62; omega
    rw [bv_add_ofNat_assoc dataPtr vBs.length s1.length (by omega),
      bv_add_ofNat_assoc dataPtr _ s2.length (by omega),
      bv_add_ofNat_assoc dataPtr _ s3.length (by omega),
      bv_add_ofNat_assoc dataPtr _ s4.length (by omega), hb_len]
    exact congrArg (dataPtr + BitVec.ofNat 64 ·) (by omega)
  rw [show encodeMessageKeyList ch.messageKeys = s4 from rfl, hptr_done] at hrec4 ⊢; rw [hch_done]
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hrest_bd => ?_
  have hsp_4 := hs4.1; have hx29_4 := hs4.2.1
  have hr4 : r4 = { r4 with
      x19 := e.bufPtrPtr, x21 := BitVec.ofNat 64 rest.length,
      x29 := e.sp0 + 160#64, sp := e.sp0 } := by
    cases r4; dsimp [ChainEnv.sp0] at hsp_4 hx29_4 h19_4 h21_4; subst hsp_4 hx29_4 h19_4 h21_4; rfl
  rw [hr4]; dsimp only [ChainMergeSavedArea, ptsToU64, ChainEnv.sp0]
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  sym_steps; sym_branch hls_end
  swap; · simp at hls_end
  sym_steps; sym_stack_free; sym_bind_regs rRet
  refine AtomSep.Reaches.ret (rb0 := e.rb) rfl (chainMergeSavedRegs_csp (rEnd := rRet) hs4) ?_
  refine Entails.trans ?_ (bupd_intro _)
  have hpack_c := pack_cursor hbpp hsl hrest_bd; dsimp only [ptsToU64] at hpack_c
  sep_rw [hpack_c]; sep_rw [protoChainCapOwn_to_own]; sep_rw [hexit pa4 sa4]
  have hpa_end : physAvail - chainDecodePhys pops ch ≤ pa4 := by
    dsimp only [chMid] at hpa4
    dsimp only [chainDecodePhys, chainInnerDecodePhys, DESER_POOL_WARMUP_PHYS, List.length_nil,
      pa3, pa2, pa1] at hpa4 hpa_eq ⊢
    omega
  have hsa_end : slotsAvail - chainDecodeSlots pops ch ≤ sa4 := by
    dsimp only [chMid] at hsa4
    dsimp only [chainDecodeSlots, chainInnerDecodeSlots, DESER_POOL_WARMUP_SLOTS, List.length_nil,
      sa3, sa2, sa1] at hsa4 hsa_eq ⊢
    omega
  sep_rw [hrec4]
  rw [Nat.add_comm (chainMergeSubStack m' pops) 240]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa4)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa4)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, hpa_end, hsa_end⟩ Entails.rfl)))
  sep_frame

theorem handshake_chain_merge_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) :
    AbiCallOk onExit (pl.atomAddr handshakeMessageMergeChainAtom.id) ctx
      (handshakeChainMergeFreshSpec m pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest
        physAvail slotsAvail) := by
  have hcode := ws_ctx_merge_chain hctx
  have hv34 := hpl.no_veneers handshakeMessageMergeChainAtom.id 0x34
  obtain ⟨_, pool⟩ := hpool
  obtain ⟨DeserIface, hblk_d, hm_d, hms_d, hrs_d, hfs_d, h64_d,
    henter_d, hexit_d, hreheap_d, halloc_d⟩ := pool.deser_pool
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeChainMergeFreshSpec]
  let body := encodeChainRaw ch; let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  let bs := vBs ++ (body ++ rest)
  refine LibsignalBinary.Proofs.Cli.HandshakeBase.reaches_pure_4th fun ⟨hx0_wt, hx1_in, hx2_in, hch_al, hch104,
    _hbody24, hch_b, hbs62, hpa_in, hsa_in⟩ => ?_
  subst hx1_in hx2_in
  dsimp only [chainDecodePhys, chainDecodeSlots] at hpa_in hsa_in
  let pa0 := physAvail - DESER_POOL_WARMUP_PHYS; let sa0 := slotsAvail - DESER_POOL_WARMUP_SLOTS
  have hpa_eq : DESER_POOL_WARMUP_PHYS + pa0 = physAvail := by
    dsimp only [pa0, DESER_POOL_WARMUP_PHYS]; omega
  have hsa_eq : DESER_POOL_WARMUP_SLOTS + sa0 = slotsAvail := by
    dsimp only [sa0, DESER_POOL_WARMUP_SLOTS]; omega
  have henter0 : m.Heap physAvail slotsAvail ⊢ ∃ₛ gid0, (DeserIface gid0).Heap pa0 sa0 := by
    rw [← hpa_eq, ← hsa_eq]; exact henter_d pa0 sa0
  sep_rw [henter0]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  let m' := DeserIface gid0
  have hblk : m'.Block = m.Block := hblk_d gid0
  have hcms_eq : chainMergeSubStack m' pops = chainMergeSubStack m pops :=
    chainMergeSubStack_congr m' m pops (hms_d gid0) (hrs_d gid0) (hfs_d gid0)
  have hwire' : ProtocolExtWire onExit pl ctx m' := hreheap_d gid0 pext.wire
  have hslow' : SlowVarintDep ctx m' := pext.decode_varint_slow_iface_ok m' (hm_d gid0) (h64_d gid0)
  have hdec_st := (chainMergeSubStack_bounds m' pops).1
  rw [← hcms_eq]
  refine reaches_stack_bd (by sep_frame; exact Entails.rfl) fun hsp240 => ?_
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl _ => ?_
  sym_stack_alloc 240
  let sp0 := rb.sp - 240#64
  have hsp0_bd : sp0.toNat + 240 ≤ 2 ^ 64 := sp_sub240_bound hsp240
  have hu240 := ptsToUninit_eq_chunks sp0 [160, 16, 8, 8, 16, 16, 16] (by decide) hsp0_bd
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hu240
  rw [show 240 + chainMergeSubStack m' pops - 240 = chainMergeSubStack m' pops by omega,
    show ptsToUninit (rb.sp - 240#64) 240 = ptsToUninit sp0 240 from rfl, hu240]
  dsimp only [sp0]
  have hwmask := and_ff_u32_eq_two hx0_wt
  sym_steps; sym_branch hbne_wt
  · exfalso; rw [hwmask] at hbne_wt; simp at hbne_wt
  sym_steps
  have hdec_len : vBs.length + (body.length + rest.length) < 2 ^ 64 := by
    dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62; omega
  have hp72 : mallocPhysCost 72 ≤ pa0 := by dsimp only [pa0, DESER_POOL_WARMUP_PHYS]; omega
  have hs72 : mallocSlotsCost 72 ≤ sa0 := by dsimp only [sa0, DESER_POOL_WARMUP_SLOTS]; omega
  have hs0 : ChainMergeSavedRegs rb { rb with x29 := sp0 + 160#64, sp := sp0 } :=
    ⟨rfl, rfl, rfl, rfl, rfl, simdCsEq_refl rb⟩
  sym_call (ws_handshake_decode_varint_encode_ok m' rb.x2 slicePtr dataPtr dq
    (BitVec.ofNat 64 body.length) (body ++ rest) pa0 sa0 hpl hctx hwire'
    (hslow' rb.x2 slicePtr dataPtr .full dq bs pa0 sa0))
  have hcs_len : CalleeSavedPreserved _ _ := ‹_›
  have hs_len := chainMergeSavedRegs_after_call hs0 hcs_len
  sym_open_inv as ⟨hx0_len, hx1_len⟩
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hbody_bd⟩
  let p0 := dataPtr + BitVec.ofNat 64 vBs.length
  change p0.toNat + (body ++ rest).length ≤ 2 ^ 64 at hbody_bd
  have hsplit_v : ptsTo dataPtr dq bs = (ptsTo dataPtr dq vBs ∗ ptsTo p0 dq (body ++ rest)) :=
    ptsTo_append (by dsimp only [bs, vBs, body] at hbs62 ⊢; simp only [List.length_append] at hbs62 ⊢; omega)
  rw [hx0_len, hx1_len]; sep_rw [hsplit_v]; sym_steps; sym_branch hbhs_sub
  swap
  · exfalso
    exact bv64_not_le_add (a := body.length) (b := rest.length) (by omega)
      (by simpa [List.length_append] using hbhs_sub)
  try simp only [List.length_append]
  rw [bv64_sub_add_ofNat (a := body.length) (b := rest.length) (by omega)]; sym_steps to 0xa8; sym_bind_regs rA8; rw [← hblk]
  have hpack_c0 := pack_cursor hbpp hsl hbody_bd
  rw [List.length_append] at hpack_c0; sep_rw [hpack_c0]
  let e : ChainEnv (ctx := ctx) m' pops :=
    ⟨rb.x1, rb.x2, slicePtr, dq, rb, hsp, hsp240, hch_al, hch104, hpl, hctx, hrt_ctx, hrt,
     hcode, hwire', halloc_d gid0, pext.grow_one_mk_iface_ok m' (hm_d gid0), hslow'⟩
  refine Reaches.mono_pre ?_
    (chain_body_at_a8 (m := m) e dataPtr ch rest physAvail slotsAvail pa0 sa0 rA8
      (hexit_d gid0) hch_b hbs62 (by dsimp [pa0, DESER_POOL_WARMUP_PHYS]; omega)
      (by dsimp [sa0, DESER_POOL_WARMUP_SLOTS]; omega) hpa_eq hsa_eq
      (chainMergeSavedRegs_upd rA8 hs_len
        (hx26 := hcs_len.x26_eq.symm) (hx27 := hcs_len.x27_eq.symm) (hx28 := hcs_len.x28_eq.symm))
      rfl rfl rfl rfl rfl rfl)
  dsimp only [ChainMergeSavedArea, ChainEnv.sp0, ptsToU64, e]; sep_frame

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1
